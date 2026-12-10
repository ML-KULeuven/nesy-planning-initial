#!/usr/bin/env python3
"""
sarcnn_torch.py -- the PyTorch implementation of the person-location CNN.

Architecture and training protocol:

    input 64x64x3, scaled to [-0.5, 0.5]
    conv 3x3, 3->8,   pad 1 -> ReLU -> maxpool 2x2
    conv 3x3, 8->16,  pad 1 -> ReLU -> maxpool 2x2
    conv 3x3, 16->32, pad 1 -> ReLU -> maxpool 2x2
    flatten (in NHWC order) -> linear -> n*n logits -> softmax
    He init - Adam lr 1e-3 - batch 128 - cross-entropy

Checkpoints are torch state_dicts (.pt), loaded through `load_model` /
`belief_for` below; this module is the only thing that computes a belief.

    python3 sarcnn_torch.py --data data/sar4.npz --out model/sar4.pt
"""
import argparse, json, os, sys, time

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


class Net(nn.Module):
    def __init__(self, px, ncls, chans=(8, 16, 32)):
        super().__init__()
        c1, c2, c3 = chans
        self.c1 = nn.Conv2d(3, c1, 3, padding=1)
        self.c2 = nn.Conv2d(c1, c2, 3, padding=1)
        self.c3 = nn.Conv2d(c2, c3, 3, padding=1)
        self.fc = nn.Linear((px // 8) * (px // 8) * c3, ncls)
        for m in (self.c1, self.c2, self.c3, self.fc):
            nn.init.kaiming_normal_(m.weight, nonlinearity="relu")
            nn.init.zeros_(m.bias)

    def forward(self, x):                       # x: (N, 3, H, W)
        for c in (self.c1, self.c2, self.c3):
            x = F.max_pool2d(F.relu(c(x)), 2)
        # flatten in NHWC order, so cell k of the output corresponds to grid
        # position (k // n, k % n) in the same order the PDDL emitter uses
        x = x.permute(0, 2, 3, 1).reshape(x.shape[0], -1)
        return self.fc(x)


def save_ckpt(net, path, n, px, step):
    torch.save({"state": net.state_dict(), "n": n, "px": px, "step": step}, path)


def load_model(path):
    """Checkpoint -> (net in eval mode, grid size n, image size px)."""
    d = torch.load(path, map_location="cpu", weights_only=False)
    net = Net(int(d["px"]), int(d["n"]) ** 2)
    net.load_state_dict(d["state"])
    net.eval()
    return net, int(d["n"]), int(d["px"])


def belief_for(model_path, img, n, true_idx=None):
    """The network's softmax over the n*n cells, as {cell name: probability}.

    This IS `:neural-init`. Nothing is masked: mass the network puts on wall
    cells stays there, and `:constraints` is what removes it."""
    net, nn_, _ = load_model(model_path)
    with torch.no_grad():
        x = torch.tensor(prep(img[None]).transpose(0, 3, 1, 2))
        p = F.softmax(net(x), 1)[0].numpy()
    return {"f%d-%df" % (k // n, k % n): float(p[k]) for k in range(n * n)}


def prep(X):
    return (X.astype(np.float32) / 255.0 - 0.5)


def evaluate(net, X, y, bs=512):
    net.eval()
    correct = top1 = nll = 0.0
    with torch.no_grad():
        for i in range(0, len(X), bs):
            xb = torch.tensor(prep(X[i:i + bs]).transpose(0, 3, 1, 2))
            yb = torch.tensor(y[i:i + bs])
            logits = net(xb)
            p = F.softmax(logits, 1)
            correct += (p.argmax(1) == yb).sum().item()
            top1 += p.max(1).values.sum().item()
            nll += F.cross_entropy(logits, yb, reduction="sum").item()
    net.train()
    return correct / len(X), top1 / len(X), nll / len(X)


def train(a):
    torch.manual_seed(a.seed)
    np.random.seed(a.seed)
    d = np.load(a.data)
    X, y, n, split = d["X"], d["y"], int(d["n"]), d["split"]
    Xtr, ytr = X[split == 0], y[split == 0]
    Xva, yva = X[split == 1], y[split == 1]
    Xte, yte = X[split == 2], y[split == 2]
    Xse, yse = X[split == 3], y[split == 3]

    px = X.shape[1]
    net = Net(px, n * n)
    opt = torch.optim.Adam(net.parameters(), lr=a.lr)
    outdir = os.path.dirname(a.out) or "."
    os.makedirs(outdir, exist_ok=True)
    print("torch %s | train %d  val %d  test %d  seen %d | %d params"
          % (torch.__version__, len(Xtr), len(Xva), len(Xte), len(Xse),
             sum(p.numel() for p in net.parameters())))

    Xs, ys = Xva[:a.val_subset], yva[:a.val_subset]
    hist, step = [], 0
    rng = np.random.default_rng(a.seed)

    def snapshot():
        acc, t1, nll = evaluate(net, Xs, ys)
        path = os.path.join(outdir, "step_%05d.pt" % step)
        save_ckpt(net, path, n, px, step)
        hist.append(dict(step=step, val_acc=float(acc), val_top1=float(t1),
                         val_nll=float(nll), path=path))
        print("step %5d  val acc %.3f   val mean top-1 %.3f   nll %.3f"
              % (step, acc, t1, nll))
        return t1

    snapshot()
    stop = False
    for ep in range(1, a.epochs + 1):
        if stop:
            break
        idx = rng.permutation(len(Xtr))
        for i in range(0, len(idx) - a.batch + 1, a.batch):
            bi = idx[i:i + a.batch]
            xb = torch.tensor(prep(Xtr[bi]).transpose(0, 3, 1, 2))
            yb = torch.tensor(ytr[bi])
            opt.zero_grad()
            F.cross_entropy(net(xb), yb).backward()
            opt.step()
            step += 1
            if step % a.eval_every == 0:
                if snapshot() >= a.stop_top1 or step >= a.max_steps > 0:
                    stop = True
                    break

    picked = next((h for h in hist if h["val_top1"] >= a.select_top1), hist[-1])
    print("\nselection rule: earliest checkpoint with val mean top-1 >= %.2f"
          % a.select_top1)
    print("selected step %d (val top-1 %.3f)" % (picked["step"], picked["val_top1"]))

    net.load_state_dict(torch.load(picked["path"], map_location="cpu",
                                   weights_only=False)["state"])

    report = {}
    for nm, (Xq, yq) in (("val", (Xva, yva)), ("test", (Xte, yte)),
                         ("seen", (Xse, yse))):
        acc, t1, nll = evaluate(net, Xq, yq)
        report[nm] = dict(acc=float(acc), mean_top1=float(t1), nll=float(nll),
                          n=int(len(Xq)))
        print("  %-5s (%5d imgs)  acc %.3f   mean top-1 %.3f   nll %.3f"
              % (nm, len(Xq), acc, t1, nll))
    report["seen_minus_test_acc"] = report["seen"]["acc"] - report["test"]["acc"]
    print("  gap seen-scene minus unseen-scene accuracy: %+.3f"
          % report["seen_minus_test_acc"])

    save_ckpt(net, a.out, n, px, picked["step"])
    json.dump(dict(framework="pytorch", torch=torch.__version__,
                   history=hist, selected=picked, report=report),
              open(os.path.join(outdir, "history.json"), "w"), indent=1)
    print("saved %s  (+ %d step checkpoints)" % (a.out, len(hist)))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", default="data/sar4.npz")
    ap.add_argument("--out", default="model/sar4.pt")
    ap.add_argument("--epochs", type=int, default=2)
    ap.add_argument("--batch", type=int, default=128)
    ap.add_argument("--lr", type=float, default=1e-3)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--eval-every", type=int, default=4)
    ap.add_argument("--max-steps", type=int, default=0)
    ap.add_argument("--stop-top1", type=float, default=0.97)
    ap.add_argument("--select-top1", type=float, default=0.35)
    ap.add_argument("--val-subset", type=int, default=512)
    train(ap.parse_args())
