# Bridging Neurosymbolic AI and Planning — code and data

Code and data for the small experiment in

> Luc De Raedt and Vasilis Manginas. **Bridging Neurosymbolic AI and Planning.**
> AAAI-27 Senior Member Track, 2027.

The experiment is neurosymbolic conformant planning on Search and Rescue. A CNN
reads the rendered scene and outputs a distribution over the person's location.
The distribution is conditioned on the domain constraints, and two off-the-shelf
conformant probabilistic planners (Probabilistic-FF and P-CPCES) each find a
plan that reaches the goal with probability at least τ = 0.60.

## Reproduce

On macOS with Apple Silicon, with [uv](https://docs.astral.sh/uv/) and the Xcode
Command Line Tools (`xcode-select --install`) installed, run:

```bash
./reproduce.sh
```

This regenerates Figure 1a and Figure 2 of the paper in `results/figures/`, then
checks the numbers behind them (belief, posterior, plans, success probability)
against `expected/expected.json`. The figures as printed in the paper are in
`expected/figures/`.

## Contents

```
reproduce.sh           the single command
src/paper.py           the pipeline behind the paper's figures
src/                   instance generation, rendering, CNN, PDDL conversion, plan checking, plotting
data/sar4.npz          the Search and Rescue image dataset (4x4 boards, 64x64 px)
data/cnn_step28.pt     the trained CNN checkpoint used in the paper
expected/              the paper's figures and the numbers they show
planners/              Probabilistic-FF (patched to build on macOS) and Probabilistic-CPCES
```

The files in `data/` were produced as follows. These steps are not part of
`reproduce.sh`, which uses the shipped files.

```bash
python3 src/sardata.py --n 4 --px 64 --samples 24000 --seed 0 --out data/sar4.npz
python3 src/sarcnn_torch.py --data data/sar4.npz --out model/sar4.pt --epochs 2 \
        --eval-every 4 --stop-top1 0.97 --select-top1 0.35 --seed 0
# data/cnn_step28.pt is model/step_00028.pt, the checkpoint selected by --select-top1
```
The code is released under the MIT licence (`LICENSE`). For third-party software and
data, and the changes made to them, see `THIRD_PARTY.md`.
