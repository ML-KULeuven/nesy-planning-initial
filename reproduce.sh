#!/usr/bin/env bash
# Reproduce every experimental result in the paper:
#   1. create a Python virtualenv (.venv) with pinned dependencies
#   2. build Probabilistic-FF (P-CPCES ships prebuilt arm64 helpers)
#   3. run the pipeline and check its numbers against expected/expected.json
#
# Requirements: macOS on Apple Silicon, uv, Xcode Command Line Tools.
# Everything is written inside this directory. Steps 1-2 are skipped if done.
set -euo pipefail
cd "$(dirname "$0")"

[ "$(uname -sm)" = "Darwin arm64" ] \
  || { echo "This release supports macOS on Apple Silicon only (got: $(uname -sm))."; exit 1; }

echo "== 1/3  Python environment"
command -v uv >/dev/null || { echo "uv is required: https://docs.astral.sh/uv/getting-started/installation/"; exit 1; }
if ! .venv/bin/python -c "import torch, nnf, z3, pysat, matplotlib" 2>/dev/null; then
  rm -rf .venv
  uv venv --python 3.12 .venv            # the version that produced the paper
  uv pip install --python .venv/bin/python -r requirements.txt
fi
# P-CPCES needs nnf.dsharp.compile to also return var_labels (see its readme).
.venv/bin/python - <<'PY'
import importlib.util, io
p = importlib.util.find_spec("nnf.dsharp").origin
s = io.open(p, encoding="utf-8").read()
if "return result, var_labels" not in s:
    assert "\n    return result\n" in s, "unexpected nnf version: " + p
    io.open(p, "w", encoding="utf-8").write(
        s.replace("\n    return result\n", "\n    return result, var_labels\n", 1))
PY

echo "== 2/3  Planners"
[ -x planners/probabilistic-ff/ff ] || planners/probabilistic-ff/build.sh
chmod +x planners/probabilistic-cpces/classical_planner/ff planners/probabilistic-cpces/NNFCompiler/dsharp
xattr -dr com.apple.quarantine planners/probabilistic-cpces 2>/dev/null || true

echo "== 3/3  Experiments"
.venv/bin/python src/paper.py --out results
