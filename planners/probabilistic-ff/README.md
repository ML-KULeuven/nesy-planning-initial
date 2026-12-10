# probabilistic-ff — macOS (Apple Silicon) port

Probabilistic-FF, a **conformant probabilistic planner**: it finds a single action
sequence that reaches the goal with probability ≥ τ, given a probability distribution
over the initial state and probabilistic action effects, with **no observations during
execution**.

Domshlak & Hoffmann, *Probabilistic Planning via Heuristic Forward Search and Weighted
Model Counting*, JAIR 30 (2007). Forked from
[dtolpin/probabilistic-ff](https://github.com/dtolpin/probabilistic-ff), which forks
Jörg Hoffmann's original.

This fork makes it build and run on Apple Silicon macOS with Apple clang, and **fixes a
genuine bug in the planner** that corrupted the relaxed-plan heuristic on every
probabilistic query.

---

## Build

```
./build.sh
```

**Use `build.sh`, not `make`.** `make` alone builds `ff` but does not install the Cachet
weighted model counter, which `ff` invokes at run time through a **hardcoded path**,
`~/CACHET/cachet`. That path is outside the repository, so no `git clone` can create it.
Without it, `ff` parses your input, prints `... done.`, and then fails with:

```
can't open Catchet's answer file
```

`build.sh` checks the toolchain, builds Cachet, installs `cachet` to `~/CACHET/`, builds
`ff`, and runs the validation suite. `./build.sh clean` does the same from scratch.

Requirements: Xcode Command Line Tools only (clang, make, flex, bison). No Homebrew
packages. Verified on arm64 macOS with Apple clang 21 and Apple's bison 2.3.

Expected final line: `5 passed, 0 failed`.

## Run

```
./ff -p /path/to/dir/ -o domain.pddl -f problem.pddl
```

`-p` is a path *prefix* and needs the trailing slash; `-o` and `-f` are filenames
relative to it.

Note the input language is **not PPDDL**: priors are `(cpt <atom> <p>)`, constraints are
`(or ...)` / `(oneof ...)`, real preconditions must be written as conditional effects,
and the threshold goes inline in the goal — `(:goal 0.85 (and ...))`. See
[PORTING.md, Part 4](PORTING.md) before writing any domain.

## Validate

```
./validation/run.sh
```

Five cases with hand-computed posteriors, each bracketed by a τ that must be met and a τ
that must not, so a wrong probability cannot slip through. They cover the factored
prior, `or`-constraint conditioning **with renormalisation**, fusion of correlated
network outputs, and probabilistic effects.

**Run this after any change to the planner, and treat a failure as blocking.**

---

## Repository layout

Only a handful of things here are ours; the rest is inherited 2007 code.

| | |
|---|---|
| `README.md`, `PORTING.md` | this port: what changed, what's still broken |
| `build.sh` | the only build entry point you should use |
| `validation/` | five bracketed probability tests — run after any change |
| `makefile` | patched flags (see PORTING.md item 5) |
| `relax.cpp` | contains the one real bug fix (`PFF_EFF_P`, PORTING.md Part 2) |
| `*.c`, `*.h`, `*.cpp` | Probabilistic-FF / Conformant-FF, upstream |
| `scan-*.y`, `lex-*.l` | bison/flex PDDL grammars (patched, item 4) |
| `Cachet-1.21-wmc/` | the weighted model counter — third party, built by `build.sh` |
| `MiniSat_v1.14/` | **unused.** The MiniSat compiled into `ff` is the *top-level* `Solver.cpp`, `Global.h`, `Heap.h`, `SolverTypes.h`, `Sort.h`, `VarOrder.h`. This directory is only a `-L` path containing no library — kept because it holds MiniSat's LICENSE. |

Build products (`*.o`, `ff`, generated `lex.*.c` / `scan-*.tab.c`, Cachet's `libsat.a`
and `cachet`) are gitignored. `build.sh` also untracks the two Cachet binaries that
upstream committed, so `git status` stays clean.

---

## Read PORTING.md

[`PORTING.md`](PORTING.md) documents:

- **Part 1** — nine build fixes for the modern toolchain, each with its error message,
  the fix, and the residual risk.
- **Part 2** — the real defect: `gef_conn[-1]` in the probabilistic goal preselection.
  It read 200 bytes before an array on **every query with τ < 1**. glibc returned
  harmless padding, so it never crashed on Linux — it just fed garbage into the
  heuristic's ordering decisions. macOS faults instead. Fixed at 11 sites.
  **This means plan lengths and timings will not match published Probabilistic-FF
  results.**
- **Part 3** — thirteen known issues, ordered by risk. Four could in principle affect
  results, including an undiagnosed use-after-free and a silent renormalisation failure
  for `or` constraints over 0-ary predicates.
- **Part 4** — input-language traps that will otherwise cost you an afternoon each.

## Provenance

Everything in this fork was arrived at empirically: each change traced to a specific
compiler error, sanitizer report, or crash backtrace, and the numerical behaviour
checked against hand-computed posteriors. Nothing was changed speculatively. The one
non-portability change — the `gef_conn[-1]` guard — matches a guard the original author
wrote himself elsewhere in the same file and left commented out.
