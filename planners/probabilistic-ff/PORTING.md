# Probabilistic-FF on macOS (Apple Silicon) — what was changed and why

This is a fork of [dtolpin/probabilistic-ff](https://github.com/dtolpin/probabilistic-ff),
itself a fork of Jörg Hoffmann's Probabilistic-FF (Domshlak & Hoffmann,
*Probabilistic Planning via Heuristic Forward Search and Weighted Model Counting*,
JAIR 30, 2007). The planner is C/C++ from ~2007 and does not build with a modern
toolchain unmodified.

**Everything here has been verified on the machine described under
[Verified environment](#verified-environment). It has not been tested anywhere else.**


> **Release note (AAAI-SMT 2027 code release).** The hard-coded
> `~/CACHET/cachet` path described below has since been replaced: `ff` now runs
> the binary named by the `PFF_CACHET` environment variable (falling back to
> `cachet` on the `PATH`), and `build.sh` no longer writes anything outside this
> directory. `reproduce.sh` sets `PFF_CACHET` for you. The validation suite
> mentioned below is not part of this release.

---

## Quick start

```
./build.sh          # builds Cachet, installs cachet, builds ff, runs validation
./build.sh clean    # same, from scratch
```

Expected final output: `5 passed, 0 failed`.

Then:

```
./ff -p /path/to/dir/ -o domain.pddl -f problem.pddl
```

The `-p` path is a *prefix* and needs the trailing slash; `-o` and `-f` are filenames
relative to it.

### One thing `git pull` cannot give you

`ff` shells out to the Cachet model counter through a **hardcoded absolute path**:

```c
system( "~/CACHET/cachet CNF -c 100000" );   // relax.cpp, state_transitions.cpp
```

`~/CACHET/cachet` lives outside the repository. `build.sh` installs it. If you clone
this and run `make` by hand instead, `ff` will parse your files, print
`... done.`, and then die with **`can't open Catchet's answer file`**. That is the
single most likely way for a fresh checkout to appear broken.

---

## Verified environment

| | |
|---|---|
| Hardware | Apple M5 (arm64) |
| OS | macOS Tahoe 26.3.1 (Darwin 25.3) |
| Compiler | Apple clang 21.0.0 — **not** Homebrew GCC |
| flex / bison | Xcode Command Line Tools; bison **2.3** (Apple's) |
| Everything else | none — no Homebrew packages required |

`-fpermissive` is **not** used. That flag is GCC-only and my first attempt assumed it
would be needed; the `hash.h` change (item 7) removes the need for it, so plain Apple
clang suffices.

---

## Part 1 — portability fixes

Nothing in this section changes what the planner computes. Each is a
2026-toolchain incompatibility in 2007 code.

### 1. `Global.h` — `uint` typedef collides with the system one

**Symptom:** `error: typedef redefinition with different types ('unsigned long' vs 'unsigned int')`

macOS `<sys/types.h>` declares `typedef unsigned int uint;` ("Sys V compatibility").
The bundled MiniSat header declares it as `unsigned long`.

**Fix:** changed to `typedef unsigned int uint;`. Redefining a typedef with the *same*
type is legal, so this works whether or not `<sys/types.h>` is in scope.

**A wrong turn worth recording:** deleting the typedef outright (which is what works on
Linux, where glibc always supplies it) breaks `Solver.cpp`, because `<sys/types.h>` is
not on that translation unit's include path — you get `unknown type name 'uint'`.

**Risk:** `uint` is now 32-bit rather than 64-bit. This matches what it resolved to on
Linux/glibc, and all validation passes, but MiniSat's uses of `uint` were not audited
for anything needing more than 32 bits.

### 2. `Global.h` — MiniSat's "vec is non-copyable" trick

**Symptom:** `error: implicit instantiation of undefined template 'STATIC_ASSERTION_FAILURE<false>'`

MiniSat prevents copying a `vec<T>` by giving `operator=` and the copy constructor
bodies that instantiate a deliberately-undefined template. 2007 compilers only errored
if those members were actually *used*; clang instantiates eagerly.

**Fix:** the two members are now declared without bodies. Copying a `vec` is still
forbidden — it becomes a **link** error rather than a **compile** error.

**Risk:** if future code ever copies a `vec`, you get an obscure undefined-symbol
message instead of a clear diagnostic. Nothing in the current tree does.

### 3. Global `end` collides with `std::end`

**Symptom:** `error: reference to 'end' is ambiguous` — candidates `::end` and
`std::__1::end` from libc++'s `__iterator/access.h` and `initializer_list`.

The planner declares `extern struct tms start, end;` for timing. Three translation
units are C++ and pull in libc++.

**Fix:** renamed the global to `ff_end` across `ff.h`, `main.c`, `relax.cpp`,
`repeated_states.c`, `state_transitions.cpp` (~130 lines, purely mechanical: the
`TIME()` macro and every `times( &end )`).

**Risk:** none. The definition was renamed too, so any missed reference is a compile or
link error, and the tree builds clean.

### 4. Bison/flex parsers — implicit function declarations

**Symptom:** `error: call to undeclared function 'fcterr' / 'fct_pddllex' / 'fct_pddlerror';
ISO C99 and later do not support implicit function declarations`

clang ≥ 16 makes implicit declarations a hard error. The original makefile's `-ansi`
(C89) permitted them; removing it exposed this.

**Fix, in three parts:**

- `-Wno-implicit-function-declaration` in `CFLAGS`, restoring the behaviour GCC still
  has by default.
- Added prototypes `void fcterr(int, char*)` / `void opserr(int, char*)` to the `%{ %}`
  prologues of `scan-fct_pddl.y` / `scan-ops_pddl.y`. These are needed *in addition* to
  the flag, because they return `void` while an implicit declaration assumes `int` —
  producing `error: conflicting types for 'fcterr'`.
- Renamed their parameter `errno` → `err_code`. **`errno` is a macro on macOS**
  (`#define errno (*__error())`), and once a prototype existed, clang reported the
  byte-identical declaration and definition as conflicting types.

**Deliberately not fixed:** `yyerror` has **no** prototype. It is defined as
`int yyerror(char *msg)` but called with **zero arguments** at `scan-fct_pddl.y:191`.
Adding an honest prototype would turn that into a too-few-arguments error. It relies on
the implicit declaration, which is why the `-Wno-` flag above cannot simply be dropped.

### 5. `makefile` — compiler flags

| was | now | why |
|---|---|---|
| `CFLAGS = -O6 -g -ansi` | `-O2 -g -fcommon -Wno-implicit-function-declaration` | see below |
| `CPPFLAGS` commented out | `-O2 -g -w` | C++ was being built with *no* flags at all, including no optimisation |

- `-O6` is not a clang level (it warns and uses `-O3`).
- **`-fcommon` is required.** clang defaults to `-fno-common`. Six globals are declared
  *identically* in both `search.c` and `repeated_states.c`
  (`lehc_hash_entry`, `lnum_ehc_hash_entry`, `lchanged_ehc_entry`,
  `lchanged_ehc_entrys`, `lnum_changed_ehc_entrys`, `lbfs_hash_entry`), plus
  `gbracket_count` in `main.c` and both lexers. The code was written for the
  pre-GCC-10 default where tentative definitions merge. **I verified the declarations
  are identical in type and size**, so merging reproduces the original semantics rather
  than papering over a conflict.
- `-w` silences warnings, which is a convenience, not a virtue — see Known issues.

### 6. `Cachet-1.21-wmc/hash.h` — Linux-only headers

**Symptom:** `fatal error: 'linux/kernel.h' file not found`

`hash.h` included `<linux/kernel.h>`, `<linux/sys.h>` and `<sys/sysinfo.h>`, none of
which exist on macOS (and `linux/sys.h` no longer exists on Linux either).

**Fix:** removed all three, and the `struct sysinfo si;` member they were there for.
That member is **never used** — every reference to it in the file is commented out.

### 7. `Cachet-1.21-wmc/hash.h` — extra qualification

**Symptom:** `error: extra qualification on member 'in_hash_table'`

Two declarations inside `class CHashTable` were written as
`bool CHashTable::in_hash_table(...)`. That is invalid C++; g++ tolerates it under
`-fpermissive`, clang does not.

**Fix:** stripped the redundant `CHashTable::`. **This is what makes a pure-clang build
possible** and removes any need for `-fpermissive`.

### 8. `libsat.a` must be rebuilt

**Symptom:** `ld: archive member '/' not a mach-o file in 'Cachet-1.21-wmc/libsat.a'`

The archive committed upstream is a prebuilt 32-bit x86 binary. `build.sh` always
rebuilds it.

### 9. `cachet` must be installed at `~/CACHET/cachet`

Covered under [Quick start](#quick-start). Repeated here because it is the one step a
`git pull` cannot perform for you.

---

## Part 2 — an actual bug in Probabilistic-FF

Items 1–9 are porting. **This one is a genuine defect in the planner**, and it is in the
probabilistic machinery specifically.

### `gef_conn[-1]` in `select_disjunctions_supported_by_formula` (`relax.cpp`)

**Symptom on macOS:** `zsh: bus error`, non-deterministically in either enforced
hill-climbing or best-first search, on anything beyond a trivial instance. Under
AddressSanitizer: `BUS on unknown address ... relax.cpp:9411`, with `x10 = -200`,
`x11 = 200` — an index of **−1** into an array of 200-byte elements.

**The defect.** In the probabilistic goal preselection, support-graph edges are stored
in `in_efs[]` / `pfatherefs[][][]`. An entry of **−1** is legitimate and means *this
edge is not produced by an action effect* — a noop / persistence edge. The code knows
this: `select_disjunctions_supported_by_formula` explicitly tests
`p[gfti][i]->in_efs[j] != -1` about 36 lines earlier. But the `eff_p` comparisons then
index `gef_conn[ in_efs[j] ]` **without the check**, reading 200 bytes before the array.

**When it triggers.** `initialize_goals` calls `preselect_P_actions` only when
`ggoal_percent < 100`. Since τ is a probability in (0,1], that means **every genuinely
probabilistic query hits this**. The sole exception is τ = 1.0 exactly — "reach the goal
with certainty" — which PFF special-cases and which is really classical conformant
planning, not probabilistic planning. So in practice: every query you would actually run
this planner for.

**Why nobody noticed.** Under glibc, `gef_conn[-1]` reads allocated heap padding: no
fault, just garbage. On macOS that address is unmapped.

**The fix.** A guard applied at 11 sites:

```c
#define PFF_EFF_P(e) ( ((e) >= 0) ? gef_conn[(e)].eff_p : 1.0 )
```

A noop edge is deterministic, so its probability is 1.

**Why 1.0 is certainly right, and not a guess.** The author wrote this exact guard
himself, in `rec_get_pnode_pathsweight` (commented out, `relax.cpp` ~line 8415):

```c
((pfatherefs[gfti][pnode][i] >= 0) ? gef_conn[pfatherefs[gfti][pnode][i]].eff_p : 1.0)
```

### This is not only a crash fix — read this bit

Before the fix, on Linux, the planner **did not crash but was comparing against
garbage**. Those comparisons order the "fathers" in the support graph, which steers the
relaxed-plan heuristic. So:

- Plans and search paths from an unpatched build were influenced by whatever bytes
  happened to precede `gef_conn`.
- Observed directly: the same 3-block instance produced a **6-step** plan on unpatched
  Linux and a **5-step** plan here after the fix.
- Published Probabilistic-FF results were produced by a build with this defect active.

The *probability* PFF reports should be unaffected — this is heuristic ordering, not the
weighted model count — and the validation suite supports that. But do not expect to
reproduce upstream timings or plan lengths exactly.

---

## Part 3 — known issues, unaddressed

Ordered by how much they should worry you.

### Unresolved, could in principle affect results

1. **Use-after-free.** AddressSanitizer aborts on `validation`-sized input with shadow
   bytes `fd` = *freed heap region*. **Not diagnosed.** The production build returns
   correct answers on every case we check, and a use-after-free reading not-yet-reused
   memory is usually benign — but "usually" is doing work in that sentence. To
   reproduce: rebuild with
   `CFLAGS="-O1 -g -fcommon -Wno-implicit-function-declaration -fsanitize=address" CPPFLAGS="-O1 -g -w -fsanitize=address"`
   and run without piping stderr away.

2. **Unguarded `gef_conn[in_efs[j]]` remains on debug paths.** Lines ~5109, ~7500,
   ~9441, ~9472 dereference `.op` the same way without a −1 check. They execute only
   under `gcmd_line.R && gcmd_line.debug`. **Running `ff -R -d <n>` will crash the same
   way.** Fixed only the `.eff_p` sites that run in normal operation.

3. **Never validated against upstream benchmarks.** Neither repo ships the JAIR-2007
   benchmark set (`probabilistic-ff-original` contains only a stray `p5-50` problem file
   with no matching domain). Correctness rests entirely on the five hand-computed cases
   in `validation/`. Getting Hoffmann's benchmark suite and comparing against published
   numbers is the obvious next validation step.

4. **`or` constraints over 0-ary predicates are filtered but NOT renormalised.**
   Measured on Linux: with unary predicates, priors 0.7/0.6 and `(or (on s1) (on s2))`
   gives the correct 0.477; the identical problem written with nullary predicates gives
   0.42, the unnormalised value, silently. **Not re-verified on macOS.**
   **Never use 0-ary predicates** — reify them (`(arm-empty ?g)` with a single gripper
   object). This matters for blocksworld, where `handempty` is the natural 0-ary
   predicate.

### Accepted risks from the patches themselves

5. **`-w` and `-Wno-implicit-function-declaration` hide diagnostics.** Nobody has read
   this code's warnings. Given item 1 exists, some of them are probably interesting.

6. **`uint` narrowed to 32 bits** (item 1) — matches Linux, unaudited.

7. **`-fcommon` merges globals** (item 5) — declarations verified identical, but this is
   inherited 2007 behaviour, not a design decision.

8. **`vec` copy became a link error** (item 2).

### Behavioural things that are not bugs

9. **Runtime varies enormously between identical runs.** The 3-block blocksworld
   instance: seconds in one Linux run, 147 s in another, 170 s on macOS. Do not treat
   any timing as reproducible.

10. **Build flags change the search path.** `-O0`, `-O2` and ASan builds explore
    differently and can return different (equally valid) plans. Pin your flags when
    reporting results.

11. **Hard limits that `exit(1)` with a message**, in
    `select_disjunctions_supported_by_formula`: 50 "Unode fathers", 10000 support-graph
    edges. Also in `ff.h`: `MAX_OUTCOMES` 6, `MAX_PLAN_LENGTH` 100,
    `MAX_RELEVANT_FACTS` 5000, `MAX_PREDICATES` 50, `MAX_ARITY` 5, `MAX_VARS` 15,
    `MAX_CONSTANTS` 2000, `MAX_OPERATORS` 50. Larger instances will hit these.

12. **`-D` (full repeated-states check) is disabled in this build** — the planner's own
    help says "nondet effs not implemented yet".

13. **Apple's bison is 2.3** and reports `conflicts: 1 shift/reduce` on both grammars.
    Pre-existing and benign, but a different bison version may not behave identically.

---

## Part 4 — input language gotchas

Not bugs; things that will cost you an afternoon if you don't know them.

**Preconditions must hold with certainty.** PFF inherits Conformant-FF's rule: an action
is applicable only if its precondition holds in *every* possible world. Measured with a
5-line domain, `P(p) = 0.8`, goal `g`, τ = 0.7:

| domain | result |
|---|---|
| `:precondition (p) :effect (g)` | **no plan** |
| `:precondition (and) :effect (when (p) (g))` | **plan found** |

Write real preconditions as **conditional effects**. The action then becomes
always-executable and a no-op where it doesn't apply — which is also the more faithful
model of a robot that attempts something and finds nothing there.

**Syntax.** Not PPDDL. `(cpt <atom> <p>)` for an independent prior, with `0 < p < 1`
strictly; `(cpt <atom> <p> (and <literals>))` for a CPT row; `(or <literals>)` and
`(oneof <atoms>)` for constraints, which are conditioned on and renormalised; `(multi ...)`
for multi-valued groups. The threshold is inline in the goal: `(:goal 0.85 (and ...))`.
Probability literals must match `[01]\.[0-9]+` — write `1.0`, never `1`.

**Probabilistic effects** are sibling `whenp` statements sharing a condition, and their
probabilities must sum to 1:

```lisp
:effect (and (whenp 0.90 (on ?x)) (whenp 0.10 (not (on ?x))))
```

A lone `whenp` fails with *"prob eff N of ACTION with only one alternative? check input."*
Maximum 6 outcomes.

**Lifted domains work.** `forall` inside conditional-effect conditions is fine. Put
static guards like `(not (= ?x ?y))` in `:precondition` (static facts are certain, so
they are legal preconditions) — putting them inside the `when` leaves useless ground
actions in the instantiation.

**No maximisation.** PFF answers only "is there a plan with P(goal) ≥ τ". It never
reports the achieved probability. Bisect on τ across runs to find the maximum.

**Failure is silent** — no "no plan found" message, just statistics with no plan block.
Detect by absence of `found legal plan`.

---

## Appendix — the validation suite

`./validation/run.sh` (also run by `build.sh`). Five cases, each with a hand-computed
posterior bracketed by a τ that must be met and a τ that must not, so a wrong
probability cannot pass:

| case | exercises | expected |
|---|---|---|
| independent Bernoullis 0.5 × 0.9 | the factored prior | 0.45 |
| `or` constraint, symmetric priors | conditioning **and** renormalisation | 0.3333 |
| `or` constraint, asymmetric priors | renormalisation, where its absence would show | 0.4773 |
| biconditional over redundant heads | fusing correlated network outputs | 0.6087 |
| `whenp 0.9` | probabilistic effects | 0.90 |

Between them these cover every mechanism a `:neural-init`-style encoding relies on.
**Run this after any change to the planner**, and treat a failure as blocking.
