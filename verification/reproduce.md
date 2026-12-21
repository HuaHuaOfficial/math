# Reproducing the Lean proofs

Import `ReciprocalSums` to access the four paper theorems. All names below
are in the `ReciprocalSums` namespace.

| Paper | Lean declaration | Scope |
|---|---|---|
| 1.2 | [`theorem_1_2`](../lean/ReciprocalSums.lean) | The five-variable threshold and the four-variable obstruction |
| 1.3 | [`theorem_1_3`](../lean/ReciprocalSums.lean) | Rational ranges, primitive endpoints, density and infinitude |
| 6.1 | [`theorem_6_1`](../lean/ReciprocalSums/Quantitative/Theorems.lean) | Five prime values with prescribed local valuations |
| 6.1 | [`theorem_6_1_open` and `theorem_6_1_selected`](../lean/ReciprocalSums/Quantitative/LocalOpenSets.lean) | Choice of congruence balls in the given p-adic open sets and the bound for any admissible choice |
| 10.1 | [`theorem_10_1`](../lean/ReciprocalSums/Quantitative/Theorems.lean) | One quadratic form and any fixed number `k ≥ 2` of linear forms |

The [count](../lean/ReciprocalSums/Quantitative/CongruenceClasses.lean)
is a lower bound of order `H² / (log H)^(k+1)` for **every sufficiently
large real H**. Each witness is a coprime integer pair in the specified open
rectangle at scale H. Removing the fixed local factors gives distinct primes
outside the prescribed set. The [general hypotheses](../lean/ReciprocalSums/Quantitative/GeneralHypotheses.lean)
allow the two coordinate forms in any positions. The proof uses a
[smaller rectangle](../lean/ReciprocalSums/Quantitative/PrimitivePairs.lean)
and [scale interpolation](../lean/ReciprocalSums/Quantitative/RealScales.lean)
to cover the full range of real scales. The quantitative development can
also be imported on its own as `ReciprocalSums.Quantitative.Theorems`.

Start in a fresh checkout of this revision. Use Git, Python 3.11 or later and
[elan](https://github.com/leanprover/elan) with its bin directory on PATH.
Use a short checkout path on Windows. The first run needs network access for
Lean 4.36.0 and the nine packages pinned in [lake-manifest.json](../lean/lake-manifest.json).
Mathlib is pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## From source

On Linux, run the following from the repository root. On Windows, replace
`python3` with `python` and use Git Bash for the optional checksum command.

```sh
sha256sum --quiet -c SHA256SUMS
cd lean
python3 build.py
lake exe cache get
lake env python3 build.py --compile -j 2
lake env lean --trust=0 --tstack=400000 -j2 --run VerifyTheorems.lean
lake env lean --trust=0 --tstack=400000 -j2 --run VerifyStatements.lean ../verification/statements.tsv
lake env lean --trust=0 --tstack=400000 -j2 --run VerifyClosure.lean
```

The cache command obtains public Mathlib build products. No precompiled
project objects are required. Leave the lockfile in place and avoid `lake update`.
If the public cache is unavailable, `lake build Mathlib` can build the pinned
external library locally. Allow substantial time and disk space for thousands
of Lean processes. Use `-j 1` on a memory-constrained machine.

[build.py](../lean/build.py) checks all source digests, dependency order and
reachability from the paper. Each logical module maps directly to its
path under `lean/`. For example, `ReciprocalSums.PrimeSelection.SimultaneousChoice`
is [this source](../lean/ReciprocalSums/PrimeSelection/SimultaneousChoice.lean).
The [inventory](../lean/sources.tsv) lists the module, source path, SHA-256
and compilation group. The compiler reads the options in
[lakefile.toml](../lean/lakefile.toml). No staging or renaming step is needed.

All 795 compact GRH modules use one `Dirichlet` configuration, including
`maxSynthPendingDepth=3`. In `SmoothMatrices`, the two projections now use
the matrix identity already obtained by simplification. Both build methods
apply the same options to the entire group.

After preparation and obtaining Mathlib, `lake build` is the native Lake
alternative to the bounded Python compilation step. Choose one build method
in a fresh checkout. The Python driver does not generate Lake traces.

For a controlled restart with the same sources, toolchain and build method,
`--start N` assumes the first N entries in the selected order have all finished.
`--end M` stops before zero-based index M. Parallel completion can be out of
order. Resume only at a completed batch boundary. A fresh build starts at zero.

## What the checks establish

* [VerifyTheorems.lean](../lean/VerifyTheorems.lean) replays both entry modules
  over their imports, audits the reachable axioms and checks eleven required
  links, including all four quantitative declarations' use of `all_frames`.
* [VerifyStatements.lean](../lean/VerifyStatements.lean) checks the presence
  of 22,147 named theorems in the [migration index](statements.tsv), including
  all six entry declarations. The index was produced from local baseline objects by
  translating the names referenced by the types, including generated proof
  constants, private declarations and module-derived instance names, and
  recording Lean's 64-bit hash of universe parameters and the type. It omits
  private, internal, duplicate and selected generated declarations. Missing
  or duplicate names, an incomplete index or differing paper fingerprints
  fail the check. Both local and CI verification require all 22,147 entries to match.
  Fingerprints are change detectors. They can differ
  for definitionally equal expressions and do not prove equivalence.
* [VerifyClosure.lean](../lean/VerifyClosure.lean) reads the compiled import
  graph from `ReciprocalSums`, including split module data. It requires 5,545
  project modules, rejects project axioms and replays safe declarations in
  Lean's kernel in 33 stages. The first 32 process 1,723 split modules by
  dependency depth using exported interfaces of earlier layers. The final
  stage imports these checked modules and replays the remaining 3,822 modules
  before auditing the theorem roots. Each stage runs in a fresh process.
  Use the command above without extra arguments for a full local replay.
  Passing an inventory and a zero-based stage index checks only that stage.
  The checker keeps one
  proof for duplicate theorem names with identical types and universe parameters.
  Unsafe and partial helpers are excluded. Each theorem's dependency scan rejects
  unsafe or partial dependencies and any axiom outside `propext`,
  `Classical.choice` and `Quot.sound`. Look for `project kernel replay OK`.
  The external libraries are imported, not themselves replayed by this checker.

## GitHub Actions

On every push to `main` or `lean/mathematical-names`, the [integrity check](../.github/workflows/integrity.yml)
validates `CITATION.cff` and compares `SHA256SUMS` with all other tracked files in Git order.
Changes confined to the manuscript, Markdown, citation metadata or checksums run only this check.

The [Lean workflow](../.github/workflows/g5.yml) also runs when a push changes
`lean/` (except Markdown), `verification/ci.sh`, `verification/replay.sh` or
`verification/statements.tsv`. Use manual dispatch to test workflow-only changes
or to request a full build of any revision.

Four sections build concurrently. Modularity (1,722 modules), Dirichlet (795),
arithmetic progressions (109) and the independent project subgraph (2,712)
do not import one another. The last 207 modules join their outputs. The
partition is computed from the checked import graph. Each batch uses a fresh
Ubuntu runner. Normal builds download artifacts only from the same run.
The final job counts the compiled modules and runs all three checks.

For a checker or reference index change on the same branch, a push with `[replay only]`
in the commit message and a `Replay-Run: <run ID>` Git trailer can reuse
all 19 build batches from a push or manual build of the immediate parent.
CI verifies their source
commit, repository, branch, workflow, batch success and availability. The
entire Lean tree except `VerifyClosure.lean` must be unchanged. Manual dispatch
always performs the full build. The replay job reports its stages separately.
Inspect the [run for the exact commit](https://github.com/HuaHuaOfficial/math/actions/workflows/g5.yml)
before citing a CI result. Logs show the modules completed in each batch.
Intermediate artifacts expire after five days.

## Scope of the records

The original [paper verification](https://github.com/HuaHuaOfficial/math/blob/35d96c09fceb0d8e843be7b8de6c795c32a7f666/verification/g5-replay.json)
and [terminal signatures](https://github.com/HuaHuaOfficial/math/blob/35d96c09fceb0d8e843be7b8de6c795c32a7f666/verification/terminals.json)
are historical records from the initial publication. Their names and hashes
belong to that version. The [previous build](https://github.com/HuaHuaOfficial/math/actions/runs/50280947993)
and [previous staged replay](https://github.com/HuaHuaOfficial/math/actions/runs/50332107721)
also predate the namespace migration. Check the Actions run for this revision
separately. The public targets retain their names and statements.

The historical work lists include modules outside the final import closure. Only 162 of the 176
affected downstream modules are reachable here, along with all 795 compact
GRH modules. The separate literature-based development with four explicit
inputs is outside this proof chain. The quantitative proofs use the general row count and are checked alongside the original results.
Kernel acceptance does not establish correspondence with every claim in
the manuscript or substitute for mathematical peer review.
