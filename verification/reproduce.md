# Reproducing the Lean proofs

The two targets are `ReciprocalSums.theorem_1_2` and `ReciprocalSums.theorem_1_3`.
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
lake env lean --trust=0 --tstack=400000 -j2 --run VerifyClosure.lean
```

The cache command obtains public Mathlib build products. No precompiled
project objects are required. Leave the lockfile in place and avoid `lake update`.
If the public cache is unavailable, `lake build Mathlib` can build the pinned
external library locally. Allow substantial time and disk space for thousands
of Lean processes. Use `-j 1` on a memory-constrained machine.

[build.py](../lean/build.py) checks all source digests, dependency order and
reachability from the paper, then copies the 2,885 flat modules in
`Sources/` into the ignored `.lake/sources/` directory under the logical
names required by their imports. The [index](../lean/sources.tsv) relates
each name to the distributed file, SHA-256 and compilation group.
The original Lean namespaces remain intact. The other modules already have
their import paths. The compiler reads the options in [lakefile.toml](../lean/lakefile.toml).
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

* [VerifyTheorems.lean](../lean/VerifyTheorems.lean) replays the paper entry
  over its imports, audits the reachable axioms and checks seven required
  links from the two named theorems.
* [VerifyClosure.lean](../lean/VerifyClosure.lean) reads the compiled import
  graph from `ReciprocalSums`, including split module data. It requires 5,515
  project modules, rejects project axioms and replays safe declarations in
  Lean's kernel in 33 stages. The first 32 process 1,723 split modules by
  dependency depth using exported interfaces of earlier layers. The final
  stage imports these checked modules and replays the remaining 3,792 modules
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

The [workflow](../.github/workflows/g5.yml) starts on relevant pushes to
`lean/reproducible-g5` and supports manual dispatch once present on the
default branch. Four sections build concurrently. Modularity (1,722 modules), Dirichlet (795),
arithmetic progressions (109) and the independent project subgraph (2,694)
do not import one another. The last 195 modules join their outputs. The
partition is computed from the checked import graph. Each batch uses a fresh
Ubuntu runner. Normal builds download artifacts only from the same run.
The final job counts the compiled modules and runs both checkers.

For a checker-only change on the same branch, a push with `[replay only]`
in the commit message and a `Replay-Run: <run ID>` Git trailer can reuse
all 19 build batches from the immediate parent. CI verifies their source
commit, repository, branch, workflow, batch success and availability. The
entire Lean tree except `VerifyClosure.lean` must be unchanged. Manual dispatch
always performs the full build. The replay job reports its stages separately.
Inspect the [run for the exact commit](https://github.com/HuaHuaOfficial/math/actions/workflows/g5.yml)
before citing a CI result. Logs show the modules completed in each batch.
Intermediate artifacts expire after five days.

## Scope of the records

[g5-replay.json](g5-replay.json) and [terminals.json](terminals.json)
are historical local records preserved from v1.0.0. Their larger work lists
include modules outside the final import closure. Only 162 of the 176
affected downstream modules are reachable here, along with all 795 compact
GRH modules. The separate literature-based development with four explicit
inputs is outside this proof chain. The paper's general quantitative
Theorems 6.1 and 10.1 have no equivalent complete Lean statement here.
Kernel acceptance does not establish correspondence with every claim in
the manuscript or substitute for mathematical peer review.
