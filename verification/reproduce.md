# Formalization and verification

The author reports a successful local Lean 4.36.0 kernel replay using Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

- Theorem 1.2: ReciprocalSums.theorem_1_2.
- Theorem 1.3: ReciprocalSums.theorem_1_3.
- The recorded axiom set is propext, Classical.choice, and Quot.sound.
- The paper's general quantitative Theorems 6.1 and 10.1 have no equivalent complete Lean statement in this release.
- The separate literature-based formalization retains four explicit literature inputs. The main theorem statements use the alternative closed formalization.

The local verification record states that 795 compact GRH source modules and 176 affected downstream modules passed the end-to-end verification. The paper entry replay covers 25 safe declarations. The underlying compact GRH work is based on Levent Alpoge with Claude, https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact.

The JSON files in this directory record the author's local verification. They are provided for inspecting the results. The three Lean files are the paper entry point and its checker; they import additional locally verified modules absent from the initial public snapshot. A complete independent checkout build is therefore not yet available. The paper's general quantitative theorems and the independent mathematical review remain outside this recorded formal verification.
