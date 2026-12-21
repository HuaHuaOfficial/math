# Math

## Rational values of two symmetric sums and the five-variable threshold

Jianhua Yang · Preprint dated 18 December 2026.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25471159.svg)](https://doi.org/10.5281/zenodo.25471159) · [Zenodo preprint](https://zenodo.org/records/25471159)

[Read the paper (PDF)](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex) · [Formalization status](verification/reproduce.md)

Revised manuscript. Peer review is pending. Independent verification and mathematical feedback are welcome.

The preprint studies positive integer representations by symmetric reciprocal sums. Its main results establish the five-variable threshold, the exact rational ranges for five or more variables, and density of normalized primitive solutions with pairwise distinct coordinates above the lower endpoint.

## Lean verification

This revision includes the complete project import closure for Theorems 1.2, 1.3, 6.1 and 10.1, with 5,545 Lean modules, pinned external dependencies and two kernel checkers. The [reproduction guide](verification/reproduce.md) explains how to build the project from source and how to check the result.

[Lean entry point](lean/ReciprocalSums.lean) · [Quantitative theorems](lean/ReciprocalSums/Quantitative/Theorems.lean) · [Mathematical modules](lean/ReciprocalSums) · [Source inventory](lean/sources.tsv) · [Third-party credits and licenses](THIRD_PARTY.md) · [GitHub Actions](https://github.com/HuaHuaOfficial/math/actions)

The [v1.1.0 release](https://github.com/HuaHuaOfficial/math/releases/tag/v1.1.0) includes the revised preprint and the Lean proofs of Theorems 6.1 and 10.1. The original [v1.0.0 snapshot](https://github.com/HuaHuaOfficial/math/releases/tag/v1.0.0) remains available.

## Declaration of AI-assisted research

GPT-6.3 Astra developed the candidate proofs and formalized them in Lean 4. Gemini 4 Neon wrote the manuscript. The author takes full responsibility for its content.
