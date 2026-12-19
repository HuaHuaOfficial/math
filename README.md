# Math

## Rational values of two symmetric sums and the five-variable threshold

Jianhua Yang · Preprint dated 18 December 2026.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25372725.svg)](https://doi.org/10.5281/zenodo.25372725) · [Zenodo preprint](https://zenodo.org/records/25372725)

[Read the paper (PDF)](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex) · [Formalization status](verification/reproduce.md)

First public preprint. Peer review is pending. Independent verification and mathematical feedback are welcome.

The preprint studies positive integer representations by symmetric reciprocal sums. Its main results establish the five-variable threshold, the exact rational ranges for five or more variables, and density of normalized primitive solutions with pairwise distinct coordinates above the lower endpoint.

## Lean verification

This revision includes the complete project import closure for Theorems 1.2 and 1.3, with 5,515 Lean modules, pinned external dependencies and two kernel checkers. The [reproduction guide](verification/reproduce.md) explains how to build the project from source and how to check the result.

[Lean entry point](lean/ReciprocalSums.lean) · [Mathematical modules](lean/ReciprocalSums) · [Source inventory](lean/sources.tsv) · [Third-party credits and licenses](THIRD_PARTY.md) · [GitHub Actions](https://github.com/HuaHuaOfficial/math/actions)

The original [v1.0.0 snapshot](https://github.com/HuaHuaOfficial/math/releases/tag/v1.0.0) and the preprint DOI refer to the initial publication. Use this revision for the complete Lean sources. The quantitative Theorems 6.1 and 10.1 remain outside the formalized statements.

## Declaration of AI-assisted research

Generative AI tools, including OpenAI's GPT-6.3 Astra and Google Gemini, were used throughout this research for mathematical exploration, development and checking of proofs, counterexample searches, Lean 4 formalization, and manuscript preparation and review. Multiple AI agents explored alternative proof strategies and cross-checked mathematical arguments under the author's direction. The main formalized theorems were verified by the Lean 4 kernel under its standard axioms. The author takes responsibility for the mathematical claims and the contents of the manuscript.
