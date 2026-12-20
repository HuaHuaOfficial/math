# Third-party Lean code

The [source inventory](lean/sources.tsv) gives the exact files used by the
paper. The licenses below apply to the respective upstream material.
Upstream authors have not been asked to endorse this preprint.

## Modularity

The 1,722 modules under [lean/OAI](lean/OAI) derive from
[OpenAI/math, Lean sources at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean).
The 1,541 entries marked `Modularity` match the upstream bytes. The 181
`ModularityPort` entries include changes to imports, library interfaces or
elaboration for Lean 4.36. The [assembly](lean/ReciprocalSums/Modularity/Assembly.lean)
connects the resulting modules. See the [Apache 2.0 license](third_party/openai/LICENSE)
for the upstream Lean code.

## Arithmetic progressions

The 109 modules in [ProgressionsPort](lean/Conjectures/Erdos/ProgressionsPort)
come from the [Goldbach port at 877763f](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/877763f2819ed34b4be3d6cac0de9ba53e854ecb/lean/Conjectures/Erdos/ProgressionsPort)
of OpenAI's *Quasipolynomial Bounds for Arithmetic Progressions*. The port
groups modules and changes imports, scopes and elaboration. This distribution
includes the [license](third_party/progressions/LICENSE), [source note](third_party/progressions/SOURCES),
[upstream discussion](third_party/progressions/SOURCES.md) and a
[file mapping](third_party/progressions/manifest.json) reconstructed from
the module headers of the included subset.

## Dirichlet L-functions

The 795 [GRHSource](lean/ResearchSupport/GRHSource) modules adapt the
[compact GRH project at 72fead1](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact),
copyright 2026 Anthropic, PBC, based on Levent Alpöge's proof with Claude.
The Goldbach integration prefixes module paths with `ResearchSupport.GRHSource`.
The included version also contains compatibility changes to imports and proofs.
See [LICENSE](third_party/grh-compact/LICENSE), [NOTICE](third_party/grh-compact/NOTICE)
and the [Mathlib attribution table](third_party/grh-compact/ATTRIBUTION.md).
Paths beginning with `src/` there are relative to the upstream project.

## Analytic and Fourier estimates

The [auxiliary sources](lean/ReciprocalSums/AnalyticNumberTheory) include adaptations of
[goldbach-proofs at 9dd5954](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/9dd595451259c00083e7a049b22d670cf049a2b9)
for the major and minor arcs, character sums and the U² estimate, and
[877763f](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/877763f2819ed34b4be3d6cac0de9ba53e854ecb)
for progression, smoothing and higher order estimates. Local changes include
factorization into modules, application-specific statements, imports and proof
adaptations. The [finite Fourier modules](lean/ReciprocalSums/FiniteFourierAnalysis) derive from the corresponding QuadraticPrimes sources.
The port preserves the attribution and reorganizes modules and imports.
The [Hecke analysis](lean/ReciprocalSums/HeckeAnalysis) also adapts
the Perron rectangle argument from AnalyticNumberTheory-Lean and retains its source notice.
The [minor arc estimates](lean/ReciprocalSums/AnalyticNumberTheory/Minor.lean)
include material from [OpenAI/math at 3344da5](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions).
See the [Goldbach license](third_party/goldbach/LICENSE).

Lean, Mathlib and its package dependencies are fetched separately by elan and
Lake. Their versions are fixed in [lean-toolchain](lean/lean-toolchain) and
[lake-manifest.json](lean/lake-manifest.json).
