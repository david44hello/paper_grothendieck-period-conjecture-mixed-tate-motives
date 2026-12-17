# Grothendieck's (1966) Period Conjecture Holds for Mixed Tate Motives over Every Number Field

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (December 17, 2026)  
**Preprint:** [Zenodo DOI 10.5281/zenodo.25141985](https://doi.org/10.5281/zenodo.25141985) | [Hexagon 2612.01575](https://hexagonmath.org/2612.01575)

## Summary

We prove Grothendieck's (1966) period conjecture for rational mixed Tate motives over every number field and over the algebraic numbers, building on the motivic universality preprints of Kupers, Rudenko, and Sierra (2026) and the period orbit bound and étale realization preprints of OpenAI (2026). A recent preprint of OpenAI (2026) treated only unramified mixed Tate motives over $\mathbb{Z}$, where simple extensions in Tate index $1$ and in even Tate indices vanish. Directly from motivic universality, we prove that every finite family of Tate-index span $d \ge 1$ over a number field $F$ is generated over $F$ by $\mathbb{Q}(1)$ and a single path torsor of length $d$ between $0$ and $1$ on a punctured affine line, with $d$ uniformly optimal. Smooth-affine realization and all-weights $2$-adic Galois density then yield injectivity of the period map and joint algebraic independence of independent extension periods across all weights. Elementary steps of the proofs are verified in Lean.

## Repository Contents

- `paper/grothendieck_period_conjecture_mixed_tate_motives_v2.pdf` — Manuscript (`v2`, 24 pages, 4 figures; MD5 `59936c5a65c1b63051c0cca4dab51fee`)
- `paper/grothendieck_period_conjecture_mixed_tate_motives_v2.tex` — Standalone single-file public LaTeX source with all 4 TikZ figures inlined (MD5 `b8b2ecb4ef32719a93108bc85f266d74`)
- `CITATION.cff` — Machine-readable citation metadata
- `SHA256SUMS` — SHA-256 checksums for tracked files on `main`

## Formal Verification Companion

Elementary steps of the proofs are formalized in Lean 4 at the tagged companion [`tree/v2.01/lean`](https://github.com/david44hello/paper_grothendieck-period-conjecture-mixed-tate-motives/tree/v2.01/lean) (Apache-2.0).

## Rights

- Manuscript (`main`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).
