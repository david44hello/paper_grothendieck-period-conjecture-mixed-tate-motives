# Grothendieck's (1966) Period Conjecture Holds for Mixed Tate Motives over Every Number Field

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-22)  
**Permanent record:** https://mathpreprints.org/CPTCK.YXMUN  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25549531  
**Zenodo Concept DOI:** https://doi.org/10.5281/zenodo.25141985  
**Hexagon Math:** https://hexagonmath.org/2612.01575

## Abstract

We prove Grothendieck's (1966) period conjecture for rational mixed Tate motives over every number field and over the algebraic numbers, building on the motivic universality preprints of Kupers, Rudenko, and Sierra (2026) and the period orbit bound and etale realization preprints of OpenAI (2026). A recent preprint of OpenAI (2026) treated only unramified mixed Tate motives over Z, where simple extensions in Tate index 1 and in even Tate indices vanish. Directly from motivic universality, we prove that every finite family of Tate-index span d >= 1 over a number field F is generated over F by Q(1) and a single length-d path torsor between 0 and 1 on a punctured affine line, with d uniformly optimal. Smooth-affine realization and all-weights 2-adic Galois density then yield injectivity of the period map and joint algebraic independence of independent extension periods across all weights.

## Formal Verification Companion

Lean 4 source: https://github.com/david44hello/paper_grothendieck-period-conjecture-mixed-tate-motives/tree/v2.01/lean (checked with lake comparator using nanoda 0.4.32). The 36 checked statements are supporting algebraic, number-theoretic, combinatorial, and homological steps from Sections 1-5 and Appendix A, including the S-unit saturation, Dirichlet S-unit finite generation, and integral pro-2 separation steps used in Lemmas 4.2 and 4.3. All full paper-level motivic, Tannakian, cohomological, K-theoretic, and period-conjecture statements — including Theorems 1.1 and 1.2, Corollary 1.3, and Proposition 4.4 — are not formalized as stated.

## Repository Contents

- `paper/grothendieck_period_conjecture_mixed_tate_motives_v4.pdf` — Frozen `v3` manuscript PDF.
- `paper/grothendieck_period_conjecture_mixed_tate_motives_v4.tex` — Standalone single-file public LaTeX source with all 4 TikZ figures inlined.
- `CITATION.cff` — Machine-readable citation metadata.
- `SHA256SUMS` — SHA-256 checksums for tracked files on `main`.

## Rights

- Manuscript (`main`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-22 22:05:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981239** (`2026-12-22 22:53:33 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:44:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
