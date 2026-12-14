# Number-field S-unit saturation, Dirichlet S-unit finite generation, and global p-adic Kummer power separation

The [single compared theorem](RegistryChallenge.lean) proves Dedekind `S`-unit saturation `U_{Σ₀} ∩ (Kˣ)^m = U_{Σ₀}^m` (`m ≥ 1`), unconditional Dirichlet `S`-unit finite generation over every number field `K`, end-to-end global `p`-adic Kummer power separation directly in `Kˣ` for arbitrary primes `p` and multiplicatively independent tuples (without a pre-supplied support `Σ₀`), and general finitely generated abelian group pro-`p` separation, formalizing the arithmetic and pro-`p` algebraic core of [Section 4.2 (Lemma 4.2, lines 1058–1077, and the reused separation step of Lemma 4.3, line 1108)](https://doi.org/10.5281/zenodo.25141985) (also posted on [Hexagon](https://hexagonmath.org/2612.01575)).

The [proof](RegistrySolution.lean) imports only Mathlib. The [guide](WHAT_TO_READ.md) explains the Dedekind-valuation, Dirichlet-unit, and `p`-adic separation arguments and lists the [36 separate supporting declarations](CLAIM_MAP.tsv). The comparison excludes continuous Galois cohomology `H¹(F₀, ℚ₂(n))`, Hilbert's Theorem 90 Kummer isomorphism, motivic cohomology and the `2`-adic étale realization map, Beilinson–Lichtenbaum / Quillen injectivity in weights `n ≥ 2`, `2`-adic Galois density (Proposition 4.4), Sections 1–3 and 5 (Theorems 1.1–1.2, Corollary 1.3), and Appendix A.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and supporting library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 37 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
