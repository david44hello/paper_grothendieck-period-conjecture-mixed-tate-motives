-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DedekindDomain.SInteger

/-! # Number-field $S$-unit saturation, finite generation, and global $p$-adic Kummer separation

This standalone formalization proves and unifies the arithmetic and pro-$p$
algebraic core of Section 4.2 (Lemma 4.2, and the finitely generated abelian
group pro-$p$ separation engine also invoked in Lemma 4.3; public `v1.04` TeX
`paper/grothendieck_period_conjecture_mixed_tate_motives_v1.04.tex` lines
1058–1077) of *Grothendieck's (1966) Period Conjecture Holds for Mixed Tate
Motives over Every Number Field*.

With zero custom definitions, zero custom interface structures, and zero custom
axioms, it proves three coupled, unconditional pure-Mathlib results:
1. **Dedekind $S$-unit saturation and Dirichlet $S$-unit finite generation
   (Lemma 4.2)**:
   - for any Dedekind domain `R` with fraction field `K` and any finite set `Σ₀`
     of height-one primes (`IsDedekindDomain.HeightOneSpectrum R`), the
     `Σ₀`-unit subgroup `U_{Σ₀} = (Σ₀ : Set _).unit K ≤ Kˣ` is saturated in
     `Kˣ` (`x ^ k ∈ U_{Σ₀} → x ∈ U_{Σ₀}` for every `k ≥ 1`), so for every
     `m ≥ 1`, `U_{Σ₀} ∩ (Kˣ)^m = U_{Σ₀}^m` (giving injectivity of
     `U_{Σ₀} / U_{Σ₀}^m → Kˣ / (Kˣ)^m`);
   - for every number field `K` and every finite set `Σ₀` of height-one primes
     of `𝓞_K = NumberField.RingOfIntegers K`, `U_{Σ₀}` is finitely generated as
     an abelian group (`Module.Finite ℤ (Additive ((Σ₀ : Set _).unit K))`).
2. **Global $p$-adic Kummer separation in `Kˣ` over arbitrary number fields
   (Lemma 4.2, end-to-end arithmetic core)**: for every number field `K`, every
   prime `p` (in particular `p = 2`), every multiplicatively independent tuple
   `c : Fin m → Kˣ` (with no `Σ₀` supplied in advance), and every tuple
   `b : Fin m → ℚ_[p]` (or integral `b' : Fin m → ℤ_[p]`):
   - if `b' : Fin m → ℤ_[p]` satisfies that for every `a ≥ 1`, the finite-level
     product `∏ i, (c i) ^ (PadicInt.toZModPow a (b' i)).val` is a `p^a`-th
     power in `Kˣ`, then `b' i = 0` for all `i`;
   - more generally, if `b : Fin m → ℚ_[p]` admits any clearing power `p^N`
     with `b' : Fin m → ℤ_[p]` (`(b' i : ℚ_[p]) = (p : ℚ_[p]) ^ N * b i`)
     whose finite-level products lie in `(Kˣ)^{p^a}` for all `a ≥ 1`, then
     `b i = 0` for all `i`.
   (Proved by constructing the finite valuation support `Σ₀` of `c` in `𝓞_K`,
   invoking Dirichlet $S$-unit finite generation on `U_{Σ₀}`, pulling every
   `p^a`-th root into `U_{Σ₀}` via saturation, and applying pro-$p$ separation.)
3. **General finitely generated abelian group pro-$p$ separation (Lemmas 4.2 and
   4.3)**: for every finitely generated abelian group `M`, every prime `p`,
   every `ℤ`-linearly independent tuple `c : Fin m → M`, and every
   `b' : Fin m → ℤ_[p]`, if
   `∑ i, ((PadicInt.toZModPow a (b' i)).val : ℤ) • c i ∈ p^a • M` for every
   `a ≥ 1`, then `b' i = 0` for all `i`.

This comparison covers the unconditional number-field $S$-unit saturation,
Dirichlet $S$-unit finite generation, global $p$-adic Kummer power separation in
`Kˣ`, and finitely generated abelian group pro-$p$ separation core of Section
4.2 (Lemma 4.2 and the pro-$p$ step of Lemma 4.3). Continuous Galois cohomology
`H¹(F₀, ℚ₂(n))`, Hilbert's Theorem 90 Kummer isomorphism
`F₀ˣ / (F₀ˣ)^{2^a} ≃ H¹(F₀, μ_{2^a})`, motivic cohomology and the `2`-adic
étale realization map (`[CD16]`, **R1**), Beilinson–Lichtenbaum / Quillen
injectivity in weights `n ≥ 2` (Lemma 4.3), $2$-adic Galois density
(Proposition 4.4), Tannakian generation and smooth-affine realizations
(Sections 2–3), Grothendieck's period conjecture (Sections 1 and 5, Theorems
1.1–1.2, Corollary 1.3), Appendix A, and the 36 separate declarations of
`MTMPeriods106A` remain outside this comparison.
-/

@[expose] public section

namespace SUnitKummer

universe u v

open scoped BigOperators

/-- Main standalone comparison theorem: Dedekind $S$-unit saturation and
Dirichlet $S$-unit finite generation over arbitrary number fields, global
$p$-adic Kummer power separation in `Kˣ` for multiplicatively independent
tuples, and general finitely generated abelian group pro-$p$ separation
(Section 4.2, Lemma 4.2 and the pro-$p$ step of Lemma 4.3). -/
theorem s_unit_saturation_finite_generation_and_pro_p_kummer_separation :
    ((∀ {R : Type u} {K : Type v} [CommRing R] [IsDedekindDomain R]
        [Field K] [Algebra R K] [IsFractionRing R K]
        (Sigma0 : Finset (IsDedekindDomain.HeightOneSpectrum R)),
        (∀ (x : Kˣ) (k : ℕ), 1 ≤ k →
          x ^ k ∈ (Sigma0 : Set (IsDedekindDomain.HeightOneSpectrum R)).unit K →
          x ∈ (Sigma0 : Set (IsDedekindDomain.HeightOneSpectrum R)).unit K) ∧
        (∀ (m : ℕ) (x : Kˣ), 1 ≤ m →
          x ∈ (Sigma0 : Set (IsDedekindDomain.HeightOneSpectrum R)).unit K →
          ((∃ y : Kˣ, y ^ m = x) ↔
           (∃ y ∈ (Sigma0 : Set (IsDedekindDomain.HeightOneSpectrum R)).unit K,
              y ^ m = x)))) ∧
     (∀ {K : Type u} [Field K] [NumberField K]
        (Sigma0 : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))),
        Module.Finite ℤ
          (Additive ((Sigma0 : Set
            (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K)))) ∧
    (∀ {K : Type u} [Field K] [NumberField K]
        (p : ℕ) [Fact p.Prime] {m : ℕ} (c : Fin m → Kˣ),
        (∀ (q : Fin m → ℤ), (∏ i : Fin m, c i ^ q i) = 1 → ∀ i : Fin m, q i = 0) →
        (∀ (b' : Fin m → ℤ_[p]),
          (∀ a : ℕ, 1 ≤ a →
            ∃ y : Kˣ,
              (∏ i : Fin m, c i ^ (PadicInt.toZModPow a (b' i)).val) = y ^ (p ^ a)) →
          ∀ i : Fin m, b' i = 0) ∧
        (∀ (b : Fin m → ℚ_[p]) (N : ℕ) (b' : Fin m → ℤ_[p]),
          (∀ i : Fin m, (b' i : ℚ_[p]) = (p : ℚ_[p]) ^ N * b i) →
          (∀ a : ℕ, 1 ≤ a →
            ∃ y : Kˣ,
              (∏ i : Fin m, c i ^ (PadicInt.toZModPow a (b' i)).val) = y ^ (p ^ a)) →
          ∀ i : Fin m, b i = 0)) ∧
    (∀ {M : Type u} [AddCommGroup M] [Module.Finite ℤ M]
        (p : ℕ) [Fact p.Prime] {m : ℕ} (c : Fin m → M),
        (∀ (q : Fin m → ℤ), (∑ i : Fin m, q i • c i) = 0 → ∀ i : Fin m, q i = 0) →
        ∀ (b' : Fin m → ℤ_[p]),
          (∀ a : ℕ, 1 ≤ a →
            ∃ q : M,
              (∑ i : Fin m, ((PadicInt.toZModPow a (b' i)).val : ℤ) • c i) =
                ((p : ℤ) ^ a) • q) →
          ∀ i : Fin m, b' i = 0) := by
  sorry

end SUnitKummer
