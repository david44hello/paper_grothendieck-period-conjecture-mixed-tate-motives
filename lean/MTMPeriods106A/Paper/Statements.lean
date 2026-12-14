/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import MTMPeriods106A.Defs.CoreDefs
public import MTMPeriods106A.Algebra.WindowSliding
public import MTMPeriods106A.Geometry.BeilinsonSuspension
public import MTMPeriods106A.Algebra.GaloisDensityAndGPC
public import MTMPeriods106A.Proofs.FreeLieSharpness
public import MTMPeriods106A.Proofs.KummerProTwo
public import MTMPeriods106A.Proofs.DoldKanHomotopy
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Units.Basic

@[expose] public section
noncomputable section
namespace MTMPeriods106A

open scoped BigOperators Cardinal TensorProduct

/-!
# Concrete Pure-Mathlib Statement Surface (Single-Writer)

Every declaration in this file is a concrete, unconditional pure-Mathlib theorem resting
strictly on Lean's standard logical foundations (zero custom foundational declarations,
zero abstract motivic/Tannakian wrapper structures). Paper-level motivic, cohomological,
and preprint-dependent assertions beyond Mathlib are documented separately in the coverage
map as unformalized applications.
-/

/-! ### Section 2: Window-Sliding, Finite Puncture Union, and Free-Lie Sharpness -/

/-- Lemma 2.1 Step 3 (`n ≥ 2`): Over any infinite type `F`, if distinct-entry correlators
`C : (Fin (n + 1) → F) → V` span `V` over `ℚ`, satisfy one-step window-shift invariance
modulo `W ≤ V`, and satisfy the `(1, n - 1)`-shuffle relation, then `W = ⊤`. -/
theorem lemma_2_1_step3_window_sliding {F : Type*} [Infinite F] {V : Type*}
    [AddCommGroup V] [Module ℚ V] {n : ℕ} (hn : 2 ≤ n)
    (W : Submodule ℚ V) (C : (Fin (n + 1) → F) → V)
    (hspan : Submodule.span ℚ { v : V | ∃ a : Fin (n + 1) → F, Function.Injective a ∧ C a = v } = ⊤)
    (hshift : ∀ x : Fin (n + 2) → F, Function.Injective x → C (tailTuple x) - C (initTuple x) ∈ W)
    (hshuf : ∀ y : Fin (n + 1) → F, Function.Injective y →
      (∑ j : Fin n, C (shuffleOneTuple y j)) = 0) :
    W = ⊤ :=
  window_sliding_eq_top hn W C hspan hshift hshuf

/-- Theorem 1.2(1) affine endpoint normalization (`a ≠ b`, `s ∉ {a, b}`). -/
theorem theorem_1_2_part1_affine_normalize {F : Type*} [Field F] {a b s : F}
    (hab : a ≠ b) (hsa : s ≠ a) (hsb : s ≠ b) :
    affineNormalize a b a = 0 ∧
    affineNormalize a b b = 1 ∧
    Function.Injective (affineNormalize a b) ∧
    affineNormalize a b s ≠ 0 ∧
    affineNormalize a b s ≠ 1 :=
  ⟨affineNormalize_left, affineNormalize_right hab, affineNormalize_injective hab,
    (affineNormalize_ne_zero_ne_one hab hsa hsb).1,
    (affineNormalize_ne_zero_ne_one hab hsa hsb).2⟩

/-- Theorem 1.2(1) Kummer puncture normalization (`z ∉ {0, 1}`). -/
theorem theorem_1_2_part1_kummer_puncture {F : Type*} [Field F] {z : F}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    affineNormalize 1 z 0 = 1 / (1 - z) ∧
    affineNormalize 1 z 0 ≠ 0 ∧
    affineNormalize 1 z 0 ≠ 1 :=
  affineNormalize_kummer_puncture hz0 hz1

/-- Theorem 1.2(1) dual-functional kernel inclusion. -/
theorem theorem_1_2_part1_kernel_inclusion {𝕜 : Type*} [Field 𝕜]
    {U U_V U_M : Type*} [AddCommGroup U] [Module 𝕜 U]
    [AddCommGroup U_V] [Module 𝕜 U_V] [AddCommGroup U_M] [Module 𝕜 U_M]
    (π_V : U →ₗ[𝕜] U_V) (π_M : U →ₗ[𝕜] U_M)
    {ι : Type*} (φ : ι → (U_M →ₗ[𝕜] 𝕜))
    (hsep : ∀ y : U_M, (∀ i, φ i y = 0) → y = 0)
    (hfac : ∀ i, ∃ ψ : U_V →ₗ[𝕜] 𝕜, φ i ∘ₗ π_M = ψ ∘ₗ π_V) :
    LinearMap.ker π_V ≤ LinearMap.ker π_M :=
  ker_le_of_dual_span_factors π_V π_M φ hsep hfac

/-- Theorem 1.2(1) linear finite-puncture-union & kernel-inclusion engine:
Given a `ℚ`-linear evaluation pairing `evalL n : L n →ₗ[ℚ] (U →ₗ[ℚ] ℚ)`, a finite separating
family of dual functionals `φ_i` on `U_M` (`i : ι`, `[Fintype ι]`) lifting to degrees
`1 ≤ deg i ≤ d` in the span of length-`n` ordinary path subspaces `pathCoeff n S a b`
(with `S = {0}, a = 1, b ∈ F \ {0, 1}` when `n = 1`, and `|S| = n, a ≠ b, a, b ∉ S` when
`n ≥ 2`), affine invariance, and puncture-filling monotonicity into `π_V S : U →ₗ[ℚ] U_V S`,
there exists a single finite puncture set `S ⊂ F \ {0, 1}` such that
`ker (π_V S) ≤ ker π_M`. -/
theorem theorem_1_2_part1_finite_puncture_union {F : Type*} [Field F] [DecidableEq F]
    {U U_M : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup U_M] [Module ℚ U_M]
    (L : ℕ → Type*) [∀ n, AddCommGroup (L n)] [∀ n, Module ℚ (L n)]
    (evalL : ∀ n, L n →ₗ[ℚ] (U →ₗ[ℚ] ℚ))
    (pathCoeff : ∀ n, Finset F → F → F → Submodule ℚ (L n))
    (U_V : Finset F → Type*) [∀ S, AddCommGroup (U_V S)] [∀ S, Module ℚ (U_V S)]
    (π_V : ∀ S, U →ₗ[ℚ] U_V S) (π_M : U →ₗ[ℚ] U_M)
    (d : ℕ) (hd : 1 ≤ d)
    {ι : Type*} [Fintype ι] (φ : ι → (U_M →ₗ[ℚ] ℚ)) (deg : ι → ℕ) (ℓ : ∀ i, L (deg i))
    (hdeg : ∀ i, 1 ≤ deg i ∧ deg i ≤ d)
    (hsep : ∀ y : U_M, (∀ i, φ i y = 0) → y = 0)
    (hlift : ∀ i, φ i ∘ₗ π_M = evalL (deg i) (ℓ i))
    (hspan1 : (⨆ z : { z : F // z ≠ 0 ∧ z ≠ 1 }, pathCoeff 1 ({0} : Finset F) 1 z.val) = ⊤)
    (hspan2 : ∀ n, 2 ≤ n → n ≤ d →
      (⨆ (S : Finset F) (_ : S.card = n) (a : F) (b : F) (_ : a ≠ b) (_ : a ∉ S) (_ : b ∉ S),
        pathCoeff n S a b) = ⊤)
    (haff : ∀ n (S : Finset F) (a b : F), a ≠ b → a ∉ S → b ∉ S →
      pathCoeff n S a b ≤ pathCoeff n (S.image (affineNormalize a b)) 0 1)
    (hfill : ∀ n (S' S : Finset F), 1 ≤ n → n ≤ d → S' ⊆ S → (0 : F) ∉ S → (1 : F) ∉ S →
      ∀ v ∈ pathCoeff n S' 0 1, ∃ ψ : U_V S →ₗ[ℚ] ℚ, evalL n v = ψ ∘ₗ π_V S) :
    ∃ S : Finset F, (0 : F) ∉ S ∧ (1 : F) ∉ S ∧ LinearMap.ker (π_V S) ≤ LinearMap.ker π_M :=
  finite_puncture_union_kernel_le L evalL pathCoeff U_V π_V π_M d hd φ deg ℓ hdeg hsep hlift
    hspan1 hspan2 haff hfill

/-- Theorem 1.2(2) multiplicative independence of `2` and `3` in any characteristic-zero field. -/
theorem theorem_1_2_part2_two_three_indep {F : Type*} [Field F] [CharZero F]
    (a b : ℤ) (h : (2 : F) ^ a * (3 : F) ^ b = 1) :
    a = 0 ∧ b = 0 :=
  theorem_1_2_part2_two_three_indep_proved a b h

/-- Theorem 1.2(2) `ℚ`-linear independence of `[2], [3]` in `Additive Fˣ ⊗[ℤ] ℚ` and inside
a finite `Σ_{2,3}`-unit subgroup `Additive (sUnitSubgroup Σ) ⊗[ℤ] ℚ` for any number field `F`. -/
theorem theorem_1_2_part2_two_three_tensor_rat {F : Type*} [Field F] [NumberField F] :
    ∃ (Sigma23 : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)))
      (u2 u3 : sUnitSubgroup (R := NumberField.RingOfIntegers F) (K := F) Sigma23),
      ((u2 : Fˣ) : F) = 2 ∧ ((u3 : Fˣ) : F) = 3 ∧
      LinearIndependent ℚ
        (fun i : Fin 2 =>
          (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (if i = 0 then u2 else u3)) :=
  theorem_1_2_part2_two_three_tensor_rat_proved

/-- Theorem 1.2(2) concrete graded representation of `FreeLieAlgebra ℚ (Fin 2)`:
for `d ≥ 1` and `0 ≤ k ≤ d - 1`, `sharpnessRep d (adIter X Y k) v_0 = v_{k+1}`;
in particular `(ad X)^{d - 1}(Y)(v_0) = v_d ≠ 0`. -/
theorem theorem_1_2_part2_free_lie_ad_iter {d : ℕ} (hd : 1 ≤ d) :
    (∀ (k : ℕ) (hk : k + 1 < d + 1),
      sharpnessRep d (adIter freeGenX freeGenY k) (stdBasisVec d ⟨0, Nat.succ_pos d⟩) =
        stdBasisVec d ⟨k + 1, hk⟩) ∧
    sharpnessRep d (adIter freeGenX freeGenY (d - 1)) (stdBasisVec d ⟨0, Nat.succ_pos d⟩)
      (Fin.last d) = 1 ∧
    sharpnessRep d (adIter freeGenX freeGenY (d - 1)) (stdBasisVec d ⟨0, Nat.succ_pos d⟩) ≠ 0 :=
  theorem_1_2_part2_free_lie_ad_iter_proved hd

/-- Theorem 1.2(2) degree-span annihilation: any `GradedActionObj d` supported in `[a, b]`
with `b - a < d` is annihilated by its degree-`d` operator. -/
theorem theorem_1_2_part2_span_annihilation {d : ℕ} (M : GradedActionObj d)
    (a b : ℤ) (hsupp : M.supportedIn a b) (hlt : b - a < (d : ℤ)) :
    M.opIsZero :=
  theorem_1_2_part2_span_annihilation_proved M a b hsupp hlt

/-- Theorem 1.2(2) Leibniz closure: zero action is preserved under direct sums, tensor products,
duals, and invariant submodules/quotients. -/
theorem theorem_1_2_part2_leibniz_closure {d : ℕ}
    (M N : GradedActionObj d) (hM : M.opIsZero) (hN : N.opIsZero) :
    (M.directSum N).opIsZero ∧ M.dual.opIsZero :=
  theorem_1_2_part2_leibniz_closure_proved M N hM hN

theorem theorem_1_2_part2_leibniz_tensor_dual_subquot {M N : Type*}
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (D_M : Module.End ℚ M) (D_N : Module.End ℚ N)
    (hM : D_M = 0) (hN : D_N = 0)
    (S : Submodule ℚ M) (hS : ∀ x ∈ S, D_M x ∈ S) :
    leibnizTensorOp D_M D_N = 0 ∧
    leibnizDualOp D_M = 0 ∧
    (∀ x : S, (⟨D_M x.val, hS x.val x.property⟩ : S) = 0) ∧
    (∀ q : M ⧸ S, Submodule.mapQ S S D_M (fun _ hx => hS _ hx) q = 0) :=
  theorem_1_2_part2_leibniz_tensor_dual_subquot_proved D_M D_N hM hN S hS

/-! ### Section 3: Beilinson SNC, Smooth-Affine Suspension, and Saturated Lattices -/

/-- Proposition 3.1(1): telescoping sum, empty `(N + 1)`-fold locus for `x ≠ y`, and linear
independence of `{df_i : i ∈ I}` for every proper subset `I ⊂neq {0, ..., N}`. -/
theorem proposition_3_1_part1_snc {F : Type*} [CommRing F] {N : ℕ}
    {x y : F} (hxy : x ≠ y) :
    (∀ t : Fin N → F, (∑ i : Fin (N + 1), beilinsonFun x y t i) = y - x) ∧
    (∀ t : Fin N → F, ¬ ∀ i : Fin (N + 1), beilinsonFun x y t i = 0) ∧
    (∀ I : Finset (Fin (N + 1)), I ≠ Finset.univ →
      LinearIndependent F (fun i : I => beilinsonDiff (F := F) N i.val)) :=
  ⟨fun t => beilinsonFun_sum x y t,
    fun t => beilinson_full_intersection_empty hxy t,
    fun I hI => beilinson_differentials_linearIndependent I hI⟩

/-- Lemma 3.2 smoothness criterion on ambient and punctured loci `u_i v_i = f_i` (`x ≠ y`):
full Jacobian rank `N + 1` and numerical dimension `(N + 2(N + 1)) - (N + 1) = 2N + 1`. -/
theorem lemma_3_2_jacobian_full_rank {F : Type*} [Field F] {N : ℕ}
    {x y : F} (hxy : x ≠ y) :
    (∀ p : AmbientSuspensionPoint F N x y, LinearIndependent F (suspensionJacobianRow p)) ∧
    (∀ (S : Finset F) (p : PuncturedSuspensionPoint F N S x y),
      LinearIndependent F (suspensionJacobianRow p.toAmbientSuspensionPoint)) ∧
    (N + 2 * (N + 1) - (N + 1) = 2 * N + 1) :=
  ⟨fun p => suspension_jacobian_full_rank hxy p,
    fun _ p => suspension_jacobian_full_rank hxy p.toAmbientSuspensionPoint,
    suspension_dimension N⟩

/-- Lemma 3.2 algebraic retractions `τ_k`: idempotent, pairwise commuting, preserving the
ambient locus, the punctured locus, and the open locus `Z^∘ = {∏ u_i ≠ 0}` over any domain. -/
theorem lemma_3_2_retractions_and_open_locus {F : Type*} [CommRing F] [IsDomain F] {N : ℕ}
    {x y : F} :
    (∀ (k : Fin (N + 1)) (p : AmbientSuspensionPoint F N x y),
      suspensionRetraction k (suspensionRetraction k p) = suspensionRetraction k p) ∧
    (∀ (j k : Fin (N + 1)) (p : AmbientSuspensionPoint F N x y),
      suspensionRetraction j (suspensionRetraction k p) =
        suspensionRetraction k (suspensionRetraction j p)) ∧
    (∀ (k : Fin (N + 1)) (p : AmbientSuspensionPoint F N x y),
      ((∏ i : Fin (N + 1), p.u i) ≠ 0 ↔ ∀ i, p.u i ≠ 0) ∧
      ((∏ i : Fin (N + 1), p.u i) ≠ 0 → (∏ i : Fin (N + 1), (suspensionRetraction k p).u i) ≠ 0)) :=
  ⟨fun k p => suspensionRetraction_idempotent k p,
    fun j k p => suspensionRetraction_comm j k p,
    fun k p => suspensionRetraction_preserves_prod_open k p⟩

/-- Lemma 3.2 algebraic idempotent projector `ε = ∏ (1 - p_i)` and idempotent+nilpotent vanishing. -/
theorem lemma_3_2_commuting_idempotent_projector {R : Type*} [Ring R] {ι : Type*}
    (p : ι → R) (hidem : ∀ i, p i * p i = p i) (hcomm : ∀ i j, p i * p j = p j * p i)
    (l : List ι) :
    let eps := (l.map (fun i => (1 : R) - p i)).prod
    eps * eps = eps ∧ (∀ i ∈ l, eps * p i = 0 ∧ p i * eps = 0) :=
  commuting_idempotent_projector p hidem hcomm l

theorem lemma_3_2_idempotent_nilpotent_zero {R : Type*} [Ring R] {e : R} (he : e * e = e)
    {m : ℕ} (hm : 1 ≤ m) (hnil : e ^ m = 0) :
    e = 0 :=
  idempotent_nilpotent_eq_zero he hm hnil

/-- Lemma 3.2 algebraic equation-preservation identities for nodal-cross and polydisk
contractions (purely algebraic locus identities, not topological cohomology). -/
theorem lemma_3_2_contraction_identities {F : Type*} [Field F]
    {a s u_0 v_0 u_i v_i f_i u_k f_k' : F}
    (h0 : u_0 * v_0 = 0) (hi : u_i * v_i = f_i) (hk : u_k ≠ 0) :
    (s * u_0) * (s * v_0) = 0 ∧
    (a * u_i) * (a * v_i) = a ^ 2 * f_i ∧
    u_k * (f_k' / u_k) = f_k' :=
  nodal_and_polydisk_contraction_eq_preserved h0 hi hk

/-- Remark 2.2(2) & Corollary 3.3: saturated `ℤ`-submodule splitting and divisibility reflection. -/
theorem remark_2_2_saturated_lattice_split {L : Type*} [AddCommGroup L] [Module.Finite ℤ L]
    (L₀ : Submodule ℤ L)
    (hsat : ∀ (n : ℤ) (x : L), n ≠ 0 → n • x ∈ L₀ → x ∈ L₀) :
    (∃ s : (L ⧸ L₀) →ₗ[ℤ] L, L₀.mkQ.comp s = LinearMap.id) ∧
    (∀ (m : ℤ), m ≠ 0 → ∀ x ∈ L₀, (∃ y : L, x = m • y) → ∃ y : L₀, x = m • y.val) :=
  ⟨saturated_lattice_splits L₀ hsat,
    fun _ hm _ hx hdiv => saturated_lattice_exact_mod L₀ hsat hm hx hdiv⟩

/-! ### Section 4 & Section 5: Density, Saturation, `S`-Units, Pro-`2`, Orbit, Colimit, Transcendence -/

/-- Lemma 4.1(3): transfer injectivity `cor ∘ res = d • id` (`d ≠ 0`) on `ℚ`-vector spaces. -/
theorem lemma_4_1_part3_transfer_injective {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (res : V →ₗ[ℚ] W) (cor : W →ₗ[ℚ] V) {d : ℕ} (hd : d ≠ 0)
    (hcomp : cor.comp res = (d : ℚ) • LinearMap.id) :
    Function.Injective res :=
  transfer_injective res cor hd hcomp

/-- Lemma 4.2 saturation: `U_{Σ_0}` is saturated in `Kˣ`, `U_{Σ_0} ∩ (Kˣ)^{2^a} = U_{Σ_0}^{2^a}`,
and the induced quotient map `U_{Σ_0} / U_{Σ_0}^{2^a} → Kˣ / (Kˣ)^{2^a}` is injective. -/
theorem lemma_4_2_s_unit_saturated {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (Sigma0 : Finset (IsDedekindDomain.HeightOneSpectrum R)) :
    (∀ (x : Kˣ) (k : ℕ), 1 ≤ k → x ^ k ∈ sUnitSubgroup (R := R) (K := K) Sigma0 →
      x ∈ sUnitSubgroup (R := R) (K := K) Sigma0) ∧
    (∀ (a : ℕ) (x : Kˣ), x ∈ sUnitSubgroup (R := R) (K := K) Sigma0 →
      (∃ y : Kˣ, y ^ (2 ^ a) = x) →
      ∃ y : sUnitSubgroup (R := R) (K := K) Sigma0, (y : Kˣ) ^ (2 ^ a) = x) :=
  lemma_4_2_s_unit_saturated_proved Sigma0

/-- Lemma 4.2 Dirichlet `S`-unit finite generation: for every number field `K` and every finite
set `Σ_0` of height-one primes of `𝓞_K`, the `Σ_0`-unit group `U_{Σ_0}` is finitely generated
as a `ℤ`-module (`Module.Finite ℤ (Additive (sUnitSubgroup Σ_0))`). -/
theorem lemma_4_2_s_unit_finite_generation {K : Type*} [Field K] [NumberField K]
    (Sigma0 : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) :
    Module.Finite ℤ (Additive (sUnitSubgroup (R := NumberField.RingOfIntegers K) (K := K) Sigma0)) :=
  lemma_4_2_s_unit_finite_generation_proved Sigma0

/-- Lemma 4.2 & Lemma 4.3 integral pro-`2` separation: for any finitely generated abelian group
`M` and `ℤ`-linearly independent `c : Fin m → M`, if `b' : Fin m → ℤ_2` satisfies that
`∑ (PadicInt.toZModPow a (b' i)).val • c_i ∈ 2^a M` for every `a ≥ 1`, then `b' = 0`. -/
theorem lemma_4_2_fg_abgroup_padic_injective {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    {m : ℕ} (c : Fin m → M)
    (hc : ∀ (q : Fin m → ℤ), (∑ i : Fin m, q i • c i) = 0 → ∀ i, q i = 0)
    (b' : Fin m → ℤ_[2])
    (hmod : ∀ a : ℕ, 1 ≤ a →
      ∃ q : M, (∑ i : Fin m, ((PadicInt.toZModPow a (b' i)).val : ℤ) • c i) = ((2 : ℤ) ^ a) • q) :
    ∀ i : Fin m, b' i = 0 :=
  lemma_4_2_fg_abgroup_padic_injective_proved c hc b' hmod

/-- Lemma 4.3 Step 3: prime-torsion-free + torsion implies zero. -/
theorem lemma_4_3_torsion_rat_zero {A : Type*} [AddCommGroup A]
    (hprime : ∀ (p : ℕ), Nat.Prime p → ∀ x : A, p • x = 0 → x = 0)
    (hrat : ∀ x : A, ∃ k : ℕ, 0 < k ∧ k • x = 0) :
    ∀ x : A, x = 0 :=
  eq_zero_of_no_prime_torsion_and_torsion hprime hrat

/-- Lemma 4.3 Step 4: Bloch--Lichtenbaum `d_r` bidegree arithmetic (`n ≥ 2, r ≥ 2`). -/
theorem lemma_4_3_edge_survival (n r : ℤ) (hn : 2 ≤ n) (hr : 2 ≤ r) :
    let a : ℤ := 1 - n
    let b : ℤ := -n
    let q_out : ℤ := -(b + (1 - r))
    let s_out : ℤ := (a + r) - (b + (1 - r))
    let q_in : ℤ := -(b - (1 - r))
    let s_in : ℤ := (a - r) - (b - (1 - r))
    q_out = n + r - 1 ∧ s_out = 2 * r ∧ 4 ≤ s_out ∧
    q_in = n + 1 - r ∧ s_in = 2 - 2 * r ∧ s_in ≤ -2 ∧ s_in < 0 ∧
    2 ≤ 2 * n - 2 ∧ Even (2 * n - 2) :=
  bloch_lichtenbaum_edge_survival n r hn hr

/-- Proposition 4.4: Frattini generation of any nilpotent Lie algebra from its abelianization. -/
theorem proposition_4_4_nilpotent_frattini {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieModule.IsNilpotent L L]
    (H : LieSubalgebra R L)
    (hab : ∀ x : L, ∃ h ∈ H, ∃ y ∈ LieModule.lowerCentralSeries R L L 1, x = h + y) :
    H = ⊤ :=
  nilpotent_lie_eq_top_of_abelianization H hab

/-- Proposition 4.4 & Corollary 1.3: `𝔾_m`-weight functional extraction on proper subspaces
with pairwise distinct weights in characteristic `0`. -/
theorem proposition_4_4_weight_functional {K : Type*} [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (w : ι → ℕ) (hw : Function.Injective w)
    (W : Submodule K (∀ i, V i)) (hW : W ≠ ⊤)
    (hstab : ∀ x ∈ W, weightScale w (2 : K) x ∈ W) :
    ∃ (k : ι) (lam : V k →ₗ[K] K), lam ≠ 0 ∧ ∀ x ∈ W, lam (x k) = 0 :=
  proper_weight_stable_exists_functional w hw W hW hstab

/-- Theorem 1.1(1) subgroup-orbit denominator clearing (ambient group `G`, subgroup `H ≤ G`,
ambient torsor point `P : G` not required to lie in `H`, clearing on the inverse torsor
`h * P⁻¹` for `h ∈ H`). -/
theorem theorem_1_1_subgroup_orbit_clear {K G : Type*} [Field K] [Group G]
    (H : Subgroup G) (P : G)
    (det : G → K) (hdet : ∀ h ∈ H, det (h * P⁻¹) ≠ 0)
    (f Φ : G → K) (m : ℕ)
    (hclear : ∀ h ∈ H, (det (h * P⁻¹)) ^ m * f (h * P⁻¹)⁻¹ = Φ (h * P⁻¹))
    (hP : f P = 0)
    (horbit : Φ P⁻¹ = 0 → ∀ h ∈ H, Φ (h * P⁻¹) = 0) :
    ∀ h ∈ H, f (P * h⁻¹) = 0 :=
  subgroup_orbit_invariance_denominator_clear H P det hdet f Φ m hclear hP horbit

/-- Theorem 1.1(1) & 1.1(3) filtered colimit injectivity for additive homomorphisms:
if every stage map `per i : R i →+ C` is injective and every element of `R_lim` comes from
some stage `emb i : R i →+ R_lim` commuting with `per_lim`, then `per_lim` is injective. -/
theorem theorem_1_1_filtered_colimit_injective {ι : Type*} {R : ι → Type*} {R_lim C : Type*}
    [∀ i, AddCommGroup (R i)] [AddCommGroup R_lim] [AddCommGroup C]
    (emb : ∀ i, R i →+ R_lim) (per_lim : R_lim →+ C) (per : ∀ i, R i →+ C)
    (hcover : ∀ x : R_lim, ∃ (i : ι) (y : R i), emb i y = x)
    (hcompat : ∀ i (y : R i), per_lim (emb i y) = per i y)
    (hinj : ∀ i, Function.Injective (per i)) :
    Function.Injective per_lim :=
  filtered_colimit_addHom_injective emb per_lim per hcover hcompat hinj

/-- Corollary 1.3 distinct-weight subspace surjectivity: if `U ≤ Π k, Fin (m k) → ℚ` is
`𝔾_m`-stable for strictly increasing positive weights and no nonzero linear functional on any
single block vanishes on `U`, then `U = ⊤`. -/
theorem corollary_1_3_weight_subspace_eq_top {r : ℕ}
    (w : Fin r → ℕ) (hw : StrictMono w) (m : Fin r → ℕ)
    (U : Submodule ℚ (∀ k : Fin r, Fin (m k) → ℚ))
    (hstab : ∀ x ∈ U, weightScale w (2 : ℚ) x ∈ U)
    (hno : ∀ (k : Fin r) (lam : (Fin (m k) → ℚ) →ₗ[ℚ] ℚ),
      lam ≠ 0 → (∀ x ∈ U, lam (x k) = 0) → False) :
    U = ⊤ :=
  weight_subspace_eq_top_of_no_functional w hw m U hstab hno

/-- Corollary 1.3 transcendence-degree joint algebraic independence over `K(π)`. -/
theorem corollary_1_3_algIndep_over_pi {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} [Fintype ι]
    (pi_val : L) (z : ι → L)
    (htrdeg : ((Fintype.card ι + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg K (Algebra.adjoin K (Set.range (Option.elim' pi_val z)))) :
    AlgebraicIndependent (IntermediateField.adjoin K ({pi_val} : Set L)) z :=
  algIndep_over_field_adjoin_pi_of_trdeg pi_val z htrdeg

/-! ### Appendix A: Full Dold--Kan Sign-Scaled Complex, Contracting Homotopy & Homology -/

/-- Appendix A sign ratio & parity congruence connecting `doldKanSign` to `(-1)^(s + i)`. -/
theorem appendix_a_sign_congruence {N s : ℕ}
    (I : Finset (Fin (N + 1))) (hs : I.card + s = N)
    (b : Fin (N + 1)) (hb : b ∉ I) :
    let J := Finset.univ \ I
    let i := posInFinset J b
    (I.filter (· < b)).card = b.val - i ∧
    (I.card + 1).choose 2 - I.card.choose 2 = I.card ∧
    doldKanSign (insert b I) = (-1 : ℤ) ^ (b.val + I.card) * doldKanSign I ∧
    (N + (b.val - i) + (b.val + I.card)) % 2 = (s + i) % 2 :=
  appendix_a_sign_congruence_proved I hs b hb

/-- Appendix A horizontal differential satisfies `d_hor ∘ d_hor = 0`. -/
theorem appendix_a_dhor_sq_zero (N h : ℕ) :
    (doldKanHor N h).comp (doldKanHor N h) = 0 :=
  appendix_a_dhor_sq_zero_proved N h

/-- Appendix A subcomplex closure: `K_h` is preserved by `d_hor`. -/
theorem appendix_a_kh_subcomplex (N h : ℕ) :
    ∀ x ∈ doldKanKhSubmodule N h, doldKanHor N h x ∈ doldKanKhSubmodule N h :=
  appendix_a_kh_subcomplex_proved N h

/-- Appendix A contracting homotopy modulo `K_h` and vertical operator anticommutation:
`d_hor (h_con x) + h_con (d_hor x) - x ∈ K_h` and `colSignOp ∘ h_con + h_con ∘ colSignOp = 0`. -/
theorem appendix_a_contracting_homotopy (N h : ℕ) :
    (∀ x : SurjPair N h →₀ ℤ,
      doldKanHor N h (doldKanHCon N h x) + doldKanHCon N h (doldKanHor N h x) - x ∈
        doldKanKhSubmodule N h) ∧
    (doldKanColSignOp N h).comp (doldKanHCon N h) +
      (doldKanHCon N h).comp (doldKanColSignOp N h) = 0 :=
  appendix_a_contracting_homotopy_proved N h

/-- Appendix A inductive shift equivalence `K_{h+1}(N + 1) ≃ₗ[ℤ] C(N, h)` with exact minus sign
`e (d_hor x) = -d_hor (e x)` and augmentation preservation `Ψ_{h+1} x = Ψ_h (e x)`. -/
theorem appendix_a_kh_shift_equiv (N h : ℕ) :
    ∃ e : doldKanKhSubmodule (N + 1) (h + 1) ≃ₗ[ℤ] (SurjPair N h →₀ ℤ),
      (∀ (x : doldKanKhSubmodule (N + 1) (h + 1))
        (hx : doldKanHor (N + 1) (h + 1) x.val ∈ doldKanKhSubmodule (N + 1) (h + 1)),
        e ⟨doldKanHor (N + 1) (h + 1) x.val, hx⟩ = -(doldKanHor N h (e x))) ∧
      (∀ x : doldKanKhSubmodule (N + 1) (h + 1),
        doldKanPsi (N + 1) (h + 1) x.val = doldKanPsi N h (e x)) :=
  appendix_a_kh_shift_equiv_proved N h

/-- Appendix A full chain homotopy equivalence and homology concentration in column `-h`
(`h ≤ N`): `Ψ_h` is a chain map sending the cycle `survivingPair` (in column `-h`) to `1`,
and there exists a total contracting homotopy `H_total` anticommuting with `colSignOp` such
that `d_hor (H_total x) + H_total (d_hor x) = x - Ψ_h(x) • e_{survivingPair}` for every `x`. -/
theorem appendix_a_homology_equivalence (N h : ℕ) (hN : h ≤ N) :
    (doldKanPsi N h).comp (doldKanHor N h) = 0 ∧
    doldKanHor N h (Finsupp.single (doldKanSurvivingPair N h hN) 1) = 0 ∧
    (doldKanSurvivingPair N h hN).colDeg = h ∧
    doldKanPsi N h (Finsupp.single (doldKanSurvivingPair N h hN) 1) = 1 ∧
    ∃ H_total : (SurjPair N h →₀ ℤ) →ₗ[ℤ] (SurjPair N h →₀ ℤ),
      (∀ x : SurjPair N h →₀ ℤ,
        doldKanHor N h (H_total x) + H_total (doldKanHor N h x) =
          x - doldKanPsi N h x • Finsupp.single (doldKanSurvivingPair N h hN) 1) ∧
      (doldKanColSignOp N h).comp H_total + H_total.comp (doldKanColSignOp N h) = 0 :=
  appendix_a_homology_equivalence_proved N h hN

end MTMPeriods106A
