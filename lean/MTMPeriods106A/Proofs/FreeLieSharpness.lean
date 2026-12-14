/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import MTMPeriods106A.Defs.CoreDefs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Free-Lie Uniform Sharpness Engine (Theorem 1.2(2))

Unconditional pure-Mathlib proofs against `CoreDefs.lean`:
- `theorem_1_2_part2_two_three_indep_proved`: multiplicative independence of `2` and `3`.
- `theorem_1_2_part2_two_three_tensor_rat_proved`: finite `Σ_{2,3}` and `ℚ`-linear
  independence of `[2], [3]` in `ℚ ⊗[ℤ] Additive (sUnitSubgroup Σ_{2,3})`.
- `theorem_1_2_part2_free_lie_ad_iter_proved`: `sharpnessRep d (adIter X Y k) v_0 = v_{k+1}`
  and `(ad X)^{d - 1}(Y)(v_0) = v_d ≠ 0`.
- `theorem_1_2_part2_span_annihilation_proved`: degree-`d` shift annihilation for span `< d`.
- `theorem_1_2_part2_leibniz_closure_proved`,
  `theorem_1_2_part2_leibniz_tensor_dual_subquot_proved`: Leibniz closure on direct sums,
  duals, tensor products, invariant submodules, and quotients.
-/

@[expose] public section
noncomputable section
namespace MTMPeriods106A

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Multiplicative and `ℚ`-Linear Independence of `2` and `3` -/

/-- Prime power uniqueness for `2` and `3` in `ℕ`. -/
theorem pow_two_mul_pow_three_inj {a₁ b₁ a₂ b₂ : ℕ}
    (h : 2 ^ a₁ * 3 ^ b₁ = 2 ^ a₂ * 3 ^ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h2 := congrArg (fun n : ℕ => n.factorization 2) h
  have h3 := congrArg (fun n : ℕ => n.factorization 3) h
  have h2a₁ : (2 : ℕ) ^ a₁ ≠ 0 := pow_ne_zero a₁ (by decide)
  have h3b₁ : (3 : ℕ) ^ b₁ ≠ 0 := pow_ne_zero b₁ (by decide)
  have h2a₂ : (2 : ℕ) ^ a₂ ≠ 0 := pow_ne_zero a₂ (by decide)
  have h3b₂ : (3 : ℕ) ^ b₂ ≠ 0 := pow_ne_zero b₂ (by decide)
  rw [Nat.factorization_mul h2a₁ h3b₁, Nat.factorization_mul h2a₂ h3b₂] at h2 h3
  simp only [Nat.factorization_pow, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two,
    Nat.Prime.factorization_self Nat.prime_three] at h2 h3
  have h23 : (3 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h32 : (2 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [h23] at h2
  rw [h32] at h3
  omega

/-- Multiplicative independence of `2` and `3` in any characteristic-zero field. -/
theorem theorem_1_2_part2_two_three_indep_proved {F : Type*} [Field F] [CharZero F]
    (a b : ℤ) (h : (2 : F) ^ a * (3 : F) ^ b = 1) :
    a = 0 ∧ b = 0 := by
  have hq : (2 : ℚ) ^ a * (3 : ℚ) ^ b = 1 := by
    apply (Rat.castHom F).injective
    simpa only [map_mul, map_zpow₀, map_one, map_ofNat] using h
  have h2pos : (2 : ℚ) ≠ 0 := by norm_num
  have h3pos : (3 : ℚ) ≠ 0 := by norm_num
  have hnat :
      ((2 ^ a.toNat * 3 ^ b.toNat : ℕ) : ℚ) =
        ((2 ^ (-a).toNat * 3 ^ (-b).toNat : ℕ) : ℚ) := by
    have ha : (a.toNat : ℤ) - ((-a).toNat : ℤ) = a := by omega
    have hb : (b.toNat : ℤ) - ((-b).toNat : ℤ) = b := by omega
    have hmul :
        (2 : ℚ) ^ (a.toNat : ℤ) * (3 : ℚ) ^ (b.toNat : ℤ) =
          (2 : ℚ) ^ ((-a).toNat : ℤ) * (3 : ℚ) ^ ((-b).toNat : ℤ) := by
      have h1 :
          (2 : ℚ) ^ ((a.toNat : ℤ) - ((-a).toNat : ℤ)) *
            (3 : ℚ) ^ ((b.toNat : ℤ) - ((-b).toNat : ℤ)) = 1 := by
        rw [ha, hb]
        exact hq
      rw [zpow_sub₀ h2pos, zpow_sub₀ h3pos] at h1
      have hd2 : (2 : ℚ) ^ ((-a).toNat : ℤ) ≠ 0 := zpow_ne_zero _ h2pos
      have hd3 : (3 : ℚ) ^ ((-b).toNat : ℤ) ≠ 0 := zpow_ne_zero _ h3pos
      have h2 := congrArg (· * ((2 : ℚ) ^ ((-a).toNat : ℤ) * (3 : ℚ) ^ ((-b).toNat : ℤ))) h1
      field_simp [hd2, hd3] at h2
      linarith
    push_cast
    simpa only [zpow_natCast] using hmul
  have hnat' : 2 ^ a.toNat * 3 ^ b.toNat = 2 ^ (-a).toNat * 3 ^ (-b).toNat :=
    Nat.cast_injective hnat
  have ⟨h1, h2⟩ := pow_two_mul_pow_three_inj hnat'
  omega

/-- Unit `2` in a characteristic-zero field. -/
def unitTwo (F : Type*) [Field F] [CharZero F] : Fˣ :=
  Units.mk0 (2 : F) (by norm_num)

/-- Unit `3` in a characteristic-zero field. -/
def unitThree (F : Type*) [Field F] [CharZero F] : Fˣ :=
  Units.mk0 (3 : F) (by norm_num)

/-- For any nonzero integral element `r ∈ R` of a Dedekind domain `R` with fraction field `K`,
only finitely many height-one primes have `v.valuation K (algebraMap R K r) ≠ 1`. -/
theorem finite_valuation_ne_one_of_ring {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {r : R} (hr : r ≠ 0) :
    Set.Finite {v : IsDedekindDomain.HeightOneSpectrum R |
      v.valuation K (algebraMap R K r) ≠ 1} := by
  have hI : Ideal.span ({r} : Set R) ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hfin : Set.Finite {v : IsDedekindDomain.HeightOneSpectrum R |
      v.asIdeal ∣ Ideal.span ({r} : Set R)} := by
    classical
    have hI0 : (Ideal.span ({r} : Set R) : Ideal R) ≠ 0 := by
      rwa [Submodule.zero_eq_bot]
    let S : Finset (Ideal R) :=
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r} : Set R))).toFinset
    have hinj : Function.Injective (fun v : IsDedekindDomain.HeightOneSpectrum R => v.asIdeal) :=
      fun v₁ v₂ h => by ext1; exact h
    refine Set.Finite.of_finite_image ?_ hinj.injOn
    refine S.finite_toSet.subset ?_
    rintro _ ⟨v, hv, rfl⟩
    simp only [Set.mem_ofPred_eq] at hv
    simp only [S, Finset.mem_coe, Multiset.mem_toFinset]
    obtain ⟨p, hp, hassoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI0 v.prime.irreducible hv
    rcases hassoc with ⟨u, hu⟩
    have hu1 : (u : Ideal R) = 1 := by
      have hmul : (↑u⁻¹ : Ideal R) * (u : Ideal R) = 1 := Units.inv_mul u
      rw [Ideal.one_eq_top (R := R)]
      refine le_antisymm le_top ?_
      rw [← Ideal.one_eq_top (R := R), ← hmul]
      exact Ideal.mul_le_right
    have hpeq : p = v.asIdeal := by rw [← hu, hu1, mul_one]
    exact hpeq ▸ hp
  refine hfin.subset ?_
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv ⊢
  rw [Ideal.dvd_span_singleton]
  by_contra hnot
  apply hv
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hnot

/-- Existence of a finite prime set `Σ_{2,3}` with `[2], [3]` `ℚ`-linearly independent in
`ℚ ⊗[ℤ] Additive (sUnitSubgroup Σ_{2,3})`. -/
theorem theorem_1_2_part2_two_three_tensor_rat_proved {F : Type*} [Field F] [NumberField F] :
    ∃ (Sigma23 : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)))
      (u2 u3 : sUnitSubgroup (R := NumberField.RingOfIntegers F) (K := F) Sigma23),
      ((u2 : Fˣ) : F) = 2 ∧ ((u3 : Fˣ) : F) = 3 ∧
      LinearIndependent ℚ
        (fun i : Fin 2 =>
          (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (if i = 0 then u2 else u3)) := by
  classical
  have h2R : (2 : NumberField.RingOfIntegers F) ≠ 0 := by
    intro h
    have h1 := congrArg (algebraMap (NumberField.RingOfIntegers F) F) h
    simp only [map_ofNat, map_zero] at h1
    exact two_ne_zero h1
  have h3R : (3 : NumberField.RingOfIntegers F) ≠ 0 := by
    intro h
    have h1 := congrArg (algebraMap (NumberField.RingOfIntegers F) F) h
    simp only [map_ofNat, map_zero] at h1
    exact (by norm_num : (3 : F) ≠ 0) h1
  have hfin2 := finite_valuation_ne_one_of_ring (K := F) h2R
  have hfin3 := finite_valuation_ne_one_of_ring (K := F) h3R
  let Sigma23 : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :=
    hfin2.toFinset ∪ hfin3.toFinset
  have hu2mem :
      unitTwo F ∈ sUnitSubgroup (R := NumberField.RingOfIntegers F) (K := F) Sigma23 := by
    intro v hv
    by_contra hne
    apply hv
    refine Finset.mem_union_left _ (hfin2.mem_toFinset.mpr ?_)
    simpa only [Set.mem_ofPred_eq, map_ofNat, unitTwo, Units.val_mk0] using hne
  have hu3mem :
      unitThree F ∈ sUnitSubgroup (R := NumberField.RingOfIntegers F) (K := F) Sigma23 := by
    intro v hv
    by_contra hne
    apply hv
    refine Finset.mem_union_right _ (hfin3.mem_toFinset.mpr ?_)
    simpa only [Set.mem_ofPred_eq, map_ofNat, unitThree, Units.val_mk0] using hne
  let u2 : sUnitSubgroup (R := NumberField.RingOfIntegers F) (K := F) Sigma23 :=
    ⟨unitTwo F, hu2mem⟩
  let u3 : sUnitSubgroup (R := NumberField.RingOfIntegers F) (K := F) Sigma23 :=
    ⟨unitThree F, hu3mem⟩
  have hindZ :
      LinearIndependent ℤ (fun i : Fin 2 => Additive.ofMul (if i = 0 then u2 else u3)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hcoe : (2 : F) ^ g 0 * (3 : F) ^ g 1 = 1 := by
      have hg' : g 0 • Additive.ofMul u2 + g 1 • Additive.ofMul u3 = 0 := by
        simpa [Fin.sum_univ_two] using hg
      have hu : u2 ^ g 0 * u3 ^ g 1 = 1 := by
        simpa only [← ofMul_zpow, ← ofMul_mul, ofMul_eq_zero] using hg'
      have hsub :=
        congrArg
          (fun w : sUnitSubgroup (R := NumberField.RingOfIntegers F) (K := F) Sigma23 =>
            ((w : Fˣ) : F))
          hu
      simpa only [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_one, Units.val_mul,
        Units.val_zpow_eq_zpow_val, Units.val_one, u2, u3, unitTwo, unitThree,
        Units.val_mk0] using hsub
    have ⟨h0, h1⟩ := theorem_1_2_part2_two_three_indep_proved (g 0) (g 1) hcoe
    fin_cases i
    · exact h0
    · exact h1
  exact ⟨Sigma23, u2, u3, rfl, rfl, Module.Flat.linearIndependent_one_tmul hindZ⟩

/-! ### 2. Explicit Graded Representation of `FreeLieAlgebra ℚ (Fin 2)` -/

theorem sharpnessOpX_v0 (d : ℕ) :
    sharpnessOpX d (stdBasisVec d ⟨0, Nat.succ_pos d⟩) = 0 := by
  funext i
  simp only [sharpnessOpX, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, stdBasisVec]
  split_ifs with hi
  · refine Pi.single_eq_of_ne ?_ _
    intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  · rfl

theorem sharpnessOpY_v0 {d : ℕ} (hd : 1 ≤ d) :
    sharpnessOpY d (stdBasisVec d ⟨0, Nat.succ_pos d⟩) =
      stdBasisVec d ⟨1, Nat.lt_succ_of_le hd⟩ := by
  funext i
  simp only [sharpnessOpY, LinearMap.coe_mk, AddHom.coe_mk, stdBasisVec]
  by_cases hi : i.val = 1
  · have hieq : i = ⟨1, Nat.lt_succ_of_le hd⟩ := Fin.ext hi
    subst hieq
    simp [Pi.single_eq_same]
  · have hine : i ≠ ⟨1, Nat.lt_succ_of_le hd⟩ := fun h => hi (congrArg Fin.val h)
    simp [hi, Pi.single_eq_of_ne hine]

theorem sharpnessOpX_step {d j : ℕ} (hj1 : 1 ≤ j) (hjd : j < d) :
    sharpnessOpX d (stdBasisVec d ⟨j, Nat.lt_succ_of_lt hjd⟩) =
      stdBasisVec d ⟨j + 1, Nat.succ_lt_succ hjd⟩ := by
  funext i
  simp only [sharpnessOpX, LinearMap.coe_mk, AddHom.coe_mk, stdBasisVec]
  by_cases hi : 2 ≤ i.val
  · simp only [hi, ↓reduceDIte]
    by_cases hij : i.val = j + 1
    · have hieq : i = ⟨j + 1, Nat.succ_lt_succ hjd⟩ := Fin.ext hij
      have hsub :
          (⟨i.val - 1, lt_trans (Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hi) Nat.zero_lt_one)
            i.isLt⟩ : Fin (d + 1)) = ⟨j, Nat.lt_succ_of_lt hjd⟩ := by
        ext; dsimp; omega
      rw [hsub, Pi.single_eq_same, hieq, Pi.single_eq_same]
    · have hine : i ≠ ⟨j + 1, Nat.succ_lt_succ hjd⟩ := fun h => hij (congrArg Fin.val h)
      have hsubne :
          (⟨i.val - 1, lt_trans (Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hi) Nat.zero_lt_one)
            i.isLt⟩ : Fin (d + 1)) ≠ ⟨j, Nat.lt_succ_of_lt hjd⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      rw [Pi.single_eq_of_ne hsubne, Pi.single_eq_of_ne hine]
  · simp only [hi, ↓reduceDIte]
    have hine : i ≠ ⟨j + 1, Nat.succ_lt_succ hjd⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    rw [Pi.single_eq_of_ne hine]

theorem sharpnessRep_freeGenX (d : ℕ) : sharpnessRep d freeGenX = sharpnessOpX d := by
  simp [sharpnessRep, freeGenX]

theorem sharpnessRep_freeGenY (d : ℕ) : sharpnessRep d freeGenY = sharpnessOpY d := by
  simp [sharpnessRep, freeGenY]

theorem sharpnessRep_adIter_v0 {d : ℕ} :
    ∀ (k : ℕ) (hk : k + 1 < d + 1),
      sharpnessRep d (adIter freeGenX freeGenY k) (stdBasisVec d ⟨0, Nat.succ_pos d⟩) =
        stdBasisVec d ⟨k + 1, hk⟩
  | 0, hk => by
    have hd : 1 ≤ d := by omega
    simpa [adIter, sharpnessRep_freeGenY] using sharpnessOpY_v0 hd
  | k + 1, hk => by
    have hk' : k + 1 < d + 1 := Nat.lt_of_succ_lt hk
    have ih := sharpnessRep_adIter_v0 k hk'
    simp only [adIter, LieHom.map_lie, sharpnessRep_freeGenX]
    change (sharpnessOpX d * sharpnessRep d (adIter freeGenX freeGenY k) -
        sharpnessRep d (adIter freeGenX freeGenY k) * sharpnessOpX d)
          (stdBasisVec d ⟨0, Nat.succ_pos d⟩) = _
    simp only [LinearMap.sub_apply, Module.End.mul_apply, ih, sharpnessOpX_v0, map_zero, sub_zero]
    exact sharpnessOpX_step (by omega) (by omega)

/-- Iterated adjoint evaluation on `sharpnessRep d`. -/
theorem theorem_1_2_part2_free_lie_ad_iter_proved {d : ℕ} (hd : 1 ≤ d) :
    (∀ (k : ℕ) (hk : k + 1 < d + 1),
      sharpnessRep d (adIter freeGenX freeGenY k) (stdBasisVec d ⟨0, Nat.succ_pos d⟩) =
        stdBasisVec d ⟨k + 1, hk⟩) ∧
    sharpnessRep d (adIter freeGenX freeGenY (d - 1)) (stdBasisVec d ⟨0, Nat.succ_pos d⟩)
      (Fin.last d) = 1 ∧
    sharpnessRep d (adIter freeGenX freeGenY (d - 1)) (stdBasisVec d ⟨0, Nat.succ_pos d⟩) ≠ 0 := by
  refine ⟨sharpnessRep_adIter_v0, ?_, ?_⟩
  · have hlt : d - 1 + 1 < d + 1 := by omega
    have heq := sharpnessRep_adIter_v0 (d := d) (d - 1) hlt
    have hlast : (⟨d - 1 + 1, hlt⟩ : Fin (d + 1)) = Fin.last d := by
      ext; simp; omega
    rw [heq, hlast, stdBasisVec, Pi.single_eq_same]
  · intro hzero
    have hlt : d - 1 + 1 < d + 1 := by omega
    have heq := sharpnessRep_adIter_v0 (d := d) (d - 1) hlt
    have hlast : (⟨d - 1 + 1, hlt⟩ : Fin (d + 1)) = Fin.last d := by
      ext; simp; omega
    rw [hzero] at heq
    have hcoord := congrFun heq (Fin.last d)
    rw [hlast] at hcoord
    simp only [Pi.zero_apply, stdBasisVec, Pi.single_eq_same] at hcoord
    exact zero_ne_one hcoord

/-! ### 3. Degree-Span Annihilation and Leibniz Closure -/

/-- Degree-`d` shift annihilation on any `GradedActionObj d` of span `< d`. -/
theorem theorem_1_2_part2_span_annihilation_proved {d : ℕ} (M : GradedActionObj d)
    (a b : ℤ) (hsupp : M.supportedIn a b) (hlt : b - a < (d : ℤ)) :
    M.opIsZero := by
  intro j
  ext x
  by_cases hj : a ≤ j ∧ j ≤ b
  · have hout : ¬ (a ≤ j + (d : ℤ) ∧ j + (d : ℤ) ≤ b) := by omega
    have : Subsingleton (M.piece (j + (d : ℤ))) := hsupp (j + (d : ℤ)) hout
    exact Subsingleton.elim _ _
  · have : Subsingleton (M.piece j) := hsupp j hj
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, map_zero, LinearMap.zero_apply]

/-- Leibniz closure of zero action on direct sums and duals of `GradedActionObj d`. -/
theorem theorem_1_2_part2_leibniz_closure_proved {d : ℕ}
    (M N : GradedActionObj d) (hM : M.opIsZero) (hN : N.opIsZero) :
    (M.directSum N).opIsZero ∧ M.dual.opIsZero := by
  constructor
  · intro j
    apply LinearMap.ext
    rintro ⟨x, y⟩
    simp [GradedActionObj.directSum, hM j, hN j]
    rfl
  · intro j
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro m
    simp [GradedActionObj.dual, hM (-(j + (d : ℤ)))]
    rfl

/-- Leibniz closure of zero action on tensor products, duals, submodules, and quotients. -/
theorem theorem_1_2_part2_leibniz_tensor_dual_subquot_proved {M N : Type*}
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (D_M : Module.End ℚ M) (D_N : Module.End ℚ N)
    (hM : D_M = 0) (hN : D_N = 0)
    (S : Submodule ℚ M) (hS : ∀ x ∈ S, D_M x ∈ S) :
    leibnizTensorOp D_M D_N = 0 ∧
    leibnizDualOp D_M = 0 ∧
    (∀ x : S, (⟨D_M x.val, hS x.val x.property⟩ : S) = 0) ∧
    (∀ q : M ⧸ S, Submodule.mapQ S S D_M (fun _ hx => hS _ hx) q = 0) := by
  subst hM
  subst hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply TensorProduct.ext'
    intro x y
    simp [leibnizTensorOp]
  · ext φ m
    simp [leibnizDualOp]
  · intro x
    ext
    simp
  · intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    simp

end MTMPeriods106A
