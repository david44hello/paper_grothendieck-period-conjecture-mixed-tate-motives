/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import MTMPeriods106A.Defs.CoreDefs
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Saturated `Σ_0`-Unit Kummer Injectivity & Pro-`2` Engine (Lemma 4.2)

Unconditional pure-Mathlib proofs against `CoreDefs.lean`:
- `lemma_4_2_s_unit_saturated_proved`: saturation `U_{Σ_0} ∩ (Kˣ)^{2^a} = U_{Σ_0}^{2^a}`
  and quotient-power injectivity `U_{Σ_0} / U_{Σ_0}^{2^a} ↪ Kˣ / (Kˣ)^{2^a}`.
- `lemma_4_2_s_unit_finite_generation_proved`: unconditional Dirichlet `S`-unit finite
  generation `Module.Finite ℤ (Additive (sUnitSubgroup Sigma0))`.
- `lemma_4_2_fg_abgroup_padic_injective_proved` (plus existential-clearing wrapper):
  finitely-generated abelian group pro-`2` separation.
-/

@[expose] public section
noncomputable section
namespace MTMPeriods106A

open IsDedekindDomain

/-! ### 1. Saturation and Quotient-Power Injectivity of `sUnitSubgroup` -/

/-- In `WithZero (Multiplicative ℤ)`, if `z ^ k = 1` with `k ≠ 0`, then `z = 1`. -/
theorem withZero_mulInt_pow_eq_one {z : WithZero (Multiplicative ℤ)} {k : ℕ}
    (hk : k ≠ 0) (hz : z ^ k = 1) : z = 1 := by
  cases z with
  | zero =>
    rw [zero_pow hk] at hz
    exact absurd hz zero_ne_one
  | coe u =>
    have hu : u ^ k = 1 := WithZero.coe_inj.mp (by simpa [← WithZero.coe_pow] using hz)
    have hadd : (k : ℤ) * Multiplicative.toAdd u = 0 := by
      have := congrArg Multiplicative.toAdd hu
      simpa only [toAdd_pow, toAdd_one, nsmul_eq_mul] using this
    have hk0 : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk
    have hu0 : Multiplicative.toAdd u = 0 := (mul_eq_zero.mp hadd).resolve_left hk0
    have hu1 : u = 1 := by simpa using congrArg Multiplicative.ofAdd hu0
    rw [hu1]
    rfl

/-- Saturation of `sUnitSubgroup Sigma0` in `Kˣ` and `2^a`-power reflection. -/
theorem lemma_4_2_s_unit_saturated_proved {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (Sigma0 : Finset (IsDedekindDomain.HeightOneSpectrum R)) :
    (∀ (x : Kˣ) (k : ℕ), 1 ≤ k → x ^ k ∈ sUnitSubgroup (R := R) (K := K) Sigma0 →
      x ∈ sUnitSubgroup (R := R) (K := K) Sigma0) ∧
    (∀ (a : ℕ) (x : Kˣ), x ∈ sUnitSubgroup (R := R) (K := K) Sigma0 →
      (∃ y : Kˣ, y ^ (2 ^ a) = x) →
      ∃ y : sUnitSubgroup (R := R) (K := K) Sigma0, (y : Kˣ) ^ (2 ^ a) = x) := by
  have hsat : ∀ (x : Kˣ) (k : ℕ), 1 ≤ k → x ^ k ∈ sUnitSubgroup (R := R) (K := K) Sigma0 →
      x ∈ sUnitSubgroup (R := R) (K := K) Sigma0 := by
    intro x k hk hxk v hv
    have hval : (v.valuation K (x : K)) ^ k = 1 := by
      have h1 := hxk v hv
      simpa only [Units.val_pow_eq_pow_val, map_pow] using h1
    exact withZero_mulInt_pow_eq_one (Nat.one_le_iff_ne_zero.mp hk) hval
  refine ⟨hsat, ?_⟩
  intro a x hx ⟨y, hy⟩
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hyS : y ∈ sUnitSubgroup (R := R) (K := K) Sigma0 := hsat y (2 ^ a) hpos (hy.symm ▸ hx)
  exact ⟨⟨y, hyS⟩, hy⟩

/-- Agreement between `CoreDefs.sUnitSubgroup Sigma0` and Mathlib's `Set.unit`. -/
theorem sUnitSubgroup_eq_setUnit {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (Sigma0 : Finset (IsDedekindDomain.HeightOneSpectrum R)) :
    sUnitSubgroup (R := R) (K := K) Sigma0 = (Sigma0 : Set (HeightOneSpectrum R)).unit K := by
  ext x
  rfl

/-- Subgroup of `m`-th powers of a commutative group. -/
def powSubgroup (G : Type*) [CommGroup G] (m : ℕ) : Subgroup G :=
  (powMonoidHom m : G →* G).range

/-- Injectivity of `U_{Σ_0} / U_{Σ_0}^{2^a} → Kˣ / (Kˣ)^{2^a}` for every `a : ℕ`. -/
theorem sUnitSubgroup_quot_two_pow_injective {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (Sigma0 : Finset (IsDedekindDomain.HeightOneSpectrum R)) (a : ℕ) :
    Function.Injective
      (QuotientGroup.map
        (powSubgroup (sUnitSubgroup (R := R) (K := K) Sigma0) (2 ^ a))
        (powSubgroup Kˣ (2 ^ a))
        (sUnitSubgroup (R := R) (K := K) Sigma0).subtype
        (by
          rintro x ⟨w, rfl⟩
          exact ⟨(w : Kˣ), rfl⟩)) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hq
  rcases hq with ⟨y, hy⟩
  obtain ⟨w, hw⟩ := (lemma_4_2_s_unit_saturated_proved (R := R) (K := K) Sigma0).2 a u u.2 ⟨y, hy⟩
  rw [QuotientGroup.eq_one_iff]
  exact ⟨w, Subtype.ext hw⟩

/-! ### 2. Unconditional Dirichlet `S`-Unit Finite Generation -/

/-- Valuation homomorphism `sUnitSubgroup Sigma0 →* (Sigma0 → Multiplicative ℤ)`. -/
def sUnitValHom {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (Sigma0 : Finset (HeightOneSpectrum R)) :
    sUnitSubgroup (R := R) (K := K) Sigma0 →* (Sigma0 → Multiplicative ℤ) where
  toFun u v := WithZero.unzero (show v.1.valuation K ((u : Kˣ) : K) ≠ 0 from by
    intro h
    exact u.1.ne_zero ((Valuation.zero_iff (v.1.valuation K)).mp h))
  map_one' := by
    funext v
    apply WithZero.coe_inj.mp
    simp only [Pi.one_apply, WithZero.coe_unzero, Subgroup.coe_one, Units.val_one, map_one]
    rfl
  map_mul' u₁ u₂ := by
    funext v
    apply WithZero.coe_inj.mp
    simp only [Pi.mul_apply, WithZero.coe_mul, WithZero.coe_unzero,
      Subgroup.coe_mul, Units.val_mul, map_mul]

/-- The empty-set `S`-unit group is isomorphic to `Rˣ`. -/
def emptyUnitEquivUnits {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    ((∅ : Set (HeightOneSpectrum R)).unit K) ≃* Rˣ :=
  (Set.unitEquivUnitsInteger (∅ : Set (HeightOneSpectrum R)) K).trans <|
    (Units.mapEquiv (Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K)).toMulEquiv).trans <|
      Units.mapEquiv (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).toMulEquiv

/-- Unconditional Dirichlet `S`-unit finite generation over any number field `K`. -/
theorem lemma_4_2_s_unit_finite_generation_proved {K : Type*} [Field K] [NumberField K]
    (Sigma0 : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) :
    Module.Finite ℤ
      (Additive (sUnitSubgroup (R := NumberField.RingOfIntegers K) (K := K) Sigma0)) := by
  let f : Additive (sUnitSubgroup (R := NumberField.RingOfIntegers K) (K := K) Sigma0) →ₗ[ℤ]
      (Sigma0 → ℤ) :=
    { toFun := fun u v => Multiplicative.toAdd (sUnitValHom Sigma0 (Additive.toMul u) v)
      map_add' := fun u₁ u₂ => by
        ext v
        simp [map_mul]
      map_smul' := fun n u => by
        ext v
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        change Multiplicative.toAdd (sUnitValHom Sigma0 (Additive.toMul u ^ n) v) = _
        rw [map_zpow, Pi.pow_apply, toAdd_zpow, zsmul_eq_mul, Int.cast_id] }
  rw [Module.finite_def]
  refine Submodule.fg_of_fg_map_of_fg_inf_ker f ?_ ?_
  · have : Module.Finite ℤ (Sigma0 → ℤ) := Module.Finite.pi
    exact IsNoetherian.noetherian _
  · rw [inf_of_le_right le_top]
    let eEmpty : Additive (NumberField.RingOfIntegers K)ˣ ≃ₗ[ℤ]
        Additive ((∅ : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K) :=
      AddEquiv.toIntLinearEquiv
        (MulEquiv.toAdditive
          (emptyUnitEquivUnits (R := NumberField.RingOfIntegers K) (K := K)).symm)
    let incl :
        Additive ((∅ : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K) →ₗ[ℤ]
        Additive (sUnitSubgroup (R := NumberField.RingOfIntegers K) (K := K) Sigma0) :=
      (MonoidHom.toAdditive
        (Subgroup.inclusion
          (show (∅ : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K ≤
              sUnitSubgroup (R := NumberField.RingOfIntegers K) (K := K) Sigma0 by
            intro x hx v _
            exact hx v (Set.notMem_empty v)))).toIntLinearMap
    have hker : LinearMap.ker f = LinearMap.range (incl.comp eEmpty.toLinearMap) := by
      ext u
      simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      constructor
      · intro hu
        have hall : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
            v.valuation K ((Additive.toMul u :
              sUnitSubgroup (R := NumberField.RingOfIntegers K) (K := K) Sigma0) : Kˣ) = 1 := by
          intro v
          by_cases hv : v ∈ Sigma0
          · have h0 := congrFun hu ⟨v, hv⟩
            have h1 : sUnitValHom Sigma0 (Additive.toMul u) ⟨v, hv⟩ = 1 := by
              simpa [f] using congrArg Multiplicative.ofAdd h0
            have h2 :=
              congrArg (fun z : Multiplicative ℤ => (z : WithZero (Multiplicative ℤ))) h1
            simpa [sUnitValHom] using h2
          · exact (Additive.toMul u).2 v hv
        let u0 : (∅ : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K :=
          ⟨((Additive.toMul u :
              sUnitSubgroup (R := NumberField.RingOfIntegers K) (K := K) Sigma0) : Kˣ),
            fun v _ => hall v⟩
        refine ⟨eEmpty.symm (Additive.ofMul u0), ?_⟩
        rw [LinearEquiv.apply_symm_apply]
        apply Additive.toMul.injective
        exact Subtype.ext rfl
      · rintro ⟨w, rfl⟩
        ext ⟨v, hv⟩
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        have hval :
            v.valuation K ((Additive.toMul (incl (eEmpty w)) :
              sUnitSubgroup (R := NumberField.RingOfIntegers K) (K := K) Sigma0) : Kˣ) = 1 :=
          (Additive.toMul (eEmpty w)).2 v (Set.notMem_empty v)
        have h1 : sUnitValHom Sigma0 (Additive.toMul (incl (eEmpty w))) ⟨v, hv⟩ = 1 := by
          apply WithZero.coe_inj.mp
          simpa [sUnitValHom] using hval
        simp [h1]
    rw [hker, LinearMap.range_eq_map]
    have htop : (⊤ : Submodule ℤ (Additive (NumberField.RingOfIntegers K)ˣ)).FG :=
      Module.finite_def.mp inferInstance
    exact htop.map (incl.comp eEmpty.toLinearMap)

/-! ### 3. Finitely-Generated Abelian Group Pro-`p` Separation Engine -/

/-- Any `x : ℤ_[p]` lying in `Ideal.span {p^a}` for every `a ≥ 1` is zero. -/
theorem padicInt_eq_zero_of_forall_ge_one {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : ∀ a : ℕ, 1 ≤ a → x ∈ (Ideal.span {(p : ℤ_[p]) ^ a} : Ideal ℤ_[p])) : x = 0 := by
  by_contra hne
  have hle :=
    (PadicInt.mem_span_pow_iff_le_valuation x hne (x.valuation + 1)).mp
      (hx (x.valuation + 1) (Nat.succ_le_succ (Nat.zero_le _)))
  omega

/-- Lifting `ℤ`-linear independence in `Fin r → ℤ` to `ℚ_[p]`-linear independence in `Fin r → ℚ_[p]`
via a rational left-inverse matrix mapped along `Rat.cast : ℚ → ℚ_[p]`. -/
theorem padic_linearIndependent_of_int {p : ℕ} [Fact p.Prime] {m r : ℕ}
    {c : Fin m → (Fin r → ℤ)} (hc : LinearIndependent ℤ c)
    {b : Fin m → ℚ_[p]}
    (hrel : ∀ j : Fin r, ∑ i : Fin m, b i * ((c i j : ℤ) : ℚ_[p]) = 0) :
    b = 0 := by
  let cQ : Fin m → (Fin r → ℚ) := fun i j => (c i j : ℚ)
  have hcQ : LinearIndependent ℚ cQ := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    let D : ℕ := ∏ i : Fin m, (q i).den
    have hDpos : 0 < D := Finset.prod_pos fun i _ => (q i).den_pos
    have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
    let qZ : Fin m → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
    have hqZ_cast : ∀ i : Fin m, (qZ i : ℚ) = (D : ℚ) * q i := by
      intro i
      have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hdiv : ((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hqeq : q i * ((q i).den : ℚ) = ((q i).num : ℚ) := Rat.mul_den_eq_num (q i)
      have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
      apply mul_right_cancel₀ hden_ne
      calc
        (qZ i : ℚ) * ((q i).den : ℚ)
            = ((q i).num : ℚ) * (((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ)) := by
              simp only [qZ, Int.cast_mul, Int.cast_natCast]; ring
        _ = ((q i).num : ℚ) * (D : ℚ) := by rw [hdiv]
        _ = ((D : ℚ) * q i) * ((q i).den : ℚ) := by rw [← hqeq]; ring
    have hZ : ∑ i : Fin m, qZ i • c i = 0 := by
      ext j
      have hj := congrFun hq j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, cQ] at hj ⊢
      have hDj : (D : ℚ) * (∑ i : Fin m, q i * (c i j : ℚ)) = 0 := by rw [hj, mul_zero]
      rw [Finset.mul_sum] at hDj
      have hDj' : ((∑ i : Fin m, qZ i * c i j : ℤ) : ℚ) = 0 := by
        push_cast
        simpa only [hqZ_cast, mul_assoc] using hDj
      exact Int.cast_injective hDj'
    have hqZ0 := Fintype.linearIndependent_iff.mp hc qZ hZ
    intro i
    have h0 : (D : ℚ) * q i = 0 := by
      rw [← hqZ_cast i, hqZ0 i, Int.cast_zero]
    exact (mul_eq_zero.mp h0).resolve_left hDne
  let T : (Fin m → ℚ) →ₗ[ℚ] (Fin r → ℚ) := Fintype.linearCombination ℚ cQ
  have hkerT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    ext i
    exact Fintype.linearIndependent_iff.mp hcQ v
      (by simpa [T, Fintype.linearCombination_apply] using hv) i
  obtain ⟨L, hLT⟩ := T.exists_leftInverse_of_injective hkerT
  let Mat : Fin m → Fin r → ℚ := fun i j => L (Pi.single j 1) i
  have hMat : ∀ i k : Fin m, ∑ j : Fin r, Mat i j * cQ k j = if i = k then 1 else 0 := by
    intro i k
    have hLk := congrFun (congrArg (fun f => f (Pi.single k 1)) hLT) i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi.single_apply] at hLk
    have hTk : T (Pi.single k 1) = ∑ j : Fin r, cQ k j • Pi.single j 1 := by
      have hTk0 : T (Pi.single k 1) = cQ k := by
        simp [T, Fintype.linearCombination_apply]
      rw [hTk0]
      ext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [hTk, map_sum] at hLk
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hLk
    simpa only [Mat, mul_comm, eq_comm] using hLk
  ext i
  have h0 :
      ∑ j : Fin r, (Mat i j : ℚ_[p]) * (∑ k : Fin m, b k * ((c k j : ℤ) : ℚ_[p])) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hrel j, mul_zero]
  have hswap :
      (∑ j : Fin r, (Mat i j : ℚ_[p]) * (∑ k : Fin m, b k * ((c k j : ℤ) : ℚ_[p]))) =
        ∑ k : Fin m, b k * ((∑ j : Fin r, Mat i j * cQ k j : ℚ) : ℚ_[p]) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cQ, Rat.cast_intCast]
    ring
  rw [hswap] at h0
  simp only [hMat, apply_ite (Rat.cast (K := ℚ_[p])), Rat.cast_one, Rat.cast_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h0
  exact h0

/-- General finitely-generated abelian group pro-`p` separation for any family of integer
approximants `r a i` congruent to `b' i` modulo `p^a`. -/
theorem fg_abgroup_padic_injective_general {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    {p : ℕ} [Fact p.Prime] {m : ℕ} (c : Fin m → M)
    (hc : ∀ (q : Fin m → ℤ), (∑ i : Fin m, q i • c i) = 0 → ∀ i, q i = 0)
    (b' : Fin m → ℤ_[p])
    (r : ℕ → Fin m → ℤ)
    (happrox : ∀ a : ℕ, 1 ≤ a → ∀ i : Fin m,
      b' i - (r a i : ℤ_[p]) ∈ (Ideal.span {(p : ℤ_[p]) ^ a} : Ideal ℤ_[p]))
    (hmod : ∀ a : ℕ, 1 ≤ a →
      ∃ q : M, (∑ i : Fin m, r a i • c i) = (((p : ℤ) ^ a)) • q) :
    ∀ i : Fin m, b' i = 0 := by
  let Q := M ⧸ Submodule.torsion ℤ M
  have : Module.Finite ℤ Q := Module.Finite.quotient ℤ (Submodule.torsion ℤ M)
  obtain ⟨rk, e⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Q)
  let π : M →ₗ[ℤ] (Fin rk → ℤ) :=
    e.equivFun.toLinearMap.comp (Submodule.mkQ (Submodule.torsion ℤ M))
  have hπc : LinearIndependent ℤ (fun i => π (c i)) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    have hsum : e.equivFun ((Submodule.torsion ℤ M).mkQ (∑ i : Fin m, q i • c i)) = 0 := by
      have h1 : π (∑ i : Fin m, q i • c i) = 0 := by
        simpa only [map_sum, map_smul] using hq
      exact h1
    have hmk : (Submodule.torsion ℤ M).mkQ (∑ i : Fin m, q i • c i) = 0 :=
      e.equivFun.injective (by rw [map_zero]; exact hsum)
    have htors : ∑ i : Fin m, q i • c i ∈ Submodule.torsion ℤ M :=
      (Submodule.Quotient.mk_eq_zero _).mp hmk
    rcases htors with ⟨⟨k, hk⟩, hkzero⟩
    have hkzero' : ∑ i : Fin m, (k * q i) • c i = 0 := by
      have hk1 : k • (∑ i : Fin m, q i • c i) = 0 := hkzero
      simpa only [Finset.smul_sum, mul_smul] using hk1
    have hkq := hc (fun i => k * q i) hkzero'
    have hkne : k ≠ 0 := nonZeroDivisors.ne_zero hk
    intro i
    exact (mul_eq_zero.mp (hkq i)).resolve_left hkne
  have hrel : ∀ j : Fin rk, ∑ i : Fin m, (b' i : ℚ_[p]) * ((π (c i) j : ℤ) : ℚ_[p]) = 0 := by
    intro j
    have hint : ∑ i : Fin m, b' i * ((π (c i) j : ℤ) : ℤ_[p]) = 0 := by
      apply padicInt_eq_zero_of_forall_ge_one
      intro a ha
      obtain ⟨q, hq⟩ := hmod a ha
      have hπq : ∑ i : Fin m, r a i * π (c i) j = ((p : ℤ) ^ a) * π q j := by
        have h1 := congrFun (congrArg π hq) j
        simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
      have hdiff :
          (∑ i : Fin m, b' i * ((π (c i) j : ℤ) : ℤ_[p])) =
            (∑ i : Fin m, (b' i - (r a i : ℤ_[p])) * ((π (c i) j : ℤ) : ℤ_[p])) +
              ((∑ i : Fin m, r a i * π (c i) j : ℤ) : ℤ_[p]) := by
        push_cast
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hdiff, hπq]
      refine Ideal.add_mem _ (Ideal.sum_mem _ fun i _ => ?_) ?_
      · exact Ideal.mul_mem_right _ _ (happrox a ha i)
      · rw [Ideal.mem_span_singleton]
        refine ⟨(π q j : ℤ_[p]), ?_⟩
        push_cast
        rfl
    have hcoe := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hint
    simpa only [PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_intCast,
      PadicInt.coe_zero] using hcoe
  have hbQ : (fun i => (b' i : ℚ_[p])) = 0 := padic_linearIndependent_of_int hπc hrel
  intro i
  exact Subtype.coe_injective (congrFun hbQ i)

/-- Finitely-generated abelian group pro-`2` separation via `PadicInt.toZModPow`. -/
theorem lemma_4_2_fg_abgroup_padic_injective_proved {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    {m : ℕ} (c : Fin m → M)
    (hc : ∀ (q : Fin m → ℤ), (∑ i : Fin m, q i • c i) = 0 → ∀ i, q i = 0)
    (b' : Fin m → ℤ_[2])
    (hmod : ∀ a : ℕ, 1 ≤ a →
      ∃ q : M, (∑ i : Fin m, ((PadicInt.toZModPow a (b' i)).val : ℤ) • c i) = ((2 : ℤ) ^ a) • q) :
    ∀ i : Fin m, b' i = 0 := by
  refine fg_abgroup_padic_injective_general (p := 2) c hc b'
    (fun a i => ((PadicInt.toZModPow a (b' i)).val : ℤ)) ?_ hmod
  intro a _ i
  rw [← PadicInt.ker_toZModPow a, RingHom.mem_ker, map_sub, Int.cast_natCast, map_natCast,
    ZMod.natCast_zmod_val, sub_self]

/-- Existential common-clearing rational wrapper (clears both `b` and any cobounding vector `v`
with a single sufficiently large power `p^N`). -/
theorem fg_abgroup_padic_injective_exists_clear {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    {p : ℕ} [Fact p.Prime] {m : ℕ} (c : Fin m → M)
    (hc : ∀ (q : Fin m → ℤ), (∑ i : Fin m, q i • c i) = 0 → ∀ i, q i = 0)
    (b : Fin m → ℚ_[p])
    (hscaled : ∃ (N : ℕ) (b' : Fin m → ℤ_[p]),
      (∀ i, (b' i : ℚ_[p]) = (p : ℚ_[p]) ^ N * b i) ∧
      ∀ a : ℕ, 1 ≤ a →
        ∃ q : M, (∑ i : Fin m, ((PadicInt.toZModPow a (b' i)).val : ℤ) • c i) =
          ((p : ℤ) ^ a) • q) :
    ∀ i : Fin m, b i = 0 := by
  rcases hscaled with ⟨N, b', hb', hmod⟩
  have hb'0 : ∀ i, b' i = 0 :=
    fg_abgroup_padic_injective_general (p := p) c hc b'
      (fun a i => ((PadicInt.toZModPow a (b' i)).val : ℤ))
      (fun a _ i => by
        rw [← PadicInt.ker_toZModPow a, RingHom.mem_ker, map_sub, Int.cast_natCast, map_natCast,
          ZMod.natCast_zmod_val, sub_self])
      hmod
  intro i
  have hp0 : (p : ℚ_[p]) ^ N ≠ 0 :=
    pow_ne_zero N (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hmul : (p : ℚ_[p]) ^ N * b i = 0 := by
    rw [← hb' i, hb'0 i, PadicInt.coe_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hp0

end MTMPeriods106A
