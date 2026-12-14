-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DedekindDomain.SInteger

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Ring

/-! # Number-field $S$-unit saturation, finite generation, and global $p$-adic Kummer separation

Standalone pure-Mathlib proof of
`SUnitKummer.s_unit_saturation_finite_generation_and_pro_p_kummer_separation`
matching `RegistryChallenge.lean` byte-for-byte on public imports and theorem
type.
-/

@[expose] public section

namespace SUnitKummer

universe u v

open scoped BigOperators
open IsDedekindDomain

private lemma withZero_mulInt_pow_eq_one {z : WithZero (Multiplicative ℤ)} {k : ℕ}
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

private lemma sUnit_saturated_core {R : Type u} {K : Type v} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (Sigma0 : Finset (IsDedekindDomain.HeightOneSpectrum R)) :
    (∀ (x : Kˣ) (k : ℕ), 1 ≤ k →
      x ^ k ∈ (Sigma0 : Set (IsDedekindDomain.HeightOneSpectrum R)).unit K →
      x ∈ (Sigma0 : Set (IsDedekindDomain.HeightOneSpectrum R)).unit K) ∧
    (∀ (m : ℕ) (x : Kˣ), 1 ≤ m →
      x ∈ (Sigma0 : Set (IsDedekindDomain.HeightOneSpectrum R)).unit K →
      ((∃ y : Kˣ, y ^ m = x) ↔
       (∃ y ∈ (Sigma0 : Set (IsDedekindDomain.HeightOneSpectrum R)).unit K,
          y ^ m = x))) := by
  have hsat : ∀ (x : Kˣ) (k : ℕ), 1 ≤ k →
      x ^ k ∈ (Sigma0 : Set (IsDedekindDomain.HeightOneSpectrum R)).unit K →
      x ∈ (Sigma0 : Set (IsDedekindDomain.HeightOneSpectrum R)).unit K := by
    intro x k hk hxk v hv
    have hval : (v.valuation K (x : K)) ^ k = 1 := by
      have h1 := hxk v hv
      simpa only [Units.val_pow_eq_pow_val, map_pow] using h1
    exact withZero_mulInt_pow_eq_one (Nat.one_le_iff_ne_zero.mp hk) hval
  refine ⟨hsat, fun m x hm hx => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, hsat y m hm (hy.symm ▸ hx), hy⟩
  · rintro ⟨y, _, hy⟩
    exact ⟨y, hy⟩

private noncomputable def sUnitValHom {R : Type u} {K : Type v} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (Sigma0 : Finset (HeightOneSpectrum R)) :
    ((Sigma0 : Set (HeightOneSpectrum R)).unit K) →* (Sigma0 → Multiplicative ℤ) where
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

private noncomputable def emptyUnitEquivUnits {R : Type u} {K : Type v} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    ((∅ : Set (HeightOneSpectrum R)).unit K) ≃* Rˣ :=
  (Set.unitEquivUnitsInteger (∅ : Set (HeightOneSpectrum R)) K).trans <|
    (Units.mapEquiv (Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K)).toMulEquiv).trans <|
      Units.mapEquiv (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).toMulEquiv

private lemma sUnit_finite_generation_core {K : Type u} [Field K] [NumberField K]
    (Sigma0 : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K))) :
    Module.Finite ℤ
      (Additive ((Sigma0 : Set
        (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K)) := by
  let f : Additive ((Sigma0 : Set
      (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K) →ₗ[ℤ] (Sigma0 → ℤ) :=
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
        Additive ((Sigma0 : Set
          (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K) :=
      (MonoidHom.toAdditive
        (Subgroup.inclusion
          (show (∅ : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K ≤
              (Sigma0 : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K by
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
              (Sigma0 : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K) : Kˣ) = 1 := by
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
              (Sigma0 : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K) : Kˣ),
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
              (Sigma0 : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K) : Kˣ) = 1 :=
          (Additive.toMul (eEmpty w)).2 v (Set.notMem_empty v)
        have h1 : sUnitValHom Sigma0 (Additive.toMul (incl (eEmpty w))) ⟨v, hv⟩ = 1 := by
          apply WithZero.coe_inj.mp
          simpa [sUnitValHom] using hval
        simp [h1]
    rw [hker, LinearMap.range_eq_map]
    have htop : (⊤ : Submodule ℤ (Additive (NumberField.RingOfIntegers K)ˣ)).FG :=
      Module.finite_def.mp inferInstance
    exact htop.map (incl.comp eEmpty.toLinearMap)

private lemma padicInt_eq_zero_of_forall_ge_one {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : ∀ a : ℕ, 1 ≤ a → x ∈ (Ideal.span {(p : ℤ_[p]) ^ a} : Ideal ℤ_[p])) : x = 0 := by
  by_contra hne
  have hle :=
    (PadicInt.mem_span_pow_iff_le_valuation x hne (x.valuation + 1)).mp
      (hx (x.valuation + 1) (Nat.succ_le_succ (Nat.zero_le _)))
  omega

private lemma padic_linearIndependent_of_int {p : ℕ} [Fact p.Prime] {m r : ℕ}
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

private lemma fg_abgroup_pro_p_core {M : Type u} [AddCommGroup M] [Module.Finite ℤ M]
    (p : ℕ) [Fact p.Prime] {m : ℕ} (c : Fin m → M)
    (hc : ∀ (q : Fin m → ℤ), (∑ i : Fin m, q i • c i) = 0 → ∀ i : Fin m, q i = 0)
    (b' : Fin m → ℤ_[p])
    (hmod : ∀ a : ℕ, 1 ≤ a →
      ∃ q : M,
        (∑ i : Fin m, ((PadicInt.toZModPow a (b' i)).val : ℤ) • c i) =
          ((p : ℤ) ^ a) • q) :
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
  have happrox : ∀ a : ℕ, 1 ≤ a → ∀ i : Fin m,
      b' i - (((PadicInt.toZModPow a (b' i)).val : ℤ) : ℤ_[p]) ∈
        (Ideal.span {(p : ℤ_[p]) ^ a} : Ideal ℤ_[p]) := by
    intro a _ i
    rw [← PadicInt.ker_toZModPow a, RingHom.mem_ker, map_sub, Int.cast_natCast, map_natCast,
      ZMod.natCast_zmod_val, sub_self]
  have hrel : ∀ j : Fin rk, ∑ i : Fin m, (b' i : ℚ_[p]) * ((π (c i) j : ℤ) : ℚ_[p]) = 0 := by
    intro j
    have hint : ∑ i : Fin m, b' i * ((π (c i) j : ℤ) : ℤ_[p]) = 0 := by
      apply padicInt_eq_zero_of_forall_ge_one
      intro a ha
      obtain ⟨q, hq⟩ := hmod a ha
      have hπq : ∑ i : Fin m, ((PadicInt.toZModPow a (b' i)).val : ℤ) * π (c i) j =
          ((p : ℤ) ^ a) * π q j := by
        have h1 := congrFun (congrArg π hq) j
        simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
      have hdiff :
          (∑ i : Fin m, b' i * ((π (c i) j : ℤ) : ℤ_[p])) =
            (∑ i : Fin m,
              (b' i - (((PadicInt.toZModPow a (b' i)).val : ℤ) : ℤ_[p])) *
                ((π (c i) j : ℤ) : ℤ_[p])) +
              ((∑ i : Fin m, ((PadicInt.toZModPow a (b' i)).val : ℤ) * π (c i) j : ℤ) : ℤ_[p]) := by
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

private lemma exists_finset_unit_of_unit {R : Type u} {K : Type v} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (x : Kˣ) :
    ∃ S : Finset (HeightOneSpectrum R),
      x ∈ (S : Set (HeightOneSpectrum R)).unit K := by
  have hfin : {v : HeightOneSpectrum R | v.valuation K (x : K) ≠ 1}.Finite := by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) (x : K)
    have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, map_zero, zero_div] at hab
      exact x.ne_zero hab.symm
    have hfin_int : ∀ r : R, r ≠ 0 →
        {v : HeightOneSpectrum R | v.intValuation r ≠ 1}.Finite := by
      intro r hr
      have hspan : Ideal.span ({r} : Set R) ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hr
      have hsub : {v : HeightOneSpectrum R | v.intValuation r ≠ 1} ⊆
          (fun v : HeightOneSpectrum R => v.asIdeal) ⁻¹'
            ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r} : Set R))).toFinset :
              Set (Ideal R)) := by
        intro v hv
        change v.asIdeal ∈
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r} : Set R))).toFinset
        rw [Multiset.mem_toFinset]
        have hlt : v.intValuation r < 1 :=
          lt_of_le_of_ne (v.intValuation_le_one r) hv
        have hdvd : v.asIdeal ∣ Ideal.span ({r} : Set R) := by
          rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
          exact (v.intValuation_lt_one_iff_mem r).mp hlt
        obtain ⟨q, hq_mem, hq_assoc⟩ :=
          UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hspan v.prime.irreducible hdvd
        have hq_eq : q = v.asIdeal := associated_iff_eq.mp hq_assoc.symm
        rwa [← hq_eq]
      refine Set.Finite.subset ?_ hsub
      exact Set.Finite.preimage (fun v₁ _ v₂ _ h => HeightOneSpectrum.ext h) (Finset.finite_toSet _)
    have hsub : {v : HeightOneSpectrum R | v.valuation K (x : K) ≠ 1} ⊆
        {v : HeightOneSpectrum R | v.intValuation a ≠ 1} ∪
          {v : HeightOneSpectrum R | v.intValuation b ≠ 1} := by
      intro v hv
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have ha1 : v.intValuation a = 1 := not_ne_iff.mp hnot.1
      have hb1 : v.intValuation b = 1 := not_ne_iff.mp hnot.2
      apply hv
      rw [← hab, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap, ha1, hb1, div_one]
    exact ((hfin_int a ha).union (hfin_int b (nonZeroDivisors.ne_zero hb))).subset hsub
  classical
  refine ⟨hfin.toFinset, ?_⟩
  intro v hv
  by_contra hne
  exact hv (hfin.mem_toFinset.mpr hne)

private lemma global_kummer_pro_p_core {K : Type u} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] {m : ℕ} (c : Fin m → Kˣ)
    (hc : ∀ (q : Fin m → ℤ), (∏ i : Fin m, c i ^ q i) = 1 → ∀ i : Fin m, q i = 0) :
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
      ∀ i : Fin m, b i = 0) := by
  classical
  choose S hS using fun i : Fin m =>
    exists_finset_unit_of_unit (R := NumberField.RingOfIntegers K) (K := K) (c i)
  let Sigma0 : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
    Finset.univ.biUnion S
  have hcMem : ∀ i : Fin m,
      c i ∈ (Sigma0 : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K := by
    intro i v hv
    exact hS i v fun hvS => hv (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvS⟩))
  have : Module.Finite ℤ
      (Additive ((Sigma0 : Set
        (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K)) :=
    sUnit_finite_generation_core Sigma0
  let cAdd : Fin m → Additive ((Sigma0 : Set
      (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K) :=
    fun i => Additive.ofMul ⟨c i, hcMem i⟩
  have hcAdd : ∀ (q : Fin m → ℤ), (∑ i : Fin m, q i • cAdd i) = 0 → ∀ i : Fin m, q i = 0 := by
    intro q hq
    apply hc q
    have h1 := congrArg (fun x => ((Additive.toMul x :
      (Sigma0 : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K) : Kˣ)) hq
    simpa [cAdd, toMul_sum, toMul_zsmul] using h1
  have hint : ∀ (b' : Fin m → ℤ_[p]),
      (∀ a : ℕ, 1 ≤ a →
        ∃ y : Kˣ,
          (∏ i : Fin m, c i ^ (PadicInt.toZModPow a (b' i)).val) = y ^ (p ^ a)) →
      ∀ i : Fin m, b' i = 0 := by
    intro b' hpow
    refine fg_abgroup_pro_p_core p cAdd hcAdd b' ?_
    intro a ha
    obtain ⟨y, hy⟩ := hpow a ha
    have hprod_mem :
        (∏ i : Fin m, c i ^ (PadicInt.toZModPow a (b' i)).val) ∈
          (Sigma0 : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K :=
      Subgroup.prod_mem _ fun i _ => Subgroup.pow_mem _ (hcMem i) _
    have hpa_pos : 1 ≤ p ^ a := Nat.one_le_pow a p (Fact.out : p.Prime).pos
    have hy_mem :
        y ∈ (Sigma0 : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K :=
      (sUnit_saturated_core (R := NumberField.RingOfIntegers K) (K := K) Sigma0).1
        y (p ^ a) hpa_pos (hy.symm ▸ hprod_mem)
    refine ⟨Additive.ofMul ⟨y, hy_mem⟩, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    have hcoe :
        (((Additive.toMul (∑ i : Fin m, ((PadicInt.toZModPow a (b' i)).val : ℤ) • cAdd i) :
          (Sigma0 : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K) : Kˣ)) =
        ∏ i : Fin m, c i ^ (PadicInt.toZModPow a (b' i)).val := by
      rw [toMul_sum]
      change ((Sigma0 : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K).subtype _ = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [toMul_zsmul]
      exact zpow_natCast (c i) (PadicInt.toZModPow a (b' i)).val
    have hcoe_rhs :
        (((Additive.toMul (((p : ℤ) ^ a) • Additive.ofMul (⟨y, hy_mem⟩ :
          (Sigma0 : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K)) :
          (Sigma0 : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))).unit K) : Kˣ)) =
        y ^ (p ^ a) := by
      rw [toMul_zsmul, Subgroup.coe_zpow]
      change y ^ ((p : ℤ) ^ a) = y ^ (p ^ a)
      rw [← Int.natCast_pow, zpow_natCast]
    exact hcoe.trans (hy.trans hcoe_rhs.symm)
  refine ⟨hint, ?_⟩
  intro b N b' hb' hpow i
  have hb'0 := hint b' hpow i
  have hp0 : (p : ℚ_[p]) ^ N ≠ 0 :=
    pow_ne_zero N (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hmul : (p : ℚ_[p]) ^ N * b i = 0 := by
    rw [← hb' i, hb'0, PadicInt.coe_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hp0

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
          ∀ i : Fin m, b' i = 0) :=
  ⟨⟨fun {_ _} _ _ _ _ _ Sigma0 => sUnit_saturated_core Sigma0,
    fun {_} _ _ Sigma0 => sUnit_finite_generation_core Sigma0⟩,
   fun {_} _ _ p _ {_} c hc => global_kummer_pro_p_core p c hc,
   fun {_} _ _ p _ {_} c hc b' hmod => fg_abgroup_pro_p_core p c hc b' hmod⟩

end SUnitKummer
