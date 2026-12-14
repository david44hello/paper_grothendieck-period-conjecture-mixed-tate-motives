/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import MTMPeriods106A.Defs.CoreDefs
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace MTMPeriods106A

open scoped BigOperators Cardinal

/-!
# Galois Density, Nilpotent Lie Generation, and GPC Algebraic Engines

Unconditional pure-Mathlib proofs for Lemma 4.1(3), Lemma 4.3 Steps 3--4, Proposition 4.4
(nilpotent Lie Frattini generation and `𝔾_m`-weight functional extraction), Theorem 1.1
(denominator-clearing orbit invariance and filtered colimit injectivity), and Corollary 1.3
(joint algebraic independence over `ℚ̄(π)` from `trdeg ≥ N + 1`).
-/

/-! ### Lemma 4.1(3): Transfer Injectivity -/

theorem transfer_injective {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (res : V →ₗ[ℚ] W) (cor : W →ₗ[ℚ] V) {d : ℕ} (hd : d ≠ 0)
    (hcomp : cor.comp res = (d : ℚ) • LinearMap.id) :
    Function.Injective res := by
  intro x y hxy
  have h1 : cor (res x) = cor (res y) := congrArg cor hxy
  have h2 : (d : ℚ) • x = (d : ℚ) • y := by
    have hx := LinearMap.congr_fun hcomp x
    have hy := LinearMap.congr_fun hcomp y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hx hy
    rwa [hx, hy] at h1
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h3 := congrArg ((d : ℚ)⁻¹ • ·) h2
  simpa [smul_smul, inv_mul_cancel₀ hdq] using h3

/-! ### Lemma 4.3 (Steps 3--4): Torsion/Rational Vanishing & Bloch--Lichtenbaum Edge Survival -/

theorem eq_zero_of_no_prime_torsion_and_torsion {A : Type*} [AddCommGroup A]
    (hprime : ∀ (p : ℕ), Nat.Prime p → ∀ x : A, p • x = 0 → x = 0)
    (hrat : ∀ x : A, ∃ k : ℕ, 0 < k ∧ k • x = 0) :
    ∀ x : A, x = 0 := by
  have hnat : ∀ (k : ℕ), 0 < k → ∀ x : A, k • x = 0 → x = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk x hkx
      by_cases hk1 : k = 1
      · subst hk1; simpa using hkx
      · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
        rcases hpk with ⟨m, rfl⟩
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp at hk
          · exact hm
        have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
        have hpm : p • (m • x) = 0 := by rwa [← mul_nsmul']
        have hmx : m • x = 0 := hprime p hp (m • x) hpm
        exact ih m hm_lt hm_pos x hmx
  intro x
  rcases hrat x with ⟨k, hk, hkx⟩
  exact hnat k hk x hkx

theorem bloch_lichtenbaum_edge_survival (n r : ℤ) (hn : 2 ≤ n) (hr : 2 ≤ r) :
    let a : ℤ := 1 - n
    let b : ℤ := -n
    let q_out : ℤ := -(b + (1 - r))
    let s_out : ℤ := (a + r) - (b + (1 - r))
    let q_in : ℤ := -(b - (1 - r))
    let s_in : ℤ := (a - r) - (b - (1 - r))
    q_out = n + r - 1 ∧ s_out = 2 * r ∧ 4 ≤ s_out ∧
    q_in = n + 1 - r ∧ s_in = 2 - 2 * r ∧ s_in ≤ -2 ∧ s_in < 0 ∧
    2 ≤ 2 * n - 2 ∧ Even (2 * n - 2) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  exact ⟨n - 1, by omega⟩

/-! ### Proposition 4.4: Frattini Generation of Nilpotent Lie Algebras -/

lemma lie_lcs_one_mem_lcs_add_two {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (k : ℕ) {y b : L}
    (hy : y ∈ LieModule.lowerCentralSeries R L L 1)
    (hb : b ∈ LieModule.lowerCentralSeries R L L k) :
    ⁅y, b⁆ ∈ LieModule.lowerCentralSeries R L L (k + 2) := by
  let T : Submodule R L :=
    { carrier := { z : L | ⁅z, b⁆ ∈ LieModule.lowerCentralSeries R L L (k + 2) }
      zero_mem' := by simp
      add_mem' := by
        intro z₁ z₂ hz₁ hz₂
        change ⁅z₁ + z₂, b⁆ ∈ LieModule.lowerCentralSeries R L L (k + 2)
        rw [add_lie]
        exact (LieModule.lowerCentralSeries R L L (k + 2)).add_mem hz₁ hz₂
      smul_mem' := by
        intro r z hz
        change ⁅r • z, b⁆ ∈ LieModule.lowerCentralSeries R L L (k + 2)
        rw [smul_lie]
        exact (LieModule.lowerCentralSeries R L L (k + 2)).smul_mem r hz }
  have hle : (LieModule.lowerCentralSeries R L L 1 : LieSubmodule R L L).toSubmodule ≤ T := by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨u, _, v, _, rfl⟩
    change ⁅⁅u, v⁆, b⁆ ∈ LieModule.lowerCentralSeries R L L (k + 2)
    have hjac : ⁅⁅u, v⁆, b⁆ = ⁅u, ⁅v, b⁆⁆ - ⁅v, ⁅u, b⁆⁆ := by
      have h := lie_jacobi u v b
      have h1 : ⁅b, u⁆ = -⁅u, b⁆ := by rw [← lie_skew u b, neg_neg]
      have h2 : ⁅b, ⁅u, v⁆⁆ = -⁅⁅u, v⁆, b⁆ := by rw [← lie_skew ⁅u, v⁆ b, neg_neg]
      rw [h1, lie_neg, h2] at h
      exact eq_of_sub_eq_zero (by
        have h' : ⁅⁅u, v⁆, b⁆ - (⁅u, ⁅v, b⁆⁆ - ⁅v, ⁅u, b⁆⁆) =
            -(⁅u, ⁅v, b⁆⁆ + -⁅v, ⁅u, b⁆⁆ + -⁅⁅u, v⁆, b⁆) := by abel
        rw [h', h, neg_zero])
    rw [hjac]
    have hvb : ⁅v, b⁆ ∈ LieModule.lowerCentralSeries R L L (k + 1) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top v) hb
    have hub : ⁅u, b⁆ ∈ LieModule.lowerCentralSeries R L L (k + 1) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hb
    have h1 : ⁅u, ⁅v, b⁆⁆ ∈ LieModule.lowerCentralSeries R L L (k + 2) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hvb
    have h2 : ⁅v, ⁅u, b⁆⁆ ∈ LieModule.lowerCentralSeries R L L (k + 2) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top v) hub
    exact (LieModule.lowerCentralSeries R L L (k + 2)).sub_mem h1 h2
  exact hle hy

/-- Note: in Mathlib v4.35, `LieModule.IsNilpotent L L` is defined via `ℤ`-lower central series,
and `LieModule.lowerCentralSeries R L L m` coincides with `LieModule.lowerCentralSeries ℤ L L m`
as sets (every `R`-linear span of brackets equals the `ℤ`-span because `⁅r • x, y⁆ = r • ⁅x, y⁆`
and `L` is an `R`-Lie algebra — in fact `lowerCentralSeries ℤ L L m ≤ lowerCentralSeries R L L m`,
and conversely every element of `lowerCentralSeries R L L m` lies in `lowerCentralSeries ℤ L L m`
when `m = 0` or by `r • ⁅x, y⁆ = ⁅r • x, y⁆`). -/
lemma lcs_le_int_lcs {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] :
    ∀ m : ℕ, (LieModule.lowerCentralSeries R L L m : Set L) ⊆
      (LieModule.lowerCentralSeries ℤ L L m : Set L)
  | 0 => by
    intro x _
    rw [LieModule.lowerCentralSeries_zero]
    trivial
  | m + 1 => by
    intro x hx
    rw [LieModule.lowerCentralSeries_succ] at hx
    let S : Submodule R L :=
      { carrier := (LieModule.lowerCentralSeries ℤ L L (m + 1) : Set L)
        zero_mem' := (LieModule.lowerCentralSeries ℤ L L (m + 1)).zero_mem
        add_mem' := fun ha hb => (LieModule.lowerCentralSeries ℤ L L (m + 1)).add_mem ha hb
        smul_mem' := by
          intro r z hz
          change r • z ∈ LieModule.lowerCentralSeries ℤ L L (m + 1)
          rw [LieModule.lowerCentralSeries_succ] at hz ⊢
          let M := (⁅(⊤ : LieIdeal ℤ L), LieModule.lowerCentralSeries ℤ L L m⁆ :
            LieSubmodule ℤ L L)
          let T : Submodule ℤ L :=
            { carrier := { w : L | r • w ∈ M }
              zero_mem' := by
                show r • (0 : L) ∈ M
                rw [smul_zero]
                exact M.zero_mem
              add_mem' := by
                intro w₁ w₂ hw₁ hw₂
                show r • (w₁ + w₂) ∈ M
                rw [smul_add]
                exact M.add_mem hw₁ hw₂
              smul_mem' := by
                intro (k : ℤ) (w : L) hw
                show r • (k • w) ∈ M
                rw [smul_comm]
                exact M.smul_mem k hw }
          have hle : M.toSubmodule ≤ T := by
            rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
            rintro _ ⟨a, _, b, hb, rfl⟩
            show r • ⁅a, b⁆ ∈ M
            rw [← smul_lie]
            exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (r • a)) hb
          exact hle hz }
    have hle : (⁅(⊤ : LieIdeal R L), LieModule.lowerCentralSeries R L L m⁆ :
        LieSubmodule R L L).toSubmodule ≤ S := by
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
      rintro _ ⟨a, _, b, hb, rfl⟩
      change ⁅a, b⁆ ∈ LieModule.lowerCentralSeries ℤ L L (m + 1)
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (lcs_le_int_lcs m hb)
    exact hle hx

theorem nilpotent_lie_eq_top_of_abelianization {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieModule.IsNilpotent L L]
    (H : LieSubalgebra R L)
    (hab : ∀ x : L, ∃ h ∈ H, ∃ y ∈ LieModule.lowerCentralSeries R L L 1, x = h + y) :
    H = ⊤ := by
  have hstep : ∀ k : ℕ, ∀ x ∈ LieModule.lowerCentralSeries R L L k,
      ∃ h ∈ H, ∃ y ∈ LieModule.lowerCentralSeries R L L (k + 1), x = h + y := by
    intro k
    induction k with
    | zero =>
      intro x _
      exact hab x
    | succ k ih =>
      intro x hx
      rw [LieModule.lowerCentralSeries_succ] at hx
      let S : Submodule R L :=
        { carrier := { z : L | ∃ h ∈ H, ∃ y ∈ LieModule.lowerCentralSeries R L L (k + 2), z = h + y }
          zero_mem' := ⟨0, H.zero_mem, 0, (LieModule.lowerCentralSeries R L L (k + 2)).zero_mem, by simp⟩
          add_mem' := by
            rintro _ _ ⟨h₁, hh₁, y₁, hy₁, rfl⟩ ⟨h₂, hh₂, y₂, hy₂, rfl⟩
            exact ⟨h₁ + h₂, H.add_mem hh₁ hh₂, y₁ + y₂,
              (LieModule.lowerCentralSeries R L L (k + 2)).add_mem hy₁ hy₂, by abel⟩
          smul_mem' := by
            rintro r _ ⟨h, hh, y, hy, rfl⟩
            exact ⟨r • h, H.smul_mem r hh, r • y,
              (LieModule.lowerCentralSeries R L L (k + 2)).smul_mem r hy, by rw [smul_add]⟩ }
      have hle : (⁅(⊤ : LieIdeal R L), LieModule.lowerCentralSeries R L L k⁆ :
          LieSubmodule R L L).toSubmodule ≤ S := by
        rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
        rintro _ ⟨a, _, b, hb, rfl⟩
        rcases hab a with ⟨h₁, hh₁, y₁, hy₁, rfl⟩
        rcases ih b hb with ⟨h₂, hh₂, y₂, hy₂, hb_eq⟩
        show ⁅h₁ + y₁, b⁆ ∈ S
        have hdecomp : ⁅h₁ + y₁, b⁆ = ⁅h₁, h₂⁆ + (⁅h₁, y₂⁆ + ⁅y₁, b⁆) := by
          rw [add_lie, hb_eq, lie_add, add_assoc]
        have h_hh : ⁅h₁, h₂⁆ ∈ H := H.lie_mem hh₁ hh₂
        have h_hy : ⁅h₁, y₂⁆ ∈ LieModule.lowerCentralSeries R L L (k + 2) := by
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top h₁) hy₂
        have h_yb : ⁅y₁, b⁆ ∈ LieModule.lowerCentralSeries R L L (k + 2) :=
          lie_lcs_one_mem_lcs_add_two k hy₁ hb
        exact ⟨⁅h₁, h₂⁆, h_hh, ⁅h₁, y₂⁆ + ⁅y₁, b⁆,
          (LieModule.lowerCentralSeries R L L (k + 2)).add_mem h_hy h_yb, hdecomp⟩
      exact hle hx
  have hall : ∀ m : ℕ, ∀ x : L,
      ∃ h ∈ H, ∃ y ∈ LieModule.lowerCentralSeries R L L m, x = h + y := by
    intro m
    induction m with
    | zero =>
      intro x
      exact ⟨0, H.zero_mem, x, by rw [LieModule.lowerCentralSeries_zero]; trivial, by simp⟩
    | succ m ih =>
      intro x
      rcases ih x with ⟨h₁, hh₁, y₁, hy₁, rfl⟩
      rcases hstep m y₁ hy₁ with ⟨h₂, hh₂, y₂, hy₂, rfl⟩
      exact ⟨h₁ + h₂, H.add_mem hh₁ hh₂, y₂, hy₂, (add_assoc h₁ h₂ y₂).symm⟩
  obtain ⟨m, hm⟩ := LieModule.IsNilpotent.nilpotent (L := L) (M := L) (R := ℤ)
  rw [eq_top_iff]
  intro x _
  rcases hall m x with ⟨h, hh, y, hy, rfl⟩
  have hyZ : y ∈ LieModule.lowerCentralSeries ℤ L L m := lcs_le_int_lcs m hy
  rw [hm] at hyZ
  have hy0 : y = 0 := hyZ
  simpa [hy0] using hh

/-! ### Proposition 4.4 & Corollary 1.3: `𝔾_m`-Weight Decomposition & Functional Extraction -/

theorem weight_stable_mem_single {K : Type*} [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (w : ι → ℕ) (hw : Function.Injective w)
    (W : Submodule K (∀ i, V i))
    (hstab : ∀ x ∈ W, weightScale w (2 : K) x ∈ W)
    {x : ∀ i, V i} (hx : x ∈ W) (k : ι) :
    Pi.single k (x k) ∈ W := by
  let lam : ι → K := fun j => (2 : K) ^ w j
  have hlam_inj : Function.Injective lam := by
    intro i j hij
    have hnat : ((2 ^ w i : ℕ) : K) = ((2 ^ w j : ℕ) : K) := by
      simpa [lam] using hij
    have hpow : (2 : ℕ) ^ w i = (2 : ℕ) ^ w j := Nat.cast_injective hnat
    exact hw (Nat.pow_right_injective (by norm_num) hpow)
  let T : (∀ i, V i) →ₗ[K] (∀ i, V i) := weightScaleLinear w (2 : K)
  have hT_mem : ∀ z ∈ W, T z ∈ W := hstab
  let factor : ι → ((∀ i, V i) →ₗ[K] (∀ i, V i)) := fun j =>
    (lam k - lam j)⁻¹ • (T - lam j • LinearMap.id)
  have hfac_mem : ∀ j, ∀ z ∈ W, factor j z ∈ W := by
    intro j z hz
    apply W.smul_mem
    exact W.sub_mem (hT_mem z hz) (W.smul_mem (lam j) hz)
  have hfac_apply : ∀ j (z : ∀ i, V i) (i : ι),
      factor j z i = ((lam k - lam j)⁻¹ * (lam i - lam j)) • z i := by
    intro j z i
    simp [factor, T, weightScaleLinear, weightScale, lam, sub_smul, mul_smul]
  let others : List ι := (Finset.univ.erase k).toList
  have hothers_mem : ∀ j, j ∈ others ↔ j ≠ k := by
    intro j
    simp [others]
  have hfold_mem : ∀ (l : List ι) (z : ∀ i, V i), z ∈ W →
      (l.foldl (fun acc j => factor j acc) z) ∈ W := by
    intro l
    induction l with
    | nil => intro z hz; exact hz
    | cons a t ih =>
      intro z hz
      exact ih (factor a z) (hfac_mem a z hz)
  have hfold_apply : ∀ (l : List ι) (z : ∀ i, V i) (i : ι),
      (l.foldl (fun acc j => factor j acc) z) i =
        (l.map (fun j => (lam k - lam j)⁻¹ * (lam i - lam j))).prod • z i := by
    intro l
    induction l with
    | nil => intro z i; simp
    | cons a t ih =>
      intro z i
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih (factor a z) i, hfac_apply a z i, smul_smul, mul_comm]
  have hres_mem : (others.foldl (fun acc j => factor j acc) x) ∈ W :=
    hfold_mem others x hx
  have hres_eq : others.foldl (fun acc j => factor j acc) x = Pi.single k (x k) := by
    funext i
    rw [hfold_apply]
    by_cases hik : i = k
    · subst hik
      have hprod1 : (others.map (fun j => (lam i - lam j)⁻¹ * (lam i - lam j))).prod = 1 := by
        apply List.prod_eq_one
        intro c hc
        rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
        have hjk : j ≠ i := (hothers_mem j).mp hj
        have hne : lam i - lam j ≠ 0 := sub_ne_zero.mpr (fun h => hjk (hlam_inj h.symm))
        exact inv_mul_cancel₀ hne
      rw [hprod1, one_smul, Pi.single_eq_same]
    · have hi_mem : i ∈ others := (hothers_mem i).mpr hik
      have hzero_mem : (0 : K) ∈ others.map (fun j => (lam k - lam j)⁻¹ * (lam i - lam j)) := by
        refine List.mem_map.mpr ⟨i, hi_mem, ?_⟩
        simp
      have hprod0 : (others.map (fun j => (lam k - lam j)⁻¹ * (lam i - lam j))).prod = 0 :=
        List.prod_eq_zero hzero_mem
      rw [hprod0, zero_smul, Pi.single_eq_of_ne hik]
  rwa [hres_eq] at hres_mem

theorem proper_weight_stable_exists_functional {K : Type*} [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (w : ι → ℕ) (hw : Function.Injective w)
    (W : Submodule K (∀ i, V i)) (hW : W ≠ ⊤)
    (hstab : ∀ x ∈ W, weightScale w (2 : K) x ∈ W) :
    ∃ (k : ι) (lam : V k →ₗ[K] K), lam ≠ 0 ∧ ∀ x ∈ W, lam (x k) = 0 := by
  let Wk : ∀ k, Submodule K (V k) := fun k => W.map (LinearMap.proj k)
  have hex : ∃ k : ι, Wk k ≠ ⊤ := by
    by_contra hall
    push Not at hall
    apply hW
    rw [eq_top_iff]
    intro y _
    have hcomp : ∀ k : ι, Pi.single k (y k) ∈ W := by
      intro k
      have hyk : y k ∈ Wk k := by rw [hall k]; trivial
      rcases Submodule.mem_map.mp hyk with ⟨x, hxW, hxk⟩
      have hxk' : x k = y k := hxk
      have hs := weight_stable_mem_single w hw W hstab hxW k
      rwa [hxk'] at hs
    have hsum : (∑ k : ι, Pi.single k (y k)) = y := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [← hsum]
    exact W.sum_mem (fun k _ => hcomp k)
  rcases hex with ⟨k, hk⟩
  have hne : ∃ v : V k, v ∉ Wk k := by
    by_contra hall
    push Not at hall
    apply hk
    rw [eq_top_iff]
    exact fun v _ => hall v
  rcases hne with ⟨v, hv⟩
  obtain ⟨lam, hlam_v, hlam_ker⟩ := Submodule.exists_le_ker_of_notMem hv
  refine ⟨k, lam, ?_, ?_⟩
  · intro h0
    rw [h0, LinearMap.zero_apply] at hlam_v
    exact hlam_v rfl
  · intro x hxW
    exact hlam_ker (Submodule.mem_map.mpr ⟨x, hxW, rfl⟩)

/-! ### Theorem 1.1: Subgroup-Orbit Denominator Clearing & Additive Filtered Colimit Injectivity -/

theorem subgroup_orbit_invariance_denominator_clear {K G : Type*} [Field K] [Group G]
    (H : Subgroup G) (P : G)
    (det : G → K) (hdet : ∀ h ∈ H, det (h * P⁻¹) ≠ 0)
    (f Φ : G → K) (m : ℕ)
    (hclear : ∀ h ∈ H, (det (h * P⁻¹)) ^ m * f (h * P⁻¹)⁻¹ = Φ (h * P⁻¹))
    (hP : f P = 0)
    (horbit : Φ P⁻¹ = 0 → ∀ h ∈ H, Φ (h * P⁻¹) = 0) :
    ∀ h ∈ H, f (P * h⁻¹) = 0 := by
  have hPhiP : Φ P⁻¹ = 0 := by
    have hc := hclear 1 H.one_mem
    rw [one_mul, inv_inv, hP, mul_zero] at hc
    exact hc.symm
  intro h hh
  have hPhih : Φ (h * P⁻¹) = 0 := horbit hPhiP h hh
  have hc := hclear h hh
  rw [mul_inv_rev, inv_inv, hPhih] at hc
  have hdetpow : (det (h * P⁻¹)) ^ m ≠ 0 := pow_ne_zero m (hdet h hh)
  exact (mul_eq_zero.mp hc).resolve_left hdetpow

theorem filtered_colimit_addHom_injective {ι : Type*} {R : ι → Type*} {R_lim C : Type*}
    [∀ i, AddCommGroup (R i)] [AddCommGroup R_lim] [AddCommGroup C]
    (emb : ∀ i, R i →+ R_lim) (per_lim : R_lim →+ C) (per : ∀ i, R i →+ C)
    (hcover : ∀ x : R_lim, ∃ (i : ι) (y : R i), emb i y = x)
    (hcompat : ∀ i (y : R i), per_lim (emb i y) = per i y)
    (hinj : ∀ i, Function.Injective (per i)) :
    Function.Injective per_lim := by
  intro x₁ x₂ hx
  have hdiff : per_lim (x₁ - x₂) = 0 := by
    rw [map_sub, hx, sub_self]
  rcases hcover (x₁ - x₂) with ⟨i, y, hy⟩
  rw [← hy, hcompat i y] at hdiff
  have hy0 : y = 0 := hinj i (by rwa [map_zero])
  rw [hy0, map_zero] at hy
  exact sub_eq_zero.mp hy.symm

/-! ### Corollary 1.3: Weight Subspace Surjectivity & Joint Algebraic Independence over `ℚ̄(π)` -/

theorem weight_subspace_eq_top_of_no_functional {r : ℕ}
    (w : Fin r → ℕ) (hw : StrictMono w) (m : Fin r → ℕ)
    (U : Submodule ℚ (∀ k : Fin r, Fin (m k) → ℚ))
    (hstab : ∀ x ∈ U, weightScale w (2 : ℚ) x ∈ U)
    (hno : ∀ (k : Fin r) (lam : (Fin (m k) → ℚ) →ₗ[ℚ] ℚ),
      lam ≠ 0 → (∀ x ∈ U, lam (x k) = 0) → False) :
    U = ⊤ := by
  by_contra hne
  rcases proper_weight_stable_exists_functional w hw.injective U hne hstab with
    ⟨k, lam, hlam_ne, hlam_van⟩
  exact hno k lam hlam_ne hlam_van

section
universe u_1 u_2 u_3

theorem algIndep_over_adjoin_pi_of_trdeg {K : Type u_1} {L : Type u_2} [Field K] [Field L] [Algebra K L]
    {ι : Type u_3} [Fintype ι]
    (pi_val : L) (z : ι → L)
    (htrdeg : ((Fintype.card ι + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg K (Algebra.adjoin K (Set.range (Option.elim' pi_val z)))) :
    AlgebraicIndependent (Algebra.adjoin K ({pi_val} : Set L)) z := by
  let x : Option ι → L := Option.elim' pi_val z
  let A := Algebra.adjoin K (Set.range x)
  let xA : Option ι → A := fun o => ⟨x o, Algebra.subset_adjoin ⟨o, rfl⟩⟩
  have hrange : Algebra.adjoin K (Set.range xA) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hsub : Set.range x ⊆ (Subalgebra.map A.val (Algebra.adjoin K (Set.range xA)) : Set L) := by
      rintro _ ⟨o, rfl⟩
      exact ⟨xA o, Algebra.subset_adjoin ⟨o, rfl⟩, rfl⟩
    have hle : A ≤ Subalgebra.map A.val (Algebra.adjoin K (Set.range xA)) :=
      Algebra.adjoin_le hsub
    rcases hle hy with ⟨zA, hzA, hzA_eq⟩
    have hEq : zA = ⟨y, hy⟩ := Subtype.ext hzA_eq
    rwa [← hEq]
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range xA)) A := by
    constructor
    intro a
    have ha : a ∈ Algebra.adjoin K (Set.range xA) := by rw [hrange]; trivial
    exact (isIntegral_algebraMap (x := (⟨a, ha⟩ : Algebra.adjoin K (Set.range xA)))).isAlgebraic
  have hcard : Cardinal.lift.{u_2} (#(Option ι)) ≤ Cardinal.lift.{u_3} (Algebra.trdeg K A) := by
    have hmk : #(Option ι) = ((Fintype.card ι + 1 : ℕ) : Cardinal) := by
      rw [Cardinal.mk_fintype, Fintype.card_option]
    rw [hmk, Cardinal.lift_natCast]
    have htr' := Cardinal.lift_le.{u_3}.mpr htrdeg
    simpa [Cardinal.lift_natCast] using htr'
  have htb : IsTranscendenceBasis K xA :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K xA hcard
  have hind_xA : AlgebraicIndependent K xA := htb.1
  have hind_x : AlgebraicIndependent K x :=
    hind_xA.map' (f := A.val) Subtype.val_injective
  have hind_sum : AlgebraicIndependent K (Sum.elim z (fun _ : Unit => pi_val)) := by
    let e : ι ⊕ Unit ≃ Option ι :=
      { toFun := fun s => match s with | Sum.inl i => some i | Sum.inr () => none
        invFun := fun o => match o with | some i => Sum.inl i | none => Sum.inr ()
        left_inv := fun s => by cases s <;> rfl
        right_inv := fun o => by cases o <;> rfl }
    have hcomp : Sum.elim z (fun _ : Unit => pi_val) = x ∘ e := by
      funext s
      cases s <;> rfl
    rw [hcomp]
    exact hind_x.comp e e.injective
  have hind_adjoin := (AlgebraicIndependent.sumElim_iff (R := K)
    (x := fun _ : Unit => pi_val) (y := z)).mp hind_sum
  have hrange_pi : Set.range (fun _ : Unit => pi_val) = ({pi_val} : Set L) := by
    ext a; simp [eq_comm]
  have hfin := hind_adjoin.2
  rw [hrange_pi] at hfin
  exact hfin

theorem algIndep_over_field_adjoin_pi_of_trdeg {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} [Fintype ι]
    (pi_val : L) (z : ι → L)
    (htrdeg : ((Fintype.card ι + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg K (Algebra.adjoin K (Set.range (Option.elim' pi_val z)))) :
    AlgebraicIndependent (IntermediateField.adjoin K ({pi_val} : Set L)) z := by
  have h_sub := algIndep_over_adjoin_pi_of_trdeg pi_val z htrdeg
  rw [algebraicIndependent_iff]
  intro p hp
  classical
  let R := Algebra.adjoin K ({pi_val} : Set L)
  let F := IntermediateField.adjoin K ({pi_val} : Set L)
  have hmemF : ∀ c : L, c ∈ F → ∃ a b : R, (b : L) ≠ 0 ∧ c * (b : L) = (a : L) := by
    intro c hc
    have hfrac : c ∈ Subfield.closure (Set.range (algebraMap K L) ∪ ({pi_val} : Set L)) := by
      change c ∈ (IntermediateField.adjoin K ({pi_val} : Set L)).toSubfield at hc
      rw [IntermediateField.adjoin_toSubfield] at hc
      exact hc
    refine Subfield.closure_induction
      (p := fun c _ => ∃ a b : R, (b : L) ≠ 0 ∧ c * (b : L) = (a : L))
      (mem := fun x hx => ?_)
      (one := ⟨1, 1, one_ne_zero, by simp⟩)
      (add := fun x y _ _ ihx ihy => ?_)
      (neg := fun x _ ihx => ?_)
      (inv := fun x _ ihx => ?_)
      (mul := fun x y _ _ ihx ihy => ?_)
      hfrac
    · rcases hx with ⟨k, rfl⟩ | hx
      · exact ⟨⟨algebraMap K L k, R.algebraMap_mem k⟩, ⟨1, R.one_mem⟩,
          one_ne_zero, by simp⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩, ⟨1, R.one_mem⟩,
          one_ne_zero, by simp⟩
    · rcases ihx with ⟨ax, bx, hbx, hxe⟩
      rcases ihy with ⟨ay, by_, hby, hye⟩
      refine ⟨ax * by_ + ay * bx, bx * by_, mul_ne_zero hbx hby, ?_⟩
      push_cast
      calc
        (x + y) * ((bx : L) * (by_ : L))
            = (x * (bx : L)) * (by_ : L) + (y * (by_ : L)) * (bx : L) := by ring
        _ = (ax : L) * (by_ : L) + (ay : L) * (bx : L) := by rw [hxe, hye]
    · rcases ihx with ⟨ax, bx, hbx, hxe⟩
      refine ⟨-ax, bx, hbx, ?_⟩
      push_cast
      rw [neg_mul, hxe]
    · rcases ihx with ⟨ax, bx, hbx, hxe⟩
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨0, 1, one_ne_zero, by simp⟩
      · have hax : (ax : L) ≠ 0 := by
          intro h0
          rw [h0] at hxe
          exact (mul_eq_zero.mp hxe).elim hx0 hbx
        refine ⟨bx, ax, hax, ?_⟩
        calc
          x⁻¹ * (ax : L) = x⁻¹ * (x * (bx : L)) := by rw [hxe]
          _ = (bx : L) := inv_mul_cancel_left₀ hx0 (bx : L)
    · rcases ihx with ⟨ax, bx, hbx, hxe⟩
      rcases ihy with ⟨ay, by_, hby, hye⟩
      refine ⟨ax * ay, bx * by_, mul_ne_zero hbx hby, ?_⟩
      push_cast
      calc
        (x * y) * ((bx : L) * (by_ : L))
            = (x * (bx : L)) * (y * (by_ : L)) := by ring
        _ = (ax : L) * (ay : L) := by rw [hxe, hye]
  choose num den hden_ne hden_eq using fun m => hmemF (p.coeff m : L) (p.coeff m).2
  let D : R := ∏ m ∈ p.support, den m
  have hD_ne : (D : L) ≠ 0 := by
    have hval : (D : L) = ∏ m ∈ p.support, (den m : L) := by simp [D]
    rw [hval]
    exact Finset.prod_ne_zero_iff.mpr (fun m _ => hden_ne m)
  let q : MvPolynomial ι R :=
    ∑ m ∈ p.support, MvPolynomial.monomial m
      (num m * ∏ k ∈ p.support.erase m, den k)
  have hleRF : R ≤ F.toSubalgebra := fun x hx =>
    Algebra.adjoin_le (fun y hy => IntermediateField.subset_adjoin K _ hy) hx
  let inc : R →+* F := (Subalgebra.inclusion hleRF).toRingHom
  have hq_map : MvPolynomial.map inc q =
      MvPolynomial.C (⟨(D : L), hleRF D.2⟩ : F) * p := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte]
        have hL : ((num m : L) * ∏ k ∈ p.support.erase m, (den k : L)) = (D : L) * (p.coeff m : L) := by
          have hDsplit : (D : L) = (den m : L) * ∏ k ∈ p.support.erase m, (den k : L) := by
            have : D = den m * ∏ k ∈ p.support.erase m, den k :=
              (Finset.mul_prod_erase p.support den hm).symm
            simpa using congrArg Subtype.val this
          rw [hDsplit, mul_comm (den m : L), mul_assoc, mul_comm (den m : L), hden_eq m]
          ring
        have hinc : ∀ r : R, ((Subalgebra.inclusion hleRF r : F) : L) = (r : L) := fun _ => rfl
        simpa [inc, SubmonoidClass.coe_finsetProd, hinc] using hL
      · intro b _ hbm; simp [hbm]
      · intro h; exact absurd hm h
    · have h0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      rw [h0, mul_zero]
      have hsum0 : (∑ b ∈ p.support, if b = m then num b * ∏ k ∈ p.support.erase b, den k else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        have hbm : b ≠ m := fun h => hm (h ▸ hb)
        simp [hbm]
      rw [hsum0, map_zero]
  have hq_eval : MvPolynomial.aeval z q = 0 := by
    have hcomp : MvPolynomial.aeval z (MvPolynomial.map inc q) = MvPolynomial.aeval z q := by
      have hring : (algebraMap F L).comp inc = algebraMap R L := rfl
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hring]
    rw [← hcomp, hq_map, map_mul, hp, mul_zero]
  have hq0 : q = 0 := (algebraicIndependent_iff.mp h_sub) q hq_eval
  have hDp0 : MvPolynomial.C (⟨(D : L), hleRF D.2⟩ : F) * p = 0 := by
    rw [← hq_map, hq0, map_zero]
  have hC_ne : (MvPolynomial.C (⟨(D : L), hleRF D.2⟩ : F) : MvPolynomial ι F) ≠ 0 := by
    intro h0
    apply hD_ne
    have hcoeff : (MvPolynomial.C (⟨(D : L), hleRF D.2⟩ : F) : MvPolynomial ι F).coeff 0 = 0 := by
      rw [h0]; rfl
    rw [MvPolynomial.coeff_C] at hcoeff
    simp only [↓reduceIte] at hcoeff
    exact congrArg Subtype.val hcoeff
  exact (mul_eq_zero.mp hDp0).resolve_left hC_ne

end

end MTMPeriods106A
