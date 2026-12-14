/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import MTMPeriods106A.Defs.CoreDefs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace MTMPeriods106A

open scoped BigOperators

/-!
# Beilinson SNC Divisor and Smooth-Affine Divisor Suspension Engine

Unconditional proofs for Proposition 3.1(1), Lemma 3.2 (full Jacobian rank on ambient and
punctured loci, commuting idempotent retractions, algebraic projector, idempotent+nilpotent
vanishing, algebraic contraction identities), and Remark 2.2(2) / Corollary 3.3 (saturated
integral lattice splitting). Uses definitions from `MTMPeriods106A.Defs.CoreDefs`.
-/

/-- Telescoping sum on `Fin (m + 1)`: `∑_{i : Fin (m + 1)} (g i.succ - g i.castSucc) = g (last (m + 1)) - g 0`. -/
lemma fin_sum_sub_telescope {R : Type*} [Ring R] :
    ∀ (m : ℕ) (g : Fin (m + 2) → R),
      (∑ i : Fin (m + 1), (g i.succ - g i.castSucc)) = g (Fin.last (m + 1)) - g 0
  | 0, g => by
    simp
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub_telescope m (fun j => g j.castSucc)
    have hstep :
        (∑ x : Fin (m + 1), (g x.castSucc.succ - g x.castSucc.castSucc)) =
          g (Fin.last (m + 1)).castSucc - g 0 := by
      have h0 : (0 : Fin (m + 2)).castSucc = (0 : Fin (m + 3)) := rfl
      simpa only [Fin.succ_castSucc, h0] using ih
    rw [hstep]
    have h2 : (Fin.last (m + 1)).succ = Fin.last (m + 2) := rfl
    rw [h2, sub_add_sub_cancel']

/-- Proposition 3.1(1) telescoping identity: `∑_{i=0}^N f_i(t) = y - x`. -/
theorem beilinsonFun_sum {R : Type*} [Ring R] {N : ℕ} (x y : R) (t : Fin N → R) :
    (∑ i : Fin (N + 1), beilinsonFun x y t i) = y - x := by
  have htel := fin_sum_sub_telescope N (beilinsonCoord x y t)
  change (∑ i : Fin (N + 1), (beilinsonCoord x y t i.succ - beilinsonCoord x y t i.castSucc)) = y - x
  rw [htel]
  have hlast : beilinsonCoord x y t (Fin.last (N + 1)) = y := by
    simp [beilinsonCoord]
  have hzero : beilinsonCoord x y t 0 = x := by
    simp [beilinsonCoord]
  rw [hlast, hzero]

/-- Proposition 3.1(1): When `x ≠ y`, the `(N + 1)`-fold intersection `⋂_{i=0}^N {f_i = 0}`
is empty. -/
theorem beilinson_full_intersection_empty {R : Type*} [Ring R] {N : ℕ}
    {x y : R} (hxy : x ≠ y) (t : Fin N → R) :
    ¬ (∀ i : Fin (N + 1), beilinsonFun x y t i = 0) := by
  intro hall
  have hsum := beilinsonFun_sum x y t
  simp only [hall, Finset.sum_const_zero] at hsum
  exact hxy (sub_eq_zero.mp hsum.symm).symm

lemma sum_smul_beilinsonDiff_apply {F : Type*} [CommRing F] {N : ℕ}
    (c : Fin (N + 1) → F) (k : Fin N) :
    (∑ i : Fin (N + 1), c i • beilinsonDiff (F := F) N i) k =
      c k.castSucc - c k.succ := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, beilinsonDiff, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero]
  have h1 : (∑ i : Fin (N + 1), if i.val = k.val then c i else 0) = c k.castSucc := by
    rw [Finset.sum_eq_single k.castSucc]
    · simp
    · intro b _ hb
      have hne : b.val ≠ k.val := fun h => hb (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : (∑ i : Fin (N + 1), if i.val = k.val + 1 then c i else 0) = c k.succ := by
    rw [Finset.sum_eq_single k.succ]
    · simp
    · intro b _ hb
      have hne : b.val ≠ k.val + 1 := fun h => hb (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1, h2]

lemma const_of_adj_eq {F : Type*} {N : ℕ} (c : Fin (N + 1) → F)
    (hadj : ∀ k : Fin N, c k.castSucc = c k.succ) (i j : Fin (N + 1)) :
    c i = c j := by
  have h0 : ∀ m : ℕ, (hm : m < N + 1) → c ⟨m, hm⟩ = c ⟨0, Nat.succ_pos N⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hr' : r < N := by omega
      have hstep : c ⟨r, by omega⟩ = c ⟨r + 1, hr⟩ := hadj ⟨r, hr'⟩
      rw [← hstep, ih (by omega)]
  rw [h0 i.val i.isLt, h0 j.val j.isLt]

/-- Proposition 3.1(1) SNC criterion: For every proper subset `I ⊂neq {0, ..., N}`, the
differentials `{df_i : i ∈ I}` are linearly independent over `F`. -/
theorem beilinson_differentials_linearIndependent {F : Type*} [CommRing F] {N : ℕ}
    (I : Finset (Fin (N + 1))) (hI : I ≠ Finset.univ) :
    LinearIndependent F (fun i : I => beilinsonDiff (F := F) N i.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let c : Fin (N + 1) → F := fun i => if h : i ∈ I then g ⟨i, h⟩ else 0
  have hsum_eq : (∑ i : Fin (N + 1), c i • beilinsonDiff (F := F) N i) = 0 := by
    rw [← hg]
    symm
    calc
      (∑ i : I, g i • beilinsonDiff (F := F) N i.val)
          = ∑ i ∈ I, c i • beilinsonDiff (F := F) N i := by
              rw [← Finset.sum_attach I (fun i => c i • beilinsonDiff (F := F) N i)]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [c, i.property]
      _ = ∑ i : Fin (N + 1), c i • beilinsonDiff (F := F) N i := by
              refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_
              simp [c, hi]
  have hadj : ∀ k : Fin N, c k.castSucc = c k.succ := by
    intro k
    have hk := congrFun hsum_eq k
    rw [sum_smul_beilinsonDiff_apply] at hk
    exact sub_eq_zero.mp hk
  have hex : ∃ j : Fin (N + 1), j ∉ I := by
    by_contra hall
    push Not at hall
    apply hI
    ext j
    simp [hall j]
  rcases hex with ⟨j, hj⟩
  intro i
  have hconst : c i.val = c j := const_of_adj_eq c hadj i.val j
  simp only [c, i.property, hj, ↓reduceDIte] at hconst
  exact hconst

/-- Lemma 3.2 smoothness criterion on the ambient incidence locus (and hence on the punctured
locus): when `x ≠ y`, all `N + 1` rows of the Jacobian of `G_i = u_i v_i - f_i` are linearly
independent over `F`. -/
theorem suspension_jacobian_full_rank {F : Type*} [Field F] {N : ℕ}
    {x y : F} (hxy : x ≠ y) (p : AmbientSuspensionPoint F N x y) :
    LinearIndependent F (suspensionJacobianRow p) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : (∑ i : Fin (N + 1), c i • (-beilinsonDiff (F := F) N i)) = 0 := by
    have := congrArg Prod.fst hc
    simpa [suspensionJacobianRow, Prod.fst_sum] using this
  have h2 : (∑ i : Fin (N + 1), c i • Pi.single (M := fun _ => F) i (p.v i)) = 0 := by
    have := congrArg (fun z => z.2.1) hc
    simpa [suspensionJacobianRow, Prod.fst_sum, Prod.snd_sum] using this
  have h3 : (∑ i : Fin (N + 1), c i • Pi.single (M := fun _ => F) i (p.u i)) = 0 := by
    have := congrArg (fun z => z.2.2) hc
    simpa [suspensionJacobianRow, Prod.snd_sum] using this
  have hcv : ∀ i : Fin (N + 1), c i * p.v i = 0 := by
    intro i
    have hi := congrFun h2 i
    rw [Finset.sum_apply, Finset.sum_eq_single i] at hi
    · simpa [Pi.single_eq_same] using hi
    · intro j _ hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hcu : ∀ i : Fin (N + 1), c i * p.u i = 0 := by
    intro i
    have hi := congrFun h3 i
    rw [Finset.sum_apply, Finset.sum_eq_single i] at hi
    · simpa [Pi.single_eq_same] using hi
    · intro j _ hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro h
      exact absurd (Finset.mem_univ i) h
  let I : Finset (Fin (N + 1)) := Finset.univ.filter (fun i => p.u i = 0 ∧ p.v i = 0)
  have hI_proper : I ≠ Finset.univ := by
    intro huniv
    apply beilinson_full_intersection_empty hxy p.t
    intro i
    have hi : i ∈ I := by rw [huniv]; exact Finset.mem_univ i
    have huv : p.u i = 0 ∧ p.v i = 0 := (Finset.mem_filter.mp hi).2
    have heq := p.eq_mul i
    rw [huv.1, zero_mul] at heq
    exact heq.symm
  have hc_zero_outside : ∀ i : Fin (N + 1), i ∉ I → c i = 0 := by
    intro i hi
    have hnot : ¬ (p.u i = 0 ∧ p.v i = 0) := fun h =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    by_cases hu : p.u i = 0
    · have hv : p.v i ≠ 0 := fun hv => hnot ⟨hu, hv⟩
      exact (mul_eq_zero.mp (hcv i)).resolve_right hv
    · exact (mul_eq_zero.mp (hcu i)).resolve_right hu
  have hlin : (∑ i : I, c i.val • beilinsonDiff (F := F) N i.val) = 0 := by
    have hneg : (∑ i : Fin (N + 1), c i • beilinsonDiff (F := F) N i) = 0 := by
      have h1' : -(∑ i : Fin (N + 1), c i • beilinsonDiff (F := F) N i) = 0 := by
        simpa only [smul_neg, Finset.sum_neg_distrib] using h1
      exact neg_eq_zero.mp h1'
    rw [← hneg]
    calc
      (∑ i : I, c i.val • beilinsonDiff (F := F) N i.val)
          = ∑ i ∈ I, c i • beilinsonDiff (F := F) N i :=
              Finset.sum_attach I (fun i => c i • beilinsonDiff (F := F) N i)
      _ = ∑ i : Fin (N + 1), c i • beilinsonDiff (F := F) N i := by
              refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_
              rw [hc_zero_outside i hi, zero_smul]
  have hI_zero := Fintype.linearIndependent_iff.mp
    (beilinson_differentials_linearIndependent (F := F) I hI_proper) (fun i : I => c i.val) hlin
  intro i
  by_cases hi : i ∈ I
  · exact hI_zero ⟨i, hi⟩
  · exact hc_zero_outside i hi

theorem suspension_dimension (N : ℕ) :
    N + 2 * (N + 1) - (N + 1) = 2 * N + 1 := by
  omega

theorem suspensionRetraction_idempotent {F : Type*} [Ring F] {N : ℕ} {x y : F}
    (k : Fin (N + 1)) (p : AmbientSuspensionPoint F N x y) :
    suspensionRetraction k (suspensionRetraction k p) = suspensionRetraction k p := by
  cases p
  simp [suspensionRetraction]

theorem suspensionRetraction_comm {F : Type*} [Ring F] {N : ℕ} {x y : F}
    (j k : Fin (N + 1)) (p : AmbientSuspensionPoint F N x y) :
    suspensionRetraction j (suspensionRetraction k p) =
      suspensionRetraction k (suspensionRetraction j p) := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · cases p
    simp only [suspensionRetraction, AmbientSuspensionPoint.mk.injEq, true_and]
    exact ⟨Function.update_comm (Ne.symm hjk) _ _ _, Function.update_comm (Ne.symm hjk) _ _ _⟩

theorem suspensionRetraction_preserves_open {F : Type*} [Ring F] [Nontrivial F] {N : ℕ} {x y : F}
    (k : Fin (N + 1)) (p : AmbientSuspensionPoint F N x y) (hopen : ∀ i, p.u i ≠ 0) :
    ∀ i, (suspensionRetraction k p).u i ≠ 0 := by
  intro i
  by_cases hik : i = k
  · subst hik
    simp [suspensionRetraction]
  · simp [suspensionRetraction, hik, hopen i]

theorem suspensionRetraction_preserves_prod_open {F : Type*} [CommRing F] [IsDomain F]
    {N : ℕ} {x y : F} (k : Fin (N + 1)) (p : AmbientSuspensionPoint F N x y) :
    ((∏ i : Fin (N + 1), p.u i) ≠ 0 ↔ ∀ i, p.u i ≠ 0) ∧
    ((∏ i : Fin (N + 1), p.u i) ≠ 0 →
      (∏ i : Fin (N + 1), (suspensionRetraction k p).u i) ≠ 0) := by
  have hiff : (∏ i : Fin (N + 1), p.u i) ≠ 0 ↔ ∀ i, p.u i ≠ 0 := by
    simpa using (Finset.prod_ne_zero_iff (s := (Finset.univ : Finset (Fin (N + 1)))) (f := p.u))
  refine ⟨hiff, fun hprod => ?_⟩
  have hopen := hiff.mp hprod
  have hret := suspensionRetraction_preserves_open k p hopen
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hret i)

lemma comm_prod_one_sub {R : Type*} [Ring R] {ι : Type*}
    (p : ι → R) (hcomm : ∀ i j, p i * p j = p j * p i) (k : ι) :
    ∀ l : List ι, p k * (l.map (fun i => (1 : R) - p i)).prod =
      (l.map (fun i => (1 : R) - p i)).prod * p k
  | [] => by simp
  | b :: s => by
    simp only [List.map_cons, List.prod_cons]
    have hkb : p k * (1 - p b) = (1 - p b) * p k := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hcomm k b]
    rw [← mul_assoc, hkb, mul_assoc, comm_prod_one_sub p hcomm k s, ← mul_assoc]

/-- Algebraic idempotent property of `ε = ∏_{i ∈ l} (1 - p_i)` for commuting idempotents. -/
theorem commuting_idempotent_projector {R : Type*} [Ring R] {ι : Type*}
    (p : ι → R) (hidem : ∀ i, p i * p i = p i) (hcomm : ∀ i j, p i * p j = p j * p i)
    (l : List ι) :
    let eps := (l.map (fun i => (1 : R) - p i)).prod
    eps * eps = eps ∧ (∀ i ∈ l, eps * p i = 0 ∧ p i * eps = 0) := by
  induction l with
  | nil =>
    simp
  | cons a t ih =>
    rcases ih with ⟨ht_idem, ht_kill⟩
    set e_t := (t.map (fun i => (1 : R) - p i)).prod
    have hcomm_et : ∀ k, p k * e_t = e_t * p k := fun k => comm_prod_one_sub p hcomm k t
    have h1pa_idem : ((1 : R) - p a) * ((1 : R) - p a) = (1 : R) - p a := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hidem a, sub_self, sub_zero]
    have h1pa_comm : ((1 : R) - p a) * e_t = e_t * ((1 : R) - p a) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hcomm_et a]
    refine ⟨?_, ?_⟩
    · show ((1 - p a) * e_t) * ((1 - p a) * e_t) = (1 - p a) * e_t
      calc
        ((1 - p a) * e_t) * ((1 - p a) * e_t)
            = (1 - p a) * (e_t * (1 - p a)) * e_t := by simp only [mul_assoc]
        _ = (1 - p a) * ((1 - p a) * e_t) * e_t := by rw [← h1pa_comm]
        _ = ((1 - p a) * (1 - p a)) * (e_t * e_t) := by simp only [mul_assoc]
        _ = (1 - p a) * e_t := by rw [h1pa_idem, ht_idem]
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hit
      · refine ⟨?_, ?_⟩
        · show ((1 - p i) * e_t) * p i = 0
          rw [mul_assoc, ← hcomm_et i, ← mul_assoc]
          have h0 : (1 - p i) * p i = 0 := by rw [sub_mul, one_mul, hidem i, sub_self]
          rw [h0, zero_mul]
        · show p i * ((1 - p i) * e_t) = 0
          rw [← mul_assoc]
          have h0 : p i * (1 - p i) = 0 := by rw [mul_sub, mul_one, hidem i, sub_self]
          rw [h0, zero_mul]
      · refine ⟨?_, ?_⟩
        · show ((1 - p a) * e_t) * p i = 0
          rw [mul_assoc, (ht_kill i hit).1, mul_zero]
        · show p i * ((1 - p a) * e_t) = 0
          have hia : p i * (1 - p a) = (1 - p a) * p i := by
            rw [mul_sub, sub_mul, mul_one, one_mul, hcomm i a]
          rw [← mul_assoc, hia, mul_assoc, (ht_kill i hit).2, mul_zero]

/-- Lemma 3.2 First Arrow helper: an idempotent element that is nilpotent on a finite filtration
vanishes identically (`e * e = e ∧ e ^ m = 0 ∧ 1 ≤ m → e = 0`). -/
theorem idempotent_nilpotent_eq_zero {R : Type*} [Ring R] {e : R} (he : e * e = e)
    {m : ℕ} (hm : 1 ≤ m) (hnil : e ^ m = 0) :
    e = 0 := by
  have hpow : ∀ k : ℕ, 1 ≤ k → e ^ k = e := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ r ih =>
      intro _
      rcases r with _ | r'
      · simp
      · rw [pow_succ, ih (Nat.succ_le_succ (Nat.zero_le _)), he]
  rw [← hpow m hm, hnil]

/-- Algebraic equation preservation for nodal-cross and polydisk contractions (Lemma 3.2). -/
theorem nodal_and_polydisk_contraction_eq_preserved {F : Type*} [Field F]
    {a s u_0 v_0 u_i v_i f_i u_k f_k' : F}
    (h0 : u_0 * v_0 = 0) (hi : u_i * v_i = f_i) (hk : u_k ≠ 0) :
    (s * u_0) * (s * v_0) = 0 ∧
    (a * u_i) * (a * v_i) = a ^ 2 * f_i ∧
    u_k * (f_k' / u_k) = f_k' := by
  refine ⟨?_, ?_, mul_div_cancel₀ f_k' hk⟩
  · calc
      (s * u_0) * (s * v_0) = (s * s) * (u_0 * v_0) := by ring
      _ = 0 := by rw [h0, mul_zero]
  · calc
      (a * u_i) * (a * v_i) = a ^ 2 * (u_i * v_i) := by ring
      _ = a ^ 2 * f_i := by rw [hi]

/-! ### Remark 2.2(2) & Corollary 3.3: Saturated Integral Lattice Splitting -/

theorem saturated_quotient_noZeroSMulDivisors {L : Type*} [AddCommGroup L]
    (L₀ : Submodule ℤ L)
    (hsat : ∀ (n : ℤ) (x : L), n ≠ 0 → n • x ∈ L₀ → x ∈ L₀) :
    NoZeroSMulDivisors ℤ (L ⧸ L₀) := by
  constructor
  intro n q hnq
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      rw [Submodule.Quotient.mk_eq_zero]
      apply hsat n z hn
      rw [← Submodule.Quotient.mk_eq_zero]
      simpa only [← Submodule.Quotient.mk_smul] using hnq

theorem saturated_lattice_splits {L : Type*} [AddCommGroup L] [Module.Finite ℤ L]
    (L₀ : Submodule ℤ L)
    (hsat : ∀ (n : ℤ) (x : L), n ≠ 0 → n • x ∈ L₀ → x ∈ L₀) :
    ∃ s : (L ⧸ L₀) →ₗ[ℤ] L, L₀.mkQ.comp s = LinearMap.id := by
  have : NoZeroSMulDivisors ℤ (L ⧸ L₀) := saturated_quotient_noZeroSMulDivisors L₀ hsat
  have : Module.Free ℤ (L ⧸ L₀) := Module.free_of_finite_type_torsion_free'
  exact Module.projective_lifting_property L₀.mkQ LinearMap.id (Submodule.mkQ_surjective L₀)

theorem saturated_lattice_exact_mod {L : Type*} [AddCommGroup L]
    (L₀ : Submodule ℤ L)
    (hsat : ∀ (n : ℤ) (x : L), n ≠ 0 → n • x ∈ L₀ → x ∈ L₀)
    {m : ℤ} (hm : m ≠ 0) {x : L} (hx : x ∈ L₀)
    (hdiv : ∃ y : L, x = m • y) :
    ∃ y : L₀, x = m • y.val := by
  rcases hdiv with ⟨y, rfl⟩
  exact ⟨⟨y, hsat m y hm hx⟩, rfl⟩

end MTMPeriods106A
