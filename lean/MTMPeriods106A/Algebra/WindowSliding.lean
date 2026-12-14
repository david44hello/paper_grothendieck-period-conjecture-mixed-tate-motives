/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import MTMPeriods106A.Defs.CoreDefs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace MTMPeriods106A

open scoped BigOperators

/-!
# Window-Sliding and `(1, n - 1)`-Shuffle Spanning Engine

Unconditional proofs for Lemma 2.1 Step 3 and Theorem 1.2(1) affine normalization &
dual-functional kernel inclusion. Uses definitions from `MTMPeriods106A.Defs.CoreDefs`.
-/

/-- Existence of a fresh injective `(n + 1)`-tuple avoiding a given finite set in an infinite type. -/
theorem exists_fresh_injective_tuple {F : Type*} [Infinite F] (n : ℕ) (avoid : Finset F) :
    ∃ u : Fin (n + 1) → F, Function.Injective u ∧ ∀ i, u i ∉ avoid := by
  classical
  suffices ∀ m : ℕ, ∃ u : Fin m → F, Function.Injective u ∧ ∀ i, u i ∉ avoid from this (n + 1)
  intro m
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    rcases ih with ⟨u, hu_inj, hu_avoid⟩
    let S : Finset F := avoid ∪ Finset.univ.image u
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset S
    have hz_avoid : z ∉ avoid := fun h => hz (Finset.mem_union_left _ h)
    have hz_u : ∀ i : Fin k, z ≠ u i := fun i h =>
      hz (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩))
    refine ⟨Fin.snoc u z, ?_, ?_⟩
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h (hz_u j')
      · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd h.symm (hz_u i')
        · simp only [Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (hu_inj h)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa only [Fin.snoc_last] using hz_avoid
      · simpa only [Fin.snoc_castSucc] using hu_avoid i'

/-- Window `k` (`0 ≤ k ≤ n + 1`) along the concatenation of two `(n + 1)`-tuples `a` and `u`. -/
def concatWindow {F : Type*} {n : ℕ} (a u : Fin (n + 1) → F) (k : ℕ) (hk : k ≤ n + 1) :
    Fin (n + 1) → F :=
  fun i =>
    if h : k + i.val < n + 1 then
      a ⟨k + i.val, h⟩
    else
      u ⟨k + i.val - (n + 1), by have := i.isLt; omega⟩

/-- The `(n + 2)`-tuple formed by the union of consecutive windows `k` and `k + 1` (`k < n + 1`). -/
def concatBigWindow {F : Type*} {n : ℕ} (a u : Fin (n + 1) → F) (k : ℕ) (hk : k < n + 1) :
    Fin (n + 2) → F :=
  fun i =>
    if h : k + i.val < n + 1 then
      a ⟨k + i.val, h⟩
    else
      u ⟨k + i.val - (n + 1), by have := i.isLt; omega⟩

lemma concatWindow_zero {F : Type*} {n : ℕ} (a u : Fin (n + 1) → F) :
    concatWindow a u 0 (Nat.zero_le _) = a := by
  funext i
  simp [concatWindow, i.isLt]

lemma concatWindow_last {F : Type*} {n : ℕ} (a u : Fin (n + 1) → F) :
    concatWindow a u (n + 1) (le_refl _) = u := by
  funext i
  have h : ¬ (n + 1 + i.val < n + 1) := by omega
  simp [concatWindow, h]

lemma initTuple_concatBigWindow {F : Type*} {n : ℕ} (a u : Fin (n + 1) → F)
    (k : ℕ) (hk : k < n + 1) :
    initTuple (concatBigWindow a u k hk) = concatWindow a u k (le_of_lt hk) := by
  funext i
  simp [initTuple, concatBigWindow, concatWindow]

lemma tailTuple_concatBigWindow {F : Type*} {n : ℕ} (a u : Fin (n + 1) → F)
    (k : ℕ) (hk : k < n + 1) :
    tailTuple (concatBigWindow a u k hk) = concatWindow a u (k + 1) hk := by
  funext i
  have hEq : k + (i.val + 1) = k + 1 + i.val := by omega
  simp only [tailTuple, concatBigWindow, concatWindow, Fin.val_succ, hEq]

lemma concatBigWindow_injective {F : Type*} {n : ℕ} {a u : Fin (n + 1) → F}
    (ha : Function.Injective a) (hu : Function.Injective u)
    (hdisj : ∀ i j, a i ≠ u j) (k : ℕ) (hk : k < n + 1) :
    Function.Injective (concatBigWindow a u k hk) := by
  intro i j hij
  simp only [concatBigWindow] at hij
  split_ifs at hij with hi hj hj
  · have hval := congrArg Fin.val (ha hij)
    simp only at hval
    exact Fin.ext (by omega)
  · exact absurd hij (hdisj _ _)
  · exact absurd hij.symm (hdisj _ _)
  · have hval := congrArg Fin.val (hu hij)
    simp only at hval
    exact Fin.ext (by omega)

/-- Sliding across a disjoint pair `(a, u)` preserves `C` modulo `W`. -/
theorem window_slide_disjoint {F : Type*} {V : Type*} [AddCommGroup V] [Module ℚ V]
    {n : ℕ} (W : Submodule ℚ V) (C : (Fin (n + 1) → F) → V)
    (hshift : ∀ x : Fin (n + 2) → F, Function.Injective x → C (tailTuple x) - C (initTuple x) ∈ W)
    {a u : Fin (n + 1) → F} (ha : Function.Injective a) (hu : Function.Injective u)
    (hdisj : ∀ i j, a i ≠ u j) :
    C u - C a ∈ W := by
  suffices ∀ k (hk : k ≤ n + 1), C (concatWindow a u k hk) - C a ∈ W by
    simpa only [concatWindow_last] using this (n + 1) (le_refl _)
  intro k
  induction k with
  | zero =>
    intro _
    rw [concatWindow_zero, sub_self]
    exact W.zero_mem
  | succ m ih =>
    intro hm
    have hmlt : m < n + 1 := hm
    have hstep : C (concatWindow a u (m + 1) hm) - C (concatWindow a u m (le_of_lt hmlt)) ∈ W := by
      have h1 := hshift (concatBigWindow a u m hmlt)
        (concatBigWindow_injective ha hu hdisj m hmlt)
      rwa [initTuple_concatBigWindow, tailTuple_concatBigWindow] at h1
    have hprev := ih (le_of_lt hmlt)
    have hadd := W.add_mem hstep hprev
    rwa [sub_add_sub_cancel] at hadd

/-- Lemma 2.1 Step 3a: Window-sliding across a fresh buffer shows that any two injective
`(n + 1)`-tuples have the same correlator class modulo `W`. -/
theorem window_sliding_mod_subspace {F : Type*} [Infinite F] {V : Type*}
    [AddCommGroup V] [Module ℚ V] {n : ℕ}
    (W : Submodule ℚ V) (C : (Fin (n + 1) → F) → V)
    (hshift : ∀ x : Fin (n + 2) → F, Function.Injective x → C (tailTuple x) - C (initTuple x) ∈ W)
    {a b : Fin (n + 1) → F} (ha : Function.Injective a) (hb : Function.Injective b) :
    C a - C b ∈ W := by
  classical
  let avoid : Finset F := Finset.univ.image a ∪ Finset.univ.image b
  obtain ⟨u, hu_inj, hu_avoid⟩ := exists_fresh_injective_tuple n avoid
  have hdisj_au : ∀ i j, a i ≠ u j := fun i j h =>
    hu_avoid j (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩))
  have hdisj_ub : ∀ i j, u i ≠ b j := fun i j h =>
    hu_avoid i (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩))
  have h1 : C u - C a ∈ W := window_slide_disjoint W C hshift ha hu_inj hdisj_au
  have h2 : C b - C u ∈ W := window_slide_disjoint W C hshift hu_inj hb hdisj_ub
  have hba : C b - C a ∈ W := by
    have hadd := W.add_mem h2 h1
    rwa [sub_add_sub_cancel] at hadd
  have hneg := W.neg_mem hba
  rwa [neg_sub] at hneg

lemma shuffleOneIdx_injective {n : ℕ} (j : Fin n) :
    Function.Injective (shuffleOneIdx j) := by
  intro i₁ i₂ h
  have hv : (shuffleOneIdx j i₁).val = (shuffleOneIdx j i₂).val := congrArg Fin.val h
  have hval : ∀ i : Fin (n + 1), (shuffleOneIdx j i).val =
      if i.val = 0 then 0
      else if i.val ≤ j.val then i.val + 1
      else if i.val = j.val + 1 then 1
      else i.val := by
    intro i
    unfold shuffleOneIdx
    split_ifs <;> rfl
  rw [hval i₁, hval i₂] at hv
  have h1 := i₁.isLt
  have h2 := i₂.isLt
  have hj := j.isLt
  split_ifs at hv <;> exact Fin.ext (by omega)

lemma shuffleOneTuple_injective {F : Type*} {n : ℕ} {y : Fin (n + 1) → F}
    (hy : Function.Injective y) (j : Fin n) :
    Function.Injective (shuffleOneTuple y j) :=
  hy.comp (shuffleOneIdx_injective j)

/-- Lemma 2.1 Step 3b: Combining window-sliding with the `(1, n - 1)`-shuffle relation (`n ≥ 2`)
over `ℚ` forces every distinct-entry correlator `C a` to lie in `W`. -/
theorem window_sliding_shuffle_mem {F : Type*} [Infinite F] {V : Type*}
    [AddCommGroup V] [Module ℚ V] {n : ℕ} (hn : 2 ≤ n)
    (W : Submodule ℚ V) (C : (Fin (n + 1) → F) → V)
    (hshift : ∀ x : Fin (n + 2) → F, Function.Injective x → C (tailTuple x) - C (initTuple x) ∈ W)
    (hshuf : ∀ y : Fin (n + 1) → F, Function.Injective y →
      (∑ j : Fin n, C (shuffleOneTuple y j)) = 0)
    {a : Fin (n + 1) → F} (ha : Function.Injective a) :
    C a ∈ W := by
  have hdiff : ∀ j : Fin n, C (shuffleOneTuple a j) - C a ∈ W := fun j =>
    window_sliding_mod_subspace W C hshift (shuffleOneTuple_injective ha j) ha
  have hsum_mem : (∑ j : Fin n, (C (shuffleOneTuple a j) - C a)) ∈ W :=
    W.sum_mem (fun j _ => hdiff j)
  rw [Finset.sum_sub_distrib, hshuf a ha, zero_sub, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at hsum_mem
  have hnsmul : n • C a ∈ W := by
    have := W.neg_mem hsum_mem
    rwa [neg_neg] at this
  have hqsmul : (n : ℚ) • C a ∈ W := by
    rwa [← Nat.cast_smul_eq_nsmul ℚ] at hnsmul
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv := W.smul_mem ((n : ℚ)⁻¹) hqsmul
  rwa [smul_smul, inv_mul_cancel₀ hn0, one_smul] at hinv

/-- Full Lemma 2.1 Step 3 conclusion (`n ≥ 2`): `W = ⊤`. -/
theorem window_sliding_eq_top {F : Type*} [Infinite F] {V : Type*}
    [AddCommGroup V] [Module ℚ V] {n : ℕ} (hn : 2 ≤ n)
    (W : Submodule ℚ V) (C : (Fin (n + 1) → F) → V)
    (hspan : Submodule.span ℚ { v : V | ∃ a : Fin (n + 1) → F, Function.Injective a ∧ C a = v } = ⊤)
    (hshift : ∀ x : Fin (n + 2) → F, Function.Injective x → C (tailTuple x) - C (initTuple x) ∈ W)
    (hshuf : ∀ y : Fin (n + 1) → F, Function.Injective y →
      (∑ j : Fin n, C (shuffleOneTuple y j)) = 0) :
    W = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro v ⟨a, ha, rfl⟩
  exact window_sliding_shuffle_mem hn W C hshift hshuf ha

/-! ### Theorem 1.2(1) Algebraic Helpers: Affine Normalization & Kernel Inclusion -/

theorem affineNormalize_left {F : Type*} [Field F] {a b : F} :
    affineNormalize a b a = 0 := by
  simp [affineNormalize]

theorem affineNormalize_right {F : Type*} [Field F] {a b : F} (hab : a ≠ b) :
    affineNormalize a b b = 1 := by
  simp [affineNormalize, div_self (sub_ne_zero.mpr hab.symm)]

theorem affineNormalize_injective {F : Type*} [Field F] {a b : F} (hab : a ≠ b) :
    Function.Injective (affineNormalize a b) := by
  intro t₁ t₂ h
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hmul : t₁ - a = t₂ - a := by
    have := congrArg (· * (b - a)) h
    simpa [affineNormalize, div_mul_cancel₀ _ hba] using this
  exact sub_left_inj.mp hmul

theorem affineNormalize_ne_zero_ne_one {F : Type*} [Field F] {a b s : F}
    (hab : a ≠ b) (hsa : s ≠ a) (hsb : s ≠ b) :
    affineNormalize a b s ≠ 0 ∧ affineNormalize a b s ≠ 1 := by
  have hinj := affineNormalize_injective hab
  refine ⟨?_, ?_⟩
  · intro h
    rw [← affineNormalize_left (a := a) (b := b)] at h
    exact hsa (hinj h)
  · intro h
    rw [← affineNormalize_right hab] at h
    exact hsb (hinj h)

theorem affineNormalize_kummer_puncture {F : Type*} [Field F] {z : F}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    affineNormalize 1 z 0 = 1 / (1 - z) ∧
    affineNormalize 1 z 0 ≠ 0 ∧ affineNormalize 1 z 0 ≠ 1 := by
  refine ⟨?_, affineNormalize_ne_zero_ne_one hz1.symm zero_ne_one hz0.symm⟩
  simp only [affineNormalize, zero_sub]
  have h : z - 1 = -(1 - z) := by ring
  rw [h, neg_div_neg_eq]

/-- Dual-functional kernel inclusion for Theorem 1.2(1). -/
theorem ker_le_of_dual_span_factors {𝕜 : Type*} [Field 𝕜]
    {U U_V U_M : Type*} [AddCommGroup U] [Module 𝕜 U]
    [AddCommGroup U_V] [Module 𝕜 U_V] [AddCommGroup U_M] [Module 𝕜 U_M]
    (π_V : U →ₗ[𝕜] U_V) (π_M : U →ₗ[𝕜] U_M)
    {ι : Type*} (φ : ι → (U_M →ₗ[𝕜] 𝕜))
    (hsep : ∀ y : U_M, (∀ i, φ i y = 0) → y = 0)
    (hfac : ∀ i, ∃ ψ : U_V →ₗ[𝕜] 𝕜, φ i ∘ₗ π_M = ψ ∘ₗ π_V) :
    LinearMap.ker π_V ≤ LinearMap.ker π_M := by
  intro D hD
  rw [LinearMap.mem_ker] at hD ⊢
  apply hsep
  intro i
  rcases hfac i with ⟨ψ, hψ⟩
  have hev := congrArg (fun f : U →ₗ[𝕜] 𝕜 => f D) hψ
  simp only [LinearMap.comp_apply, hD, map_zero] at hev
  exact hev

/-- Theorem 1.2(1) linear finite-puncture-union & kernel-inclusion engine. -/
theorem finite_puncture_union_kernel_le {F : Type*} [Field F] [DecidableEq F]
    {U U_M : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup U_M] [Module ℚ U_M]
    (L : ℕ → Type*) [∀ n, AddCommGroup (L n)] [∀ n, Module ℚ (L n)]
    (evalL : ∀ n, L n →ₗ[ℚ] (U →ₗ[ℚ] ℚ))
    (pathCoeff : ∀ n, Finset F → F → F → Submodule ℚ (L n))
    (U_V : Finset F → Type*) [∀ S, AddCommGroup (U_V S)] [∀ S, Module ℚ (U_V S)]
    (π_V : ∀ S, U →ₗ[ℚ] U_V S) (π_M : U →ₗ[ℚ] U_M)
    (d : ℕ) (_hd : 1 ≤ d)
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
    ∃ S : Finset F, (0 : F) ∉ S ∧ (1 : F) ∉ S ∧ LinearMap.ker (π_V S) ≤ LinearMap.ker π_M := by
  have hfact : ∀ (n : ℕ), 1 ≤ n → n ≤ d → ∀ v : L n,
      ∃ S : Finset F, (0 : F) ∉ S ∧ (1 : F) ∉ S ∧
        ∀ T : Finset F, S ⊆ T → (0 : F) ∉ T → (1 : F) ∉ T →
          ∃ ψ : U_V T →ₗ[ℚ] ℚ, evalL n v = ψ ∘ₗ π_V T := by
    intro n hn1 hnd
    let Msub : Submodule ℚ (L n) :=
      { carrier := { v : L n | ∃ S : Finset F, (0 : F) ∉ S ∧ (1 : F) ∉ S ∧
          ∀ T : Finset F, S ⊆ T → (0 : F) ∉ T → (1 : F) ∉ T →
            ∃ ψ : U_V T →ₗ[ℚ] ℚ, evalL n v = ψ ∘ₗ π_V T }
        zero_mem' := ⟨∅, Finset.notMem_empty _, Finset.notMem_empty _,
          fun T _ _ _ => ⟨0, by simp⟩⟩
        add_mem' := by
          rintro v₁ v₂ ⟨S₁, h01, h11, hf₁⟩ ⟨S₂, h02, h12, hf₂⟩
          refine ⟨S₁ ∪ S₂, by simp [h01, h02], by simp [h11, h12], fun T hST h0T h1T => ?_⟩
          rcases hf₁ T (Finset.union_subset_left hST) h0T h1T with ⟨ψ₁, hψ₁⟩
          rcases hf₂ T (Finset.union_subset_right hST) h0T h1T with ⟨ψ₂, hψ₂⟩
          refine ⟨ψ₁ + ψ₂, ?_⟩
          rw [map_add, hψ₁, hψ₂, LinearMap.add_comp]
        smul_mem' := by
          rintro c v ⟨S, h0S, h1S, hf⟩
          refine ⟨S, h0S, h1S, fun T hST h0T h1T => ?_⟩
          rcases hf T hST h0T h1T with ⟨ψ, hψ⟩
          refine ⟨c • ψ, ?_⟩
          rw [map_smul, hψ, LinearMap.smul_comp] }
    have hnorm_le : ∀ (S' : Finset F), (0 : F) ∉ S' → (1 : F) ∉ S' →
        pathCoeff n S' 0 1 ≤ Msub := by
      intro S' h0S' h1S' v hv
      exact ⟨S', h0S', h1S', fun T hST h0T h1T => hfill n S' T hn1 hnd hST h0T h1T v hv⟩
    have htop : Msub = ⊤ := by
      rw [eq_top_iff]
      by_cases hn2 : n = 1
      · subst hn2
        rw [← hspan1]
        refine iSup_le fun z => ?_
        have h1z : (1 : F) ≠ z.val := z.property.2.symm
        have h01 : (0 : F) ∉ ({0} : Finset F) → False := fun h => h (Finset.mem_singleton_self 0)
        have h1not : (1 : F) ∉ ({0} : Finset F) := by simp
        have hznot : z.val ∉ ({0} : Finset F) := by simp [z.property.1]
        have hle := haff 1 ({0} : Finset F) 1 z.val h1z h1not hznot
        have hkp := affineNormalize_kummer_puncture z.property.1 z.property.2
        have h0img : (0 : F) ∉ ({0} : Finset F).image (affineNormalize 1 z.val) := by
          simp [hkp.2.1.symm]
        have h1img : (1 : F) ∉ ({0} : Finset F).image (affineNormalize 1 z.val) := by
          simp [hkp.2.2.symm]
        exact le_trans hle (hnorm_le _ h0img h1img)
      · have hge2 : 2 ≤ n := by omega
        rw [← hspan2 n hge2 hnd]
        refine iSup_le fun S' => iSup_le fun _ => iSup_le fun a => iSup_le fun b =>
          iSup_le fun hab => iSup_le fun ha => iSup_le fun hb => ?_
        have hle := haff n S' a b hab ha hb
        have h0img : (0 : F) ∉ S'.image (affineNormalize a b) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨s, hs, hs0⟩
          have hsa : s ≠ a := fun h => ha (h ▸ hs)
          have hsb : s ≠ b := fun h => hb (h ▸ hs)
          exact (affineNormalize_ne_zero_ne_one hab hsa hsb).1 hs0
        have h1img : (1 : F) ∉ S'.image (affineNormalize a b) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨s, hs, hs1⟩
          have hsa : s ≠ a := fun h => ha (h ▸ hs)
          have hsb : s ≠ b := fun h => hb (h ▸ hs)
          exact (affineNormalize_ne_zero_ne_one hab hsa hsb).2 hs1
        exact le_trans hle (hnorm_le _ h0img h1img)
    intro v
    have hv : v ∈ Msub := by rw [htop]; trivial
    exact hv
  choose S_i h0_i h1_i hfac_i using fun i : ι =>
    hfact (deg i) (hdeg i).1 (hdeg i).2 (ℓ i)
  let S : Finset F := Finset.univ.biUnion S_i
  have h0S : (0 : F) ∉ S := by
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact h0_i
  have h1S : (1 : F) ∉ S := by
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact h1_i
  refine ⟨S, h0S, h1S, ?_⟩
  refine ker_le_of_dual_span_factors (π_V S) π_M φ hsep (fun i => ?_)
  have hsub : S_i i ⊆ S := Finset.subset_biUnion_of_mem S_i (Finset.mem_univ i)
  rcases hfac_i i S hsub h0S h1S with ⟨ψ, hψ⟩
  exact ⟨ψ, by rw [hlift i, hψ]⟩

end MTMPeriods106A
