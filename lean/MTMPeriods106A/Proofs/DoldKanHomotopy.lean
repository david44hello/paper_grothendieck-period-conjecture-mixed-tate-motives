/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import MTMPeriods106A.Defs.CoreDefs
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Sign-Scaled Dold–Kan Contracting Homotopy & Graded Homology (Appendix A)

Unconditional pure-Mathlib proofs for Appendix A against `CoreDefs.lean`'s
`SurjPair N h`, `doldKanHor`, `doldKanHCon`, `doldKanColSignOp`, `doldKanKhSubmodule`,
`doldKanSurvivingPair`, and `doldKanPsi`:
1. `appendix_a_sign_congruence_proved`: exact sign-scaling ratio and parity identity.
2. `appendix_a_dhor_sq_zero_proved`: `d_hor ∘ d_hor = 0`.
3. `appendix_a_kh_subcomplex_proved`: `K_h` is preserved by `d_hor`.
4. `appendix_a_contracting_homotopy_proved`: `d_hor (h_con x) + h_con (d_hor x) - x ∈ K_h`
   and vertical operator anticommutation `colSignOp ∘ h_con + h_con ∘ colSignOp = 0`.
5. `appendix_a_kh_shift_equiv_proved`: linear `[1]`-shift equivalence
   `K_{h+1}(N + 1) ≃ₗ[ℤ] C(N, h)` with `e (d_hor x) = -d_hor (e x)` and `Ψ_{h+1} x = Ψ_h (e x)`.
6. `appendix_a_homology_equivalence_proved`: full chain homotopy equivalence with total
   contracting homotopy `H_total` anticommuting with `colSignOp`.
-/

@[expose] public section
noncomputable section
namespace MTMPeriods106A

open scoped BigOperators

/-! ### 1. Sign-Scaling Congruence (Appendix A) -/

/-- In `Fin (N + 1)`, the count of elements `< b` equals `b.val`. -/
theorem card_lt_fin_val {N : ℕ} (b : Fin (N + 1)) :
    (Finset.univ.filter (fun x : Fin (N + 1) => x < b)).card = b.val := by
  have hbij :
      (Finset.univ.filter (fun x : Fin (N + 1) => x < b)).card =
        (Finset.range b.val).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
      exact hx
    · intro x _ y _ hxy
      exact Fin.ext hxy
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k, Nat.lt_trans hk b.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
  rw [hbij, Finset.card_range]

/-- Sign ratio and parity congruence connecting `doldKanSign` to `(-1)^(s + i)`. -/
theorem appendix_a_sign_congruence_proved {N s : ℕ}
    (I : Finset (Fin (N + 1))) (hs : I.card + s = N)
    (b : Fin (N + 1)) (hb : b ∉ I) :
    let J := Finset.univ \ I
    let i := posInFinset J b
    (I.filter (· < b)).card = b.val - i ∧
    (I.card + 1).choose 2 - I.card.choose 2 = I.card ∧
    doldKanSign (insert b I) = (-1 : ℤ) ^ (b.val + I.card) * doldKanSign I ∧
    (N + (b.val - i) + (b.val + I.card)) % 2 = (s + i) % 2 := by
  dsimp only
  have hpart : (I.filter (· < b)).card + posInFinset (Finset.univ \ I) b = b.val := by
    unfold posInFinset
    have hdisj : Disjoint (I.filter (· < b)) ((Finset.univ \ I).filter (· < b)) := by
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
      rw [Finset.mem_filter] at hx₁ hx₂
      exact (Finset.mem_sdiff.mp hx₂.1).2 hx₁.1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (I.filter (· < b)) ∪ ((Finset.univ \ I).filter (· < b)) =
          Finset.univ.filter (fun x : Fin (N + 1) => x < b) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [hunion, card_lt_fin_val b]
  have hchoose : (I.card + 1).choose 2 = I.card.choose 2 + I.card := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hsign : doldKanSign (insert b I) = (-1 : ℤ) ^ (b.val + I.card) * doldKanSign I := by
    unfold doldKanSign doldKanSignExp
    rw [Finset.sum_insert hb, Finset.card_insert_of_notMem hb, hchoose]
    have hexp : b.val + ∑ x ∈ I, x.val + (I.card.choose 2 + I.card) =
        (b.val + I.card) + ((∑ x ∈ I, x.val) + I.card.choose 2) := by omega
    rw [hexp, pow_add]
  refine ⟨by omega, by omega, hsign, by omega⟩

/-! ### 2. Structural Lemmas on `SurjPair` and `posInFinset` -/

theorem SurjPair.ext' {N h : ℕ} {p q : SurjPair N h} (hJ : p.J = q.J) (hphi : p.phi = q.phi) :
    p = q := by
  cases p; cases q
  simp only [SurjPair.mk.injEq]
  exact ⟨hJ, hphi⟩

theorem SurjPair.ext_on_J {N h : ℕ} {p q : SurjPair N h} (hJ : p.J = q.J)
    (hphi : ∀ x ∈ p.J, p.phi x = q.phi x) : p = q := by
  apply SurjPair.ext' hJ
  funext x
  by_cases hx : x ∈ p.J
  · exact hphi x hx
  · rw [p.phi_outside x hx, q.phi_outside x (hJ ▸ hx)]

theorem SurjPair.card_J_ge {N h : ℕ} (p : SurjPair N h) : h + 1 ≤ p.J.card := by
  have hinj : Function.Injective (fun y : Fin (h + 1) => (p.surjective_on y).choose) := by
    intro y₁ y₂ heq
    dsimp only at heq
    have h₁ := (p.surjective_on y₁).choose_spec.2
    have h₂ := (p.surjective_on y₂).choose_spec.2
    rw [heq] at h₁
    exact h₁.symm.trans h₂
  have hsub : Finset.univ.image (fun y : Fin (h + 1) => (p.surjective_on y).choose) ⊆ p.J := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨y, _, rfl⟩
    exact (p.surjective_on y).choose_spec.1
  calc
    h + 1 = (Finset.univ : Finset (Fin (h + 1))).card := (Finset.card_fin _).symm
    _ = (Finset.univ.image (fun y : Fin (h + 1) => (p.surjective_on y).choose)).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ p.J.card := Finset.card_le_card hsub

theorem SurjPair.colDeg_add_one {N h : ℕ} (p : SurjPair N h) : p.colDeg + 1 = p.J.card := by
  have := p.card_J_ge
  unfold SurjPair.colDeg
  omega

theorem SurjPair.phi_last_eq_top {N h : ℕ} (p : SurjPair N h) (hN : Fin.last N ∈ p.J) :
    p.phi (Fin.last N) = Fin.last h := by
  rcases p.surjective_on (Fin.last h) with ⟨x, hx, hpx⟩
  have hle := p.monotone_on x hx (Fin.last N) hN (Fin.le_last x)
  rw [hpx] at hle
  exact le_antisymm (Fin.le_last _) hle

theorem posInFinset_erase_of_lt {N : ℕ} {J : Finset (Fin (N + 1))} {b₁ b₂ : Fin (N + 1)}
    (hb₁ : b₁ ∈ J) (hlt : b₁ < b₂) :
    posInFinset (J.erase b₁) b₂ + 1 = posInFinset J b₂ := by
  unfold posInFinset
  have heq : (J.erase b₁).filter (· < b₂) = (J.filter (· < b₂)).erase b₁ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [heq]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hb₁, hlt⟩)

theorem posInFinset_erase_of_gt {N : ℕ} {J : Finset (Fin (N + 1))} {b₁ b₂ : Fin (N + 1)}
    (hlt : b₁ < b₂) :
    posInFinset (J.erase b₂) b₁ = posInFinset J b₁ := by
  unfold posInFinset
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hxJ⟩, hlt'⟩; exact ⟨hxJ, hlt'⟩
  · rintro ⟨hxJ, hlt'⟩; exact ⟨⟨ne_of_lt (lt_trans hlt' hlt), hxJ⟩, hlt'⟩

theorem posInFinset_insert_last_of_lt {N : ℕ} {J : Finset (Fin (N + 1))} {b : Fin (N + 1)}
    (hb : b < Fin.last N) :
    posInFinset (insert (Fin.last N) J) b = posInFinset J b := by
  unfold posInFinset
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact absurd hlt (not_lt.mpr (le_of_lt hb))
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨Or.inr hx, hlt⟩

theorem posInFinset_insert_last_self {N : ℕ} {J : Finset (Fin (N + 1))} (hN : Fin.last N ∉ J) :
    posInFinset (insert (Fin.last N) J) (Fin.last N) = J.card := by
  unfold posInFinset
  have heq : (insert (Fin.last N) J).filter (· < Fin.last N) = J := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hlt⟩
      · exact absurd hlt (lt_irrefl _)
      · exact hx
    · intro hx
      refine ⟨Or.inr hx, lt_of_le_of_ne (Fin.le_last x) ?_⟩
      rintro rfl
      exact hN hx
  rw [heq]

theorem posInFinset_last_of_mem {N : ℕ} {J : Finset (Fin (N + 1))} (hN : Fin.last N ∈ J) :
    posInFinset J (Fin.last N) + 1 = J.card := by
  unfold posInFinset
  have heq : J.filter (· < Fin.last N) = J.erase (Fin.last N) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hx, hlt⟩; exact ⟨ne_of_lt hlt, hx⟩
    · rintro ⟨hne, hx⟩; exact ⟨hx, lt_of_le_of_ne (Fin.le_last x) hne⟩
  rw [heq]
  exact Finset.card_erase_add_one hN

theorem SurjPair.delete?_eq_some_iff {N h : ℕ} (p q : SurjPair N h) (b : Fin (N + 1)) :
    p.delete? b = some q ↔ q.J = p.J.erase b ∧ ∀ x ∈ q.J, q.phi x = p.phi x := by
  dsimp only [SurjPair.delete?]
  constructor
  · intro hsome
    split_ifs at hsome with hsurj
    have heq := Option.some.inj hsome
    subst heq
    refine ⟨rfl, fun x hx => ?_⟩
    simp [hx]
  · rintro ⟨hJ, hphi⟩
    have hsurj : ∀ y : Fin (h + 1), ∃ x ∈ p.J.erase b, p.phi x = y := by
      intro y
      rcases q.surjective_on y with ⟨x, hx, hqx⟩
      refine ⟨x, hJ ▸ hx, (hphi x hx).symm.trans hqx⟩
    split_ifs
    congr 1
    apply SurjPair.ext_on_J hJ.symm
    intro x hx
    simp only [hx, ↓reduceIte]
    exact (hphi x (hJ.symm ▸ hx)).symm

theorem SurjPair.appendLast?_eq_some_iff {N h : ℕ} (p q : SurjPair N h) :
    p.appendLast? = some q ↔
      Fin.last N ∉ p.J ∧ q.J = insert (Fin.last N) p.J ∧
      q.phi (Fin.last N) = Fin.last h ∧ ∀ x ∈ p.J, q.phi x = p.phi x := by
  dsimp only [SurjPair.appendLast?]
  constructor
  · intro hsome
    by_cases hN : Fin.last N ∈ p.J
    · simp only [hN, ↓reduceDIte] at hsome
      cases hsome
    · simp only [hN, ↓reduceDIte] at hsome
      have heq := Option.some.inj hsome
      subst heq
      refine ⟨hN, rfl, by simp, fun x hx => ?_⟩
      have hxN : x ≠ Fin.last N := fun h' => hN (h' ▸ hx)
      simp [hxN]
  · rintro ⟨hN, hJ, htop, hphi⟩
    simp only [hN, ↓reduceDIte]
    congr 1
    apply SurjPair.ext_on_J hJ.symm
    intro x hx
    by_cases hxN : x = Fin.last N
    · subst hxN; simp [htop]
    · have hxJ : x ∈ p.J := (Finset.mem_insert.mp hx).resolve_left hxN
      simp [hxN, hphi x hxJ]

theorem SurjPair.colDeg_of_delete? {N h : ℕ} {p q : SurjPair N h} {b : Fin (N + 1)}
    (hb : b ∈ p.J) (hd : p.delete? b = some q) : q.colDeg + 1 = p.colDeg := by
  have ⟨hJ, _⟩ := (p.delete?_eq_some_iff q b).mp hd
  have h1 := p.colDeg_add_one
  have h2 := q.colDeg_add_one
  rw [hJ, Finset.card_erase_of_mem hb] at h2
  omega

theorem SurjPair.colDeg_of_appendLast? {N h : ℕ} {p q : SurjPair N h}
    (ha : p.appendLast? = some q) : q.colDeg = p.colDeg + 1 := by
  have ⟨hN, hJ, _, _⟩ := (p.appendLast?_eq_some_iff q).mp ha
  have h1 := p.colDeg_add_one
  have h2 := q.colDeg_add_one
  rw [hJ, Finset.card_insert_of_notMem hN] at h2
  omega

theorem doldKanHor_single {N h : ℕ} (p : SurjPair N h) :
    doldKanHor N h (Finsupp.single p 1) = doldKanHorBasis p := by
  simp [doldKanHor]

theorem doldKanHCon_single {N h : ℕ} (p : SurjPair N h) :
    doldKanHCon N h (Finsupp.single p 1) = doldKanHConBasis p := by
  simp [doldKanHCon]

theorem doldKanHorBasis_apply {N h : ℕ} (p q : SurjPair N h) :
    doldKanHorBasis p q =
      ∑ b ∈ p.J,
        if p.delete? b = some q then (-1 : ℤ) ^ (p.colDeg + posInFinset p.J b) else 0 := by
  unfold doldKanHorBasis
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases hdel : p.delete? b with
  | none => simp
  | some p' =>
    rw [Finsupp.single_apply]
    by_cases hpq : p' = q
    · subst hpq; simp
    · simp [hpq]

theorem mem_doldKanKhSubmodule_iff {N h : ℕ} (v : SurjPair N h →₀ ℤ) :
    v ∈ doldKanKhSubmodule N h ↔ ∀ p : SurjPair N h, v p ≠ 0 → p.inKh := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨p, hp, rfl⟩ q hq
      by_cases hpq : p = q
      · exact hpq ▸ hp
      · exfalso
        exact hq (by simp [hpq])
    · intro p hp; exact absurd rfl hp
    · intro x y _ _ hx hy p hp
      by_cases hxp : x p = 0
      · exact hy p (by simpa [hxp] using hp)
      · exact hx p hxp
    · intro c x _ hx p hp
      apply hx p
      intro hxp
      exact hp (by simp [hxp])
  · intro hv
    have hvsum : v = ∑ p ∈ v.support, v p • Finsupp.single p 1 := by
      conv_lhs => rw [← Finsupp.sum_single v]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hvsum]
    refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨p, hv p (Finsupp.mem_support_iff.mp hp), rfl⟩

/-! ### 3. `d_hor ∘ d_hor = 0` (Appendix A) -/

/-- Double deletion condition: `q` is obtained from `p` by deleting `b₁` then `b₂` (`b₁ ≠ b₂`). -/
theorem delete?_twice_iff {N h : ℕ} (p q : SurjPair N h) {b₁ b₂ : Fin (N + 1)}
    (_hb₁ : b₁ ∈ p.J) (_hb₂ : b₂ ∈ p.J) (_hne : b₁ ≠ b₂) :
    (∃ p₁ : SurjPair N h, p.delete? b₁ = some p₁ ∧ p₁.delete? b₂ = some q) ↔
      q.J = (p.J.erase b₁).erase b₂ ∧ ∀ x ∈ q.J, q.phi x = p.phi x := by
  constructor
  · rintro ⟨p₁, hd₁, hd₂⟩
    have ⟨hJ₁, hphi₁⟩ := (p.delete?_eq_some_iff p₁ b₁).mp hd₁
    have ⟨hJ₂, hphi₂⟩ := (p₁.delete?_eq_some_iff q b₂).mp hd₂
    refine ⟨by rw [hJ₂, hJ₁], fun x hx => ?_⟩
    rw [hphi₂ x hx]
    have hxp₁ : x ∈ p₁.J := Finset.mem_of_mem_erase (hJ₂ ▸ hx)
    exact hphi₁ x hxp₁
  · rintro ⟨hJ, hphi⟩
    have hsurj₁ : ∀ y : Fin (h + 1), ∃ x ∈ p.J.erase b₁, p.phi x = y := by
      intro y
      rcases q.surjective_on y with ⟨x, hx, hqx⟩
      have hx' : x ∈ (p.J.erase b₁).erase b₂ := hJ ▸ hx
      exact ⟨x, Finset.mem_of_mem_erase hx', (hphi x hx).symm.trans hqx⟩
    cases hd₁ : p.delete? b₁ with
    | none =>
      exfalso
      dsimp only [SurjPair.delete?] at hd₁
      split_ifs at hd₁
    | some p₁ =>
      have ⟨hJ₁, hphi₁⟩ := (p.delete?_eq_some_iff p₁ b₁).mp hd₁
      refine ⟨p₁, rfl, (p₁.delete?_eq_some_iff q b₂).mpr ⟨?_, ?_⟩⟩
      · rw [hJ, hJ₁]
      · intro x hx
        have hxp₁ : x ∈ p₁.J := by
          rw [hJ₁]
          exact Finset.mem_of_mem_erase (hJ ▸ hx)
        rw [hphi x hx, hphi₁ x hxp₁]

/-- Proved engine for `appendix_a_dhor_sq_zero`. -/
theorem appendix_a_dhor_sq_zero_proved (N h : ℕ) :
    (doldKanHor N h).comp (doldKanHor N h) = 0 := by
  apply Finsupp.lhom_ext'
  intro p
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, doldKanHor_single]
  ext q
  simp only [Finsupp.zero_apply]
  unfold doldKanHorBasis
  rw [map_sum, Finsupp.finsetSum_apply]
  set F : Fin (N + 1) → Fin (N + 1) → ℤ := fun b₁ b₂ =>
    if q.J = (p.J.erase b₁).erase b₂ ∧ ∀ x ∈ q.J, q.phi x = p.phi x then
      (-1 : ℤ) ^ (p.colDeg + posInFinset p.J b₁) *
        (-1 : ℤ) ^ ((p.colDeg - 1) + posInFinset (p.J.erase b₁) b₂)
    else 0
  rw [show (∑ b₁ ∈ p.J, _) = ∑ b₁ ∈ p.J, ∑ b₂ ∈ p.J.erase b₁, F b₁ b₂ from by
    refine Finset.sum_congr rfl fun b₁ hb₁ => ?_
    cases hd₁ : p.delete? b₁ with
    | none =>
      rw [map_zero, Finsupp.zero_apply]
      symm
      refine Finset.sum_eq_zero fun b₂ hb₂ => ?_
      have hne : b₁ ≠ b₂ := Ne.symm (Finset.mem_erase.mp hb₂).1
      have hb₂J : b₂ ∈ p.J := Finset.mem_of_mem_erase hb₂
      refine ite_eq_right_iff.mpr fun hcond => ?_
      exfalso
      rcases (delete?_twice_iff p q hb₁ hb₂J hne).mpr hcond with ⟨p₁, hp₁, _⟩
      rw [hd₁] at hp₁
      cases hp₁
    | some p₁ =>
      dsimp only
      have ⟨hJ₁, _⟩ := (p.delete?_eq_some_iff p₁ b₁).mp hd₁
      have hdeg₁ : p₁.colDeg = p.colDeg - 1 := by
        have := p.colDeg_of_delete? hb₁ hd₁
        omega
      have hs : Finsupp.single p₁ ((-1 : ℤ) ^ (p.colDeg + posInFinset p.J b₁)) =
          ((-1 : ℤ) ^ (p.colDeg + posInFinset p.J b₁)) • Finsupp.single p₁ 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, doldKanHor_single, Finsupp.smul_apply, smul_eq_mul,
        doldKanHorBasis_apply, hJ₁, hdeg₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ hb₂ => ?_
      have hne : b₁ ≠ b₂ := Ne.symm (Finset.mem_erase.mp hb₂).1
      have hb₂J : b₂ ∈ p.J := Finset.mem_of_mem_erase hb₂
      by_cases hcond : q.J = (p.J.erase b₁).erase b₂ ∧ ∀ x ∈ q.J, q.phi x = p.phi x
      · have hd₂ : p₁.delete? b₂ = some q := by
          rcases (delete?_twice_iff p q hb₁ hb₂J hne).mpr hcond with ⟨p₁', hp₁', hq'⟩
          rw [hd₁] at hp₁'
          cases Option.some.inj hp₁'
          exact hq'
        rw [ite_eq_left_iff.mpr (fun h => absurd hd₂ h)]
        exact (ite_eq_left_iff.mpr (fun h => absurd hcond h)).symm
      · have hd₂ : p₁.delete? b₂ ≠ some q := by
          intro hq'
          exact hcond ((delete?_twice_iff p q hb₁ hb₂J hne).mp ⟨p₁, hd₁, hq'⟩)
        simp only [F, hcond, hd₂, ↓reduceIte, mul_zero]]
  have hskew : ∀ b₁ ∈ p.J, ∀ b₂ ∈ p.J, b₁ ≠ b₂ → F b₁ b₂ + F b₂ b₁ = 0 := by
    intro b₁ hb₁ b₂ hb₂ hne
    have hcomm : (p.J.erase b₁).erase b₂ = (p.J.erase b₂).erase b₁ := Finset.erase_right_comm
    by_cases hcond : q.J = (p.J.erase b₁).erase b₂ ∧ ∀ x ∈ q.J, q.phi x = p.phi x
    · have hcond' : q.J = (p.J.erase b₂).erase b₁ ∧ ∀ x ∈ q.J, q.phi x = p.phi x :=
        ⟨hcond.1.trans hcomm, hcond.2⟩
      have h1 : F b₁ b₂ = (-1 : ℤ) ^ (p.colDeg + posInFinset p.J b₁) *
          (-1 : ℤ) ^ ((p.colDeg - 1) + posInFinset (p.J.erase b₁) b₂) :=
        ite_eq_left_iff.mpr fun h => absurd hcond h
      have h2 : F b₂ b₁ = (-1 : ℤ) ^ (p.colDeg + posInFinset p.J b₂) *
          (-1 : ℤ) ^ ((p.colDeg - 1) + posInFinset (p.J.erase b₂) b₁) :=
        ite_eq_left_iff.mpr fun h => absurd hcond' h
      rw [h1, h2, ← pow_add, ← pow_add]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hr1 := posInFinset_erase_of_lt hb₁ hlt
        have hr2 := posInFinset_erase_of_gt (J := p.J) hlt
        have hexp :
            p.colDeg + posInFinset p.J b₂ + (p.colDeg - 1 + posInFinset (p.J.erase b₂) b₁) =
              (p.colDeg + posInFinset p.J b₁ + (p.colDeg - 1 + posInFinset (p.J.erase b₁) b₂)) +
                1 := by
          omega
        rw [hexp, pow_succ]
        ring
      · have hr1 := posInFinset_erase_of_gt (J := p.J) hgt
        have hr2 := posInFinset_erase_of_lt hb₂ hgt
        have hexp :
            p.colDeg + posInFinset p.J b₁ + (p.colDeg - 1 + posInFinset (p.J.erase b₁) b₂) =
              (p.colDeg + posInFinset p.J b₂ + (p.colDeg - 1 + posInFinset (p.J.erase b₂) b₁)) +
                1 := by
          omega
        rw [hexp, pow_succ]
        ring
    · have hcond' : ¬ (q.J = (p.J.erase b₂).erase b₁ ∧ ∀ x ∈ q.J, q.phi x = p.phi x) :=
        fun h' => hcond ⟨h'.1.trans hcomm.symm, h'.2⟩
      simp [F, hcond, hcond']
  have hsum_eq :
      (∑ b₁ ∈ p.J, ∑ b₂ ∈ p.J.erase b₁, F b₁ b₂) =
        ∑ b₁ ∈ p.J, ∑ b₂ ∈ p.J, if b₁ = b₂ then 0 else F b₁ b₂ := by
    refine Finset.sum_congr rfl fun b₁ hb₁ => ?_
    rw [← Finset.sum_erase_add _ _ hb₁, ite_eq_left_iff.mpr (fun h => absurd rfl h), add_zero]
    refine Finset.sum_congr rfl fun b₂ hb₂ => ?_
    exact (ite_eq_right_iff.mpr fun heq => absurd heq.symm (Finset.mem_erase.mp hb₂).1).symm
  rw [hsum_eq]
  have h2 : 2 * (∑ b₁ ∈ p.J, ∑ b₂ ∈ p.J, if b₁ = b₂ then 0 else F b₁ b₂) = 0 := by
    calc
      2 * (∑ b₁ ∈ p.J, ∑ b₂ ∈ p.J, if b₁ = b₂ then 0 else F b₁ b₂)
          = (∑ b₁ ∈ p.J, ∑ b₂ ∈ p.J, if b₁ = b₂ then 0 else F b₁ b₂) +
            (∑ b₂ ∈ p.J, ∑ b₁ ∈ p.J, if b₁ = b₂ then 0 else F b₁ b₂) := by
          rw [two_mul, Finset.sum_comm]
      _ = ∑ b₁ ∈ p.J, ∑ b₂ ∈ p.J,
            ((if b₁ = b₂ then 0 else F b₁ b₂) + (if b₂ = b₁ then 0 else F b₂ b₁)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b₁ _ => (Finset.sum_add_distrib).symm
      _ = 0 := by
          refine Finset.sum_eq_zero fun b₁ hb₁ => Finset.sum_eq_zero fun b₂ hb₂ => ?_
          by_cases heq : b₁ = b₂
          · subst heq; simp
          · rw [ite_eq_right_iff.mpr (fun h => absurd h heq),
              ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm heq))]
            exact hskew b₁ hb₁ b₂ hb₂ heq
  omega

/-! ### 4. Subcomplex `K_h` and Contracting Homotopy `h_con` -/

/-- Proved engine for `appendix_a_kh_subcomplex`. -/
theorem appendix_a_kh_subcomplex_proved (N h : ℕ) :
    ∀ x ∈ doldKanKhSubmodule N h, doldKanHor N h x ∈ doldKanKhSubmodule N h := by
  intro x hx
  rw [mem_doldKanKhSubmodule_iff] at hx ⊢
  intro q hq
  by_contra hqnot
  apply hq
  have hsingle : ∀ p : SurjPair N h, p.inKh → doldKanHorBasis p q = 0 := by
    intro p hp
    rw [doldKanHorBasis_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    refine ite_eq_right_iff.mpr fun hd => ?_
    exfalso
    have ⟨hJ, hphi⟩ := (p.delete?_eq_some_iff q b).mp hd
    apply hqnot
    by_cases hbN : b = Fin.last N
    · subst hbN
      rcases q.surjective_on (Fin.last h) with ⟨y, hyq, hqy⟩
      have hyp : y ∈ p.J.erase (Fin.last N) := hJ ▸ hyq
      have hne : y ≠ Fin.last N := (Finset.mem_erase.mp hyp).1
      have hpy : p.phi y = Fin.last h := (hphi y hyq).symm.trans hqy
      exact absurd (hp.2 y (Finset.mem_of_mem_erase hyp) hpy) hne
    · refine ⟨hJ ▸ Finset.mem_erase.mpr ⟨Ne.symm hbN, hp.1⟩, fun y hyq hqy => ?_⟩
      have hyp : y ∈ p.J := Finset.mem_of_mem_erase (hJ ▸ hyq)
      exact hp.2 y hyp ((hphi y hyq).symm.trans hqy)
  have hdx : doldKanHor N h x = ∑ p ∈ x.support, x p • doldKanHorBasis p := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hs : Finsupp.single p (x p) = x p • Finsupp.single p 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, doldKanHor_single]
  rw [hdx, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, hsingle p (hx p (Finsupp.mem_support_iff.mp hp)), mul_zero]

theorem doldKanHCon_eq_zero_of_mem_Kh {N h : ℕ} {x : SurjPair N h →₀ ℤ}
    (hx : x ∈ doldKanKhSubmodule N h) : doldKanHCon N h x = 0 := by
  rw [mem_doldKanKhSubmodule_iff] at hx
  have hhx : doldKanHCon N h x = ∑ p ∈ x.support, x p • doldKanHConBasis p := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hs : Finsupp.single p (x p) = x p • Finsupp.single p 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, doldKanHCon_single]
  rw [hhx]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hkh := hx p (Finsupp.mem_support_iff.mp hp)
  have happ : p.appendLast? = none := by
    unfold SurjPair.appendLast?
    exact dite_eq_left_iff.mpr (fun h => absurd hkh.1 h)
  simp [doldKanHConBasis, happ]

theorem hCon_homotopy_basis_mod_Kh {N h : ℕ} (p : SurjPair N h) (hp : ¬ p.inKh) :
    doldKanHor N h (doldKanHCon N h (Finsupp.single p 1)) +
      doldKanHCon N h (doldKanHor N h (Finsupp.single p 1)) -
      Finsupp.single p 1 ∈ doldKanKhSubmodule N h := by
  rw [mem_doldKanKhSubmodule_iff]
  intro q hq
  by_contra hqnot
  apply hq
  rw [doldKanHCon_single, doldKanHor_single]
  by_cases hN : Fin.last N ∈ p.J
  · -- Case 1: `Fin.last N ∈ p.J` and `p ∉ K_h`
    have happ : p.appendLast? = none := by
      unfold SurjPair.appendLast?
      exact dite_eq_left_iff.mpr (fun h => absurd hN h)
    have hcon0 : doldKanHConBasis p = 0 := by simp [doldKanHConBasis, happ]
    rw [hcon0, map_zero, zero_add]
    have htop : p.phi (Fin.last N) = Fin.last h := p.phi_last_eq_top hN
    have hother : ∃ x ∈ p.J, p.phi x = Fin.last h ∧ x ≠ Fin.last N := by
      by_contra hall
      push Not at hall
      exact hp ⟨hN, hall⟩
    have hsurjN : ∀ y : Fin (h + 1), ∃ x ∈ p.J.erase (Fin.last N), p.phi x = y := by
      intro y
      by_cases hy : y = Fin.last h
      · subst hy
        rcases hother with ⟨x, hxJ, hpx, hxne⟩
        exact ⟨x, Finset.mem_erase.mpr ⟨hxne, hxJ⟩, hpx⟩
      · rcases p.surjective_on y with ⟨x, hxJ, hpx⟩
        have hxne : x ≠ Fin.last N := by
          rintro rfl
          exact hy (hpx.symm.trans htop)
        exact ⟨x, Finset.mem_erase.mpr ⟨hxne, hxJ⟩, hpx⟩
    cases hdN : p.delete? (Fin.last N) with
    | none =>
      exfalso
      dsimp only [SurjPair.delete?] at hdN
      split_ifs at hdN
    | some p' =>
      have ⟨hJp', hphip'⟩ := (p.delete?_eq_some_iff p' (Fin.last N)).mp hdN
      have happ' : p'.appendLast? = some p := by
        rw [p'.appendLast?_eq_some_iff]
        refine ⟨hJp' ▸ Finset.notMem_erase _ _, ?_, htop, fun x hx => ?_⟩
        · rw [hJp', Finset.insert_erase hN]
        · exact (hphip' x hx).symm
      have hhcon_dhor : doldKanHCon N h (doldKanHorBasis p) = Finsupp.single p 1 := by
        unfold doldKanHorBasis
        rw [map_sum, ← Finset.add_sum_erase _ _ hN, ← add_zero (Finsupp.single p 1)]
        congr 1
        · rw [hdN]
          dsimp only
          have hpos : posInFinset p.J (Fin.last N) = p.colDeg := by
            have h1 := posInFinset_last_of_mem hN
            have h2 := p.colDeg_add_one
            omega
          have hsign : (-1 : ℤ) ^ (p.colDeg + posInFinset p.J (Fin.last N)) = 1 := by
            rw [hpos, ← two_mul, pow_mul]
            norm_num
          rw [hsign, doldKanHCon_single]
          simp [doldKanHConBasis, happ']
        · refine Finset.sum_eq_zero fun b hb => ?_
          have hbN : b ≠ Fin.last N := (Finset.mem_erase.mp hb).1
          cases hdb : p.delete? b with
          | none => simp
          | some pb =>
            dsimp only
            have ⟨hJpb, _⟩ := (p.delete?_eq_some_iff pb b).mp hdb
            have hNpb : Fin.last N ∈ pb.J := hJpb ▸ Finset.mem_erase.mpr ⟨Ne.symm hbN, hN⟩
            have happb : pb.appendLast? = none := by
              dsimp only [SurjPair.appendLast?]
              simp only [hNpb, ↓reduceDIte]
            have hs : Finsupp.single pb ((-1 : ℤ) ^ (p.colDeg + posInFinset p.J b)) =
                ((-1 : ℤ) ^ (p.colDeg + posInFinset p.J b)) • Finsupp.single pb 1 := by
              rw [Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [hs, map_smul, doldKanHCon_single]
            simp [doldKanHConBasis, happb]
      rw [hhcon_dhor, sub_self, Finsupp.zero_apply]
  · -- Case 2: `Fin.last N ∉ p.J`
    cases happ : p.appendLast? with
    | none =>
      exfalso
      dsimp only [SurjPair.appendLast?] at happ
      simp only [hN, ↓reduceDIte] at happ
      cases happ
    | some pTop =>
      have ⟨_, hJpTop, hphiTop, hphiOld⟩ := (p.appendLast?_eq_some_iff pTop).mp happ
      have hdegTop : pTop.colDeg = p.colDeg + 1 := p.colDeg_of_appendLast? happ
      have hconp : doldKanHConBasis p = Finsupp.single pTop 1 := by simp [doldKanHConBasis, happ]
      rw [hconp, doldKanHor_single]
      simp only [Finsupp.sub_apply, Finsupp.add_apply]
      rw [doldKanHorBasis_apply, hJpTop, Finset.sum_insert hN]
      have hdN : pTop.delete? (Fin.last N) = some p := by
        rw [pTop.delete?_eq_some_iff]
        refine ⟨by rw [hJpTop, Finset.erase_insert hN], fun x hx => (hphiOld x hx).symm⟩
      have htop_term :
          (if pTop.delete? (Fin.last N) = some q then
            (-1 : ℤ) ^ (pTop.colDeg + posInFinset (insert (Fin.last N) p.J) (Fin.last N))
          else 0) = Finsupp.single p 1 q := by
        have hsign :
            (-1 : ℤ) ^ (pTop.colDeg + posInFinset (insert (Fin.last N) p.J) (Fin.last N)) = 1 := by
          rw [hdegTop, posInFinset_insert_last_self hN, ← p.colDeg_add_one]
          have hev : p.colDeg + 1 + (p.colDeg + 1) = 2 * (p.colDeg + 1) := by omega
          rw [hev, pow_mul]
          norm_num
        rw [hdN, hsign, Finsupp.single_apply]
        by_cases hpq : p = q
        · subst hpq; simp
        · simp [hpq]
      rw [htop_term]
      have hhcon_dhor :
          (doldKanHCon N h (doldKanHorBasis p)) q =
            ∑ b ∈ p.J,
              match p.delete? b with
              | none => 0
              | some pb =>
                if pb.appendLast? = some q then (-1 : ℤ) ^ (p.colDeg + posInFinset p.J b) else 0 := by
        unfold doldKanHorBasis
        rw [map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        cases hdb : p.delete? b with
        | none => simp
        | some pb =>
          dsimp only
          have hs : Finsupp.single pb ((-1 : ℤ) ^ (p.colDeg + posInFinset p.J b)) =
              ((-1 : ℤ) ^ (p.colDeg + posInFinset p.J b)) • Finsupp.single pb 1 := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [hs, map_smul, doldKanHCon_single, Finsupp.smul_apply, smul_eq_mul]
          unfold doldKanHConBasis
          cases happb : pb.appendLast? with
          | none => simp
          | some q' =>
            rw [Finsupp.single_apply]
            by_cases hqq' : q' = q
            · subst hqq'; simp
            · simp [hqq']
      rw [hhcon_dhor]
      have hcancel :
          (∑ b ∈ p.J,
            if pTop.delete? b = some q then
              (-1 : ℤ) ^ (pTop.colDeg + posInFinset (insert (Fin.last N) p.J) b)
            else 0) +
          (∑ b ∈ p.J,
            match p.delete? b with
            | none => 0
            | some pb =>
              if pb.appendLast? = some q then (-1 : ℤ) ^ (p.colDeg + posInFinset p.J b)
              else 0) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbN : b ≠ Fin.last N := fun he => hN (he ▸ hb)
        have hblt : b < Fin.last N := lt_of_le_of_ne (Fin.le_last b) hbN
        by_cases hdelq : pTop.delete? b = some q
        · have ⟨hJq, hphiq⟩ := (pTop.delete?_eq_some_iff q b).mp hdelq
          -- Since `q ∉ K_h` and `Fin.last N ∈ q.J`, there is another `x ∈ p.J.erase b` with `p.phi x = Fin.last h`
          have hNq : Fin.last N ∈ q.J := by
            rw [hJq, hJpTop]
            exact Finset.mem_erase.mpr ⟨Ne.symm hbN, Finset.mem_insert_self _ _⟩
          have hother : ∃ x ∈ q.J, q.phi x = Fin.last h ∧ x ≠ Fin.last N := by
            by_contra hall
            push Not at hall
            exact hqnot ⟨hNq, hall⟩
          have hsurjb : ∀ y : Fin (h + 1), ∃ x ∈ p.J.erase b, p.phi x = y := by
            intro y
            by_cases hy : y = Fin.last h
            · subst hy
              rcases hother with ⟨x, hxq, hqxy, hxne⟩
              have hxp : x ∈ p.J.erase b := by
                rw [hJq, hJpTop, Finset.erase_insert_of_ne (Ne.symm hbN)] at hxq
                exact (Finset.mem_insert.mp hxq).resolve_left hxne
              refine ⟨x, hxp, ?_⟩
              have h1 := hphiq x hxq
              have h2 := hphiOld x (Finset.mem_of_mem_erase hxp)
              rw [← h2, ← h1, hqxy]
            · rcases q.surjective_on y with ⟨x, hxq, hqxy⟩
              have hxne : x ≠ Fin.last N := by
                rintro rfl
                exact hy (hqxy.symm.trans (q.phi_last_eq_top hNq))
              have hxp : x ∈ p.J.erase b := by
                rw [hJq, hJpTop, Finset.erase_insert_of_ne (Ne.symm hbN)] at hxq
                exact (Finset.mem_insert.mp hxq).resolve_left hxne
              refine ⟨x, hxp, ?_⟩
              have h1 := hphiq x hxq
              have h2 := hphiOld x (Finset.mem_of_mem_erase hxp)
              rw [← h2, ← h1, hqxy]
          cases hdb : p.delete? b with
          | none =>
            exfalso
            dsimp only [SurjPair.delete?] at hdb
            split_ifs at hdb
          | some pb =>
            dsimp only
            have ⟨hJpb, hphipb⟩ := (p.delete?_eq_some_iff pb b).mp hdb
            have happb : pb.appendLast? = some q := by
              rw [pb.appendLast?_eq_some_iff]
              refine ⟨hJpb ▸ fun hm => hN (Finset.mem_of_mem_erase hm), ?_, q.phi_last_eq_top hNq, ?_⟩
              · rw [hJq, hJpTop, hJpb, Finset.erase_insert_of_ne (Ne.symm hbN)]
              · intro x hxpb
                have hxq : x ∈ q.J := by
                  rw [hJq, hJpTop, Finset.erase_insert_of_ne (Ne.symm hbN)]
                  exact Finset.mem_insert_of_mem (hJpb ▸ hxpb)
                rw [hphiq x hxq, hphipb x hxpb, hphiOld x (Finset.mem_of_mem_erase (hJpb ▸ hxpb))]
            rw [ite_eq_left_iff.mpr (fun h => absurd hdelq h),
              ite_eq_left_iff.mpr (fun h => absurd happb h), hdegTop,
              posInFinset_insert_last_of_lt hblt]
            have hexp : p.colDeg + 1 + posInFinset p.J b = (p.colDeg + posInFinset p.J b) + 1 := by
              omega
            rw [hexp, pow_succ]
            ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hdelq), zero_add]
          cases hdb : p.delete? b with
          | none => rfl
          | some pb =>
            refine ite_eq_right_iff.mpr fun happb => ?_
            exfalso
            apply hdelq
            have ⟨hJpb, hphipb⟩ := (p.delete?_eq_some_iff pb b).mp hdb
            have ⟨_, hJq, hqtop, hphiq⟩ := (pb.appendLast?_eq_some_iff q).mp happb
            rw [pTop.delete?_eq_some_iff]
            refine ⟨by rw [hJq, hJpTop, hJpb, Finset.erase_insert_of_ne (Ne.symm hbN)], ?_⟩
            intro x hxq
            by_cases hxN : x = Fin.last N
            · subst hxN; rw [hqtop, hphiTop]
            · have hxpb : x ∈ pb.J := (Finset.mem_insert.mp (hJq ▸ hxq)).resolve_left hxN
              rw [hphiq x hxpb, hphipb x hxpb,
                (hphiOld x (Finset.mem_of_mem_erase (hJpb ▸ hxpb))).symm]
      linarith

/-- `doldKanColSignOp` acts on a single basis vector by multiplying by `(-1)^colDeg`. -/
theorem doldKanColSignOp_single {N h : ℕ} (p : SurjPair N h) (c : ℤ) :
    doldKanColSignOp N h (Finsupp.single p c) = Finsupp.single p (((-1 : ℤ) ^ p.colDeg) * c) := by
  simp [doldKanColSignOp]

/-- `doldKanColSignOp` anticommutes with `doldKanHCon`. -/
theorem doldKanColSignOp_anticomm_hCon (N h : ℕ) :
    (doldKanColSignOp N h).comp (doldKanHCon N h) +
      (doldKanHCon N h).comp (doldKanColSignOp N h) = 0 := by
  apply Finsupp.lhom_ext'
  intro p
  apply LinearMap.ext_ring
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    Finsupp.lsingle_apply, doldKanHCon_single, doldKanColSignOp_single, mul_one]
  unfold doldKanHConBasis
  cases happ : p.appendLast? with
  | none =>
    have hs : Finsupp.single p ((-1 : ℤ) ^ p.colDeg) =
        ((-1 : ℤ) ^ p.colDeg) • Finsupp.single p 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [map_zero, zero_add, hs, map_smul, doldKanHCon_single]
    simp [doldKanHConBasis, happ]
  | some p' =>
    have hdeg := p.colDeg_of_appendLast? happ
    have hs : Finsupp.single p ((-1 : ℤ) ^ p.colDeg) =
        ((-1 : ℤ) ^ p.colDeg) • Finsupp.single p 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [doldKanColSignOp_single, mul_one, hs, map_smul, doldKanHCon_single]
    simp only [doldKanHConBasis, happ, Finsupp.smul_single, smul_eq_mul, mul_one,
      ← Finsupp.single_add, hdeg, pow_succ]
    have h0 : (-1 : ℤ) ^ p.colDeg * -1 + (-1 : ℤ) ^ p.colDeg = 0 := by ring
    rw [h0, Finsupp.single_zero]

/-- Contracting homotopy modulo `K_h` and vertical operator anticommutation. -/
theorem appendix_a_contracting_homotopy_proved (N h : ℕ) :
    (∀ x : SurjPair N h →₀ ℤ,
      doldKanHor N h (doldKanHCon N h x) + doldKanHCon N h (doldKanHor N h x) - x ∈
        doldKanKhSubmodule N h) ∧
    (doldKanColSignOp N h).comp (doldKanHCon N h) +
      (doldKanHCon N h).comp (doldKanColSignOp N h) = 0 := by
  refine ⟨?_, doldKanColSignOp_anticomm_hCon N h⟩
  intro x
  have hxsum : x = ∑ p ∈ x.support, x p • Finsupp.single p 1 := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hxsum]
  simp only [map_sum, map_smul]
  have hre :
      (∑ p ∈ x.support, x p • doldKanHor N h (doldKanHCon N h (Finsupp.single p 1))) +
        (∑ p ∈ x.support, x p • doldKanHCon N h (doldKanHor N h (Finsupp.single p 1))) -
        (∑ p ∈ x.support, x p • Finsupp.single p 1) =
      ∑ p ∈ x.support, x p •
        (doldKanHor N h (doldKanHCon N h (Finsupp.single p 1)) +
          doldKanHCon N h (doldKanHor N h (Finsupp.single p 1)) - Finsupp.single p 1) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← smul_add, ← smul_sub]
  rw [hre]
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
  by_cases hkh : p.inKh
  · have hsp : Finsupp.single p 1 ∈ doldKanKhSubmodule N h :=
      Submodule.subset_span ⟨p, hkh, rfl⟩
    have h1 := doldKanHCon_eq_zero_of_mem_Kh hsp
    have h2 := doldKanHCon_eq_zero_of_mem_Kh (appendix_a_kh_subcomplex_proved N h _ hsp)
    rw [h1, map_zero, h2, zero_add, zero_sub]
    exact Submodule.neg_mem _ hsp
  · exact hCon_homotopy_basis_mod_Kh p hkh

/-! ### 5. Augmentation `Ψ_h`, `[1]`-Shift Linear Equivalence, and Homology Concentration -/

theorem doldKanPsi_single {N h : ℕ} (p : SurjPair N h) (c : ℤ) :
    doldKanPsi N h (Finsupp.single p c) = if p.colDeg = h then c else 0 := by
  simp [doldKanPsi]

/-- Augmentation `Ψ_h` kills all horizontal boundaries (`Ψ_h ∘ d_hor = 0`). -/
theorem doldKanPsi_comp_doldKanHor (N h : ℕ) :
    (doldKanPsi N h).comp (doldKanHor N h) = 0 := by
  apply Finsupp.lhom_ext'
  intro p
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, doldKanHor_single]
  unfold doldKanHorBasis
  rw [map_sum]
  by_cases hdeg : p.colDeg = h + 1
  · -- `|p.J| = h + 2`, so by fiber counting `∑ (|fiber y| - 1) = 1`, there is a unique fiber of size 2
    have hcardJ : p.J.card = h + 2 := by
      have := p.colDeg_add_one
      omega
    let fib : Fin (h + 1) → Finset (Fin (N + 1)) := fun y => p.J.filter (fun x => p.phi x = y)
    have hfib_pos : ∀ y : Fin (h + 1), 1 ≤ (fib y).card := by
      intro y
      rcases p.surjective_on y with ⟨x, hx, hpx⟩
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hpx⟩⟩
    have hsum_fib : ∑ y : Fin (h + 1), (fib y).card = h + 2 := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := p.phi) (s := p.J) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      rw [← hpart, hcardJ]
    have hsum_excess : ∑ y : Fin (h + 1), ((fib y).card - 1) = 1 := by
      have hadd :
          (∑ y : Fin (h + 1), ((fib y).card - 1)) + (∑ _y : Fin (h + 1), (1 : ℕ)) =
            ∑ y : Fin (h + 1), (fib y).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have := hfib_pos y
        omega
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, hsum_fib] at hadd
      omega
    -- Extract the unique `y₀` with `(fib y₀).card = 2`
    have hex_y₀ : ∃ y₀ : Fin (h + 1), (fib y₀).card = 2 ∧ ∀ y, y ≠ y₀ → (fib y).card = 1 := by
      have hpos_ex : ∃ y₀ ∈ (Finset.univ : Finset (Fin (h + 1))), 0 < (fib y₀).card - 1 := by
        by_contra hall
        push Not at hall
        have hz : ∑ y : Fin (h + 1), ((fib y).card - 1) = 0 :=
          Finset.sum_eq_zero fun y hy => Nat.eq_zero_of_le_zero (hall y hy)
        omega
      rcases hpos_ex with ⟨y₀, _, hy₀⟩
      have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin (h + 1))))
        (f := fun y => (fib y).card - 1) (Finset.mem_univ y₀)
      rw [hsum_excess] at hsplit
      have hrest0 : ∑ y ∈ Finset.univ.erase y₀, ((fib y).card - 1) = 0 := by omega
      have hcard2 : (fib y₀).card = 2 := by omega
      refine ⟨y₀, hcard2, fun y hy => ?_⟩
      have h0 : (fib y).card - 1 = 0 :=
        (Finset.sum_eq_zero_iff.mp hrest0) y (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
      have := hfib_pos y
      omega
    rcases hex_y₀ with ⟨y₀, hcard2, hothers⟩
    rcases Finset.card_eq_two.mp hcard2 with ⟨a, b, hab, hfibeq⟩
    -- Order `{a, b}` as `b₁ < b₂`
    have hord : ∃ b₁ b₂ : Fin (N + 1), b₁ < b₂ ∧ fib y₀ = {b₁, b₂} := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hlt, hfibeq⟩
      · exact ⟨b, a, hgt, by rw [hfibeq, Finset.pair_comm]⟩
    rcases hord with ⟨b₁, b₂, hlt, hfib12⟩
    have hb₁fib : b₁ ∈ fib y₀ := by rw [hfib12]; simp
    have hb₂fib : b₂ ∈ fib y₀ := by rw [hfib12]; simp
    have hb₁J : b₁ ∈ p.J := (Finset.mem_filter.mp hb₁fib).1
    have hb₂J : b₂ ∈ p.J := (Finset.mem_filter.mp hb₂fib).1
    have hphib₁ : p.phi b₁ = y₀ := (Finset.mem_filter.mp hb₁fib).2
    have hphib₂ : p.phi b₂ = y₀ := (Finset.mem_filter.mp hb₂fib).2
    -- `p.delete? x` is `some` iff `x ∈ {b₁, b₂}`
    have hdel_iff : ∀ x ∈ p.J, (p.delete? x).isSome ↔ x = b₁ ∨ x = b₂ := by
      intro x hx
      unfold SurjPair.delete?
      constructor
      · intro hsome
        have hsurj : ∀ y : Fin (h + 1), ∃ z ∈ p.J.erase x, p.phi z = y := by
          by_contra hnot
          rw [dite_eq_right_iff.mpr (fun h => absurd h hnot)] at hsome
          simp at hsome
        rcases hsurj (p.phi x) with ⟨z, hz, hpz⟩
        have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
        have hzfib : z ∈ fib (p.phi x) := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hz, hpz⟩
        have hxfib : x ∈ fib (p.phi x) := Finset.mem_filter.mpr ⟨hx, rfl⟩
        have hge2 : 2 ≤ (fib (p.phi x)).card :=
          Finset.one_lt_card.mpr ⟨z, hzfib, x, hxfib, hzx⟩
        have hpxy₀ : p.phi x = y₀ := by
          by_contra hne
          have := hothers (p.phi x) hne
          omega
        rw [hpxy₀, hfib12] at hxfib
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hxfib
      · intro h12
        have hsurj : ∀ y : Fin (h + 1), ∃ z ∈ p.J.erase x, p.phi z = y := by
          intro y
          by_cases hy : y = y₀
          · subst hy
            rcases h12 with rfl | rfl
            · exact ⟨b₂, Finset.mem_erase.mpr ⟨ne_of_gt hlt, hb₂J⟩, hphib₂⟩
            · exact ⟨b₁, Finset.mem_erase.mpr ⟨ne_of_lt hlt, hb₁J⟩, hphib₁⟩
          · rcases p.surjective_on y with ⟨z, hzJ, hpz⟩
            have hzx : z ≠ x := by
              rintro rfl
              rcases h12 with rfl | rfl
              · exact hy (hpz.symm.trans hphib₁)
              · exact hy (hpz.symm.trans hphib₂)
            exact ⟨z, Finset.mem_erase.mpr ⟨hzx, hzJ⟩, hpz⟩
        dsimp only
        split_ifs
        rfl
    -- Adjacent ranks: `posInFinset p.J b₂ = posInFinset p.J b₁ + 1`
    have hadj : posInFinset p.J b₂ = posInFinset p.J b₁ + 1 := by
      unfold posInFinset
      have hfilt : p.J.filter (· < b₂) = insert b₁ (p.J.filter (· < b₁)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hxJ, hxb₂⟩
          rcases lt_trichotomy x b₁ with hxb₁ | rfl | hb₁x
          · exact Or.inr ⟨hxJ, hxb₁⟩
          · exact Or.inl rfl
          · exfalso
            have hle1 := p.monotone_on b₁ hb₁J x hxJ (le_of_lt hb₁x)
            have hle2 := p.monotone_on x hxJ b₂ hb₂J (le_of_lt hxb₂)
            rw [hphib₁] at hle1
            rw [hphib₂] at hle2
            have hxy₀ : p.phi x = y₀ := le_antisymm hle2 hle1
            have hxfib : x ∈ fib y₀ := Finset.mem_filter.mpr ⟨hxJ, hxy₀⟩
            rw [hfib12] at hxfib
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxfib
            rcases hxfib with rfl | rfl
            · exact lt_irrefl _ hb₁x
            · exact lt_irrefl _ hxb₂
        · rintro (rfl | ⟨hxJ, hxb₁⟩)
          · exact ⟨hb₁J, hlt⟩
          · exact ⟨hxJ, lt_trans hxb₁ hlt⟩
      have hnot : b₁ ∉ p.J.filter (· < b₁) := by simp
      rw [hfilt, Finset.card_insert_of_notMem hnot]
    -- Collapse the sum to `{b₁, b₂}`
    have hsub12 : ({b₁, b₂} : Finset (Fin (N + 1))) ⊆ p.J := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub12]
    · rw [Finset.sum_pair (ne_of_lt hlt)]
      have hsome1 : (p.delete? b₁).isSome := (hdel_iff b₁ hb₁J).mpr (Or.inl rfl)
      have hsome2 : (p.delete? b₂).isSome := (hdel_iff b₂ hb₂J).mpr (Or.inr rfl)
      cases hd1 : p.delete? b₁ with
      | none => rw [hd1] at hsome1; simp at hsome1
      | some q₁ =>
        cases hd2 : p.delete? b₂ with
        | none => rw [hd2] at hsome2; simp at hsome2
        | some q₂ =>
          have hq1deg : q₁.colDeg = h := by
            have := p.colDeg_of_delete? hb₁J hd1; omega
          have hq2deg : q₂.colDeg = h := by
            have := p.colDeg_of_delete? hb₂J hd2; omega
          simp only [doldKanPsi_single, hq1deg, hq2deg, ↓reduceIte, hadj]
          have hexp : p.colDeg + (posInFinset p.J b₁ + 1) = (p.colDeg + posInFinset p.J b₁) + 1 :=
            by omega
          rw [hexp, pow_succ]
          ring
    · intro x hx hxnot
      have hnone : p.delete? x = none := by
        cases hd : p.delete? x with
        | none => rfl
        | some _ =>
          exfalso
          have h12 := (hdel_iff x hx).mp (by simp [hd])
          apply hxnot
          simpa only [Finset.mem_insert, Finset.mem_singleton] using h12
      simp [hnone]
  · refine Finset.sum_eq_zero fun b hb => ?_
    cases hd : p.delete? b with
    | none => simp
    | some p' =>
      have hne : p'.colDeg ≠ h := by
        have := p.colDeg_of_delete? hb hd
        omega
      simp [doldKanPsi_single, hne]

/-- Column degree of `doldKanSurvivingPair N h hN` equals `h`. -/
theorem doldKanSurvivingPair_colDeg (N h : ℕ) (hN : h ≤ N) :
    (doldKanSurvivingPair N h hN).colDeg = h := by
  have hcard : (doldKanSurvivingPair N h hN).J.card = h + 1 := by
    have hbij :
        (doldKanSurvivingPair N h hN).J.card = (Finset.univ : Finset (Fin (h + 1))).card := by
      refine Finset.card_bij (fun x _ => ⟨x.val - (N - h), by omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x hx y hy heq
        have hx' : N - h ≤ x.val := (Finset.mem_filter.mp hx).2
        have hy' : N - h ≤ y.val := (Finset.mem_filter.mp hy).2
        have hv := congrArg Fin.val heq
        dsimp at hv
        exact Fin.ext (by omega)
      · intro k _
        refine ⟨⟨N - h + k.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩
    rw [hbij, Finset.card_fin]
  unfold SurjPair.colDeg
  rw [hcard]
  omega

theorem doldKanPsi_survivingPair (N h : ℕ) (hN : h ≤ N) :
    doldKanPsi N h (Finsupp.single (doldKanSurvivingPair N h hN) 1) = 1 := by
  simp [doldKanPsi_single, doldKanSurvivingPair_colDeg N h hN]

/-- Base case `h = 0`: every `p : SurjPair N 0` with `p.inKh` is the singleton `{N}`. -/
theorem inKh_zero_eq_survivingPair (N : ℕ) (p : SurjPair N 0) (hp : p.inKh) :
    p = doldKanSurvivingPair N 0 (Nat.zero_le N) := by
  apply SurjPair.ext_on_J
  · ext x
    simp only [doldKanSurvivingPair, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero]
    constructor
    · intro hx
      have hphi0 : p.phi x = Fin.last 0 := Fin.ext (by omega)
      have hxN := hp.2 x hx hphi0
      subst hxN
      simp
    · intro hge
      have hxN : x = Fin.last N := Fin.ext (by have := x.isLt; simp; omega)
      subst hxN
      exact hp.1
  · intro x _
    exact Fin.ext (by omega)

/-! ### 6. Inductive `[1]`-Shift Linear Equivalence `K_{h+1}(N + 1) ≃ C(N, h)` -/

/-- Lift a pair `q : SurjPair N h` to a pair in `K_{h+1} ⊆ SurjPair (N + 1) (h + 1)` by
adjoining `Fin.last (N + 1)` with label `Fin.last (h + 1)`. -/
def liftSurjPair {N h : ℕ} (q : SurjPair N h) : SurjPair (N + 1) (h + 1) where
  J := insert (Fin.last (N + 1)) (q.J.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩)
  nonempty := Finset.insert_nonempty _ _
  phi x :=
    if hx : x = Fin.last (N + 1) then
      Fin.last (h + 1)
    else if x.castPred hx ∈ q.J then
      Fin.castSucc (q.phi (x.castPred hx))
    else 0
  phi_outside x hx := by
    have hxN : x ≠ Fin.last (N + 1) := fun h' => hx (h' ▸ Finset.mem_insert_self _ _)
    have hxq : x.castPred hxN ∉ q.J := by
      intro hm
      apply hx
      refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x.castPred hxN, hm, ?_⟩)
      exact Fin.castSucc_castPred x hxN
    simp [hxN, hxq]
  monotone_on a ha b hb hab := by
    by_cases hbN : b = Fin.last (N + 1)
    · subst hbN
      simp only [↓reduceDIte]
      exact Fin.le_last _
    · have haN : a ≠ Fin.last (N + 1) := by
        rintro rfl
        exact hbN (le_antisymm (Fin.le_last b) hab)
      have haq : a.castPred haN ∈ q.J := by
        have hm := (Finset.mem_insert.mp ha).resolve_left haN
        rcases Finset.mem_map.mp hm with ⟨y, hy, hyEq⟩
        have : a.castPred haN = y := by
          apply Fin.castSucc_injective
          simpa using hyEq.symm
        exact this ▸ hy
      have hbq : b.castPred hbN ∈ q.J := by
        have hm := (Finset.mem_insert.mp hb).resolve_left hbN
        rcases Finset.mem_map.mp hm with ⟨y, hy, hyEq⟩
        have : b.castPred hbN = y := by
          apply Fin.castSucc_injective
          simpa using hyEq.symm
        exact this ▸ hy
      simp only [haN, hbN, haq, hbq, ↓reduceDIte, ↓reduceIte]
      exact Fin.castSucc_le_castSucc_iff.mpr
        (q.monotone_on _ haq _ hbq (by rw [Fin.le_def]; simpa using hab))
  surjective_on y := by
    by_cases hy : y = Fin.last (h + 1)
    · subst hy
      exact ⟨Fin.last (N + 1), Finset.mem_insert_self _ _, by simp⟩
    · rcases q.surjective_on (y.castPred hy) with ⟨x, hxJ, hqx⟩
      refine ⟨Fin.castSucc x, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hxJ, rfl⟩), ?_⟩
      have hxN : Fin.castSucc x ≠ Fin.last (N + 1) := Fin.castSucc_ne_last x
      simp only [hxN, ↓reduceDIte, Fin.castPred_castSucc, hxJ, ↓reduceIte, hqx,
        Fin.castSucc_castPred]

theorem liftSurjPair_inKh {N h : ℕ} (q : SurjPair N h) : (liftSurjPair q).inKh := by
  refine ⟨Finset.mem_insert_self _ _, fun x hx hpx => ?_⟩
  by_contra hxN
  have hxq : x.castPred hxN ∈ q.J := by
    have hm := (Finset.mem_insert.mp hx).resolve_left hxN
    rcases Finset.mem_map.mp hm with ⟨y, hy, hyEq⟩
    have : x.castPred hxN = y := by
      apply Fin.castSucc_injective
      simpa using hyEq.symm
    exact this ▸ hy
  simp only [liftSurjPair, hxN, ↓reduceDIte, hxq, ↓reduceIte] at hpx
  exact Fin.castSucc_ne_last _ hpx

theorem liftSurjPair_colDeg {N h : ℕ} (q : SurjPair N h) :
    (liftSurjPair q).colDeg = q.colDeg + 1 := by
  have hnot : Fin.last (N + 1) ∉ q.J.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro x _
    exact Fin.castSucc_ne_last x
  have h1 := q.colDeg_add_one
  have h2 := (liftSurjPair q).colDeg_add_one
  have hJ : (liftSurjPair q).J =
      insert (Fin.last (N + 1)) (q.J.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩) := rfl
  rw [hJ, Finset.card_insert_of_notMem hnot, Finset.card_map] at h2
  omega

/-- Drop the unique top element `Fin.last (N + 1)` from `p ∈ K_{h+1}` to obtain `SurjPair N h`. -/
def dropSurjPair {N h : ℕ} (p : SurjPair (N + 1) (h + 1)) (hp : p.inKh) : SurjPair N h where
  J := Finset.univ.filter (fun x : Fin (N + 1) => Fin.castSucc x ∈ p.J)
  nonempty := by
    rcases p.surjective_on 0 with ⟨x, hxJ, hpx⟩
    have hxN : x ≠ Fin.last (N + 1) := by
      rintro rfl
      have htop := p.phi_last_eq_top hp.1
      rw [hpx] at htop
      have hv := congrArg Fin.val htop
      simp at hv
    refine ⟨x.castPred hxN, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rwa [Fin.castSucc_castPred]
  phi x :=
    if hx : Fin.castSucc x ∈ p.J then
      (p.phi (Fin.castSucc x)).castPred (by
        intro htop
        exact Fin.castSucc_ne_last x (hp.2 (Fin.castSucc x) hx htop))
    else 0
  phi_outside x hx := by
    have hnot : Fin.castSucc x ∉ p.J := fun hm => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    simp [hnot]
  monotone_on a ha b hb hab := by
    have ha' : Fin.castSucc a ∈ p.J := (Finset.mem_filter.mp ha).2
    have hb' : Fin.castSucc b ∈ p.J := (Finset.mem_filter.mp hb).2
    simp only [ha', hb', ↓reduceDIte]
    have hle := p.monotone_on _ ha' _ hb' (Fin.castSucc_le_castSucc_iff.mpr hab)
    rw [Fin.le_def]
    simpa using hle
  surjective_on y := by
    rcases p.surjective_on (Fin.castSucc y) with ⟨x, hxJ, hpx⟩
    have hxN : x ≠ Fin.last (N + 1) := by
      rintro rfl
      have htop := p.phi_last_eq_top hp.1
      rw [hpx] at htop
      exact Fin.castSucc_ne_last y htop
    have hcast : Fin.castSucc (x.castPred hxN) = x := Fin.castSucc_castPred x hxN
    refine ⟨x.castPred hxN, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast.symm ▸ hxJ⟩, ?_⟩
    have hmem : Fin.castSucc (x.castPred hxN) ∈ p.J := hcast.symm ▸ hxJ
    simp only [hmem, ↓reduceDIte]
    apply Fin.castSucc_injective
    rw [Fin.castSucc_castPred, hcast, hpx]

theorem liftSurjPair_dropSurjPair {N h : ℕ} (p : SurjPair (N + 1) (h + 1)) (hp : p.inKh) :
    liftSurjPair (dropSurjPair p hp) = p := by
  apply SurjPair.ext_on_J
  · ext x
    simp only [liftSurjPair, dropSurjPair, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    by_cases hxN : x = Fin.last (N + 1)
    · subst hxN; simp [hp.1]
    · constructor
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact absurd rfl hxN
        · exact hy
      · intro hxJ
        exact Or.inr ⟨x.castPred hxN, by rwa [Fin.castSucc_castPred], Fin.castSucc_castPred x hxN⟩
  · intro x hx
    by_cases hxN : x = Fin.last (N + 1)
    · subst hxN
      simp [liftSurjPair, p.phi_last_eq_top hp.1]
    · have hcast : Fin.castSucc (x.castPred hxN) = x := Fin.castSucc_castPred x hxN
      have hxp : x ∈ p.J := by
        simp only [liftSurjPair, dropSurjPair, Finset.mem_insert, Finset.mem_map,
          Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
        rcases hx with rfl | ⟨y, hy, rfl⟩
        · exact absurd rfl hxN
        · exact hy
      have hmem : x.castPred hxN ∈ (dropSurjPair p hp).J :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast.symm ▸ hxp⟩
      simp only [liftSurjPair, hxN, ↓reduceDIte, hmem, ↓reduceIte]
      simp only [dropSurjPair, hcast, hxp, ↓reduceDIte, Fin.castSucc_castPred]

theorem dropSurjPair_liftSurjPair {N h : ℕ} (q : SurjPair N h) :
    dropSurjPair (liftSurjPair q) (liftSurjPair_inKh q) = q := by
  apply SurjPair.ext_on_J
  · ext x
    simp only [dropSurjPair, liftSurjPair, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (heq | ⟨y, hy, hyEq⟩)
      · exact absurd heq (Fin.castSucc_ne_last x)
      · exact (Fin.castSucc_injective _ hyEq) ▸ hy
    · intro hxJ
      exact Or.inr ⟨x, hxJ, rfl⟩
  · intro x hx
    have hxmem : Fin.castSucc x ∈ (liftSurjPair q).J := (Finset.mem_filter.mp hx).2
    have hxq : x ∈ q.J := by
      simp only [liftSurjPair, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk] at hxmem
      rcases hxmem with heq | ⟨y, hy, hyEq⟩
      · exact absurd heq (Fin.castSucc_ne_last x)
      · exact (Fin.castSucc_injective _ hyEq) ▸ hy
    simp only [dropSurjPair, hxmem, ↓reduceDIte]
    apply Fin.castSucc_injective
    rw [Fin.castSucc_castPred]
    have hxN : Fin.castSucc x ≠ Fin.last (N + 1) := Fin.castSucc_ne_last x
    simp only [liftSurjPair, hxN, ↓reduceDIte, Fin.castPred_castSucc, hxq, ↓reduceIte]

theorem liftSurjPair_survivingPair (N h : ℕ) (hN : h ≤ N) :
    liftSurjPair (doldKanSurvivingPair N h hN) =
      doldKanSurvivingPair (N + 1) (h + 1) (Nat.succ_le_succ hN) := by
  apply SurjPair.ext_on_J
  · ext x
    simp only [liftSurjPair, doldKanSurvivingPair, Finset.mem_insert, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    by_cases hxN : x = Fin.last (N + 1)
    · subst hxN; simp; omega
    · constructor
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact absurd rfl hxN
        · simp only [Fin.val_castSucc]
          omega
      · intro hge
        refine Or.inr ⟨x.castPred hxN, ?_, Fin.castSucc_castPred x hxN⟩
        simp only [Fin.coe_castPred]
        omega
  · intro x hx
    by_cases hxN : x = Fin.last (N + 1)
    · subst hxN
      simp only [liftSurjPair, ↓reduceDIte, doldKanSurvivingPair]
      have hge : N + 1 - (h + 1) ≤ (Fin.last (N + 1)).val := by simp; omega
      simp only [hge, ↓reduceDIte]
      ext; simp; omega
    · have hxq : x.castPred hxN ∈ (doldKanSurvivingPair N h hN).J := by
        simp only [liftSurjPair, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk] at hx
        rcases hx with rfl | ⟨y, hy, rfl⟩
        · exact absurd rfl hxN
        · simpa using hy
      have hge : N - h ≤ (x.castPred hxN).val := (Finset.mem_filter.mp hxq).2
      have hge' : N + 1 - (h + 1) ≤ x.val := by
        simp only [Fin.coe_castPred] at hge
        omega
      simp only [liftSurjPair, hxN, ↓reduceDIte, hxq, ↓reduceIte]
      simp only [doldKanSurvivingPair, hge, hge', ↓reduceDIte]
      ext
      simp only [Fin.val_castSucc, Fin.coe_castPred]
      omega

/-- Linear lift `khLift : (SurjPair N h →₀ ℤ) →ₗ[ℤ] (SurjPair (N + 1) (h + 1) →₀ ℤ)`. -/
def khLift (N h : ℕ) : (SurjPair N h →₀ ℤ) →ₗ[ℤ] (SurjPair (N + 1) (h + 1) →₀ ℤ) :=
  Finsupp.lsum ℤ (fun q =>
    { toFun := fun c => Finsupp.single (liftSurjPair q) c
      map_add' := fun c₁ c₂ => Finsupp.single_add _ c₁ c₂
      map_smul' := fun r c => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact (Finsupp.smul_single r (liftSurjPair q) c).symm })

/-- Linear drop `khDrop : (SurjPair (N + 1) (h + 1) →₀ ℤ) →ₗ[ℤ] (SurjPair N h →₀ ℤ)`. -/
def khDrop (N h : ℕ) : (SurjPair (N + 1) (h + 1) →₀ ℤ) →ₗ[ℤ] (SurjPair N h →₀ ℤ) :=
  Finsupp.lsum ℤ (fun p =>
    { toFun := fun c =>
        if hp : p.inKh then Finsupp.single (dropSurjPair p hp) c else 0
      map_add' := fun c₁ c₂ => by
        by_cases hp : p.inKh
        · simp [hp, Finsupp.single_add]
        · simp [hp]
      map_smul' := fun r c => by
        by_cases hp : p.inKh
        · simp only [hp, ↓reduceDIte, RingHom.id_apply, smul_eq_mul]
          exact (Finsupp.smul_single r (dropSurjPair p hp) c).symm
        · simp [hp] })

theorem khLift_single {N h : ℕ} (q : SurjPair N h) (c : ℤ) :
    khLift N h (Finsupp.single q c) = Finsupp.single (liftSurjPair q) c := by
  simp [khLift]

theorem khDrop_single_of_inKh {N h : ℕ} (p : SurjPair (N + 1) (h + 1)) (hp : p.inKh) (c : ℤ) :
    khDrop N h (Finsupp.single p c) = Finsupp.single (dropSurjPair p hp) c := by
  simp [khDrop, hp]

theorem khLift_khDrop_of_mem_Kh {N h : ℕ} {w : SurjPair (N + 1) (h + 1) →₀ ℤ}
    (hw : w ∈ doldKanKhSubmodule (N + 1) (h + 1)) :
    khLift N h (khDrop N h w) = w := by
  rw [mem_doldKanKhSubmodule_iff] at hw
  conv_rhs => rw [← Finsupp.sum_single w]
  conv_lhs => rw [← Finsupp.sum_single w]
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hkh := hw p (Finsupp.mem_support_iff.mp hp)
  rw [khDrop_single_of_inKh p hkh, khLift_single, liftSurjPair_dropSurjPair p hkh]

theorem khDrop_khLift (N h : ℕ) (u : SurjPair N h →₀ ℤ) :
    khDrop N h (khLift N h u) = u := by
  conv_rhs => rw [← Finsupp.sum_single u]
  conv_lhs => rw [← Finsupp.sum_single u]
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [khLift_single, khDrop_single_of_inKh _ (liftSurjPair_inKh q), dropSurjPair_liftSurjPair]

theorem doldKanPsi_khLift (N h : ℕ) (u : SurjPair N h →₀ ℤ) :
    doldKanPsi (N + 1) (h + 1) (khLift N h u) = doldKanPsi N h u := by
  conv_rhs => rw [← Finsupp.sum_single u]
  conv_lhs => rw [← Finsupp.sum_single u]
  rw [Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [khLift_single, doldKanPsi_single, doldKanPsi_single, liftSurjPair_colDeg]
  by_cases hdeg : q.colDeg = h
  · simp [hdeg]
  · have hdeg' : q.colDeg + 1 ≠ h + 1 := by omega
    simp only [hdeg, hdeg', ↓reduceIte]

/-- Exact `[1]`-shift differential comparison:
`d_hor (khLift u) = - khLift (d_hor u)` (top deletion is `0`, earlier ranks are preserved,
and `colDeg` increases by `1`, giving an exact minus sign). -/
theorem doldKanHor_khLift (N h : ℕ) (u : SurjPair N h →₀ ℤ) :
    doldKanHor (N + 1) (h + 1) (khLift N h u) = -khLift N h (doldKanHor N h u) := by
  conv_rhs => rw [← Finsupp.sum_single u]
  conv_lhs => rw [← Finsupp.sum_single u]
  rw [Finsupp.sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hs : Finsupp.single q (u q) = u q • Finsupp.single q 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, map_smul, map_smul, map_smul, ← smul_neg]
  congr 1
  rw [khLift_single, doldKanHor_single, doldKanHor_single]
  unfold doldKanHorBasis
  rw [map_sum, ← Finset.sum_neg_distrib]
  -- Split `Fin.last (N + 1)` from `(liftSurjPair q).J`
  have hnot : Fin.last (N + 1) ∉ q.J.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro x _
    exact Fin.castSucc_ne_last x
  change (∑ b ∈ insert (Fin.last (N + 1)) (q.J.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩), _) = _
  rw [Finset.sum_insert hnot]
  -- Top deletion loses label `Fin.last (h + 1)`, so it is `0`
  have htop_none : (liftSurjPair q).delete? (Fin.last (N + 1)) = none := by
    dsimp only [SurjPair.delete?]
    rw [dite_eq_right_iff]
    intro hsurj
    exfalso
    rcases hsurj (Fin.last (h + 1)) with ⟨x, hx, hpx⟩
    have hxne : x ≠ Fin.last (N + 1) := (Finset.mem_erase.mp hx).1
    have hxin : x ∈ (liftSurjPair q).J := Finset.mem_of_mem_erase hx
    exact hxne ((liftSurjPair_inKh q).2 x hxin hpx)
  rw [htop_none, zero_add, Finset.sum_map]
  refine Finset.sum_congr rfl fun b hb => ?_
  dsimp only [Function.Embedding.coeFn_mk]
  -- Earlier deletion `Fin.castSucc b` commutes with `liftSurjPair` and preserves rank
  have hpos :
      posInFinset (liftSurjPair q).J (Fin.castSucc b) = posInFinset q.J b := by
    change posInFinset (insert (Fin.last (N + 1)) (q.J.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩))
        (Fin.castSucc b) = posInFinset q.J b
    rw [posInFinset_insert_last_of_lt (lt_of_le_of_ne (Fin.le_last _) (Fin.castSucc_ne_last b))]
    unfold posInFinset
    have hfilt :
        (q.J.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩).filter (· < Fin.castSucc b) =
          (q.J.filter (· < b)).map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hlt⟩
        exact ⟨y, ⟨hy, Fin.castSucc_lt_castSucc_iff.mp hlt⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, Fin.castSucc_lt_castSucc_iff.mpr hlt⟩
    rw [hfilt, Finset.card_map]
  cases hdb : q.delete? b with
  | none =>
    have hnone' : (liftSurjPair q).delete? (Fin.castSucc b) = none := by
      cases hd' : (liftSurjPair q).delete? (Fin.castSucc b) with
      | none => rfl
      | some p' =>
        exfalso
        have ⟨hJp', hphip'⟩ := ((liftSurjPair q).delete?_eq_some_iff p' (Fin.castSucc b)).mp hd'
        have hsurj : ∀ y : Fin (h + 1), ∃ x ∈ q.J.erase b, q.phi x = y := by
          intro y
          rcases p'.surjective_on (Fin.castSucc y) with ⟨z, hzp', hp'z⟩
          have hz_er : z ∈ (liftSurjPair q).J.erase (Fin.castSucc b) := hJp' ▸ hzp'
          have hzb : z ≠ Fin.castSucc b := (Finset.mem_erase.mp hz_er).1
          have hzJ : z ∈ (liftSurjPair q).J := Finset.mem_of_mem_erase hz_er
          have hzN : z ≠ Fin.last (N + 1) := by
            rintro rfl
            have h1 := hphip' (Fin.last (N + 1)) hzp'
            rw [hp'z] at h1
            have htop : (liftSurjPair q).phi (Fin.last (N + 1)) = Fin.last (h + 1) := by
              simp [liftSurjPair]
            rw [htop] at h1
            exact Fin.castSucc_ne_last y h1
          have hzq : z.castPred hzN ∈ q.J := by
            have hm := (Finset.mem_insert.mp hzJ).resolve_left hzN
            rcases Finset.mem_map.mp hm with ⟨w, hw, hwEq⟩
            have : z.castPred hzN = w := by
              apply Fin.castSucc_injective
              simpa using hwEq.symm
            exact this ▸ hw
          have hne_b : z.castPred hzN ≠ b := by
            intro heq
            apply hzb
            rw [← heq, Fin.castSucc_castPred]
          refine ⟨z.castPred hzN, Finset.mem_erase.mpr ⟨hne_b, hzq⟩, ?_⟩
          have h1 := hphip' z hzp'
          rw [hp'z] at h1
          simp only [liftSurjPair, hzN, ↓reduceDIte, hzq, ↓reduceIte] at h1
          exact (Fin.castSucc_injective _ h1).symm
        dsimp only [SurjPair.delete?] at hdb
        split_ifs at hdb
    rw [hnone']
    simp
  | some q' =>
    have ⟨hJq', hphiq'⟩ := (q.delete?_eq_some_iff q' b).mp hdb
    have hd' : (liftSurjPair q).delete? (Fin.castSucc b) = some (liftSurjPair q') := by
      rw [(liftSurjPair q).delete?_eq_some_iff]
      refine ⟨?_, ?_⟩
      · ext x
        simp only [liftSurjPair, Finset.mem_insert, Finset.mem_map, Finset.mem_erase,
          Function.Embedding.coeFn_mk, hJq']
        by_cases hxN : x = Fin.last (N + 1)
        · subst hxN; simp [(Fin.castSucc_ne_last b).symm]
        · constructor
          · rintro (rfl | ⟨y, ⟨hyb, hyJ⟩, rfl⟩)
            · exact absurd rfl hxN
            · exact ⟨fun h => hyb (Fin.castSucc_injective _ h), Or.inr ⟨y, hyJ, rfl⟩⟩
          · rintro ⟨hxb, rfl | ⟨y, hyJ, rfl⟩⟩
            · exact absurd rfl hxN
            · exact Or.inr ⟨y, ⟨fun h => hxb (congrArg Fin.castSucc h), hyJ⟩, rfl⟩
      · intro x hxq'
        by_cases hxN : x = Fin.last (N + 1)
        · subst hxN; simp [liftSurjPair]
        · have hmemq' : x.castPred hxN ∈ q'.J := by
            have hm := (Finset.mem_insert.mp hxq').resolve_left hxN
            rcases Finset.mem_map.mp hm with ⟨y, hy, hyEq⟩
            have : x.castPred hxN = y := by
              apply Fin.castSucc_injective
              simpa using hyEq.symm
            exact this ▸ hy
          have hmemq : x.castPred hxN ∈ q.J := Finset.mem_of_mem_erase (hJq' ▸ hmemq')
          simp only [liftSurjPair, hxN, ↓reduceDIte, hmemq', hmemq, ↓reduceIte]
          rw [hphiq' _ hmemq']
    rw [hd']
    dsimp only
    rw [khLift_single, liftSurjPair_colDeg, hpos, ← Finsupp.single_neg]
    congr 1
    have hexp : q.colDeg + 1 + posInFinset q.J b = (q.colDeg + posInFinset q.J b) + 1 := by omega
    rw [hexp, pow_succ]
    ring

/-- `doldKanColSignOp` anticommutes with `doldKanHor`. -/
theorem doldKanColSignOp_anticomm_doldKanHor (N h : ℕ) :
    (doldKanColSignOp N h).comp (doldKanHor N h) +
      (doldKanHor N h).comp (doldKanColSignOp N h) = 0 := by
  apply Finsupp.lhom_ext'
  intro p
  apply LinearMap.ext_ring
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    Finsupp.lsingle_apply, doldKanHor_single, doldKanColSignOp_single, mul_one]
  have hs : Finsupp.single p ((-1 : ℤ) ^ p.colDeg) =
      ((-1 : ℤ) ^ p.colDeg) • Finsupp.single p 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, doldKanHor_single]
  unfold doldKanHorBasis
  rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b hb => ?_
  cases hd : p.delete? b with
  | none => simp
  | some p' =>
    dsimp only
    have hdeg := p.colDeg_of_delete? hb hd
    rw [doldKanColSignOp_single, Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add]
    have h0 :
        (-1 : ℤ) ^ p'.colDeg * (-1 : ℤ) ^ (p.colDeg + posInFinset p.J b) +
          (-1 : ℤ) ^ p.colDeg * (-1 : ℤ) ^ (p.colDeg + posInFinset p.J b) = 0 := by
      have hp : p.colDeg = p'.colDeg + 1 := hdeg.symm
      rw [hp, pow_succ]
      ring
    rw [h0, Finsupp.single_zero]

/-- `doldKanColSignOp` anticommutes with `khLift`. -/
theorem doldKanColSignOp_khLift (N h : ℕ) (u : SurjPair N h →₀ ℤ) :
    doldKanColSignOp (N + 1) (h + 1) (khLift N h u) =
      -khLift N h (doldKanColSignOp N h u) := by
  conv_lhs => rw [← Finsupp.sum_single u]
  conv_rhs => rw [← Finsupp.sum_single u]
  rw [Finsupp.sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [khLift_single, doldKanColSignOp_single, doldKanColSignOp_single, khLift_single,
    liftSurjPair_colDeg, ← Finsupp.single_neg]
  congr 1
  rw [pow_succ]
  ring

/-- `doldKanPsi` vanishes on the image of `doldKanHCon` (since `colDeg` increases to `≥ h + 1`). -/
theorem doldKanPsi_comp_doldKanHCon (N h : ℕ) :
    (doldKanPsi N h).comp (doldKanHCon N h) = 0 := by
  apply Finsupp.lhom_ext'
  intro p
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, doldKanHCon_single]
  unfold doldKanHConBasis
  cases happ : p.appendLast? with
  | none => simp
  | some p' =>
    have hdeg := p.colDeg_of_appendLast? happ
    have hge := p.card_J_ge
    have hp1 := p.colDeg_add_one
    have hne : p'.colDeg ≠ h := by omega
    simp [doldKanPsi_single, hne]

/-- The surviving pair `doldKanSurvivingPair N h hN` is a `d_hor`-cycle. -/
theorem doldKanHor_survivingPair (N h : ℕ) (hN : h ≤ N) :
    doldKanHor N h (Finsupp.single (doldKanSurvivingPair N h hN) 1) = 0 := by
  rw [doldKanHor_single]
  unfold doldKanHorBasis
  refine Finset.sum_eq_zero fun b hb => ?_
  have hnone : (doldKanSurvivingPair N h hN).delete? b = none := by
    dsimp only [SurjPair.delete?]
    rw [dite_eq_right_iff]
    intro hsurj
    exfalso
    have hbge : N - h ≤ b.val := (Finset.mem_filter.mp hb).2
    rcases hsurj ((doldKanSurvivingPair N h hN).phi b) with ⟨x, hx, hpx⟩
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxJ : x ∈ (doldKanSurvivingPair N h hN).J := Finset.mem_of_mem_erase hx
    have hxge : N - h ≤ x.val := (Finset.mem_filter.mp hxJ).2
    simp only [doldKanSurvivingPair, hxge, hbge, ↓reduceDIte, Fin.mk.injEq] at hpx
    exact hxb (Fin.ext (by omega))
  rw [hnone]

/-- Inductive `[1]`-shift linear equivalence `K_{h+1}(N + 1) ≃ₗ[ℤ] C(N, h)`. -/
theorem appendix_a_kh_shift_equiv_proved (N h : ℕ) :
    ∃ e : doldKanKhSubmodule (N + 1) (h + 1) ≃ₗ[ℤ] (SurjPair N h →₀ ℤ),
      (∀ (x : doldKanKhSubmodule (N + 1) (h + 1))
        (hx : doldKanHor (N + 1) (h + 1) x.val ∈ doldKanKhSubmodule (N + 1) (h + 1)),
        e ⟨doldKanHor (N + 1) (h + 1) x.val, hx⟩ = -(doldKanHor N h (e x))) ∧
      (∀ x : doldKanKhSubmodule (N + 1) (h + 1),
        doldKanPsi (N + 1) (h + 1) x.val = doldKanPsi N h (e x)) := by
  have hlift_mem : ∀ u : SurjPair N h →₀ ℤ, khLift N h u ∈ doldKanKhSubmodule (N + 1) (h + 1) := by
    intro u
    rw [← Finsupp.sum_single u, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [khLift_single]
    have hs : Finsupp.single (liftSurjPair q) (u q) = u q • Finsupp.single (liftSurjPair q) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨liftSurjPair q, liftSurjPair_inKh q, rfl⟩)
  let e : doldKanKhSubmodule (N + 1) (h + 1) ≃ₗ[ℤ] (SurjPair N h →₀ ℤ) :=
    LinearEquiv.ofLinearMap
      ((khDrop N h).comp (doldKanKhSubmodule (N + 1) (h + 1)).subtype)
      ((khLift N h).codRestrict (doldKanKhSubmodule (N + 1) (h + 1)) hlift_mem)
      (by ext u; simp [khDrop_khLift])
      (by ext x; exact congrArg (fun v : SurjPair (N + 1) (h + 1) →₀ ℤ => v _)
            (khLift_khDrop_of_mem_Kh x.property))
  refine ⟨e, ?_, ?_⟩
  · intro x hx
    change khDrop N h (doldKanHor (N + 1) (h + 1) x.val) = -(doldKanHor N h (khDrop N h x.val))
    have hshift := doldKanHor_khLift N h (khDrop N h x.val)
    rw [khLift_khDrop_of_mem_Kh x.property] at hshift
    have hdrop := congrArg (khDrop N h) hshift
    rw [map_neg, khDrop_khLift] at hdrop
    exact hdrop
  · intro x
    change doldKanPsi (N + 1) (h + 1) x.val = doldKanPsi N h (khDrop N h x.val)
    rw [← doldKanPsi_khLift N h (khDrop N h x.val), khLift_khDrop_of_mem_Kh x.property]

/-- Retraction `r_h(x) = x - d_hor (h_con x) - h_con (d_hor x)` landing inside `K_h`. -/
def khRetract (N h : ℕ) : (SurjPair N h →₀ ℤ) →ₗ[ℤ] (SurjPair N h →₀ ℤ) :=
  LinearMap.id - (doldKanHor N h).comp (doldKanHCon N h) -
    (doldKanHCon N h).comp (doldKanHor N h)

theorem khRetract_mem_Kh (N h : ℕ) (x : SurjPair N h →₀ ℤ) :
    khRetract N h x ∈ doldKanKhSubmodule N h := by
  have hhom := (appendix_a_contracting_homotopy_proved N h).1 x
  have hneg := Submodule.neg_mem _ hhom
  have heq : khRetract N h x =
      -(doldKanHor N h (doldKanHCon N h x) + doldKanHCon N h (doldKanHor N h x) - x) := by
    simp only [khRetract, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    abel
  rwa [heq]

theorem khRetract_comm_doldKanHor (N h : ℕ) (x : SurjPair N h →₀ ℤ) :
    doldKanHor N h (khRetract N h x) = khRetract N h (doldKanHor N h x) := by
  simp only [khRetract, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
  have hsq1 : doldKanHor N h (doldKanHor N h (doldKanHCon N h x)) = 0 := by
    have := congrArg (fun f => f (doldKanHCon N h x)) (appendix_a_dhor_sq_zero_proved N h)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using this
  have hsq2 : doldKanHor N h (doldKanHor N h x) = 0 := by
    have := congrArg (fun f => f x) (appendix_a_dhor_sq_zero_proved N h)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using this
  rw [hsq1, hsq2, map_zero, sub_zero, sub_zero]

theorem doldKanPsi_khRetract (N h : ℕ) (x : SurjPair N h →₀ ℤ) :
    doldKanPsi N h (khRetract N h x) = doldKanPsi N h x := by
  simp only [khRetract, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
  have h1 : doldKanPsi N h (doldKanHor N h (doldKanHCon N h x)) = 0 := by
    have := congrArg (fun f => f (doldKanHCon N h x)) (doldKanPsi_comp_doldKanHor N h)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using this
  have h2 : doldKanPsi N h (doldKanHCon N h (doldKanHor N h x)) = 0 := by
    have := congrArg (fun f => f (doldKanHor N h x)) (doldKanPsi_comp_doldKanHCon N h)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using this
  rw [h1, h2, sub_zero, sub_zero]

theorem khRetract_comm_colSignOp (N h : ℕ) (x : SurjPair N h →₀ ℤ) :
    doldKanColSignOp N h (khRetract N h x) = khRetract N h (doldKanColSignOp N h x) := by
  have hdh : ∀ y, doldKanColSignOp N h (doldKanHor N h y) =
      -doldKanHor N h (doldKanColSignOp N h y) := by
    intro y
    have h0 := congrArg (fun f => f y) (doldKanColSignOp_anticomm_doldKanHor N h)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hhc : ∀ y, doldKanColSignOp N h (doldKanHCon N h y) =
      -doldKanHCon N h (doldKanColSignOp N h y) := by
    intro y
    have h0 := congrArg (fun f => f y) (doldKanColSignOp_anticomm_hCon N h)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h0
    exact eq_neg_of_add_eq_zero_left h0
  simp only [khRetract, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
    hdh, hhc, map_neg, neg_neg]

/-- Inductive total contracting homotopy `H_total` on `SurjPair N h →₀ ℤ`:
`H_total N 0 = h_con`, `H_total (N + 1) (h + 1) = h_con - khLift ∘ H_total N h ∘ khDrop ∘ r_{h+1}`. -/
def doldKanHTotal : (h N : ℕ) → (SurjPair N h →₀ ℤ) →ₗ[ℤ] (SurjPair N h →₀ ℤ)
  | 0, N => doldKanHCon N 0
  | _ + 1, 0 => 0
  | h + 1, N + 1 =>
      doldKanHCon (N + 1) (h + 1) -
        ((khLift N h).comp ((doldKanHTotal h N).comp ((khDrop N h).comp (khRetract (N + 1) (h + 1)))))

/-- Verification of both the total chain homotopy identity and `colSignOp` anticommutation
for `doldKanHTotal` by induction on `h`. -/
theorem doldKanHTotal_spec :
    ∀ (h N : ℕ) (hN : h ≤ N),
      (∀ x : SurjPair N h →₀ ℤ,
        doldKanHor N h (doldKanHTotal h N x) + doldKanHTotal h N (doldKanHor N h x) =
          x - doldKanPsi N h x • Finsupp.single (doldKanSurvivingPair N h hN) 1) ∧
      (doldKanColSignOp N h).comp (doldKanHTotal h N) +
        (doldKanHTotal h N).comp (doldKanColSignOp N h) = 0
  | 0, N, hN => by
    refine ⟨fun x => ?_, doldKanColSignOp_anticomm_hCon N 0⟩
    have hrKh : khRetract N 0 x ∈ doldKanKhSubmodule N 0 := khRetract_mem_Kh N 0 x
    let s₀ := doldKanSurvivingPair N 0 hN
    have hr_eq : khRetract N 0 x = (khRetract N 0 x s₀) • Finsupp.single s₀ 1 := by
      ext p
      rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      by_cases hp : s₀ = p
      · subst hp; simp
      · simp only [hp, ↓reduceIte, mul_zero]
        by_contra hne
        have hkh := (mem_doldKanKhSubmodule_iff _).mp hrKh p hne
        exact hp (inKh_zero_eq_survivingPair N p hkh).symm
    have hpsi : doldKanPsi N 0 x = khRetract N 0 x s₀ := by
      rw [← doldKanPsi_khRetract N 0 x]
      conv_lhs => rw [hr_eq]
      rw [map_smul, doldKanPsi_survivingPair N 0 hN, smul_eq_mul, mul_one]
    rw [hpsi, ← hr_eq]
    simp only [doldKanHTotal, khRetract, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply]
    abel
  | h + 1, 0, hN => absurd hN (Nat.not_succ_le_zero h)
  | h + 1, N + 1, hN => by
    have hN' : h ≤ N := Nat.le_of_succ_le_succ hN
    obtain ⟨ih_hom, ih_anti⟩ := doldKanHTotal_spec h N hN'
    constructor
    · intro x
      let rx := khRetract (N + 1) (h + 1) x
      have hrxKh : rx ∈ doldKanKhSubmodule (N + 1) (h + 1) := khRetract_mem_Kh (N + 1) (h + 1) x
      have hdrop_d :
          khDrop N h (khRetract (N + 1) (h + 1) (doldKanHor (N + 1) (h + 1) x)) =
            -doldKanHor N h (khDrop N h rx) := by
        rw [← khRetract_comm_doldKanHor (N + 1) (h + 1) x]
        have hshift := doldKanHor_khLift N h (khDrop N h rx)
        rw [khLift_khDrop_of_mem_Kh hrxKh] at hshift
        have hdrop := congrArg (khDrop N h) hshift
        rw [map_neg, khDrop_khLift] at hdrop
        exact hdrop
      have h1 :
          doldKanHor (N + 1) (h + 1) (doldKanHTotal (h + 1) (N + 1) x) =
            doldKanHor (N + 1) (h + 1) (doldKanHCon (N + 1) (h + 1) x) +
              khLift N h (doldKanHor N h (doldKanHTotal h N (khDrop N h rx))) := by
        simp only [doldKanHTotal, LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
          doldKanHor_khLift, sub_neg_eq_add]
        rfl
      have h2 :
          doldKanHTotal (h + 1) (N + 1) (doldKanHor (N + 1) (h + 1) x) =
            doldKanHCon (N + 1) (h + 1) (doldKanHor (N + 1) (h + 1) x) +
              khLift N h (doldKanHTotal h N (doldKanHor N h (khDrop N h rx))) := by
        simp only [doldKanHTotal, LinearMap.sub_apply, LinearMap.comp_apply, hdrop_d,
          map_neg, sub_neg_eq_add]
      rw [h1, h2]
      have hsum_lift :
          khLift N h (doldKanHor N h (doldKanHTotal h N (khDrop N h rx))) +
            khLift N h (doldKanHTotal h N (doldKanHor N h (khDrop N h rx))) =
          rx - doldKanPsi (N + 1) (h + 1) x •
            Finsupp.single (doldKanSurvivingPair (N + 1) (h + 1) hN) 1 := by
        rw [← map_add, ih_hom (khDrop N h rx), map_sub, map_smul, khLift_khDrop_of_mem_Kh hrxKh,
          khLift_single, liftSurjPair_survivingPair N h hN']
        have hpsi : doldKanPsi N h (khDrop N h rx) = doldKanPsi (N + 1) (h + 1) x := by
          rw [← doldKanPsi_khLift N h (khDrop N h rx), khLift_khDrop_of_mem_Kh hrxKh,
            doldKanPsi_khRetract]
        rw [hpsi]
      calc
        doldKanHor (N + 1) (h + 1) (doldKanHCon (N + 1) (h + 1) x) +
              khLift N h (doldKanHor N h (doldKanHTotal h N (khDrop N h rx))) +
            (doldKanHCon (N + 1) (h + 1) (doldKanHor (N + 1) (h + 1) x) +
              khLift N h (doldKanHTotal h N (doldKanHor N h (khDrop N h rx))))
            = doldKanHor (N + 1) (h + 1) (doldKanHCon (N + 1) (h + 1) x) +
              doldKanHCon (N + 1) (h + 1) (doldKanHor (N + 1) (h + 1) x) +
              (khLift N h (doldKanHor N h (doldKanHTotal h N (khDrop N h rx))) +
                khLift N h (doldKanHTotal h N (doldKanHor N h (khDrop N h rx)))) := by abel
        _ = doldKanHor (N + 1) (h + 1) (doldKanHCon (N + 1) (h + 1) x) +
              doldKanHCon (N + 1) (h + 1) (doldKanHor (N + 1) (h + 1) x) +
              (rx - doldKanPsi (N + 1) (h + 1) x •
                Finsupp.single (doldKanSurvivingPair (N + 1) (h + 1) hN) 1) := by rw [hsum_lift]
        _ = x - doldKanPsi (N + 1) (h + 1) x •
              Finsupp.single (doldKanSurvivingPair (N + 1) (h + 1) hN) 1 := by
            simp only [rx, khRetract, LinearMap.sub_apply, LinearMap.id_apply,
              LinearMap.comp_apply]
            abel
    · apply LinearMap.ext
      intro x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        doldKanHTotal, LinearMap.sub_apply, map_sub]
      have hhcon_anti :
          doldKanColSignOp (N + 1) (h + 1) (doldKanHCon (N + 1) (h + 1) x) +
            doldKanHCon (N + 1) (h + 1) (doldKanColSignOp (N + 1) (h + 1) x) = 0 := by
        have := congrArg (fun f => f x) (doldKanColSignOp_anticomm_hCon (N + 1) (h + 1))
        simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] using this
      let rx := khRetract (N + 1) (h + 1) x
      have hrxKh : rx ∈ doldKanKhSubmodule (N + 1) (h + 1) := khRetract_mem_Kh (N + 1) (h + 1) x
      have hdrop_sign :
          khDrop N h (khRetract (N + 1) (h + 1) (doldKanColSignOp (N + 1) (h + 1) x)) =
            -doldKanColSignOp N h (khDrop N h rx) := by
        rw [← khRetract_comm_colSignOp (N + 1) (h + 1) x]
        have hshift := doldKanColSignOp_khLift N h (khDrop N h rx)
        rw [khLift_khDrop_of_mem_Kh hrxKh] at hshift
        have hdrop := congrArg (khDrop N h) hshift
        rw [map_neg, khDrop_khLift] at hdrop
        exact hdrop
      have hH_anti :
          doldKanColSignOp N h (doldKanHTotal h N (khDrop N h rx)) =
            -doldKanHTotal h N (doldKanColSignOp N h (khDrop N h rx)) := by
        have := congrArg (fun f => f (khDrop N h rx)) ih_anti
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at this
        exact eq_neg_of_add_eq_zero_left this
      have hterm :
          doldKanColSignOp (N + 1) (h + 1) (khLift N h (doldKanHTotal h N (khDrop N h rx))) +
            khLift N h (doldKanHTotal h N
              (khDrop N h (khRetract (N + 1) (h + 1) (doldKanColSignOp (N + 1) (h + 1) x)))) = 0 := by
        rw [doldKanColSignOp_khLift, hH_anti, hdrop_sign, map_neg, map_neg, map_neg, neg_neg]
        abel
      calc
        doldKanColSignOp (N + 1) (h + 1) (doldKanHCon (N + 1) (h + 1) x) -
              doldKanColSignOp (N + 1) (h + 1) (khLift N h (doldKanHTotal h N (khDrop N h rx))) +
            (doldKanHCon (N + 1) (h + 1) (doldKanColSignOp (N + 1) (h + 1) x) -
              khLift N h (doldKanHTotal h N
                (khDrop N h (khRetract (N + 1) (h + 1) (doldKanColSignOp (N + 1) (h + 1) x)))))
            = (doldKanColSignOp (N + 1) (h + 1) (doldKanHCon (N + 1) (h + 1) x) +
                doldKanHCon (N + 1) (h + 1) (doldKanColSignOp (N + 1) (h + 1) x)) -
              (doldKanColSignOp (N + 1) (h + 1) (khLift N h (doldKanHTotal h N (khDrop N h rx))) +
                khLift N h (doldKanHTotal h N
                  (khDrop N h (khRetract (N + 1) (h + 1) (doldKanColSignOp (N + 1) (h + 1) x))))) := by
              abel
        _ = 0 := by rw [hhcon_anti, hterm, sub_self]

/-- Full chain homotopy equivalence and homology concentration in column `-h` (`h ≤ N`). -/
theorem appendix_a_homology_equivalence_proved (N h : ℕ) (hN : h ≤ N) :
    (doldKanPsi N h).comp (doldKanHor N h) = 0 ∧
    doldKanHor N h (Finsupp.single (doldKanSurvivingPair N h hN) 1) = 0 ∧
    (doldKanSurvivingPair N h hN).colDeg = h ∧
    doldKanPsi N h (Finsupp.single (doldKanSurvivingPair N h hN) 1) = 1 ∧
    ∃ H_total : (SurjPair N h →₀ ℤ) →ₗ[ℤ] (SurjPair N h →₀ ℤ),
      (∀ x : SurjPair N h →₀ ℤ,
        doldKanHor N h (H_total x) + H_total (doldKanHor N h x) =
          x - doldKanPsi N h x • Finsupp.single (doldKanSurvivingPair N h hN) 1) ∧
      (doldKanColSignOp N h).comp H_total + H_total.comp (doldKanColSignOp N h) = 0 :=
  ⟨doldKanPsi_comp_doldKanHor N h,
   doldKanHor_survivingPair N h hN,
   doldKanSurvivingPair_colDeg N h hN,
   doldKanPsi_survivingPair N h hN,
   doldKanHTotal h N,
   doldKanHTotal_spec h N hN⟩

end MTMPeriods106A
