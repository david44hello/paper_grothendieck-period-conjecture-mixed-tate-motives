/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Algebra.Lie.Free
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace MTMPeriods106A

open scoped BigOperators TensorProduct

/-!
# Core Pure-Mathlib Definitions

Concrete pure-Mathlib definitions for the algebraic, combinatorial, linear-algebraic,
Lie-algebraic, homological, and number-theoretic theorems proved in this library:
1. Window-sliding tuples, `(1, n - 1)`-shuffles, and affine endpoint normalization.
2. Concrete `(d + 1)`-dimensional graded representation of `FreeLieAlgebra ℚ (Fin 2)` and
   `ℤ`-graded `ℚ`-vector spaces with a degree-`d` derivation action and Tannakian operations
   (direct sum, tensor product, dual, subquotient).
3. Beilinson regular functions, base differentials, ambient and punctured suspension loci
   `u_i v_i = f_i`, Jacobian rows, and commuting retractions `τ_i`.
4. Appendix A sign exponents, surjective weakly increasing pairs `(J, φ)`, subcomplex `K_h`,
   horizontal differential `d_hor`, column-sign operator `colSignOp`, contracting homotopy
   `h_con`, surviving pair, and augmentation `Ψ`.
5. Saturated `Σ_0`-unit subgroup `U_{Σ_0} ≤ Kˣ` via Dedekind height-one valuations.
6. Diagonal `𝔾_m`-weight scaling.
-/

/-! ### 1. Window-Sliding, `(1, n - 1)`-Shuffle, and Affine Normalization -/

/-- Leading `(n + 1)`-window `(x_0, ..., x_n)` of an `(n + 2)`-tuple. -/
def initTuple {F : Type*} {n : ℕ} (x : Fin (n + 2) → F) : Fin (n + 1) → F :=
  fun i => x i.castSucc

/-- Shifted `(n + 1)`-window `(x_1, ..., x_{n+1})` of an `(n + 2)`-tuple. -/
def tailTuple {F : Type*} {n : ℕ} (x : Fin (n + 2) → F) : Fin (n + 1) → F :=
  fun i => x i.succ

/-- The `(1, n - 1)`-shuffle index map fixing `0` and placing index `1` at position `j + 1`
(`j : Fin n`), shifting indices `2, ..., j + 1` left by one. -/
def shuffleOneIdx {n : ℕ} (j : Fin n) (i : Fin (n + 1)) : Fin (n + 1) :=
  if i.val = 0 then
    ⟨0, Nat.succ_pos n⟩
  else if hlt : i.val ≤ j.val then
    ⟨i.val + 1, Nat.succ_lt_succ (lt_of_le_of_lt hlt j.isLt)⟩
  else if i.val = j.val + 1 then
    ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) j.isLt)))⟩
  else
    i

/-- The `j`-th `(1, n - 1)`-shuffle of an `(n + 1)`-tuple `y`, fixing `y 0` and inserting `y 1`
at position `j + 1` among `y 2, ..., y n`. -/
def shuffleOneTuple {F : Type*} {n : ℕ} (y : Fin (n + 1) → F) (j : Fin n) : Fin (n + 1) → F :=
  y ∘ shuffleOneIdx j

/-- Unique `F`-linear affine coordinate change sending `a ↦ 0` and `b ↦ 1` (`a ≠ b`). -/
def affineNormalize {F : Type*} [Field F] (a b : F) (t : F) : F :=
  (t - a) / (b - a)

/-! ### 2. Concrete Free Lie Algebra Sharpness Representation & Graded Leibniz Operations -/

/-- Iterated adjoint bracket `(ad X)^k (Y)` in a Lie ring: `adIter X Y 0 = Y`,
`adIter X Y (k + 1) = ⁅X, adIter X Y k⁆`. -/
def adIter {L : Type*} [LieRing L] (X Y : L) : ℕ → L
  | 0 => Y
  | k + 1 => ⁅X, adIter X Y k⁆

/-- Linear endomorphism `Y` on `Fin (d + 1) → ℚ` sending `v_0 ↦ v_1` and `v_j ↦ 0` for `j ≥ 1`. -/
def sharpnessOpY (d : ℕ) : Module.End ℚ (Fin (d + 1) → ℚ) where
  toFun v i := if i.val = 1 then v ⟨0, Nat.succ_pos d⟩ else 0
  map_add' u v := by
    funext i
    by_cases h : i.val = 1 <;> simp [h]
  map_smul' c v := by
    funext i
    by_cases h : i.val = 1 <;> simp [h]

/-- Linear endomorphism `X` on `Fin (d + 1) → ℚ` sending `v_j ↦ v_{j+1}` for `1 ≤ j < d` and
`v_0 ↦ 0`, `v_d ↦ 0`. -/
def sharpnessOpX (d : ℕ) : Module.End ℚ (Fin (d + 1) → ℚ) where
  toFun v i :=
    if h : 2 ≤ i.val then
      v ⟨i.val - 1, lt_trans (Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two h) Nat.zero_lt_one) i.isLt⟩
    else 0
  map_add' u v := by
    funext i
    by_cases h : 2 ≤ i.val <;> simp [h]
  map_smul' c v := by
    funext i
    by_cases h : 2 ≤ i.val <;> simp [h]

/-- The two free generators `X = of 0` and `Y = of 1` of `FreeLieAlgebra ℚ (Fin 2)`. -/
def freeGenX : FreeLieAlgebra ℚ (Fin 2) := FreeLieAlgebra.of ℚ (0 : Fin 2)
def freeGenY : FreeLieAlgebra ℚ (Fin 2) := FreeLieAlgebra.of ℚ (1 : Fin 2)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The concrete graded representation `FreeLieAlgebra ℚ (Fin 2) →ₗ⁅ℚ⁆ End_ℚ(ℚ^{d+1})`
sending `X ↦ sharpnessOpX d` and `Y ↦ sharpnessOpY d`. -/
def sharpnessRep (d : ℕ) :
    FreeLieAlgebra ℚ (Fin 2) →ₗ⁅ℚ⁆ Module.End ℚ (Fin (d + 1) → ℚ) :=
  FreeLieAlgebra.lift ℚ (fun i : Fin 2 => if i = 0 then sharpnessOpX d else sharpnessOpY d)

/-- Standard basis vector `v_k` (`k : Fin (d + 1)`) in `Fin (d + 1) → ℚ`. -/
def stdBasisVec (d : ℕ) (k : Fin (d + 1)) : Fin (d + 1) → ℚ :=
  Pi.single k 1

/-- Abstract `ℤ`-graded `ℚ`-vector space equipped with a degree-`d` Lie operator `op`
(raising Tate index by `d`). -/
structure GradedActionObj (d : ℕ) where
  piece : ℤ → Type
  addCommGroup : ∀ j, AddCommGroup (piece j)
  moduleQ : ∀ j, Module ℚ (piece j)
  op : ∀ j, piece j →ₗ[ℚ] piece (j + (d : ℤ))

attribute [instance] GradedActionObj.addCommGroup GradedActionObj.moduleQ

/-- Predicate that a `GradedActionObj d` has all Tate constituents supported in `[a, b]`. -/
def GradedActionObj.supportedIn {d : ℕ} (M : GradedActionObj d) (a b : ℤ) : Prop :=
  ∀ j : ℤ, ¬ (a ≤ j ∧ j ≤ b) → Subsingleton (M.piece j)

/-- Predicate that the degree-`d` operator acts as zero on every graded piece of `M`. -/
def GradedActionObj.opIsZero {d : ℕ} (M : GradedActionObj d) : Prop :=
  ∀ j : ℤ, M.op j = 0

/-- Direct sum of two `GradedActionObj d` objects with componentwise operator. -/
def GradedActionObj.directSum {d : ℕ} (M N : GradedActionObj d) : GradedActionObj d where
  piece j := M.piece j × N.piece j
  addCommGroup _ := inferInstance
  moduleQ _ := inferInstance
  op j := LinearMap.prodMap (M.op j) (N.op j)

/-- Helper cast linear map between equal graded pieces of a `GradedActionObj`. -/
def GradedActionObj.castPiece {d : ℕ} (M : GradedActionObj d) {i j : ℤ} (h : i = j) :
    M.piece i →ₗ[ℚ] M.piece j :=
  h ▸ LinearMap.id

/-- Dual of a `GradedActionObj d` object: graded piece `j` is `(M.piece (-j)) →ₗ[ℚ] ℚ`,
with contragredient operator `(D·φ)(m) = -φ(D(m))`. -/
def GradedActionObj.dual {d : ℕ} (M : GradedActionObj d) : GradedActionObj d where
  piece j := M.piece (-j) →ₗ[ℚ] ℚ
  addCommGroup _ := inferInstance
  moduleQ _ := inferInstance
  op j :=
    let step : M.piece (-(j + (d : ℤ))) →ₗ[ℚ] M.piece (-j) :=
      (M.castPiece (by ring : -(j + (d : ℤ)) + (d : ℤ) = -j)).comp (M.op (-(j + (d : ℤ))))
    { toFun := fun φ => -(φ.comp step)
      map_add' := fun φ ψ => by ext m; simp [add_comm]
      map_smul' := fun c φ => by ext m; simp }

/-- Leibniz tensor action of a pair of endomorphisms `(D_M, D_N)` on `M ⊗[ℚ] N`:
`D(x ⊗ y) = D_M(x) ⊗ y + x ⊗ D_N(y)`. -/
def leibnizTensorOp {M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N]
    (D_M : Module.End ℚ M) (D_N : Module.End ℚ N) :
    Module.End ℚ (M ⊗[ℚ] N) :=
  TensorProduct.map D_M LinearMap.id + TensorProduct.map LinearMap.id D_N

/-- Contragredient dual action `(D·φ)(m) = -φ(D(m))` on `Module.Dual ℚ M`. -/
def leibnizDualOp {M : Type*} [AddCommGroup M] [Module ℚ M]
    (D_M : Module.End ℚ M) : Module.End ℚ (Module.Dual ℚ M) where
  toFun φ := -(φ.comp D_M)
  map_add' φ ψ := by ext m; simp [add_comm]
  map_smul' c φ := by ext m; simp

/-! ### 3. Beilinson SNC Divisor and Smooth-Affine Divisor Suspension -/

/-- Endpoint-padded coordinates `(x, t_1, ..., t_N, y)` for `t : Fin N → R`. -/
def beilinsonCoord {R : Type*} {N : ℕ} (x y : R) (t : Fin N → R) (j : Fin (N + 2)) : R :=
  if h0 : j.val = 0 then
    x
  else if hN : j.val ≤ N then
    t ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h0) (Nat.lt_succ_of_le hN)⟩
  else
    y

/-- Beilinson regular functions `f_0 = t_1 - x`, `f_i = t_{i+1} - t_i`, `f_N = y - t_N`. -/
def beilinsonFun {R : Type*} [Ring R] {N : ℕ} (x y : R) (t : Fin N → R)
    (i : Fin (N + 1)) : R :=
  beilinsonCoord x y t i.succ - beilinsonCoord x y t i.castSucc

/-- Base differential `df_i ∈ F^N`: entry `k` is `1` if `i = k`, `-1` if `i = k + 1`, else `0`. -/
def beilinsonDiff {F : Type*} [Ring F] (N : ℕ) (i : Fin (N + 1)) : Fin N → F :=
  fun k => (if i.val = k.val then (1 : F) else 0) - (if i.val = k.val + 1 then (1 : F) else 0)

/-- Ambient incidence locus `Z_amb = {u_i v_i = f_i(t)} ⊂ 𝔸^N × 𝔸^{2(N+1)}`. -/
structure AmbientSuspensionPoint (F : Type*) [Ring F] (N : ℕ) (x y : F) where
  t : Fin N → F
  u : Fin (N + 1) → F
  v : Fin (N + 1) → F
  eq_mul : ∀ i : Fin (N + 1), u i * v i = beilinsonFun x y t i

/-- Punctured suspension locus `Z = {u_i v_i = f_i(t)} ⊂ X_S^N × 𝔸^{2(N+1)}` where
every base coordinate `t_k` avoids the finite puncture set `S ⊂ F`. -/
structure PuncturedSuspensionPoint (F : Type*) [Ring F] (N : ℕ) (S : Finset F) (x y : F)
    extends AmbientSuspensionPoint F N x y where
  avoids_punctures : ∀ k : Fin N, t k ∉ S

/-- Explicit non-vacuity witness on the ambient locus (`t ≡ x`, `u ≡ 1`, `v = f(t)`). -/
def ambientSuspensionWitness {F : Type*} [Ring F] (N : ℕ) (x y : F) :
    AmbientSuspensionPoint F N x y where
  t := fun _ => x
  u := fun _ => 1
  v := fun i => beilinsonFun x y (fun _ => x) i
  eq_mul := fun i => by simp

/-- Explicit non-vacuity witness on the punctured locus when `x ∉ S`. -/
def puncturedSuspensionWitness {F : Type*} [Ring F] (N : ℕ) (S : Finset F) (x y : F)
    (hx : x ∉ S) : PuncturedSuspensionPoint F N S x y where
  toAmbientSuspensionPoint := ambientSuspensionWitness N x y
  avoids_punctures := fun _ => hx

/-- Row `i` of the `(N + 1) × (3N + 2)` Jacobian matrix of `G_i(t, u, v) = u_i v_i - f_i(t)`
at a point `p : AmbientSuspensionPoint F N x y`. -/
def suspensionJacobianRow {F : Type*} [CommRing F] {N : ℕ} {x y : F}
    (p : AmbientSuspensionPoint F N x y) (i : Fin (N + 1)) :
    (Fin N → F) × (Fin (N + 1) → F) × (Fin (N + 1) → F) :=
  (-beilinsonDiff (F := F) N i, Pi.single i (p.v i), Pi.single i (p.u i))

/-- Algebraic retraction `τ_k : Z_amb → Z_amb` replacing `(u_k, v_k)` by `(1, f_k(t))`. -/
def suspensionRetraction {F : Type*} [Ring F] {N : ℕ} {x y : F}
    (k : Fin (N + 1)) (p : AmbientSuspensionPoint F N x y) : AmbientSuspensionPoint F N x y where
  t := p.t
  u := Function.update p.u k 1
  v := Function.update p.v k (beilinsonFun x y p.t k)
  eq_mul := by
    intro i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, p.eq_mul i]

/-- Restriction of `τ_k` to the punctured locus `Z ⊂ X_S^N × 𝔸^{2(N+1)}`. -/
def puncturedSuspensionRetraction {F : Type*} [Ring F] {N : ℕ} {S : Finset F} {x y : F}
    (k : Fin (N + 1)) (p : PuncturedSuspensionPoint F N S x y) :
    PuncturedSuspensionPoint F N S x y where
  toAmbientSuspensionPoint := suspensionRetraction k p.toAmbientSuspensionPoint
  avoids_punctures := p.avoids_punctures

/-! ### 4. Appendix A: Dold--Kan Sign-Scaled Complex and Contracting Homotopy -/

/-- Sign exponent `∑_{b ∈ I} b + C(|I|, 2)` for a face index subset `I ⊆ {0, ..., N}`. -/
def doldKanSignExp {N : ℕ} (I : Finset (Fin (N + 1))) : ℕ :=
  (∑ b ∈ I, b.val) + I.card.choose 2

/-- Appendix A scaling sign `σ(I) = (-1)^{∑_{b ∈ I} b + C(|I|, 2)}`. -/
def doldKanSign {N : ℕ} (I : Finset (Fin (N + 1))) : ℤ :=
  (-1 : ℤ) ^ doldKanSignExp I

/-- Zero-based position `i` of `b` inside an ordered subset `J ⊆ {0, ..., N}`. -/
def posInFinset {N : ℕ} (J : Finset (Fin (N + 1))) (b : Fin (N + 1)) : ℕ :=
  (J.filter (· < b)).card

/-- A basis element `(J, φ)` of the `h`-th associated graded source complex in Appendix A:
a nonempty subset `J ⊆ {0, ..., N}` equipped with a weakly increasing surjection `φ : J ↠ [h]`. -/
structure SurjPair (N h : ℕ) where
  J : Finset (Fin (N + 1))
  nonempty : J.Nonempty
  phi : Fin (N + 1) → Fin (h + 1)
  phi_outside : ∀ x, x ∉ J → phi x = 0
  monotone_on : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → phi a ≤ phi b
  surjective_on : ∀ y : Fin (h + 1), ∃ x ∈ J, phi x = y

instance {N h : ℕ} : DecidableEq (SurjPair N h) := fun p q =>
  if hJ : p.J = q.J then
    if hphi : p.phi = q.phi then
      isTrue (by cases p; cases q; simp only [SurjPair.mk.injEq]; exact ⟨hJ, hphi⟩)
    else
      isFalse (fun h => hphi (congrArg SurjPair.phi h))
  else
    isFalse (fun h => hJ (congrArg SurjPair.J h))

/-- Column degree `s = |J| - 1` (the element sits in horizontal degree `-s`). -/
def SurjPair.colDeg {N h : ℕ} (p : SurjPair N h) : ℕ :=
  p.J.card - 1

/-- Predicate defining the subcomplex `K_h`: `N ∈ J` is the unique element with `φ(N) = h`. -/
def SurjPair.inKh {N h : ℕ} (p : SurjPair N h) : Prop :=
  Fin.last N ∈ p.J ∧ ∀ x ∈ p.J, p.phi x = Fin.last h → x = Fin.last N

instance {N h : ℕ} (p : SurjPair N h) : Decidable p.inKh :=
  inferInstanceAs (Decidable (Fin.last N ∈ p.J ∧ ∀ x ∈ p.J, p.phi x = Fin.last h → x = Fin.last N))

/-- Horizontal face deletion: remove `b ∈ p.J` from `p`, returning `some p'` if the restriction
remains surjective onto `Fin (h + 1)`, else `none`. -/
def SurjPair.delete? {N h : ℕ} (p : SurjPair N h) (b : Fin (N + 1)) : Option (SurjPair N h) :=
  let J' := p.J.erase b
  if hsurj : ∀ y : Fin (h + 1), ∃ x ∈ J', p.phi x = y then
    some
      { J := J'
        nonempty := by
          rcases hsurj 0 with ⟨x, hx, _⟩
          exact ⟨x, hx⟩
        phi := fun x => if x ∈ J' then p.phi x else 0
        phi_outside := fun x hx => by simp [hx]
        monotone_on := fun a ha b' hb' hab => by
          simp only [ha, hb', ↓reduceIte]
          exact p.monotone_on a (Finset.mem_of_mem_erase ha) b' (Finset.mem_of_mem_erase hb') hab
        surjective_on := fun y => by
          rcases hsurj y with ⟨x, hx, hxy⟩
          exact ⟨x, hx, by simp [hx, hxy]⟩ }
  else
    none

/-- Contracting homotopy `h_con` on a single basis pair `(J, φ)`: if `N ∉ J`, append `N` with
label `h`; if `N ∈ J`, return `none`. -/
def SurjPair.appendLast? {N h : ℕ} (p : SurjPair N h) : Option (SurjPair N h) :=
  if hN : Fin.last N ∈ p.J then
    none
  else
    let J' := insert (Fin.last N) p.J
    some
      { J := J'
        nonempty := Finset.insert_nonempty _ _
        phi := fun x => if x = Fin.last N then Fin.last h else p.phi x
        phi_outside := fun x hx => by
          have hxN : x ≠ Fin.last N := fun h => hx (h ▸ Finset.mem_insert_self _ _)
          have hxJ : x ∉ p.J := fun h => hx (Finset.mem_insert_of_mem h)
          simp [hxN, p.phi_outside x hxJ]
        monotone_on := fun a ha b hb hab => by
          by_cases haN : a = Fin.last N
          · have hbN : b = Fin.last N := le_antisymm (Fin.le_last b) (haN ▸ hab)
            simp [haN, hbN]
          · by_cases hbN : b = Fin.last N
            · simp [haN, hbN, Fin.le_last]
            · have haJ : a ∈ p.J := (Finset.mem_insert.mp ha).resolve_left haN
              have hbJ : b ∈ p.J := (Finset.mem_insert.mp hb).resolve_left hbN
              simp [haN, hbN, p.monotone_on a haJ b hbJ hab]
        surjective_on := fun y => by
          rcases p.surjective_on y with ⟨x, hx, hxy⟩
          have hxN : x ≠ Fin.last N := fun h => hN (h ▸ hx)
          exact ⟨x, Finset.mem_insert_of_mem hx, by simp [hxN, hxy]⟩ }

/-- Horizontal differential `d_hor` on `SurjPair N h →₀ ℤ`. -/
def doldKanHorBasis {N h : ℕ} (p : SurjPair N h) : SurjPair N h →₀ ℤ :=
  ∑ b ∈ p.J,
    match p.delete? b with
    | none => 0
    | some p' => Finsupp.single p' ((-1 : ℤ) ^ (p.colDeg + posInFinset p.J b))

def doldKanHor (N h : ℕ) : (SurjPair N h →₀ ℤ) →ₗ[ℤ] (SurjPair N h →₀ ℤ) :=
  Finsupp.lsum ℤ (fun p =>
    { toFun := fun c => c • doldKanHorBasis p
      map_add' := fun c₁ c₂ => add_smul c₁ c₂ _
      map_smul' := fun r c => mul_smul r c _ })

/-- Column-sign operator `(-1)^s` on `SurjPair N h →₀ ℤ` (modeling the vertical differential
sign `(-1)^s d_{NC_h}` on column `-s`). -/
def doldKanColSignOp (N h : ℕ) : (SurjPair N h →₀ ℤ) →ₗ[ℤ] (SurjPair N h →₀ ℤ) :=
  Finsupp.lsum ℤ (fun p =>
    { toFun := fun c => Finsupp.single p (((-1 : ℤ) ^ p.colDeg) * c)
      map_add' := fun c₁ c₂ => by rw [mul_add, Finsupp.single_add]
      map_smul' := fun r c => by
        simp only [RingHom.id_apply, smul_eq_mul, Finsupp.smul_single]
        congr 1
        ring })

/-- Contracting homotopy `h_con` on `SurjPair N h →₀ ℤ`. -/
def doldKanHConBasis {N h : ℕ} (p : SurjPair N h) : SurjPair N h →₀ ℤ :=
  match p.appendLast? with
  | none => 0
  | some p' => Finsupp.single p' 1

def doldKanHCon (N h : ℕ) : (SurjPair N h →₀ ℤ) →ₗ[ℤ] (SurjPair N h →₀ ℤ) :=
  Finsupp.lsum ℤ (fun p =>
    { toFun := fun c => c • doldKanHConBasis p
      map_add' := fun c₁ c₂ => add_smul c₁ c₂ _
      map_smul' := fun r c => mul_smul r c _ })

/-- The subcomplex `K_h` as a `ℤ`-submodule of `SurjPair N h →₀ ℤ`. -/
def doldKanKhSubmodule (N h : ℕ) : Submodule ℤ (SurjPair N h →₀ ℤ) :=
  Submodule.span ℤ { v | ∃ p : SurjPair N h, p.inKh ∧ v = Finsupp.single p 1 }

/-- The unique surviving pair `J = {N - h, ..., N}` in column `-h` for `h ≤ N`. -/
def doldKanSurvivingPair (N h : ℕ) (hN : h ≤ N) : SurjPair N h where
  J := Finset.univ.filter (fun x : Fin (N + 1) => N - h ≤ x.val)
  nonempty := ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_le N h⟩⟩
  phi := fun x =>
    if hx : N - h ≤ x.val then
      ⟨x.val - (N - h), by omega⟩
    else 0
  phi_outside := fun x hx => by
    have hnot : ¬ (N - h ≤ x.val) := fun hle =>
      hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    simp [hnot]
  monotone_on := fun a ha b hb hab => by
    have ha' : N - h ≤ a.val := (Finset.mem_filter.mp ha).2
    have hb' : N - h ≤ b.val := (Finset.mem_filter.mp hb).2
    simp only [ha', hb', ↓reduceDIte]
    exact Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hab _)
  surjective_on := fun y => by
    let x : Fin (N + 1) := ⟨N - h + y.val, by omega⟩
    have hx : x ∈ Finset.univ.filter (fun z : Fin (N + 1) => N - h ≤ z.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩
    refine ⟨x, hx, ?_⟩
    have hle : N - h ≤ x.val := Nat.le_add_right _ _
    simp only [hle, ↓reduceDIte]
    ext
    simp [x]

/-- Augmentation `Ψ_h` summing coefficients of pairs in column `-h` (`colDeg = h`). -/
def doldKanPsi (N h : ℕ) : (SurjPair N h →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (fun p =>
    { toFun := fun c => if p.colDeg = h then c else 0
      map_add' := fun c₁ c₂ => by by_cases hp : p.colDeg = h <;> simp [hp]
      map_smul' := fun r c => by by_cases hp : p.colDeg = h <;> simp [hp] })

/-! ### 5. Saturated `Σ_0`-Unit Subgroup (Lemma 4.2) -/

/-- The `Σ_0`-unit subgroup `U_{Σ_0} ≤ Kˣ` of a fraction field `K` of a Dedekind domain `R`:
elements `x ∈ Kˣ` having unit valuation (`v.valuation K x = 1`) at every prime `v ∉ Σ_0`. -/
def sUnitSubgroup {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (Sigma0 : Finset (IsDedekindDomain.HeightOneSpectrum R)) : Subgroup Kˣ where
  carrier := { x : Kˣ | ∀ v : IsDedekindDomain.HeightOneSpectrum R, v ∉ Sigma0 →
    v.valuation K (x : K) = 1 }
  one_mem' := fun v _ => by simp
  mul_mem' := fun hx hy v hv => by simp [hx v hv, hy v hv]
  inv_mem' := fun {x} hx v hv => by
    have h1 : v.valuation K ((x : K) * ((x⁻¹ : Kˣ) : K)) = 1 := by simp
    rw [map_mul, hx v hv, one_mul] at h1
    exact h1

/-! ### 6. Diagonal `𝔾_m`-Weight Scaling (Proposition 4.4 & Corollary 1.3) -/

/-- Diagonal `𝔾_m`-action with integer weights `w : ι → ℕ` on `Π i : ι, V i`. -/
def weightScale {K : Type*} [Field K] {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (w : ι → ℕ) (t : K) (x : ∀ i, V i) : ∀ i, V i :=
  fun i => (t ^ w i) • x i

/-- Linear endomorphism `T_t` given by `weightScale w t`. -/
def weightScaleLinear {K : Type*} [Field K] {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (w : ι → ℕ) (t : K) : (∀ i, V i) →ₗ[K] (∀ i, V i) where
  toFun := weightScale w t
  map_add' x y := by funext i; exact smul_add (t ^ w i) (x i) (y i)
  map_smul' c x := by funext i; exact smul_comm (t ^ w i) c (x i)

end MTMPeriods106A
