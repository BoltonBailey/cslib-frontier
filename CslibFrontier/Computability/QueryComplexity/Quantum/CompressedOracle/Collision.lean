/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Database
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.OperatorBound
import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.QueryMeasurement

/-!
# One-query collision bound for a compressed database

Suppose at most `k` cells are occupied and no two occupied cells have the same digest.
A query at `x` can create a collision only at `x`. Suppose the digest of a value at
any other address has at most `Γ` preimages at `x`. Fixing all the other registers
then marks at most `k Γ` values at `x`. We apply the single-register estimate for this
set of marks separately on each block.

`normBound_collisionProj_query_collisionFreeProj` bounds the operator from this input subspace
to the collision subspace. The estimate is for the norm, before squaring to bound
probability. It uses the compressed database of [Zhandry2019] and the single-register
commutator estimate of [DonFehrMajenzSchaffner2022, Section 3].
-/

public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset TableRegister

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*}
  [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] {Dev : Type*} [Fintype Dev] [DecidableEq Dev]
  {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl] {T : Type*} [DecidableEq T]

/-- Two distinct occupied cells have the same digest. -/
@[expose]
def HasCollision (dig : (x : X) → V x → T) (D : Database V) : Prop :=
  ∃ x y, x ≠ y ∧ ∃ v w, D x = some v ∧ D y = some w ∧ dig x v = dig y w

instance (dig : (x : X) → V x → T) (D : Database V) : Decidable (HasCollision dig D) := by
  unfold HasCollision
  infer_instance

/-- Mark the values that repeat a digest elsewhere. Blocks with more than `k` occupied
other cells get no marks, since the input projection annihilates those blocks. -/
private def repeats (dig : (x : X) → V x → T) (k : ℕ) (x : X)
    (r : (y : {y // y ≠ x}) → Option (V y)) : Finset (V x) :=
  if (univ.filter fun y => r y ≠ none).card ≤ k then
    (univ.filter fun y => r y ≠ none).biUnion fun y =>
      univ.filter fun v => ∃ w, r y = some w ∧ dig x v = dig y w
  else ∅

private theorem card_repeats_le (dig : (x : X) → V x → T) (x : X) {Γ : ℕ}
    (hΓ : ∀ y, x ≠ y → ∀ w : V y, (univ.filter fun v : V x => dig x v = dig y w).card ≤ Γ)
    (k : ℕ) (r : (y : {y // y ≠ x}) → Option (V y)) :
    (repeats dig k x r).card ≤ k * Γ := by
  unfold repeats
  split
  · next hk =>
    apply card_biUnion_le.trans
    refine (sum_le_card_nsmul _ _ Γ ?_).trans ?_
    · intro y hy
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hy).2
      simpa [hw] using hΓ y (Ne.symm y.property) w
    · simpa only [smul_eq_mul] using Nat.mul_le_mul_right Γ hk
  · simp

/-- Starting from a clean database, a new collision must involve the updated address. -/
private theorem repeat_indicator {dig : (x : X) → V x → T} {D D' : Database V}
    {k : ℕ} {x : X} (hoff : ∀ y, y ≠ x → D y = D' y)
    (hclean : ¬ HasCollision dig D') (hk : dbSize D' ≤ k) :
    (D x).elim (0 : ℂ) (fun v => if v ∈ repeats dig k x (fun y => D y) then 1 else 0) =
      if HasCollision dig D then 1 else 0 := by
  have hr : (univ.filter fun y : {y // y ≠ x} => D y ≠ none).card ≤ k := by
    refine le_trans ?_ hk
    unfold dbSize
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro y hy
    simpa [hoff y y.property] using hy
  have hiff : HasCollision dig D ↔
      ∃ v, D x = some v ∧ v ∈ repeats dig k x (fun y => D y) := by
    simp only [repeats, ite_eq_left hr, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a, b, hab, v, w, ha, hb, he⟩
      by_cases hax : a = x
      · subst a
        exact ⟨v, ha, ⟨b, hab.symm⟩, by simp [hb], w, hb, he⟩
      by_cases hbx : b = x
      · subst b
        exact ⟨w, hb, ⟨a, hab⟩, by simp [ha], v, ha, he.symm⟩
      exact absurd ⟨a, b, hab, v, w, (hoff a hax).symm.trans ha,
        (hoff b hbx).symm.trans hb, he⟩ hclean
    · rintro ⟨v, hv, y, _, w, hw, he⟩
      exact ⟨x, y, y.property.symm, v, w, hv, hw, he⟩
  cases hx : D x <;> simp [hiff, hx]

variable {I : Type*} [DecidableEq I]

/-- Retain the states for which the database decoded by `db` has a collision. -/
@[expose]
def collisionProj (db : I → Database V) (dig : (x : X) → V x → T) : Matrix I I ℂ :=
  diagonal fun i => if HasCollision dig (db i) then 1 else 0

/-- Retain the collision-free databases with at most `k` occupied cells. -/
@[expose]
def collisionFreeProj (db : I → Database V) (dig : (x : X) → V x → T) (k : ℕ) : Matrix I I ℂ :=
  diagonal fun i => if ¬ HasCollision dig (db i) ∧ dbSize (db i) ≤ k then 1 else 0

section Register

variable {W : X → Type*} [∀ x, Fintype (W x)] [∀ x, DecidableEq (W x)]

/-- Apply a uniform commutator estimate separately for each setting of the
other registers. The diagonal test may be different on every block. -/
private theorem normBound_commutator_atRegister_diagonal (x : X)
    (M : Matrix (Dev × W x) (Dev × W x) ℂ)
    (d : ((y : {y // y ≠ x}) → W y) → W x → ℂ) {b : ℝ}
    (h : ∀ r,
      let P := diagonal fun i : Dev × W x => d r i.2
      NormBound (M * P - P * M) b) :
    let Q := atRegister (W := W) x M
    let P := diagonal fun i : Dev × Table W => d (fun y => i.2 y) (i.2 x)
    NormBound (Q * P - P * Q) b := by
  let B := fun r => diagonal fun i : Dev × W x => d r i.2
  have hb : NormBound (blockDiagonal ((fun r => M * B r) - fun r => B r * M)) b := by
    rw [← controlled_submatrix_swap]
    exact (normBound_controlled h).submatrix (Equiv.prodComm _ _)
  let e := splitAt (W := W) Dev x
  have hp : (diagonal fun i : Dev × Table W => d (fun y => i.2 y) (i.2 x)) =
      (blockDiagonal B).submatrix e e := by
    unfold B
    rw [blockDiagonal_diagonal, submatrix_diagonal_equiv]
    rfl
  dsimp only
  rw [hp, atRegister, Matrix.kronecker_one, submatrix_mul_equiv, submatrix_mul_equiv,
    ← blockDiagonal_mul, ← blockDiagonal_mul]
  rw [blockDiagonal_sub] at hb
  exact hb.submatrix e

/-- A bound for the single-register marked-value test suffices even if the other
registers use unrelated encodings with unused code words. -/
theorem normBound_collisionProj_atRegister_collisionFreeProj (x : X)
    (dec : (y : X) → W y → Option (V y)) (dig : (x : X) → V x → T) {Γ : ℕ}
    (hΓ : ∀ y, x ≠ y → ∀ u : V y, (univ.filter fun v : V x => dig x v = dig y u).card ≤ Γ)
    (k : ℕ) (M : Matrix (Dev × W x) (Dev × W x) ℂ) {b : ℝ}
    (hM : ∀ S : Finset (V x), S.card ≤ k * Γ →
      let P := diagonal fun i : Dev × W x =>
        (dec x i.2).elim (0 : ℂ) fun v => if v ∈ S then 1 else 0
      NormBound (M * P - P * M) b) :
    let db := fun i : Dev × Table W => fun y => dec y (i.2 y)
    NormBound (collisionProj db dig * atRegister x M * collisionFreeProj db dig k) b := by
  intro db
  let d := fun (r : (y : {y // y ≠ x}) → W y) (w : W x) =>
    (dec x w).elim (0 : ℂ) fun v =>
      if v ∈ repeats dig k x (fun y => dec y (r y)) then 1 else 0
  let Q := atRegister (W := W) x M
  let P := diagonal fun i : Dev × Table W => d (fun y => i.2 y) (i.2 x)
  have hb : NormBound (Q * P - P * Q) b :=
    normBound_commutator_atRegister_diagonal (W := W) x M d fun r =>
      hM _ (card_repeats_le dig x hΓ k (fun y => dec y (r y)))
  -- On a clean input the marked-value projection vanishes before the update
  -- and agrees with the collision projection afterwards.
  have heq : collisionProj db dig * Q * collisionFreeProj db dig k =
      -(Q * P - P * Q) * collisionFreeProj db dig k := by
    ext i j
    rw [collisionFreeProj, mul_diagonal, mul_diagonal]
    split
    case isFalse => simp
    case isTrue hj =>
      rw [collisionProj, diagonal_mul, neg_sub, Matrix.sub_apply]
      unfold P Q
      rw [diagonal_mul, mul_diagonal, atRegister_apply]
      by_cases hag : ∀ y, y ≠ x → i.2 y = j.2 y
      · have hoff : ∀ y, y ≠ x → db i y = db j y := fun y hy => congrArg (dec y) (hag y hy)
        have hi : d (fun y => i.2 y) (i.2 x) = if HasCollision dig (db i) then 1 else 0 :=
          repeat_indicator hoff hj.1 hj.2
        have hz : d (fun y => j.2 y) (j.2 x) = 0 :=
          (repeat_indicator (x := x) (D := db j) (fun _ _ => rfl) hj.1 hj.2).trans
            (ite_eq_right hj.1)
        rw [hi, hz, mul_zero, sub_zero]
      · simp [hag]
  rw [heq, collisionFreeProj]
  simpa only [mul_one] using hb.neg.mul (normBound_diagonal_ite
    (fun i => ¬ HasCollision dig (db i) ∧ dbSize (db i) ≤ k))

end Register

/-! ### Coherent queries -/

open scoped Kronecker

omit [Fintype Ctrl] in
private theorem controlled_const_diagonal {B : Type*} [DecidableEq B] (f : B → ℂ) :
    (diagonal fun i : Ctrl × B => f i.2) = controlled fun _ : Ctrl => diagonal f := by
  rw [controlled, blockDiagonal_diagonal]
  exact (submatrix_diagonal_equiv (fun b : B × Ctrl => f b.1) (Equiv.prodComm Ctrl B)).symm

/-- The component of a compressed query taking a collision-free input with at most
`k` occupied cells to a collision has operator norm at most `2 √(2 k Γ / κ)`, where `κ`
lower-bounds every alphabet size. A control with no address leaves the database
untouched, so the bound needs no assumption on its device operator. -/
theorem normBound_collisionProj_query_collisionFreeProj (dig : (x : X) → V x → T) {Γ κ : ℕ}
    (hΓ : ∀ x y, x ≠ y → ∀ w : V y, (univ.filter fun v : V x => dig x v = dig y w).card ≤ Γ)
    (hκ0 : 0 < κ) (hκ : ∀ x, κ ≤ Fintype.card (V x)) (k : ℕ) (addr : Ctrl → Option X)
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    NormBound (collisionProj queryDatabase dig * query addr C C₀ *
        collisionFreeProj queryDatabase dig k)
      (2 * Real.sqrt (2 * k * Γ / κ)) := by
  let B := Dev × Database V
  have hp : collisionProj (I := Ctrl × B) queryDatabase dig =
      controlled (fun _ => collisionProj Prod.snd dig) :=
    controlled_const_diagonal (fun i : Dev × Database V => if HasCollision dig i.2 then 1 else 0)
  have hf : collisionFreeProj (I := Ctrl × B) queryDatabase dig k =
      controlled (fun _ => collisionFreeProj Prod.snd dig k) :=
    controlled_const_diagonal
      (fun i : Dev × Database V => if ¬ HasCollision dig i.2 ∧ dbSize i.2 ≤ k then 1 else 0)
  rw [hp, hf, query, controlled_mul_controlled, controlled_mul_controlled]
  refine normBound_controlled fun c => ?_
  cases hx : addr c with
  | some x =>
    refine normBound_collisionProj_atRegister_collisionFreeProj
      (W := fun y => Option (V y)) x (fun _ => id) dig (hΓ x) k _ ?_
    intro S hS
    have h := normBound_commutator_compressedQuery_valueProj (hC c x) S
    rw [valueProj, ← diagonal_one, diagonal_kronecker_diagonal] at h
    simp only [one_mul] at h
    apply h.mono
    rw [mul_assoc (2 : ℝ) k]
    gcongr
    · exact_mod_cast hS
    · exact hκ x
  | none =>
    have hz : collisionProj (I := Dev × Database V) Prod.snd dig *
        (C₀ c ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)) *
        collisionFreeProj Prod.snd dig k = 0 := by
      ext i j
      rw [collisionProj, collisionFreeProj, mul_diagonal, diagonal_mul, Matrix.zero_apply]
      by_cases hij : i.2 = j.2
      · rw [hij]
        by_cases hc : HasCollision dig j.2 <;> simp [hc]
      · simp [Matrix.one_apply_ne hij]
    dsimp only
    rw [hz]
    exact normBound_zero (by positivity)

end Cslib.Quantum.CompressedOracle
