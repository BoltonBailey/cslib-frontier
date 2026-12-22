/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Collision
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.TypedLayout
import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.TypedMeasurement

/-!
# Collision bounds on typed wire registers

The query embeds the entire database. On an unused encoding its action is the
identity, so it cannot create a collision. The read embeds just one cell and
can still act when another cell contains an unused word. We apply the register
lemma to the read and require correct decoding only at that address.

Both estimates bound the transition from collision-free inputs with at most
`k` occupied cells to outputs with a repeated digest. The relevant alphabet
size is the number of values at an address, independent of the encoding width.
-/

public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset TableRegister

section Lift

private theorem commutator_mul_diagonal_of_disjoint {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (d f : I → ℂ) (hd : ∀ i, d i * f i = 0) :
    (U * diagonal d - diagonal d * U) * diagonal f = -(diagonal d * U * diagonal f) := by
  rw [sub_mul, Matrix.mul_assoc U, diagonal_mul_diagonal]
  simp [hd]

variable {A W : Type*} [Fintype A] [Fintype W] [DecidableEq A] [DecidableEq W]

/-- An operator between disjoint diagonal tests acts only on the embedded basis.
The identity on unused encodings cannot move amplitude between the tests. -/
private theorem normBound_diagonal_embedOp_diagonal (e : A ↪ W) (M : Matrix A A ℂ)
    (p q : W → ℂ) (hpq : ∀ i, p i * q i = 0) {b : ℝ} (hb : 0 ≤ b)
    (h : NormBound (diagonal (p ∘ e) * M * diagonal (q ∘ e)) b) :
    NormBound (diagonal p * embedOp e M * diagonal q) b := by
  have hv (φ : EuclideanSpace ℂ W) :
      restrictVec e ((diagonal q).toEuclideanLin φ) =
        (diagonal (q ∘ e)).toEuclideanLin (restrictVec e φ) := by
    ext a
    simp [restrictVec, Matrix.toLpLin_apply, mulVec_diagonal]
  intro φ
  have hn := norm_commutator_embedOp_diagonal e M p ((diagonal q).toEuclideanLin φ)
  rw [← toEuclideanLin_mul_apply, commutator_mul_diagonal_of_disjoint _ _ _ hpq, hv,
    ← toEuclideanLin_mul_apply,
    commutator_mul_diagonal_of_disjoint _ (p ∘ e) (q ∘ e) (fun a => hpq (e a)),
    map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, norm_neg, norm_neg] at hn
  rw [hn]
  refine (h _).trans (mul_le_mul_of_nonneg_left ?_ hb)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq_eq_restrictVec_add_complVec (e := e) φ]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Lift

variable {X Ctrl : Type*} [Fintype X] [DecidableEq X] [Fintype Ctrl] [DecidableEq Ctrl]
  {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {w : ℕ} {T : Type*} [DecidableEq T]

/-- The transition bound holds on arbitrary wires, including unused code words.
The decoding is constrained only on embedded databases. -/
theorem normBound_collisionProj_typedDenseQuery_collisionFreeProj (R : Type*) [Fintype R]
    [DecidableEq R] (enc : (x : X) → V x ↪ (Fin w → Bool)) (addr : Ctrl → Option X)
    (dec : DenseWires X w → Database V) (hd : Function.LeftInverse dec (typedDbEmbed enc))
    (dig : (x : X) → V x → T) {Γ κ : ℕ}
    (hΓ : ∀ x y, x ≠ y → ∀ u : V y, (univ.filter fun v : V x => dig x v = dig y u).card ≤ Γ)
    (hκ0 : 0 < κ) (hκ : ∀ x, κ ≤ Fintype.card (V x)) (k : ℕ) :
    NormBound (collisionProj (dec ∘ queryDatabase) dig * typedDenseQuery R enc addr *
        collisionFreeProj (dec ∘ queryDatabase) dig k)
      (2 * Real.sqrt (2 * k * Γ / κ)) := by
  unfold typedDenseQuery collisionProj collisionFreeProj
  apply normBound_diagonal_embedOp_diagonal _ _ _ _ _ (by positivity)
  · simp only [Function.comp_def, typedCtrlDbEmbed_apply, queryDatabase, hd _]
    exact normBound_collisionProj_query_collisionFreeProj dig hΓ hκ0 hκ k addr
      (fun _ x o => typedXorCtrl_mem_unitaryGroup R (enc x) o) (fun _ => 1)
  · intro i
    by_cases h : HasCollision dig (dec (queryDatabase i)) <;> simp [h]

/-- The read bound only constrains the decoder at the queried address. -/
theorem normBound_collisionProj_typedReadReg_collisionFreeProj (x : X)
    (enc : V x ↪ (Fin w → Bool)) (dec : (y : X) → (Fin (w + 1) → Bool) → Option (V y))
    (hd : Function.LeftInverse (dec x) (typedRegEmbed enc))
    (dig : (x : X) → V x → T) {Γ : ℕ}
    (hΓ : ∀ y, x ≠ y → ∀ u : V y, (univ.filter fun v : V x => dig x v = dig y u).card ≤ Γ)
    (k : ℕ) :
    let db := fun i : (Fin w → Bool) × DenseWires X w => fun y => dec y (i.2 y)
    NormBound (collisionProj db dig *
        atRegister (W := fun _ : X => Fin (w + 1) → Bool) x (typedReadReg enc) *
        collisionFreeProj db dig k)
      (2 * Real.sqrt (2 * k * Γ / Fintype.card (V x))) := by
  refine normBound_collisionProj_atRegister_collisionFreeProj x dec dig hΓ k _ ?_
  intro S hS
  let p := fun a => ∃ v ∈ S, dec x a = some v
  have hp : ∀ o, p (typedRegEmbed enc o) ↔ ∃ v ∈ S, o = some v := fun o => by
    simp only [p, hd o]
  have he : (fun i : (Fin w → Bool) × (Fin (w + 1) → Bool) =>
        (dec x i.2).elim (0 : ℂ) fun v => if v ∈ S then 1 else 0) =
      fun i => if p i.2 then 1 else 0 := by
    funext i
    unfold p
    cases dec x i.2 <;> simp
  dsimp only
  rw [he]
  apply (normBound_commutator_typedReadReg enc S p hp).mono
  rw [mul_assoc (2 : ℝ) k]
  gcongr
  exact_mod_cast hS

end Cslib.Quantum.CompressedOracle
