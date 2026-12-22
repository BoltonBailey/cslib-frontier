/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.QueryMeasurement
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.TypedLayout

/-!
# First-hit measurements on a typed wire layout

The abstract first-hit bound [DonFehrMajenzSchaffner2022, Section 3] also holds on
the entire wire space of `typedDenseQuery`. On valid encodings the hit predicate must
agree with the abstract predicate. Off the image of the embedding the query acts as
the identity, so the commutator vanishes there for any diagonal test. This permits
initial vectors with amplitude on invalid encodings.

## Main results

* `norm_commutator_embedOp_diagonal` reduces the norm to the valid coordinates.
* `sum_norm_sq_commutator_typedDenseQuery_outcomeProj_le` retains the abstract constant
  for any injection of the value types into fixed-width strings.
-/

public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset

section Embed

variable {A W : Type*} [Fintype A] [Fintype W] [DecidableEq A] [DecidableEq W]
  (e : A ↪ W)

/-- The commutator of an embedded operator with a diagonal test acts only on the
embedded subspace. The input vector can be arbitrary. -/
theorem norm_commutator_embedOp_diagonal (M : Matrix A A ℂ) (d : W → ℂ)
    (φ : EuclideanSpace ℂ W) :
    ‖(embedOp e M * diagonal d - diagonal d * embedOp e M).toEuclideanLin φ‖ =
      ‖(M * diagonal (d ∘ e) - diagonal (d ∘ e) * M).toEuclideanLin (restrictVec e φ)‖ := by
  rw [← norm_embedVec (e := e)]
  congr 1
  refine ext_restrictVec_complVec (e := e) ?_ ?_
  · rw [restrictVec_embedVec]
    ext a
    simp only [restrictVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
    rw [sum_embed e]
    simp [embedOp, mul_diagonal, diagonal_mul]
  · rw [complVec_embedVec]
    ext c
    simp only [complVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
    rw [sum_embed e]
    simp only [embedOp, Matrix.sub_apply, mul_diagonal, diagonal_mul,
      blockEmbed_apply_compl_embed, blockEmbed_apply_compl, zero_mul, mul_zero, sub_zero,
      sum_const_zero, zero_add, PiLp.zero_apply]
    refine sum_eq_zero fun x _ => ?_
    by_cases h : c = x <;> simp [Matrix.one_apply, h]

variable {X : Type*} [Fintype X] [LinearOrder X] {hit : X → A → Prop}
  [∀ x a, Decidable (hit x a)] {hit' : X → W → Prop} [∀ x w, Decidable (hit' x w)]

/-- Lift a first-hit bound along any injection. Only values on the image of `e`
constrain the wire predicate. -/
theorem sum_norm_sq_commutator_embedOp_outcomeProj_le
    (M : Matrix A A ℂ) (hhit : ∀ x a, hit' x (e a) ↔ hit x a) {b : ℝ}
    (h : ∀ ψ : EuclideanSpace ℂ A,
      ∑ i, ‖(M * outcomeProj hit i - outcomeProj hit i * M).toEuclideanLin ψ‖ ^ 2 ≤
        b ^ 2 * ‖ψ‖ ^ 2) (φ : EuclideanSpace ℂ W) :
    ∑ i, ‖(embedOp e M * outcomeProj hit' i - outcomeProj hit' i * embedOp e M).toEuclideanLin
      φ‖ ^ 2 ≤ b ^ 2 * ‖φ‖ ^ 2 := by
  have hd (i : Option X) :
      diagonal ((fun w => if firstHit hit' w = i then (1 : ℂ) else 0) ∘ e) =
        outcomeProj hit i := by
    rw [outcomeProj_eq]
    congr 1
    funext a
    simp only [Function.comp_apply, firstHit_eq_of_iff (fun x => hhit x a)]
  simp only [outcomeProj_eq hit', norm_commutator_embedOp_diagonal, hd]
  refine (h _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [norm_sq_eq_restrictVec_add_complVec (e := e) φ]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Embed

variable {X R Ctrl : Type*} [Fintype X] [LinearOrder X] [Fintype R] [DecidableEq R]
  [Fintype Ctrl] [DecidableEq Ctrl] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {w : ℕ}

/-- The sum of squared commutator norms for the encoded XOR query. The bound
depends on the fraction of hits in each alphabet, independently of the wire width. -/
theorem sum_norm_sq_commutator_typedDenseQuery_outcomeProj_le
    (enc : (x : X) → V x ↪ (Fin w → Bool)) (addr : Ctrl → Option X)
    (Rx : (x : X) → Finset (V x))
    {hit : X → Ctrl × (((Fin w → Bool) × R) × DenseWires X w) → Prop}
    [∀ x b, Decidable (hit x b)]
    (hhit : ∀ x b, hit x (typedCtrlDbEmbed ((Fin w → Bool) × R) Ctrl enc b) ↔
      queryHit Rx x b)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x, Real.sqrt (2 * (Rx x).card / Fintype.card (V x)) ≤ ε)
    (φ : EuclideanSpace ℂ (Ctrl × (((Fin w → Bool) × R) × DenseWires X w))) :
    ∑ i, ‖(typedDenseQuery R enc addr * outcomeProj hit i -
      outcomeProj hit i * typedDenseQuery R enc addr).toEuclideanLin φ‖ ^ 2 ≤
      (8 * ε) ^ 2 * ‖φ‖ ^ 2 :=
  sum_norm_sq_commutator_embedOp_outcomeProj_le _ _ hhit
    (sum_norm_sq_commutator_query_outcomeProj_le addr
      (fun _ x o => typedXorCtrl_mem_unitaryGroup R (enc x) o) (fun _ => 1) Rx hε0 hε) φ

end Cslib.Quantum.CompressedOracle
