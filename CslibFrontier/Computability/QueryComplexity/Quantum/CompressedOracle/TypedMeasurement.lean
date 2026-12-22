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

A read acts on the scratch word and one register even when another register has
an invalid encoding. We apply the same argument locally at the selected cell.
The other registers' tests commute with the read.

## Main results

* `norm_commutator_embedOp_diagonal` reduces the norm to the valid coordinates.
* `sum_norm_sq_commutator_typedDenseQuery_outcomeProj_le` retains the abstract constant
  for any injection of the value types into fixed-width strings.
* `sum_norm_sq_commutator_typedReadReg_outcomeProj_le` uses only the marked fraction
  at the address being read.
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

section Query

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

end Query

section Read

open TableRegister
open scoped Kronecker

variable {V : Type*} [Fintype V] [DecidableEq V] {w : ℕ}

/-- Reading a single register nearly commutes with the test for a marked value.
The test may classify an unused code word arbitrarily. -/
theorem normBound_commutator_typedReadReg (enc : V ↪ (Fin w → Bool))
    (R : Finset V) (p : (Fin (w + 1) → Bool) → Prop) [DecidablePred p]
    (hp : ∀ o, p (typedRegEmbed enc o) ↔ ∃ v ∈ R, o = some v) :
    let P := diagonal fun b : (Fin w → Bool) × (Fin (w + 1) → Bool) =>
      if p b.2 then (1 : ℂ) else 0
    NormBound (typedReadReg enc * P - P * typedReadReg enc)
      (2 * Real.sqrt (2 * R.card / Fintype.card V)) := by
  intro P φ
  have hd : diagonal ((fun b : (Fin w → Bool) × (Fin (w + 1) → Bool) =>
      if p b.2 then (1 : ℂ) else 0) ∘ typedReadEmbed enc) =
      (1 : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) ⊗ₖ valueProj R := by
    rw [valueProj, ← diagonal_one, diagonal_kronecker_diagonal]
    congr 1
    funext b
    change (if p (typedRegEmbed enc b.2) then (1 : ℂ) else 0) = _
    rw [if_congr (hp _) rfl rfl]
    cases b.2 <;> simp
  unfold P typedReadReg
  rw [norm_commutator_embedOp_diagonal, hd]
  apply (normBound_commutator_compressedQuery_valueProj
    (typedScratchXor_mem_unitaryGroup enc) R _).trans
  gcongr
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq_eq_restrictVec_add_complVec (e := typedReadEmbed enc) φ]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {X : Type*} [Fintype X] [LinearOrder X]

/-- The first-hit bound on all registers during a read of register `x`.
Only the predicate at `x` must agree with the abstract test on valid codes. -/
theorem sum_norm_sq_commutator_typedReadReg_outcomeProj_le
    (enc : V ↪ (Fin w → Bool)) (R : Finset V) (x : X)
    (p : X → (Fin (w + 1) → Bool) → Prop) [∀ y, DecidablePred (p y)]
    (hp : ∀ o, p x (typedRegEmbed enc o) ↔ ∃ v ∈ R, o = some v)
    (φ : EuclideanSpace ℂ ((Fin w → Bool) × DenseWires X w)) :
    let hit := fun y (b : (Fin w → Bool) × DenseWires X w) => p y (b.2 y)
    let O := atRegister (W := fun _ : X => Fin (w + 1) → Bool) x (typedReadReg enc)
    ∑ i, ‖(O * outcomeProj hit i - outcomeProj hit i * O).toEuclideanLin φ‖ ^ 2 ≤
      (8 * Real.sqrt (2 * R.card / Fintype.card V)) ^ 2 * ‖φ‖ ^ 2 := by
  intro hit O
  have ha : NormBound (O * hitProj hit x - hitProj hit x * O)
      (2 * Real.sqrt (2 * R.card / Fintype.card V)) := by
    have h := normBound_atRegister (V := fun _ : X => Fin (w + 1) → Bool) (x := x)
      (normBound_commutator_typedReadReg enc R (p x) hp)
    rw [atRegister_sub, atRegister_mul, atRegister_mul, atRegister_diagonal] at h
    exact h
  have hc (y : X) (hy : y ≠ x) : O * hitProj hit y = hitProj hit y * O :=
    atRegister_mul_diagonal (V := fun _ : X => Fin (w + 1) → Bool) x _ fun _ _ hij =>
      if_congr (iff_of_eq (congrArg (p y) (hij y hy))) rfl rfl
  have ho : O * noHitOffProj hit x = noHitOffProj hit x * O :=
    atRegister_mul_diagonal (V := fun _ : X => Fin (w + 1) → Bool) x _ fun _ _ hij =>
      if_congr (forall_congr' fun y => imp_congr_right fun hy =>
        not_congr (iff_of_eq (congrArg (p y) (hij y hy)))) rfl rfl
  have hb := normBound_commutator_noHitProj hit O x ho ha
  apply sum_norm_sq_commutator_outcomeProj_le_of_normBound O swapNone none _ _ φ
  · simp only [swapNone_toEuclideanLin_single]
    exact EuclideanSpace.orthonormal_single
  · exact (normBound_commutator_purifiedMeas O x hc swapNone swapNone_mem_unitaryGroup
      ha hb).mono (le_of_eq (by ring))

end Read

end Cslib.Quantum.CompressedOracle
