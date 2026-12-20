/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Freivalds
public import CslibFrontier.Probability.SmallBias
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.SmallBias.Pointwise
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearMeasurements
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank

/-!
# Rank-sensitive matrix fingerprints from one small-bias block

Let `M` and `N` be matrices over `ZMod 2`, and let `r = (M - N).rank`. Draw all `t` probe
vectors together from an `ε`-biased distribution on `t * n` bits. The probability that every
probe gives the same matrix-vector product differs from `2 ^ (-t * r)` by at most
`(1 - 2 ^ (-t * r)) * ε`. The probes need not be independent.

The proof selects a row basis of the block matrix `1 ⊗ (M - N)`, whose rank is `t * r`.
Its independent parity measurements preserve small bias. The pointwise Fourier bound then
controls the probability that all measurements vanish. The selected basis is used only in
the proof; the verifier need not construct it or know the rank.

These are distributional soundness bounds. Their application to a seeded matrix-product
verifier is in `CslibFrontier.Algorithms.Lean.Freivalds.SmallBias`.

## Main results

* `Cslib.Probability.abs_mul_prob_forall_mulVec_eq_sub_one_le_of_smallBias`: the division-free
  deviation bound, including zero trials and rank zero.
* `Cslib.Probability.prob_forall_mulVec_eq_le_of_smallBias`: the acceptance-probability bound.
-/

public section

namespace Cslib.Probability

open Finset Matrix Cslib.BitString
open scoped BigOperators Kronecker

variable {m n κ : Type*} [Finite m] [Fintype n] [Fintype κ]
  [DecidableEq n] [DecidableEq κ]

private theorem bit_eq_bitEquiv_symm (b : Bool) : (bit b : ZMod 2) = bitEquiv.symm b := by
  cases b <;> simp

omit [Fintype n] [DecidableEq n] in
private theorem sum_bit_rows_ne_zero {r : ℕ} {c : Fin r → n → ZMod 2}
    (hc : LinearIndependent (ZMod 2) c) {S : Finset (Fin r)} (hS : S.Nonempty) :
    (∑ i ∈ S, fun j => bitEquiv (c i j)) ≠ 0 := by
  intro hz
  have hz' : ∑ i ∈ S, c i = 0 := by
    funext j
    have h := congrArg bitEquiv.symm (congrFun hz j)
    simpa only [Finset.sum_apply, map_sum, RingEquiv.symm_apply_apply, Pi.zero_apply,
      map_zero] using h
  obtain ⟨i, hi⟩ := hS
  have h := linearIndependent_iff'.mp hc S (fun _ => (1 : ZMod 2))
    (by simpa only [one_smul] using hz') i hi
  exact one_ne_zero h

private theorem abs_mul_prob_mulVec_zero_sub_one_le_of_smallBias
    {ε : ℝ} {X : PMF (n → Bool)} (hX : IsSmallBias ε X) (A : Matrix m n (ZMod 2)) :
    |(2 : ℝ) ^ A.rank *
        (X.toOuterMeasure {x | A *ᵥ (fun j => bitEquiv.symm (x j)) = 0}).toReal - 1| ≤
      (2 ^ A.rank - 1) * ε := by
  classical
  let B := Cslib.ForMathlib.Matrix.selectRowBasis A
  let c : Fin A.rank → n → Bool := fun i j => bitEquiv (A (B.rowIdx i) j)
  let f : (n → Bool) → Fin A.rank → Bool := fun x i => c i ⬝ᵥ x
  have hf : IsSmallBias ε (X.map f) := by
    apply isKWiseSmallBias_card_iff.mp
    apply hX.isKWiseSmallBias_map_dotProduct
    intro S hS _
    exact sum_bit_rows_ne_zero B.linearIndependent_rows hS
  have hf_apply (x : n → Bool) (i : Fin A.rank) :
      f x i = bitEquiv (((A.submatrix B.rowIdx id) *ᵥ
        (fun j => bitEquiv.symm (x j))) i) := by
    simp only [f, c, mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      map_sum, map_mul, RingEquiv.apply_symm_apply]
  have hevent (x : n → Bool) :
      f x = 0 ↔ A *ᵥ (fun j => bitEquiv.symm (x j)) = 0 := by
    rw [show A *ᵥ (fun j => bitEquiv.symm (x j)) = 0 ↔
      (A.submatrix B.rowIdx id) *ᵥ (fun j => bitEquiv.symm (x j)) = 0 by
        simpa only [mulVec_zero] using
          B.mulVec_eq_iff (fun j => bitEquiv.symm (x j)) 0]
    simp only [funext_iff, hf_apply, Pi.zero_apply, RingEquiv.map_eq_zero_iff]
  have hmass : (X.map f) 0 =
      X.toOuterMeasure {x | A *ᵥ (fun j => bitEquiv.symm (x j)) = 0} := by
    rw [PMF.map_apply_eq_toOuterMeasure]
    exact congrArg X.toOuterMeasure (Set.ext hevent)
  have h := hf.abs_density_sub_one_le 0
  simpa only [density_apply, Fintype.card_fin, hmass] using h

/-- The joint probability that two `𝔽₂` matrices agree on every probe from one `ε`-biased
block is within `(1 - 2 ^ (-t * r)) * ε` of `2 ^ (-t * r)`, in division-free form, where
`t` is the number of probes and `r` is their difference's rank. No independence among probes
is assumed. -/
theorem abs_mul_prob_forall_mulVec_eq_sub_one_le_of_smallBias
    {ε : ℝ} {X : PMF (κ × n → Bool)} (hX : IsSmallBias ε X)
    (M N : Matrix m n (ZMod 2)) :
    |(2 : ℝ) ^ (Fintype.card κ * (M - N).rank) *
        (X.toOuterMeasure {x | ∀ t : κ,
          M *ᵥ (fun j => bit (x (t, j))) =
            N *ᵥ (fun j => bit (x (t, j)))}).toReal - 1| ≤
      (2 ^ (Fintype.card κ * (M - N).rank) - 1) * ε := by
  classical
  let A := (1 : Matrix κ κ (ZMod 2)) ⊗ₖ (M - N)
  have hevent : {x : κ × n → Bool | A *ᵥ (fun j => bitEquiv.symm (x j)) = 0} =
      {x | ∀ t : κ, M *ᵥ (fun j => bit (x (t, j))) =
        N *ᵥ (fun j => bit (x (t, j)))} := by
    ext x
    simp only [Set.mem_ofPred_eq, funext_iff, Prod.forall, A,
      Cslib.ForMathlib.Matrix.one_kronecker_mulVec_apply, Pi.zero_apply, sub_mulVec,
      Pi.sub_apply, sub_eq_zero, bit_eq_bitEquiv_symm]
  have hrank : A.rank = Fintype.card κ * (M - N).rank := by
    simp only [A, rank_kronecker, rank_one]
  simpa only [hevent, hrank] using
    abs_mul_prob_mulVec_zero_sub_one_le_of_smallBias hX A

/-- Rank-sensitive soundness for a whole small-bias probe block. With `t` probes and error
matrix rank `r`, acceptance is at most `2 ^ (-t * r) + (1 - 2 ^ (-t * r)) * ε`. -/
theorem prob_forall_mulVec_eq_le_of_smallBias
    {ε : ℝ} {X : PMF (κ × n → Bool)} (hX : IsSmallBias ε X)
    (M N : Matrix m n (ZMod 2)) :
    (X.toOuterMeasure {x | ∀ t : κ,
      M *ᵥ (fun j => bit (x (t, j))) =
        N *ᵥ (fun j => bit (x (t, j)))}).toReal ≤
      (1 + (2 ^ (Fintype.card κ * (M - N).rank) - 1) * ε) /
        (2 : ℝ) ^ (Fintype.card κ * (M - N).rank) := by
  have h := (le_abs_self _).trans
    (abs_mul_prob_forall_mulVec_eq_sub_one_le_of_smallBias hX M N)
  rw [le_div_iff₀ (by positivity)]
  linarith

end Cslib.Probability
