/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.OfflineCompression
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.OnlineCompression
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PolyhedronHeight
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.SignRounding
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Epoch Generator Commitments and Dimension-Polynomial Bit Budgets

This module formalizes the online commitment and fiber-extension component of Theorem 4
(Online compression, §4.2, p. 16; proof in §5, application in §3 of
[OpenAI2026StronglyPolynomialLP]): at the start of every restart epoch, before any future minor
requests are known, sign-preserving lattice rounding (`exists_bounded_sign_representative`) fixes a
bounded rational commitment `γ : J → ℚ` on the current dissociated generator set `J` whose bit
length is bounded by a fixed dimension-only polynomial `onlineMinorBitPolynomial` and which
simultaneously extends across every accepted online request to a global four-term clipped
assignment.

1. **Affine sign commitment** (`commitHeight`, `normalizeCommit`,
   `exists_bounded_affine_representative`, `projection_tests_of_requestSigns`,
   `exists_bounded_projection_commit`): normalizes a homogeneous sign representative on `(x, 1)`
   so that every bounded integer halfspace containing `x` also contains `γ`.
2. **Uniform epoch bit-budget polynomial** (`fiberCommitCap`, `fiberProjectionBudget`,
   `fiberPinnedHeight`, `onlineMinorBitFormula`, `onlineMinorBitPolynomial`,
   `fiber_manuscript_value_height`): aggregates auxiliary completion dimensions `d ≤ (N + 1) ^ 6`
   into a single polynomial exponent `onlineMinorBitPolynomial.eval N` independent of the input
   scalars and request transcript.
3. **Epoch realization and accepted-request extension** (`epochRowHeight`, `epochCommit`,
   `ValidEpochCommit`, `epochCommit_valid`, `epochValueCap`, `epoch_realization`,
   `epoch_commit_extends_accepted`, `seventeen_units_le_clip_precision`): combines
   `preserves_generator_fiber`, `exists_small_rat_feasible_with_fixed`, and
   `exists_completed_affineFamily` to prove that every accepted online request in an epoch extends
   to one common bounded assignment accurate on all clipped 4-term comparisons.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.commitHeight`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.normalizeCommit`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.fiberCommitCap`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.fiberProjectionBudget`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.onlineMinorBitPolynomial`: uniform
  commitment height caps and polynomial bit-length envelope.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.epochRowHeight`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.epochCommit`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.ValidEpochCommit`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.epochValueCap`: per-epoch commitment
  predicate and global assignment height cap.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_bounded_affine_representative`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_bounded_projection_commit`:
  bounded rational commitments preserving all bounded integer halfspaces.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.fiber_manuscript_value_height`:
  dimension-polynomial bit-length bound `2 ^ (onlineMinorBitPolynomial.eval N)` at Section 3
  constants.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.epoch_realization`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.epoch_commit_extends_accepted`:
  every set of accepted online requests in an epoch extends to one common clipped assignment
  consistent with the predetermined generator commitment.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Theorem 4 (Online compression, §4.2, p. 16; proof in §5, application in §3)
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Compression.{Commit,CommitCap,BitBudget,Epoch}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open SignType
open scoped BigOperators Matrix

section GeneratorCommitment

/-- Strict numerator and denominator height cap for a normalized sign-preserving commitment. -/
@[expose] def commitHeight (d M : ℕ) : ℕ := comparisonRadix (d + 1) M ^ (d + 1)

/-- Polynomial binary-logarithm bound on `commitHeight d M`. -/
theorem commitHeight_log2_le (d M : ℕ) :
    (commitHeight d M).log2 ≤ ((d + M.log2 + 4) * (d + 1) + M.log2 + 4) * (d + 1) := by
  let p := d + 1
  let m := M.log2 + 1
  let t := 2 + p + m
  let h := t * p
  have hbase : 4 * p * M ≤ 2 ^ t := calc
    _ ≤ (2 ^ 2 * 2 ^ p) * 2 ^ m :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 p.lt_two_pow_self.le) M.lt_log2_self.le
    _ = _ := by rw [← pow_add, ← pow_add]
  have hone : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hD : directionBound p M ≤ 2 ^ (h + 1) := by
    unfold directionBound
    calc
      _ ≤ (2 ^ t) ^ p + 1 := Nat.add_le_add_right (Nat.pow_le_pow_left hbase p) 1
      _ = 2 ^ h + 1 := by rw [← pow_mul]
      _ ≤ 2 ^ (h + 1) := by rw [pow_succ]; omega
  let k := 1 + m + (h + 1)
  have hr : 2 * M * directionBound p M ≤ 2 ^ k := calc
    _ ≤ (2 ^ 1 * 2 ^ m) * 2 ^ (h + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 M.lt_log2_self.le) hD
    _ = _ := by rw [← pow_add, ← pow_add]
  have hk : 2 ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k from by dsimp [k]; omega)
  have hradix : comparisonRadix p M ≤ 2 ^ (k + 1) := by
    rw [comparisonRadix, pow_succ]
    omega
  have hp : commitHeight d M ≤ 2 ^ ((k + 1) * p) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hradix p
  have hlog : (commitHeight d M).log2 ≤ (k + 1) * p := by
    by_cases hz : commitHeight d M = 0
    · simp [hz]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt hz).mpr (hp.trans_lt
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))
  convert hlog using 1
  dsimp [k, h, t, m, p]
  ring

/-- Divide the first `d` coordinates of a homogeneous representative by its last coordinate. -/
@[expose] def normalizeCommit {d : ℕ} (z : Fin (d + 1) → ℤ) (i : Fin d) : ℚ :=
  (z i.castSucc : ℚ) / (z (Fin.last d) : ℚ)

/-- A homogeneous sign representative for `(x, 1)` normalizes to a bounded rational vector
preserving exact signs of all affine forms of `ℓ₁` budget `M`. -/
theorem normalizeCommit_spec_of_height {d M H : ℕ} (x : Fin d → ℝ) (hM : 0 < M)
    (z : Fin (d + 1) → ℤ) (hzb : ∀ i, (z i).natAbs < H)
    (hz : ∀ a : Fin (d + 1) → ℤ, (∑ i, |a i|) ≤ (M : ℤ) →
      sign (dotProduct a z) = sign (dotProduct (realCoordinates a) (Fin.snoc x 1))) :
    0 < z (Fin.last d) ∧
    (∀ i, (normalizeCommit z i).num.natAbs < H ∧ (normalizeCommit z i).den < H) ∧
    (∀ (a : Fin d → ℤ) (c : ℤ), (∑ i, |a i|) + |c| ≤ (M : ℤ) →
      sign (requestForm (fun i => (normalizeCommit z i : ℝ)) a + c) =
        sign (requestForm x a + c)) ∧
    RequestSigns x (fun i => (normalizeCommit z i : ℝ)) M := by
  classical
  let q := z (Fin.last d)
  have test (a : Fin d → ℤ) (c : ℤ) (ha : (∑ i, |a i|) + |c| ≤ (M : ℤ)) :
      sign ((∑ i, a i * z i.castSucc) + c * q) = sign (requestForm x a + c) := by
    have h := hz (Fin.snoc a c) (by simpa [Fin.sum_univ_castSucc] using ha)
    simpa [q, requestForm, realCoordinates, dotProduct, Fin.sum_univ_castSucc] using h
  have hq : 0 < q := sign_eq_one_iff.mp (by
    have hm' : (1 : ℤ) ≤ M := by exact_mod_cast hM
    have h := test (fun _ => 0) 1 (by simpa using hm')
    simpa [requestForm] using h)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let γ : Fin d → ℚ := fun i => (z i.castSucc : ℚ) / (q : ℚ)
  have hsign (a : Fin d → ℤ) (c : ℤ) (ha : (∑ i, |a i|) + |c| ≤ (M : ℤ)) :
      sign (requestForm (fun i => (γ i : ℝ)) a + c) = sign (requestForm x a + c) := by
    have hnorm : requestForm (fun i => (γ i : ℝ)) a + c =
        (((∑ i, a i * z i.castSucc) + c * q : ℤ) : ℝ) / (q : ℝ) := by
      simp only [requestForm, γ, Rat.cast_div, Rat.cast_intCast, Int.cast_add, Int.cast_sum,
        Int.cast_mul, ← mul_div_assoc, ← Finset.sum_div]
      field_simp [hqr.ne']
    rw [hnorm, div_eq_mul_inv, sign_mul, sign_pos (inv_pos.mpr hqr), mul_one, sign_intCast]
    exact test a c ha
  refine ⟨hq, ?_, hsign, ?_⟩
  · intro i
    obtain ⟨hn, hd⟩ := reduced_fraction_height (z i.castSucc) q hq.ne'
    exact ⟨hn.trans_lt (hzb _), hd.trans_lt (hzb _)⟩
  · intro a c hbudget
    have ha : (∑ i, |a i|) + |c| ≤ (M : ℤ) := by exact_mod_cast hbudget
    calc
      _ ↔ 0 ≤ sign (requestForm x a + c) := sign_nonneg_iff.symm
      _ ↔ 0 ≤ sign (requestForm (fun i => (γ i : ℝ)) a + c) := by rw [hsign a c ha]
      _ ↔ _ := sign_nonneg_iff

/-- Specialization of `normalizeCommit_spec_of_height` to `commitHeight d M`. -/
theorem normalizeCommit_spec {d M : ℕ} (x : Fin d → ℝ) (hM : 0 < M)
    (z : Fin (d + 1) → ℤ)
    (hzb : ∀ i, |z i| < (comparisonRadix (d + 1) M : ℤ) ^ (d + 1))
    (hz : ∀ a : Fin (d + 1) → ℤ, (∑ i, |a i|) ≤ (M : ℤ) →
      sign (dotProduct a z) = sign (dotProduct (realCoordinates a) (Fin.snoc x 1))) :
    0 < z (Fin.last d) ∧
    (∀ i, (normalizeCommit z i).num.natAbs < commitHeight d M ∧
      (normalizeCommit z i).den < commitHeight d M) ∧
    (∀ (a : Fin d → ℤ) (c : ℤ), (∑ i, |a i|) + |c| ≤ (M : ℤ) →
      sign (requestForm (fun i => (normalizeCommit z i : ℝ)) a + c) =
        sign (requestForm x a + c)) ∧
    RequestSigns x (fun i => (normalizeCommit z i : ℝ)) M := by
  apply normalizeCommit_spec_of_height x hM z _ hz
  intro i
  have h : ((z i).natAbs : ℤ) < (commitHeight d M : ℤ) := by
    simpa [commitHeight, Int.natCast_natAbs] using hzb i
  exact_mod_cast h

/-- Existence of a bounded rational vector preserving exact signs (including `0`) of every affine
integer form of `ℓ₁` budget `M`. -/
theorem exists_bounded_affine_representative {d M : ℕ} (x : Fin d → ℝ) (hM : 0 < M) :
    ∃ γ : Fin d → ℚ,
      (∀ i, (γ i).num.natAbs < commitHeight d M ∧ (γ i).den < commitHeight d M) ∧
      (∀ (a : Fin d → ℤ) (c : ℤ), (∑ i, |a i|) + |c| ≤ (M : ℤ) →
        sign (requestForm (fun i => (γ i : ℝ)) a + c) = sign (requestForm x a + c)) ∧
      RequestSigns x (fun i => (γ i : ℝ)) M := by
  obtain ⟨z, hzb, hz⟩ := exists_bounded_sign_representative (Nat.succ_pos d) hM (Fin.snoc x (1 : ℝ))
  exact ⟨normalizeCommit z, (normalizeCommit_spec x hM z hzb hz).2⟩

/-- Reindexing a `RequestSigns` witness preserves all integer halfspaces with box height `≤ Q`. -/
theorem projection_tests_of_requestSigns {κ : Type*} [Fintype κ] {d : ℕ} (e : κ ≃ Fin d)
    (x : κ → ℝ) (γ : Fin d → ℚ) (Q : ℕ)
    (hγ : RequestSigns (fun i => x (e.symm i)) (fun i => (γ i : ℝ)) ((d + 1) * Q + 1)) :
    ∀ (a : κ → ℤ) (b : ℤ), (∀ i, (a i).natAbs ≤ Q) → b.natAbs ≤ Q →
      (∑ i, (a i : ℝ) * x i) ≤ b → (∑ i, (a i : ℝ) * (γ (e i) : ℝ)) ≤ b := by
  classical
  let M := (d + 1) * Q + 1
  have hcard : Fintype.card κ = d := (Fintype.card_congr e).trans (Fintype.card_fin d)
  intro a b ha hbc hx
  let a' := fun i => -a (e.symm i)
  have hsum : (∑ i : κ, |(a i : ℝ)|) ≤ Fintype.card κ * (Q : ℝ) := calc
    _ ≤ ∑ _ : κ, (Q : ℝ) := Finset.sum_le_sum fun i _ => by
      exact_mod_cast (Int.natCast_natAbs (a i)) ▸
        (show ((a i).natAbs : ℤ) ≤ (Q : ℤ) from by exact_mod_cast ha i)
    _ = _ := by simp
  have hb' : |(b : ℝ)| ≤ Q := by
    exact_mod_cast (Int.natCast_natAbs b) ▸
      (show ((b.natAbs : ℕ) : ℤ) ≤ (Q : ℤ) from by exact_mod_cast hbc)
  have hbudget : (∑ i, |(a' i : ℝ)|) + |(b : ℝ)| ≤ M := by
    simp only [a', Int.cast_neg, abs_neg]
    rw [e.symm.sum_comp (fun i => |(a i : ℝ)|)]
    dsimp [M]
    push_cast
    rw [hcard] at hsum
    linarith
  have evaluate (w : κ → ℝ) :
      requestForm (fun i => w (e.symm i)) a' = -(∑ i, (a i : ℝ) * w i) := by
    simp only [requestForm, a', Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    rw [e.symm.sum_comp (fun i => (a i : ℝ) * w i)]
  have htest := (hγ a' b hbudget).mp (by rw [evaluate]; linarith)
  have heval := evaluate (fun i => (γ (e i) : ℝ))
  simp only [Equiv.apply_symm_apply] at heval
  rw [heval] at htest
  linarith

/-- Every `x : κ → ℝ` admits a bounded rational commitment obeying all integer halfspaces with
coefficients and constant bounded by `Q`. -/
theorem exists_bounded_projection_commit {κ : Type*} [Fintype κ] (x : κ → ℝ) (Q : ℕ) :
    ∃ γ : κ → ℚ,
      (∀ i, (γ i).num.natAbs < commitHeight (Fintype.card κ) ((Fintype.card κ + 1) * Q + 1) ∧
        (γ i).den < commitHeight (Fintype.card κ) ((Fintype.card κ + 1) * Q + 1)) ∧
      ∀ (a : κ → ℤ) (b : ℤ), (∀ i, (a i).natAbs ≤ Q) → b.natAbs ≤ Q →
        (∑ i, (a i : ℝ) * x i) ≤ b → (∑ i, (a i : ℝ) * (γ i : ℝ)) ≤ b := by
  classical
  let e := Fintype.equivFin κ
  let M := (Fintype.card κ + 1) * Q + 1
  obtain ⟨γ, hb, _, hγ⟩ :=
    exists_bounded_affine_representative (M := M) (fun i => x (e.symm i)) (Nat.succ_pos _)
  exact ⟨fun i => γ (e i), fun i => hb (e i), projection_tests_of_requestSigns e x γ Q hγ⟩

/-- Unified height cap covering both existential (`commitHeight`) and computed (`radixWidth`)
epoch commitments. -/
@[expose] def fiberCommitCap (d M : ℕ) : ℕ :=
  max (commitHeight d M) (2 ^ (radixWidth (d + 1) M * (d + 1)))

/-- `commitHeight` is bounded by `fiberCommitCap`. -/
theorem commitHeight_le_fiberCommitCap (d M : ℕ) : commitHeight d M ≤ fiberCommitCap d M :=
  le_max_left _ _

/-- Any natural of bit-size `≤ radixWidth (d + 1) M * (d + 1)` lies strictly below
`fiberCommitCap d M`. -/
theorem computed_lt_fiberCommitCap {d M a : ℕ}
    (ha : a.size ≤ radixWidth (d + 1) M * (d + 1)) : a < fiberCommitCap d M :=
  (Nat.size_le.mp ha).trans_le (le_max_right _ _)

/-- Polynomial exponent formula for `fiberCommitCap d M` when `M ≤ 2 ^ m`. -/
@[expose] def fiberCommitCapFormula {R : Type*} [CommSemiring R] (d m : R) : R :=
  ((m + 1) + (4 * (d + 2) + (m + 1) + 6) * (d + 2) + 3) * (d + 1)

/-- Power-of-two envelope for `fiberCommitCap d M`. -/
theorem fiberCommitCap_le_two_pow (d M m : ℕ) (hM : M ≤ 2 ^ m) :
    fiberCommitCap d M ≤ 2 ^ (fiberCommitCapFormula d m) := by
  have hsize : M.size ≤ m + 1 := Nat.size_le.mpr (hM.trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)))
  have hlog : M.log2 ≤ m := by
    by_cases h : M = 0
    · simp [h]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt h).mpr (hM.trans_lt
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m))))
  apply max_le
  · apply (commitHeight d M).lt_log2_self.le.trans
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ ((d + M.log2 + 4) * (d + 1) + M.log2 + 4) * (d + 1) + 1 :=
        Nat.add_le_add_right (commitHeight_log2_le d M) 1
      _ ≤ ((d + m + 4) * (d + 1) + m + 4) * (d + 1) + 1 := by gcongr
      _ ≤ fiberCommitCapFormula d m := by unfold fiberCommitCapFormula; ring_nf; omega
  · apply Nat.pow_le_pow_right (by decide)
    let exponent (v : ℕ) := (v + (4 * ((d + 1) + 1) + v + 6) * ((d + 1) + 1) + 3) * (d + 1)
    have mono : Monotone exponent := fun a b hab => by dsimp [exponent]; gcongr
    exact mono hsize

end GeneratorCommitment

section OnlineBitBudgets

/-- Projection-cut bound summed over all auxiliary completion dimensions `d ≤ width`. -/
@[expose] def fiberProjectionBudget (k width H : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (width + 1), projectionCoefficientBound d (clearedProjectionRowBound k d H)

/-- Each auxiliary dimension `d ≤ width` is bounded by `fiberProjectionBudget`. -/
theorem fiberProjectionBudget_term_le (k width H : ℕ) {d : ℕ} (hd : d ≤ width) :
    projectionCoefficientBound d (clearedProjectionRowBound k d H) ≤
      fiberProjectionBudget k width H :=
  Finset.single_le_sum
    (f := fun d => projectionCoefficientBound d (clearedProjectionRowBound k d H))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))

/-- Bit-length exponent for `fiberProjectionBudget`. -/
@[expose] def fiberProjectionBits (k width L : ℕ) : ℕ :=
  width + 1 + projectionTestBitBound k width L

/-- Power-of-two bound for `fiberProjectionBudget`. -/
theorem fiberProjectionBudget_le_two_pow (k width H L : ℕ) (hH : H ≤ 2 ^ L) :
    fiberProjectionBudget k width H ≤ 2 ^ fiberProjectionBits k width L := by
  have mono {d : ℕ} (hd : d ≤ width) :
      projectionTestBitBound k d L ≤ projectionTestBitBound k width L := by
    unfold projectionTestBitBound; dsimp only; gcongr
  calc
    _ ≤ ∑ _d ∈ Finset.range (width + 1), 2 ^ projectionTestBitBound k width L := by
      apply Finset.sum_le_sum
      intro d hd
      exact (projection_test_height_le_pow k d H L hH).trans
        (Nat.pow_le_pow_right (by decide) (mono (Nat.le_of_lt_succ (Finset.mem_range.mp hd))))
    _ = (width + 1) * 2 ^ projectionTestBitBound k width L := by simp
    _ ≤ 2 ^ (width + 1) * 2 ^ projectionTestBitBound k width L :=
      Nat.mul_le_mul_right _ (width + 1).lt_two_pow_self.le
    _ = _ := (pow_add ..).symm

/-- Bit-length exponent for the full affine sign query budget `(k + 1) * Q + 1`. -/
@[expose] def fiberCommitInputBits (k width L : ℕ) : ℕ := k + 1 + fiberProjectionBits k width L + 1

/-- Power-of-two bound for `(k + 1) * fiberProjectionBudget + 1`. -/
theorem fiberCommitInput_le_two_pow (k width H L : ℕ) (hH : H ≤ 2 ^ L) :
    (k + 1) * fiberProjectionBudget k width H + 1 ≤ 2 ^ fiberCommitInputBits k width L := by
  apply add_one_le_next_pow
  rw [pow_add]
  exact Nat.mul_le_mul (k + 1).lt_two_pow_self.le (fiberProjectionBudget_le_two_pow k width H L hH)

/-- Bit-length exponent for `fiberCommitCap` at the uniform epoch budget. -/
@[expose] def fiberCommitBits (k width L : ℕ) : ℕ :=
  fiberCommitCapFormula k (fiberCommitInputBits k width L)

/-- Power-of-two bound for `fiberCommitCap` at the uniform epoch budget. -/
theorem fiberCommitCap_budget_le_two_pow (k width H L : ℕ) (hH : H ≤ 2 ^ L) :
    fiberCommitCap k ((k + 1) * fiberProjectionBudget k width H + 1) ≤
      2 ^ fiberCommitBits k width L :=
  fiberCommitCap_le_two_pow _ _ _ (fiberCommitInput_le_two_pow k width H L hH)

/-- Power-of-two bound for `commitHeight` at the uniform epoch budget. -/
theorem fiberCommitHeight_le_two_pow (k width H L : ℕ) (hH : H ≤ 2 ^ L) :
    commitHeight k ((k + 1) * fiberProjectionBudget k width H + 1) ≤
      2 ^ fiberCommitBits k width L :=
  (commitHeight_le_fiberCommitCap ..).trans (fiberCommitCap_budget_le_two_pow k width H L hH)

/-- Row height bound after pinning the committed generator coordinates. -/
@[expose] def fiberPinnedHeight (k width H : ℕ) : ℕ :=
  H + fiberCommitCap k ((k + 1) * fiberProjectionBudget k width H + 1) + 1

/-- Bit-length exponent for `fiberPinnedHeight`. -/
@[expose] def fiberPinnedBits (k width L : ℕ) : ℕ := L + fiberCommitBits k width L + 2

/-- Power-of-two bound for `fiberPinnedHeight`. -/
theorem fiberPinnedHeight_le_two_pow (k width H L : ℕ) (hH : H ≤ 2 ^ L) :
    fiberPinnedHeight k width H ≤ 2 ^ fiberPinnedBits k width L := by
  let c := fiberCommitBits k width L
  have hc := fiberCommitCap_budget_le_two_pow k width H L hH
  have hL : 2 ^ L ≤ (2 : ℕ) ^ (L + c) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc' : 2 ^ c ≤ (2 : ℕ) ^ (L + c) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : H + fiberCommitCap k ((k + 1) * fiberProjectionBudget k width H + 1) ≤
      2 ^ (L + c + 1) := by
    rw [pow_succ]
    exact (Nat.add_le_add (hH.trans hL) (hc.trans hc')).trans_eq (by omega)
  exact add_one_le_next_pow hsum

/-- Bit-length exponent for a Cramer vertex in the pinned clipping polyhedron. -/
@[expose] def fiberPointBits (k width dim L : ℕ) : ℕ :=
  dim * dim + fiberPinnedBits k width L * (dim + 2) * dim

/-- Power-of-two bound for `offlinePointCap dim (fiberPinnedHeight k width H)`. -/
theorem fiberPointHeight_le_two_pow (k width dim H L : ℕ) (hH : H ≤ 2 ^ L) :
    offlinePointCap dim (fiberPinnedHeight k width H) ≤ 2 ^ fiberPointBits k width dim L :=
  offlinePointCap_le_two_pow dim (fiberPinnedHeight_le_two_pow k width H L hH)

/-- Bit-length exponent for affine evaluations of the pinned vertex. -/
@[expose] def fiberValueBits (k width dim L A : ℕ) : ℕ :=
  dim + 1 + ((A + 1) + (fiberPointBits k width dim L + 1)) * (dim + 2)

/-- Power-of-two bound for `offlineValueCap` on the pinned clipping polyhedron. -/
theorem fiberValueHeight_le_two_pow (k width dim H L C A : ℕ) (hH : H ≤ 2 ^ L) (hC : C ≤ 2 ^ A) :
    offlineValueCap dim C (offlinePointCap dim (fiberPinnedHeight k width H)) ≤
      2 ^ fiberValueBits k width dim L A := by
  unfold offlineValueCap fiberValueBits
  rw [pow_add 2 (dim + 1) _, pow_mul 2 ((A + 1) + (fiberPointBits k width dim L + 1)) _,
    pow_add 2 (A + 1) _]
  exact Nat.mul_le_mul (dim + 1).lt_two_pow_self.le
    (Nat.pow_le_pow_left (Nat.mul_le_mul (add_one_le_next_pow hC)
      (add_one_le_next_pow (fiberPointHeight_le_two_pow k width dim H L hH))) _)

/-- Bit-length exponent covering both accepted request coefficients and `2 * 2 ^ (B + 7)`. -/
@[expose] def fiberCoefficientBits (B Xbits : ℕ) : ℕ := Xbits + B + 8

/-- Power-of-two bound for `max X (2 * 2 ^ (B + 7))`. -/
theorem fiberCoefficientHeight_le_two_pow (B X Xbits : ℕ) (hX : X ≤ 2 ^ Xbits) :
    max X (2 * 2 ^ (B + 7)) ≤ 2 ^ fiberCoefficientBits B Xbits := by
  apply max_le
  · exact hX.trans (Nat.pow_le_pow_right (by decide) (by unfold fiberCoefficientBits; omega))
  · rw [Nat.mul_comm 2, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold fiberCoefficientBits; omega)

/-- Bit-length exponent for the 4-term clipping system row height. -/
@[expose] def fiberClipBits (B A : ℕ) : ℕ := ((B + 17) + (2 + A) + 1) + ((B + 7) + A * 4)

/-- Power-of-two bound for `(B + 17 + 4 * C) * (2 ^ (B + 7) * C ^ 4)`. -/
theorem fiberClipHeight_le_two_pow (B C A : ℕ) (hC : C ≤ 2 ^ A) :
    (B + 17 + 4 * C) * (2 ^ (B + 7) * C ^ 4) ≤ 2 ^ fiberClipBits B A := by
  have hB : B + 17 ≤ (2 : ℕ) ^ (B + 17 + (2 + A)) := (B + 17).lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : 4 * C ≤ (2 : ℕ) ^ (B + 17 + (2 + A)) := by
    have h₁ : 4 * C ≤ 2 ^ (2 + A) := by rw [pow_add]; exact Nat.mul_le_mul_left _ hC
    exact h₁.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hsum : B + 17 + 4 * C ≤ 2 ^ (B + 17 + (2 + A) + 1) := by
    rw [pow_succ]; exact (Nat.add_le_add hB hc).trans_eq (by omega)
  unfold fiberClipBits
  rw [pow_add 2 (B + 17 + (2 + A) + 1) _, pow_add 2 (B + 7) _, pow_mul 2 A 4]
  exact Nat.mul_le_mul hsum (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC 4))

/-- Monotonicity of `fiberValueBits` in all five parameters. -/
theorem fiberValueBits_mono {k k' w w' d d' L L' A A' : ℕ} (hk : k ≤ k') (hw : w ≤ w')
    (hd : d ≤ d') (hL : L ≤ L') (hA : A ≤ A') :
    fiberValueBits k w d L A ≤ fiberValueBits k' w' d' L' A' := by
  unfold fiberValueBits fiberPointBits fiberPinnedBits fiberCommitBits fiberCommitCapFormula
    fiberCommitInputBits fiberProjectionBits projectionTestBitBound
  dsimp only
  gcongr

/-- Dimension-uniform power-of-two height bound valid across every restart epoch. -/
theorem fiber_uniform_value_height_le_two_pow (B width X Xbits k dim : ℕ)
    (hk : k ≤ width) (hd : dim ≤ width) (hX : X ≤ 2 ^ Xbits) :
    let E := (2 : ℕ) ^ (B + 7)
    let C := max X (2 * E)
    let H := (B + 17 + 4 * C) * (E * C ^ 4)
    let A := fiberCoefficientBits B Xbits
    offlineValueCap dim C (offlinePointCap dim (fiberPinnedHeight k width H)) ≤
      2 ^ fiberValueBits width width width (fiberClipBits B A) A := by
  dsimp only
  have hC := fiberCoefficientHeight_le_two_pow B X Xbits hX
  exact (fiberValueHeight_le_two_pow k width dim _ _ _ _
    (fiberClipHeight_le_two_pow B _ _ hC) hC).trans
    (Nat.pow_le_pow_right (by decide) (fiberValueBits_mono hk le_rfl hd le_rfl le_rfl))

/-- Power-of-two bound on the lattice-request representation height `requestCutoff (k + 1) * E`. -/
theorem fiber_request_height_le_two_pow {k width B : ℕ} (hk : k ≤ width) :
    requestCutoff (k + 1) * 2 ^ (B + 7) ≤ 2 ^ (2 * width + B + 14) := by
  have hx : requestCutoff (k + 1) ≤ 2 ^ ((k + 1 + 2) + (k + 1 + 3)) := by
    unfold requestCutoff
    rw [pow_add 2 (k + 1 + 2)]
    exact Nat.mul_le_mul_left _ (k + 1 + 3).lt_two_pow_self.le
  calc
    _ ≤ 2 ^ ((k + 1 + 2) + (k + 1 + 3)) * 2 ^ (B + 7) := Nat.mul_le_mul_right _ hx
    _ = 2 ^ (((k + 1 + 2) + (k + 1 + 3)) + (B + 7)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Polynomial formula bounding the online minor-compression bit length in dimension `N`. -/
@[expose] def onlineMinorBitFormula {R : Type*} [CommSemiring R] (N : R) : R :=
  let w := (N + 1) ^ 6
  let B := 100 * (N + 1) ^ 3
  let a := (2 * w + B + 14) + B + 8
  let L := ((B + 17) + (2 + a) + 1) + ((B + 7) + a * 4)
  let n := w + 1
  let u := L * (w + w + 2)
  let cuts := w + 1 + (n + ((n * n + (n + u * 2) * n) * 2 + u))
  let m := w + 1 + cuts + 1
  let commitment := fiberCommitCapFormula w m
  let pinned := L + commitment + 2
  let point := w * w + pinned * (w + 2) * w
  w + 1 + ((a + 1) + (point + 1)) * (w + 2)

/-- Fixed polynomial in `Polynomial ℕ` bounding online compression output bit lengths. -/
@[expose] noncomputable def onlineMinorBitPolynomial : Polynomial ℕ :=
  onlineMinorBitFormula Polynomial.X

@[simp, scoped grind =]
theorem onlineMinorBitPolynomial_eval (N : ℕ) :
    onlineMinorBitPolynomial.eval N = onlineMinorBitFormula N := by
  simp only [onlineMinorBitPolynomial, onlineMinorBitFormula, fiberCommitCapFormula,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Uniform Section 3 online height bound `≤ 2 ^ (onlineMinorBitPolynomial.eval N)`. -/
theorem fiber_manuscript_value_height (N k dim : ℕ) (hk : k ≤ (N + 1) ^ 6)
    (hd : dim ≤ (N + 1) ^ 6) :
    let width := (N + 1) ^ 6
    let B := 100 * (N + 1) ^ 3
    let E := (2 : ℕ) ^ (B + 7)
    let C := max (requestCutoff (k + 1) * E) (2 * E)
    let H := (B + 17 + 4 * C) * (E * C ^ 4)
    offlineValueCap dim C (offlinePointCap dim (fiberPinnedHeight k width H)) ≤
      2 ^ (onlineMinorBitPolynomial.eval N) := by
  rw [onlineMinorBitPolynomial_eval]
  exact fiber_uniform_value_height_le_two_pow _ _ _ _ _ _ hk hd
    (fiber_request_height_le_two_pow hk)

end OnlineBitBudgets

section EpochRealization

/-- Row height `(B + 17 + 4 * C) * (E * C ^ 4)` of the 4-term clipping system in an epoch. -/
@[expose] def epochRowHeight (B E C : ℕ) : ℕ := (B + 17 + 4 * C) * (E * C ^ 4)

/-- Predetermined bounded rational generator commitment for an epoch. -/
@[expose] noncomputable def epochCommit {σ : Type*} [Fintype σ] (x : σ → ℝ)
    (width rowHeight : ℕ) : σ → ℚ :=
  Classical.choose
    (exists_bounded_projection_commit x (fiberProjectionBudget (Fintype.card σ) width rowHeight))

/-- Validity predicate for an epoch generator commitment `γ : σ → ℚ`. -/
structure ValidEpochCommit {σ : Type*} [Fintype σ] (x : σ → ℝ)
    (width H : ℕ) (γ : σ → ℚ) : Prop where
  /-- Numerator and denominator height cap on every committed coordinate. -/
  size : ∀ j,
    (γ j).num.natAbs < fiberCommitCap (Fintype.card σ)
      ((Fintype.card σ + 1) * fiberProjectionBudget (Fintype.card σ) width H + 1) ∧
    (γ j).den < fiberCommitCap (Fintype.card σ)
      ((Fintype.card σ + 1) * fiberProjectionBudget (Fintype.card σ) width H + 1)
  /-- Preservation of all bounded integer halfspaces (including equalities). -/
  tests : ∀ (a : σ → ℤ) (c : ℤ),
    (∀ j, (a j).natAbs ≤ fiberProjectionBudget (Fintype.card σ) width H) →
    c.natAbs ≤ fiberProjectionBudget (Fintype.card σ) width H →
    (∑ j, (a j : ℝ) * x j) ≤ c → (∑ j, (a j : ℝ) * (γ j : ℝ)) ≤ c

/-- The existential commitment `epochCommit` satisfies `ValidEpochCommit`. -/
theorem epochCommit_valid {σ : Type*} [Fintype σ] (x : σ → ℝ) (width H : ℕ) :
    ValidEpochCommit x width H (epochCommit x width H) := by
  have h := Classical.choose_spec
    (exists_bounded_projection_commit x (fiberProjectionBudget (Fintype.card σ) width H))
  exact ⟨fun j => ⟨(h.1 j).1.trans_le (commitHeight_le_fiberCommitCap ..),
    (h.1 j).2.trans_le (commitHeight_le_fiberCommitCap ..)⟩, h.2⟩

/-- Uniform numerator and denominator height cap for the full epoch assignment. -/
@[expose] def epochValueCap (k width B E C : ℕ) : ℕ :=
  offlineValueCap width C (offlinePointCap width (fiberPinnedHeight k width (epochRowHeight B E C)))

private theorem cast_matrix_feasible {α κ : Type*} [Fintype κ]
    {A : Matrix α κ ℚ} {b : α → ℚ} {y : κ → ℚ} (h : A *ᵥ y ≤ b) :
    A.map (Rat.cast : ℚ → ℝ) *ᵥ (fun i => (y i : ℝ)) ≤ (fun i => (b i : ℝ)) := by
  intro i
  have hh : (((A *ᵥ y) i : ℚ) : ℝ) ≤ (b i : ℝ) := by exact_mod_cast h i
  simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hh

/-- Any `ValidEpochCommit` on the old generators extends to a bounded rational point of the
completed clipping polyhedron accurate on all 4-term clipped comparisons. -/
theorem epoch_realization {α σ κ : Type*} [Fintype α] [Fintype σ] [Fintype κ]
    (F : AffineFamily α κ) (proxy trueLog : α → ℝ) (x : κ → ℝ) (anchor : σ → κ)
    (width B E C : ℕ) (hw : Fintype.card κ ≤ width) (hE : 0 < E) (hC : 0 < C)
    (hF : ∀ u, |F.eval x u - proxy u| ≤ 1 / (E : ℝ))
    (hl : ∀ u, |proxy u - trueLog u| ≤ 1 / (E : ℝ))
    (hc : ∀ u j, (F.coefficient u j).num.natAbs ≤ C ∧ (F.coefficient u j).den ≤ C)
    (ho : ∀ u, (F.offset u).num.natAbs ≤ C ∧ (F.offset u).den ≤ C)
    (γ : σ → ℚ) (hγ : ValidEpochCommit (x ∘ anchor) width (epochRowHeight B E C) γ) :
    ∃ y : κ → ℚ,
      (∀ j, y (anchor j) = γ j) ∧
      (∀ u, (F.evalRat y u).num.natAbs ≤ epochValueCap (Fintype.card σ) width B E C ∧
        (F.evalRat y u).den ≤ epochValueCap (Fintype.card σ) width B E C) ∧
      ∀ a : α → ℤ, (∑ u, |(a u : ℝ)|) ≤ 4 →
        |clip B (intForm a (fun u => (F.evalRat y u : ℝ))) - clip B (intForm a trueLog)| ≤
          17 * (1 / (E : ℝ)) := by
  classical
  let k := Fintype.card σ
  let H := epochRowHeight B E C
  let Q := fiberProjectionBudget k width H
  let K := fiberPinnedHeight k width H
  have hH : 1 ≤ H := Nat.succ_le_of_lt (by dsimp [H, epochRowHeight]; positivity)
  have hη : (0 : ℚ) < 1 / E := by positivity
  have hηcast : (((1 / (E : ℚ)) : ℚ) : ℝ) = 1 / (E : ℝ) := by simp
  have mag (q : ℚ) (h : q.num.natAbs ≤ C) : |q| ≤ (C : ℚ) :=
    (Cslib.ForMathlib.Rat.abs_le_natAbs_num q).trans (by exact_mod_cast h)
  let A := clippingMatrix F B (1 / (E : ℚ)) trueLog
  let b := clippingRhs F B (1 / (E : ℚ)) trueLog
  obtain ⟨hA, hb⟩ := clipping_system_height F B E trueLog hC hE
    (fun u j => ⟨mag _ (hc u j).1, (hc u j).2⟩) (fun u => ⟨mag _ (ho u).1, (ho u).2⟩)
  have hx : A.map (Rat.cast : ℚ → ℝ) *ᵥ x ≤ (fun t => (b t : ℝ)) := by
    apply (comparisonRows_iff_mulVec_le _ _ _ _ _).mp
    apply affineFamily_comparisonRows_feasible F x proxy trueLog B _ hη
    · simpa only [hηcast] using hF
    · simpa only [hηcast] using hl
  have hbudget := fiberProjectionBudget_term_le k width H hw
  have hproj := preserves_generator_fiber A b anchor hH hA hb
    (x := x ∘ anchor) (x' := fun j => (γ j : ℝ)) ⟨x, hx, fun _ => rfl⟩
    (fun a c ha hbc => hγ.tests a c (fun j => (ha j).trans hbudget) (hbc.trans hbudget))
  have hHK : H ≤ K := by dsimp [K, fiberPinnedHeight]; omega
  have hK : 1 ≤ K := hH.trans hHK
  have hγK (j : σ) : (γ j).num.natAbs ≤ K ∧ (γ j).den ≤ K := by
    have hcommit : fiberCommitCap k ((k + 1) * Q + 1) ≤ K := by
      dsimp [K, fiberPinnedHeight, Q]; omega
    exact ⟨(hγ.size j).1.le.trans hcommit, (hγ.size j).2.le.trans hcommit⟩
  obtain ⟨y, hy, hfix, hsize⟩ := exists_small_rat_feasible_with_fixed A b anchor γ hK
    (fun t j => ⟨(hA t j).1.trans hHK, (hA t j).2.trans hHK⟩)
    (fun t => ⟨(hb t).1.trans hHK, (hb t).2.trans hHK⟩) hγK hproj
  refine ⟨y, hfix, ?_, ?_⟩
  · have hcap := offlinePointCap_mono hw hK
    intro u
    exact affine_evalRat_height F y u width C (offlinePointCap width K) hw (hc u) (ho u)
      fun j => ⟨(hsize j).1.trans hcap, (hsize j).2.trans hcap⟩
  · intro a ha
    have hrow := (comparisonRows_iff_mulVec_le F B _ trueLog _).mpr
      (cast_matrix_feasible hy) a ha
    have habs := comparisonRow_abs_clip_sub_le (by positivity : 0 ≤ (B : ℚ)) hη hrow
    simpa only [AffineFamily.cast_evalRat, Rat.cast_natCast, hηcast] using habs

/-- Every accepted affine request during an epoch extends to one common bounded assignment
matching `known.evalRat γ` on all accepted minors. -/
theorem epoch_commit_extends_accepted {ι : Type*}
    (proxy : ι → ℝ) (U J : Finset ι) (trueLog : U → ℝ)
    (hJU : J ⊆ U) (hJ : IsDissociated proxy J) (width B E H : ℕ) (hE : 0 < E)
    (hwidth : ∀ I ⊆ U, IsDissociated proxy I → I.card ≤ width)
    (hl : ∀ u : U, |proxy u - trueLog u| ≤ 1 / (E : ℝ))
    (accepted : Finset U) (known : AffineFamily U J)
    (hk : ∀ u ∈ accepted, |known.eval (fun j => proxy j) u - proxy u| ≤ 1 / (E : ℝ))
    (hc : ∀ u ∈ accepted, ∀ j, (known.coefficient u j).num.natAbs ≤ H ∧
      (known.coefficient u j).den ≤ H)
    (ho : ∀ u ∈ accepted, (known.offset u).num.natAbs ≤ H ∧ (known.offset u).den ≤ H)
    (γ : J → ℚ) (hγ : ValidEpochCommit (fun j : J => proxy j) width
      (epochRowHeight B E (max H (2 * E))) γ) :
    let C := max H (2 * E)
    ∃ f : U → ℚ, (∀ u ∈ accepted, f u = known.evalRat γ u) ∧
      (∀ u, (f u).num.natAbs ≤ epochValueCap J.card width B E C ∧
        (f u).den ≤ epochValueCap J.card width B E C) ∧
      ∀ a : U → ℤ, (∑ u, |(a u : ℝ)|) ≤ 4 →
        |clip B (intForm a (fun u => (f u : ℝ))) - clip B (intForm a trueLog)| ≤
          17 * (1 / (E : ℝ)) := by
  classical
  obtain ⟨I, hJI, hIU, hI, F, hF, hknown, hFc, hFo⟩ :=
    exists_completed_affineFamily proxy U J hJU hJ E H hE accepted known hk hc ho
  let anchor : J → I := fun j => ⟨j.val, hJI j.property⟩
  have hw : Fintype.card I ≤ width := by simpa using hwidth I hIU hI
  have hC : 0 < max H (2 * E) := by omega
  obtain ⟨y, hy, hsize, hclip⟩ := epoch_realization F (fun u => proxy u) trueLog
    (fun j => proxy j) anchor width B E (max H (2 * E)) hw hE hC hF hl hFc hFo γ hγ
  refine ⟨F.evalRat y, ?_, by simpa only [Fintype.card_coe] using hsize, hclip⟩
  intro u hu
  rw [hknown u hu y]
  congr 1
  funext j
  exact hy j

/-- Seventeen grid units at denominator `2 ^ (B + 7)` fit inside `2 ^ (-B)`. -/
theorem seventeen_units_le_clip_precision (B : ℕ) :
    17 * (1 / (2 : ℝ) ^ (B + 7)) ≤ 1 / (2 : ℝ) ^ B := by
  rw [pow_add]
  have hb : 0 < (2 : ℝ) ^ B := by positivity
  field_simp
  norm_num

end EpochRealization

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
