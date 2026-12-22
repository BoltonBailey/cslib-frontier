/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedTable
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateRow
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumStream

/-!
# Digits of the retention test of a compressed row

The two input signals of each representative determine its entry size. The threshold takes
the maximum of the old default, the floor and the rank of the sizes of the representatives.
Absent representatives supply zero to the rank. The retention decision compares finite
prefixes of the size and of the threshold shifted by half the floor, both in twice the unit of
the input streams. This file specifies these digits and decisions; no procedure computes them
here.

## Main definitions

* `retentionInputExp`: the exponent of the common unit before retention.
* `retentionFloorDigit`: the digits of the normalized floor when the sensitivity is a power of
  two.
* `RetentionInputDigits`: the digits of a row in a common unit, with
  `RetentionInputDigits.firstRankOperand`, the operands of the rank of the first signals.
* `retentionDecision`: keep a representative whose size prefix exceeds the cutoff prefix, by
  the comparison automaton `cmpPrefix`.
* `RetentionInputDigits.thresholdDigits`, `RetentionInputDigits.cutoff`,
  `RetentionInputDigits.retains`: the threshold and cutoff digits, and the retention bits.

## Main results

* `retentionInput_bounds`: the unit bounds the input signals, the default and the floor.
* `RetentionInputDigits.firstRankDigits_spec`: the rank digits of the first signals.
* `halfSizeDigits_value`, `RetentionInputDigits.thresholdDigits_spec`: the digits represent the
  entry size and the threshold.
* `RetentionInputDigits.tests_of_retains`: retention bits computed by `retains` pass the
  retention test of the current group.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib.RowCompression Cslib.SignedDigitStream

/-- Digits for the input row in a common unit, before taking its order statistics. -/
structure RetentionInputDigits (ι : Type*) where
  /-- The two signals of an entry at a row position. -/
  entry : ι → Fin 2 → ℕ → Dig
  /-- The default from the previous group. -/
  oldDefault : ℕ → Dig

namespace RetentionInputDigits

variable {ι : Type*} (x : RetentionInputDigits ι)

/-- Digits of a representative's first signal, with zero padding for missing positions. -/
@[expose] def firstRankOperand (pos : ℕ → Option ι) (c t : ℕ) : Dig :=
  (pos c).elim zeroDig fun y => x.entry y 0 t

/-- The guarded first-signal rank is normalized and represents the zero-padded order statistic
of the first signals in the unit `U ≥ 0`. Only the first signals of the representatives listed
below `count` are constrained. -/
theorem firstRankDigits_spec {U : ℝ} {w : ι → Fin 2 → ℝ} (hU : 0 ≤ U)
    {pos : ℕ → Option ι} {count : ℕ}
    (hentry : ∀ i < count, ∀ y, pos i = some y → (streamVal fun t => (x.entry y 0 t).val) ≤ 1)
    (hw : ∀ i < count, ∀ y, pos i = some y →
      U * streamVal (fun t => (x.entry y 0 t).val) = w y 0) (k : ℕ) :
    let val := streamVal (fun t => (rankDigits k count (x.firstRankOperand pos) t).val)
    |val| ≤ 1 ∧ U * val = Finset.kthLargest k (Finset.range count)
      (Cslib.RowCompression.PosList.guarded pos (fun y => w y 0)) := by
  apply rankDigits_spec hU
  · intro i hi
    cases hp : pos i with
    | none => simp [firstRankOperand, hp, streamVal, zeroDig]
    | some y => simpa only [firstRankOperand, hp, Option.elim_some] using hentry i hi y hp
  · intro i hi
    cases hp : pos i with
    | none => simp [firstRankOperand, Cslib.RowCompression.PosList.guarded, hp, streamVal, zeroDig]
    | some y => simpa only [firstRankOperand, Cslib.RowCompression.PosList.guarded, hp,
        Option.elim_some] using hw i hi y hp

end RetentionInputDigits

/-- The unit of the input row is twice the previous group's clamp range. The previous group's
slack is twice the current slack. The same unit also accommodates the first group. -/
@[expose] def retentionInputExp (b d : ℕ) : ℕ := b + 6 * d + 1

/-- The floor divided by the input unit is a single nonzero bit when the sensitivity is
`(2 ^ ηBits)⁻¹`. -/
@[expose] def retentionFloorDigit (b ηBits d t : ℕ) : Dig :=
  unitBitDigit (ηBits + 10 * d + retentionInputExp b d) t

/-- Multiplying the floor stream by the input unit recovers the dyadic floor of the group. -/
theorem retentionFloorDigit_value (b ηBits g j : ℕ) :
    (2 : ℝ) ^ retentionInputExp b (dyadicSlack g j) *
        streamVal (fun t => (retentionFloorDigit b ηBits (dyadicSlack g j) t).val) =
      dyadicFloor (((2 : ℝ) ^ ηBits)⁻¹) g j := by
  let d := dyadicSlack g j
  let u := retentionInputExp b d
  change (2 : ℝ) ^ u * (streamVal fun t => (unitBitDigit (ηBits + 10 * d + u) t).val) =
    ((2 ^ ηBits : ℝ)⁻¹) * (1 / 1024) ^ d
  rw [streamVal_unitBitDigit, pow_add (2 : ℝ) (ηBits + 10 * d) u, pow_add (2 : ℝ) ηBits (10 * d),
    pow_mul (2 : ℝ) 10 d]
  simp only [one_div, inv_pow]
  norm_num
  field_simp

/-- A value scaled by a positive unit to a value bounded by the unit is bounded by one. -/
theorem abs_le_one_of_mul_eq {u v w : ℝ} (hu : 0 < u) (h : u * v = w) (hw : |w| ≤ u) :
    |v| ≤ 1 :=
  le_of_mul_le_mul_left (by rwa [mul_one, ← abs_of_pos hu, ← abs_mul, h, abs_of_pos hu]) hu

/-- The common input unit bounds the previous clamped row plus the current increment, the
previous default, and the floor. -/
theorem retentionInput_bounds {ι : Type*} {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
    {n K : ℕ → ℕ} {ρ : ℕ → ℝ} {M j : ℕ} (b : ℕ)
    (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) (hρ : |ρ j| ≤ 1) :
    let U : ℝ := 2 ^ retentionInputExp b (dyadicSlack (groups M) j)
    (∀ y i, |CandidateRow.input mask n K ρ (clampRange b M) Δ j y i| ≤ U) ∧
      |(CandidateRow.state mask n K ρ (clampRange b M) Δ j).defaultValue| ≤ U ∧
      |ρ j| ≤ U := by
  let d := dyadicSlack (groups M) j
  let prev : ℝ := 2 ^ (b + 6 * d)
  let U : ℝ := 2 ^ retentionInputExp b d
  let state := CandidateRow.state mask n K ρ (clampRange b M) Δ j
  have hprev : 0 ≤ prev := by positivity
  have hU : prev + prev = U := by
    change (2 : ℝ) ^ (b + 6 * d) + 2 ^ (b + 6 * d) = 2 ^ (b + 6 * d + 1)
    rw [pow_succ]
    ring
  have hR (k : ℕ) : 0 ≤ clampRange b M k := by
    unfold clampRange
    positivity
  have hstate : (∀ y i, |state.row y i| ≤ prev) ∧ |state.defaultValue| ≤ prev := by
    cases j with
    | zero =>
      refine ⟨fun y i => ?_, ?_⟩ <;> simpa [state, clampedIterate] using hprev
    | succ k =>
      have hscale : clampRange b M k ≤ prev := by
        have hslack : dyadicSlack (groups M) k ≤ 2 * d := by
          unfold d dyadicSlack
          rw [← pow_succ']
          exact Nat.pow_le_pow_right two_pos (by omega)
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      refine ⟨fun y i => (abs_clampedIterate_le ⟨0, 0⟩ k (hR k) y i).trans hscale, ?_⟩
      rw [abs_of_nonneg (clampedIterate_default_nonneg le_rfl (fun i _ => hR i))]
      exact (clampedIterate_default_le ⟨0, 0⟩ k).trans hscale
  have hΔunit : clampRange b M j ≤ prev := by
    change (2 : ℝ) ^ (b + 3 * d) ≤ 2 ^ (b + 6 * d)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨?_, hstate.2.trans ?_, hρ.trans ?_⟩
  · intro y i
    change |state.row y i + Δ j y i| ≤ U
    exact ((abs_add_le ..).trans
      (add_le_add (hstate.1 y i) ((hΔ y i).trans hΔunit))).trans_eq hU
  · change prev ≤ U
    rw [← hU]
    exact le_add_of_nonneg_right hprev
  · exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)


/-- **The input operands are normalized.** If digits represent the input row, the previous
default and the floor in the common input unit, these values are bounded by the unit and the
digit streams are normalized. -/
theorem RetentionInputDigits.input_normalized {ι : Type*} (x : RetentionInputDigits ι)
    (floor : ℕ → Dig) {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} {n K : ℕ → ℕ} {ρ : ℕ → ℝ}
    {M j : ℕ} (b : ℕ) (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) (hρ : |ρ j| ≤ 1) :
    let U : ℝ := 2 ^ retentionInputExp b (dyadicSlack (groups M) j)
    let R := clampRange b M
    (∀ y i, U * streamVal (fun t => (x.entry y i t).val) =
      CandidateRow.input mask n K ρ R Δ j y i) →
    U * streamVal (fun t => (x.oldDefault t).val) =
      (CandidateRow.state mask n K ρ R Δ j).defaultValue →
    U * streamVal (fun t => (floor t).val) = ρ j →
    (∀ y i, |CandidateRow.input mask n K ρ R Δ j y i| ≤ U) ∧
      (∀ y i, |streamVal fun t => (x.entry y i t).val| ≤ 1) ∧
      |streamVal fun t => (x.oldDefault t).val| ≤ 1 ∧ |streamVal fun t => (floor t).val| ≤ 1 := by
  intro U R hw hz hfloor
  have hU : 0 < U := pow_pos two_pos _
  obtain ⟨hwB, hzB, hfB⟩ := retentionInput_bounds (mask := mask) (n := n) (K := K) b hΔ hρ
  exact ⟨hwB, fun y i => abs_le_one_of_mul_eq hU (hw y i) (hwB y i),
    abs_le_one_of_mul_eq hU hz hzB, abs_le_one_of_mul_eq hU hfloor hfB⟩

/-- The entry size `max |a 0| |a 1|` of the two signals `a`. -/
@[expose] def entrySizeExpr : NumExpr (Fin 2) :=
  let first : NumExpr (Fin 2) := .leaf 0
  let second : NumExpr (Fin 2) := .leaf 1
  .maximum (.maximum first (.neg first)) (.maximum second (.neg second))

private theorem entrySizeExpr_valid {a : Fin 2 → ℝ} (h : ∀ i, |a i| ≤ 1) : entrySizeExpr.Valid a :=
  ⟨⟨h 0, h 0⟩, ⟨h 1, h 1⟩⟩

private theorem entrySizeExpr_eval (a : Fin 2 → ℝ) : entrySizeExpr.eval a = entrySize a := by
  simp only [entrySizeExpr, NumExpr.eval, ← abs_eq_max_neg, entrySize]

/-- The normalized threshold inputs. The rank takes the full entry size of each representative. -/
inductive RetentionCutoffInput where
  /-- The old default. -/
  | oldDefault
  /-- The group floor. -/
  | floor
  /-- The zero-padded order statistic of the representative sizes. -/
  | rank
  deriving DecidableEq

/-- The row threshold, in the common input unit. -/
@[expose] def retentionThresholdExpr : NumExpr RetentionCutoffInput :=
  .maximum (.leaf .oldDefault) (.maximum (.leaf .floor) (.leaf .rank))

/-- The comparison cutoff in twice the input unit. It adds half of the floor to the threshold. -/
@[expose] def retentionCutoffExpr : NumExpr RetentionCutoffInput :=
  .add 0 1 retentionThresholdExpr (.add 0 1 (.leaf .floor) (.const 0 1))

/-- Digits of an entry size in twice the unit of its input coordinates. -/
@[expose] def halfSizeDigits (coordinate : Fin 2 → ℕ → Dig) : ℕ → Dig :=
  (NumExpr.add 0 1 entrySizeExpr (.const 0 1)).digits coordinate

/-- The last place read by the retention comparison. The stream unit is at most `2 ^ (a + v * d)`,
and the sensitivity is at least `1 / 2 ^ e`. -/
@[expose] def retentionPlace (a v e d : ℕ) : ℕ :=
  a + e + 6 + (v + 10) * d

/-- Keep a representative when its size prefix strictly exceeds the cutoff prefix, as decided by
the comparison automaton `cmpPrefix` (`cmpPrefix_pos_iff`). -/
@[expose] def retentionDecision (place : ℕ) (representative : Bool)
    (size cutoff : ℕ → Dig) : Bool :=
  representative && decide (0 < cmpPrefix (fun j => (size j).val) (fun j => (cutoff j).val) place)

/-- **The tail of the retention comparison is small.** In a stream unit `U ≤ 2 ^ (a + v * d)`
with sensitivity `1 / 2 ^ e ≤ η`, the tail after `retentionPlace a v e d` is at most an eighth of
the dyadic floor of group `j`. -/
theorem retention_tail_le {U η : ℝ} {a v e g j : ℕ}
    (hU : U ≤ 2 ^ (a + v * dyadicSlack g j)) (hη : 1 / 2 ^ e ≤ η) :
    U * (6 / 2 ^ retentionPlace a v e (dyadicSlack g j)) ≤ dyadicFloor η g j / 8 := by
  let d := dyadicSlack g j
  have h : retentionPlace a v e d = (a + v * d) + (e + 10 * d) + 6 := by
    unfold retentionPlace
    rw [Nat.add_mul]
    omega
  have h₁ : (2 : ℝ) ^ (a + v * d) * (6 / 2 ^ retentionPlace a v e d) =
      (6 / 64) * (1 / (2 : ℝ) ^ e * (1 / 1024) ^ d) := by
    rw [h, pow_add (2 : ℝ) _ 6, pow_add (2 : ℝ) (a + v * d) (e + 10 * d),
      pow_add (2 : ℝ) e (10 * d), pow_mul (2 : ℝ) 10 d]
    simp only [div_eq_mul_inv, one_mul, inv_pow]
    norm_num
    field_simp
    ring
  calc
    U * (6 / 2 ^ retentionPlace a v e d) ≤
      2 ^ (a + v * d) * (6 / 2 ^ retentionPlace a v e d) :=
        mul_le_mul_of_nonneg_right hU (by positivity)
    _ = (6 / 64) * (1 / 2 ^ e * (1 / 1024) ^ d) := h₁
    _ ≤ (1 / 8) * (η * (1 / 1024) ^ d) :=
      mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right hη (by positivity))
        (by positivity) (by norm_num)
    _ = dyadicFloor η g j / 8 := by
      simp only [dyadicFloor, div_eq_mul_inv, one_mul]
      ac_rfl

private theorem scale_entrySize (v : Fin 2 → ℝ) {U : ℝ} (hU : 0 ≤ U) :
    U * entrySize v = entrySize (fun i => U * v i) := by
  simp only [entrySize, mul_max_of_nonneg _ _ hU, abs_mul, abs_of_nonneg hU]

/-- The comparison size represents the entry size of two normalized coordinates in twice their
unit `U ≥ 0`. -/
theorem halfSizeDigits_value {U : ℝ} (hU : 0 ≤ U) {coordinate : Fin 2 → ℕ → Dig} {v : Fin 2 → ℝ}
    (hnorm : ∀ i, |streamVal fun t => (coordinate i t).val| ≤ 1)
    (hv : ∀ i, U * streamVal (fun t => (coordinate i t).val) = v i) :
    2 * U * streamVal (fun t => (halfSizeDigits coordinate t).val) = entrySize v := by
  have hval : (NumExpr.add 0 1 entrySizeExpr (.const 0 1)).Valid
      (fun i => streamVal fun t => (coordinate i t).val) :=
    NumExpr.valid_halfAdd (entrySizeExpr_valid hnorm) (by simp [NumExpr.Valid])
  rw [halfSizeDigits, NumExpr.streamVal_digits _ hval]
  simp only [NumExpr.eval, entrySizeExpr_eval]
  norm_num
  rw [← mul_assoc (2 * U) (1 / 2 : ℝ), show 2 * U * (1 / 2 : ℝ) = U by ring,
    scale_entrySize _ hU]
  simp only [hv]

namespace RetentionInputDigits

variable {ι : Type*} (x : RetentionInputDigits ι)

/-- Digits of a candidate size in the input unit, or zero when it has no representative
position. These are the operands of the rank. -/
@[expose] def rankOperand (pos : ℕ → Option ι) (c : ℕ) : ℕ → Dig :=
  (pos c).elim (fun _ => zeroDig) fun y => entrySizeExpr.digits (x.entry y)

/-- The cutoff expression reads the old default, floor and order statistic. -/
@[expose] def cutoffOperand (floor : ℕ → Dig) (pos : ℕ → Option ι) (k count : ℕ) :
    RetentionCutoffInput → ℕ → Dig
  | .oldDefault => x.oldDefault
  | .floor => floor
  | .rank => rankDigits k count (x.rankOperand pos)

/-- The exact threshold in the input unit, shared by retention and the row update. -/
@[expose] def thresholdDigits (floor : ℕ → Dig) (pos : ℕ → Option ι) (k count : ℕ) :
    ℕ → Dig :=
  retentionThresholdExpr.digits (x.cutoffOperand floor pos k count)

/-- Digits of the cutoff in twice the unit of the input streams. -/
@[expose] def cutoff (floor : ℕ → Dig) (pos : ℕ → Option ι) (k count : ℕ) : ℕ → Dig :=
  retentionCutoffExpr.digits (x.cutoffOperand floor pos k count)

/-- The retention decision for a numbered candidate in a group. Missing representatives are
rejected. -/
@[expose] def retains (pos : ℕ → Option ι)
    (capacity count b ηBits slack candidate : ℕ) : Bool :=
  retentionDecision (retentionPlace (b + 2) 6 ηBits slack) (pos candidate).isSome
    ((pos candidate).elim (fun _ => zeroDig) fun y => halfSizeDigits (x.entry y))
    (x.cutoff (retentionFloorDigit b ηBits slack) pos capacity count)

variable {U : ℝ} {w : ι → Fin 2 → ℝ}
  (hU : 0 ≤ U) (hentry : ∀ y i, |streamVal fun t => (x.entry y i t).val| ≤ 1)
  (hw : ∀ y i, U * streamVal (fun t => (x.entry y i t).val) = w y i)

include hentry in
private theorem rankOperand_spec (pos : ℕ → Option ι) (c : ℕ) :
    |streamVal fun t => (x.rankOperand pos c t).val| ≤ 1 ∧
      (streamVal fun t => (x.rankOperand pos c t).val) =
        PosList.guarded pos (fun y => entrySize (fun i => streamVal fun t => (x.entry y i t).val))
          c := by
  unfold rankOperand
  cases hp : pos c with
  | none => simp [PosList.guarded, hp, streamVal, zeroDig]
  | some y =>
    simp only [Option.elim_some, PosList.guarded, hp]
    rw [NumExpr.streamVal_digits _ (entrySizeExpr_valid (hentry y)), entrySizeExpr_eval]
    refine ⟨?_, rfl⟩
    rw [← entrySizeExpr_eval]
    exact NumExpr.abs_eval_le_one (entrySizeExpr_valid (hentry y))

include hU hentry hw in
private theorem threshold_expr_spec (floor : ℕ → Dig) {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow mask Δ) {n K : ℕ → ℕ} {ρ R : ℕ → ℝ} {j : ℕ}
    (hn : ∀ i, 0 < n i) (hR : ∀ i, 0 ≤ R i) (ht : ∀ i < j, X.Tests n K ρ R i)
    (hw' : w = CandidateRow.input mask n K ρ R Δ j)
    (hz : U * streamVal (fun t => (x.oldDefault t).val) =
      (CandidateRow.state mask n K ρ R Δ j).defaultValue)
    (hfloor : U * streamVal (fun t => (floor t).val) = ρ j)
    (hzBound : |streamVal fun t => (x.oldDefault t).val| ≤ 1)
    (hfloorBound : |streamVal fun t => (floor t).val| ≤ 1) :
    let a o := streamVal fun t => (x.cutoffOperand floor (X.repPos n j) (n j) (X.count n j) o t).val
    retentionThresholdExpr.Valid a ∧
      U * retentionThresholdExpr.eval a = CandidateRow.thresholdAt mask n K ρ R Δ j := by
  intro a
  let pos := X.repPos n j
  obtain ⟨hrankBound, hrank⟩ := rankDigits_spec hU (n j) (X.count n j) (x.rankOperand pos)
    (PosList.guarded pos (entrySize ∘ w))
    (fun i _ => (abs_le.mp (x.rankOperand_spec hentry pos i).1).2)
    (fun i _ => by
      rw [(x.rankOperand_spec hentry pos i).2]
      cases hp : pos i with
      | none => simp [PosList.guarded, hp]
      | some y =>
        simp only [PosList.guarded, hp, Option.elim_some, Function.comp_apply,
          scale_entrySize _ hU, hw])
  refine ⟨⟨hzBound, hfloorBound, hrankBound⟩, ?_⟩
  simp only [retentionThresholdExpr, NumExpr.eval, mul_max_of_nonneg _ _ hU]
  change max (U * streamVal (fun t => (x.oldDefault t).val))
    (max (U * streamVal (fun t => (floor t).val))
      (U * streamVal (fun t => (rankDigits (n j) (X.count n j) (x.rankOperand pos) t).val))) = _
  rw [hz, hfloor, hrank, X.threshold_eq hn hR ht, hw']
  rfl

include hU hentry hw in
/-- If the earlier groups passed their retention tests, the threshold digits represent the
current threshold in the input unit and are normalized. -/
theorem thresholdDigits_spec (floor : ℕ → Dig) {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow mask Δ) {n K : ℕ → ℕ} {ρ R : ℕ → ℝ} {j : ℕ}
    (hn : ∀ i, 0 < n i) (hR : ∀ i, 0 ≤ R i) (ht : ∀ i < j, X.Tests n K ρ R i)
    (hw' : w = CandidateRow.input mask n K ρ R Δ j)
    (hz : U * streamVal (fun t => (x.oldDefault t).val) =
      (CandidateRow.state mask n K ρ R Δ j).defaultValue)
    (hfloor : U * streamVal (fun t => (floor t).val) = ρ j)
    (hzBound : |streamVal fun t => (x.oldDefault t).val| ≤ 1)
    (hfloorBound : |streamVal fun t => (floor t).val| ≤ 1) :
    let val := streamVal (fun t =>
      (x.thresholdDigits floor (X.repPos n j) (n j) (X.count n j) t).val)
    |val| ≤ 1 ∧ U * val = CandidateRow.thresholdAt mask n K ρ R Δ j := by
  obtain ⟨hvalid, hval⟩ :=
    x.threshold_expr_spec hU hentry hw floor X hn hR ht hw' hz hfloor hzBound hfloorBound
  dsimp only [thresholdDigits]
  rw [NumExpr.streamVal_digits _ hvalid]
  exact ⟨NumExpr.abs_eval_le_one hvalid, hval⟩

include hU hentry hw in
/-- If the earlier groups passed their retention tests, the cutoff digits represent the
current group's threshold plus half its floor, in twice the input unit. -/
theorem cutoff_value (floor : ℕ → Dig) {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow mask Δ) {n K : ℕ → ℕ} {ρ R : ℕ → ℝ} {j : ℕ}
    (hn : ∀ i, 0 < n i) (hR : ∀ i, 0 ≤ R i) (ht : ∀ i < j, X.Tests n K ρ R i)
    (hw' : w = CandidateRow.input mask n K ρ R Δ j)
    (hz : U * streamVal (fun t => (x.oldDefault t).val) =
      (CandidateRow.state mask n K ρ R Δ j).defaultValue)
    (hfloor : U * streamVal (fun t => (floor t).val) = ρ j)
    (hzBound : |streamVal fun t => (x.oldDefault t).val| ≤ 1)
    (hfloorBound : |streamVal fun t => (floor t).val| ≤ 1) :
    2 * U * streamVal (fun t => (x.cutoff floor (X.repPos n j) (n j) (X.count n j) t).val) =
      CandidateRow.thresholdAt mask n K ρ R Δ j + ρ j / 2 := by
  obtain ⟨hvalid, hval⟩ :=
    x.threshold_expr_spec hU hentry hw floor X hn hR ht hw' hz hfloor hzBound hfloorBound
  let a o := streamVal fun t =>
    (x.cutoffOperand floor (X.repPos n j) (n j) (X.count n j) o t).val
  have ha : retentionCutoffExpr.Valid a :=
    NumExpr.valid_halfAdd hvalid (NumExpr.valid_halfAdd hfloorBound (by simp [NumExpr.Valid]))
  rw [cutoff, NumExpr.streamVal_digits _ ha]
  calc
    _ = U * retentionThresholdExpr.eval a + (U * a .floor) / 2 := by
      simp only [retentionCutoffExpr, NumExpr.eval, Nat.cast_zero, Nat.cast_one, pow_zero,
        pow_one, zero_div]
      ring
    _ = _ := by
      change U * retentionThresholdExpr.eval a +
        (U * streamVal (fun t => (floor t).val)) / 2 = _
      rw [hval, hfloor]

omit hU hentry hw in
/-- **Computed retention bits pass the retention test.** If the input digits represent the
previous clamped row plus the increment in the unit `2 ^ retentionInputExp b d`, and the
retention bits of the group are those of `retains`, the group passes its retention test with
the estimator's clamp range and dyadic floor. -/
theorem tests_of_retains {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow mask Δ) {n K : ℕ → ℕ} (b ηBits : ℕ) {M j : ℕ}
    (hn : ∀ i, 0 < n i) (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) :
    let g := groups M
    let d := dyadicSlack g j
    let R := clampRange b M
    let ρ := dyadicFloor (((2 : ℝ) ^ ηBits)⁻¹) g
    let U : ℝ := 2 ^ retentionInputExp b d
    (∀ i < j, X.Tests n K ρ R i) →
    (∀ y i, U * streamVal (fun t => (x.entry y i t).val) =
      CandidateRow.input mask n K ρ R Δ j y i) →
    U * streamVal (fun t => (x.oldDefault t).val) =
      (CandidateRow.state mask n K ρ R Δ j).defaultValue →
    (∀ c < X.count n j, X.keep j c = x.retains (X.repPos n j) (n j) (X.count n j) b ηBits d c) →
    X.Tests n K ρ R j := by
  intro g d R ρ U ht hw hz hkeep
  have hU : 0 < U := pow_pos two_pos _
  have hR (k : ℕ) : 0 ≤ R k := pow_nonneg zero_le_two _
  have hη₀ : (0 : ℝ) ≤ ((2 : ℝ) ^ ηBits)⁻¹ := by positivity
  have hρ : |ρ j| ≤ 1 := by
    rw [abs_of_nonneg (dyadicFloor_nonneg hη₀ g j)]
    exact (dyadicFloor_le_scale_div hη₀ g j).trans (div_le_one_of_le₀
      ((inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))).trans (by norm_num)) (by norm_num))
  let floor := retentionFloorDigit b ηBits d
  have hfloor : U * streamVal (fun t => (floor t).val) = ρ j :=
    retentionFloorDigit_value b ηBits g j
  obtain ⟨-, he, hz1, hf1⟩ := x.input_normalized floor b hΔ hρ hw hz hfloor
  have hunit : 2 * U ≤ (2 : ℝ) ^ ((b + 2) + 6 * d) := by
    change 2 * (2 : ℝ) ^ (b + 6 * d + 1) ≤ 2 ^ (b + 2 + 6 * d)
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  let k := retentionPlace (b + 2) 6 ηBits d
  let pref (s : ℕ → Dig) := streamPrefix (fun t => (s t).val) k
  have htail (s : ℕ → Dig) :
      |2 * U * pref s - 2 * U * streamVal (fun t => (s t).val)| ≤ ρ j / 8 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left
      (abs_streamVal_sub_streamPrefix_le (isSignedStream_val s) k) (by positivity)).trans
      (retention_tail_le hunit (le_of_eq (one_div _)))
  let cut := x.cutoff floor (X.repPos n j) (n j) (X.count n j)
  let size (c : ℕ) := (X.repPos n j c).elim (fun _ => zeroDig) fun y => halfSizeDigits (x.entry y)
  have hcut := x.cutoff_value hU.le he hw floor X hn hR ht rfl hz hfloor hz1 hf1
  refine CandidateRow.tests_of_approx (X := X) (dyadicFloor_nonneg hη₀ g j)
    (2 * U * pref cut - ρ j / 2) (fun c => 2 * U * pref (size c)) ?_ ?_ ?_
  · convert htail cut using 1
    rw [hcut]
    congr 1
    ring
  · intro c _ y hy
    have hs := halfSizeDigits_value hU.le (he y) (hw y)
    simp only [size, hy, Option.elim_some] at hs ⊢
    rw [← hs]
    exact htail _
  · intro c hc
    rw [hkeep c hc]
    simp only [retains, retentionDecision, Bool.and_eq_true, decide_eq_true_eq]
    refine and_congr_right fun _ => ?_
    rw [cmpPrefix_pos_iff (isSignedStream_val _) (isSignedStream_val _)]
    change pref cut < pref (size c) ↔ 2 * U * pref cut - ρ j / 2 + ρ j / 2 < 2 * U * pref (size c)
    rw [sub_add_cancel, mul_lt_mul_iff_of_pos_left (by positivity)]

end RetentionInputDigits

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
