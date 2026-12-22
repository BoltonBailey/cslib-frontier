/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetentionDigits

/-!
# Digits of one group update of a compressed row

A group of the compressed row reads the previous clamped row plus the group's increment, in a
common input unit. It computes the next default from the threshold and an order statistic of
the representatives' first signals, and every next entry from the threshold, its size and the
next default. Shifting and clipping converts both to the group's clamp unit. This file
specifies these digits and shows that they represent the next clamped state.

## Main definitions

* `RetentionInputDigits.ofClamped`: the input digits of a group from the previous row's digits
  and the increment digits.
* `RetentionInputDigits.clampedDefaultDigits`, `RetentionInputDigits.clampedEntryDigits`: the
  digits of the next default and of the next entries.

## Main results

* `RetentionInputDigits.ofClamped_values`: the input digits represent the input row and the old
  default.
* `RetentionInputDigits.clampedDefaultDigits_value`,
  `RetentionInputDigits.clampedEntryDigits_value`: the update digits represent the next clamped
  state.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib.RowCompression Cslib.SignedDigitStream

/-- The average of a previous entry and an increment, as an expression of two leaves. -/
@[expose] def retentionInputExpr : NumExpr Bool := .add 0 1 (.leaf false) (.leaf true)

/-- The input digits of an entry: the average of the previous entry, zero in the first group,
and the increment delayed by `3 * d` places. With the previous entry in the unit `2 ^ (b + 6 d)`
and the increment in `2 ^ (b + 3 d)`, they represent the sum in the input unit. -/
@[expose] def retentionInputDigit (first : Bool) (d : ℕ) (previous increment : ℕ → Dig) :
    ℕ → Dig :=
  retentionInputExpr.digits fun useIncrement =>
    if useIncrement then delayDigits (3 * d) increment
    else if first then fun _ => zeroDig else previous

/-- The input digits represent the sum of the previous entry and the increment in the common
input unit. In the first group the previous entry is zero. -/
theorem retentionInputDigit_value (b d : ℕ) (first : Bool) (previous increment : ℕ → Dig)
    {old δ : ℝ}
    (hprev : first = false → |streamVal fun t => (previous t).val| ≤ 1)
    (hinc : |streamVal fun t => (increment t).val| ≤ 1)
    (hold : (2 : ℝ) ^ (b + 6 * d) *
      (if first then 0 else streamVal (fun t => (previous t).val)) = old)
    (hδ : (2 : ℝ) ^ (b + 3 * d) * streamVal (fun t => (increment t).val) = δ) :
    (2 : ℝ) ^ retentionInputExp b d *
        streamVal (fun t => (retentionInputDigit first d previous increment t).val) = old + δ := by
  let operand : Bool → ℕ → Dig := fun useIncrement =>
    if useIncrement then delayDigits (3 * d) increment
    else if first then fun _ => zeroDig else previous
  have h₀ : (streamVal fun t => (operand false t).val) =
      if first then 0 else streamVal (fun t => (previous t).val) := by
    cases first <;> simp [operand, streamVal, zeroDig]
  have h₁ : (streamVal fun t => (operand true t).val) =
      ((2 : ℝ) ^ (3 * d))⁻¹ * streamVal (fun t => (increment t).val) :=
    streamVal_delayDigits _ _
  have hc : ((2 : ℝ) ^ (3 * d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hv : retentionInputExpr.Valid fun i => streamVal fun t => (operand i t).val := by
    refine NumExpr.valid_halfAdd (a := fun i => streamVal fun t => (operand i t).val) ?_ ?_
    · change |streamVal fun t => (operand false t).val| ≤ 1
      rw [h₀]
      cases first
      · simpa using hprev rfl
      · simp
    · change |streamVal fun t => (operand true t).val| ≤ 1
      rw [h₁, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul hc hinc (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  change (2 : ℝ) ^ retentionInputExp b d *
    streamVal (fun t => (retentionInputExpr.digits operand t).val) = old + δ
  rw [NumExpr.streamVal_digits _ hv]
  simp only [retentionInputExpr, NumExpr.eval]
  rw [h₀, h₁, ← hold, ← hδ, retentionInputExp, pow_succ,
    show b + 6 * d = b + 3 * d + 3 * d by omega, pow_add (2 : ℝ) (b + 3 * d) (3 * d)]
  field_simp

/-- The input digits of a group from the digits of the previous clamped row and its default, in
the previous clamp unit, and the increment digits, in the current clamp unit. The old default is
the previous default delayed by one place, as the input unit is twice the previous clamp unit. -/
@[expose] def RetentionInputDigits.ofClamped {ι : Type*} (j d : ℕ)
    (previous increment : ι → Fin 2 → ℕ → Dig) (default : ℕ → Dig) : RetentionInputDigits ι where
  entry y i := retentionInputDigit (decide (j = 0)) d (previous y i) (increment y i)
  oldDefault := if j = 0 then fun _ => zeroDig else delayDigits 1 default

/-- The clamped-row streams supply the entry and old-default operands of the retention test. The
first group requires only increment streams. -/
theorem RetentionInputDigits.ofClamped_values {ι : Type*} {mask : Finset ι}
    {n K : ℕ → ℕ} {ρ : ℕ → ℝ} {Δ : ℕ → ι → Fin 2 → ℝ} {b M j : ℕ}
    (hj : j < groups M) (previous increment : ι → Fin 2 → ℕ → Dig) (default : ℕ → Dig)
    (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) :
    let d := dyadicSlack (groups M) j
    let R := clampRange b M
    let U : ℝ := 2 ^ retentionInputExp b d
    let a := CandidateRow.state mask n K ρ R Δ j
    let x := ofClamped j d previous increment default
    (j ≠ 0 → ∀ y i, R (j - 1) * streamVal (fun t => (previous y i t).val) = a.row y i) →
    (j ≠ 0 → R (j - 1) * streamVal (fun t => (default t).val) = a.defaultValue) →
    (∀ y i, R j * streamVal (fun t => (increment y i t).val) = Δ j y i) →
    (∀ y i, U * streamVal (fun t => (x.entry y i t).val) =
      CandidateRow.input mask n K ρ R Δ j y i) ∧
      U * streamVal (fun t => (x.oldDefault t).val) = a.defaultValue := by
  intro d R U a x hprev hz hinc
  have hpos k : 0 < R k := pow_pos two_pos _
  have hscale (h : j ≠ 0) : R (j - 1) = (2 : ℝ) ^ (b + 6 * d) := by
    have hs : dyadicSlack (groups M) (j - 1) = 2 * d := by
      have he : j - 1 + 1 = j := by omega
      have hh := dyadicSlack_succ (m := groups M) (show j - 1 + 1 < groups M by omega)
      simpa only [he, d] using hh
    simp only [R, clampRange, hs]
    congr 1
    omega
  constructor
  · intro y i
    apply retentionInputDigit_value
    · intro h
      have hne : j ≠ 0 := of_decide_eq_false h
      refine abs_le_one_of_mul_eq (hpos _) (hprev hne y i) ?_
      have he : j - 1 + 1 = j := by omega
      simpa only [he] using abs_clampedIterate_le (s := mask) (n := n) (K := K) (ρ := ρ)
        (Δ := Δ) (⟨0, 0⟩ : State ι) (j - 1) (hpos _).le y i
    · exact abs_le_one_of_mul_eq (hpos _) (hinc y i) (hΔ y i)
    · by_cases h : j = 0
      · subst j
        simp [clampedIterate]
      · simpa only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, ← hscale h] using hprev h y i
    · exact hinc y i
  · by_cases h : j = 0
    · subst j
      simp [x, ofClamped, streamVal, zeroDig, a, clampedIterate]
    · have hpad : (streamVal fun t => (x.oldDefault t).val) =
          ((2 : ℝ) ^ (1 : ℕ))⁻¹ * streamVal (fun t => (default t).val) := by
        simpa only [x, ofClamped, h, ↓reduceIte] using streamVal_delayDigits 1 default
      rw [hpad, ← hz h, hscale h]
      dsimp only [U, retentionInputExp]
      rw [pow_succ]
      norm_num
      ring

/-- The inputs of the default update. -/
inductive DefaultDigitInput where
  /-- The old default in the input unit. -/
  | oldDefault
  /-- The exact threshold, before adding the retention comparison's buffer. -/
  | threshold
  /-- The zero-padded rank of the first signals. -/
  | firstRank
  deriving DecidableEq

/-- The default formula in four times the input unit. -/
@[expose] def defaultQuarterExpr : NumExpr DefaultDigitInput :=
  let u : NumExpr DefaultDigitInput := .leaf .threshold
  let z := NumExpr.maximum (.leaf .oldDefault) (.leaf .firstRank)
  .maximum (.mul (.const 1 4) u) (.minimum (.mul (.const 1 4) z) (.mul (.const 3 4) u))

/-- The inputs of one entry update. -/
inductive EntryUpdateInput where
  /-- Half the entry size, in the input unit. -/
  | halfSize
  /-- The exact threshold in the input unit. -/
  | threshold
  /-- The requested coordinate in the input unit. -/
  | coordinate
  /-- The requested coordinate of the next default, in four times the input unit. -/
  | quarterDefault
  deriving DecidableEq

/-- One entry update in sixty-four times the input unit. -/
@[expose] def entryUpdateExpr : NumExpr EntryUpdateInput :=
  let excess := NumExpr.maximum (.add 0 1 (.leaf .halfSize) (.neg (.leaf .threshold))) (.const 0 1)
  let rad := NumExpr.mul (.const 7 8) excess
  let def32 := NumExpr.mul (.const 1 8) (.leaf .quarterDefault)
  let disp := NumExpr.add 0 1 (.mul (.const 1 16) (.leaf .coordinate))
    (.neg (.mul (.const 1 4) (.leaf .quarterDefault)))
  .add 0 1 (.maximum (.neg rad) (.minimum disp rad)) def32

/-- The entry update is a valid expression on leaves in `[-1, 1]`. -/
theorem entryUpdateExpr_valid (a : EntryUpdateInput → ℝ)
    (h : ∀ i, |a i| ≤ 1) : entryUpdateExpr.Valid a := by
  have hexcess := NumExpr.valid_halfAdd (a := a) (x := .leaf .halfSize)
    (y := .neg (.leaf .threshold)) (h .halfSize) (h .threshold)
  have hc : ∀ p q : ℕ, p ≤ q → 0 < q → (NumExpr.const p q).Valid a := fun _ _ hp hq => ⟨hp, hq⟩
  have hrad : (NumExpr.mul (.const 7 8)
      (.maximum (.add 0 1 (.leaf .halfSize) (.neg (.leaf .threshold))) (.const 0 1))).Valid a :=
    ⟨hc 7 8 (by decide) (by decide), hexcess, hc 0 1 (by decide) (by decide)⟩
  have hdisp := NumExpr.valid_halfAdd (a := a)
    (x := .mul (.const 1 16) (.leaf .coordinate))
    (y := .neg (.mul (.const 1 4) (.leaf .quarterDefault)))
    ⟨hc 1 16 (by decide) (by decide), h .coordinate⟩
    ⟨hc 1 4 (by decide) (by decide), h .quarterDefault⟩
  exact NumExpr.valid_halfAdd (a := a) ⟨hrad, hdisp, hrad⟩
    ⟨hc 1 8 (by decide) (by decide), h .quarterDefault⟩

/-- **The entry update expression computes `updateEntry`.** If the leaves are half the entry
size, the threshold and the coordinate in the unit `U`, and the coordinate of the next default in
the unit `4 U`, then the expression in the unit `64 U` is the updated entry. -/
theorem entryUpdateExpr_value (a : EntryUpdateInput → ℝ) {U u z : ℝ}
    (hU : 0 ≤ U) (w : Fin 2 → ℝ) (ν : Fin 2)
    (hsize : 2 * U * a .halfSize = entrySize w) (hthreshold : U * a .threshold = u)
    (hcoord : U * a .coordinate = w ν) (hdefault : 4 * U * a .quarterDefault = defaultEntry z ν) :
    64 * U * entryUpdateExpr.eval a = updateEntry u z w ν := by
  let rad := (7 / 8 : ℝ) * max (1 / 2 * (a .halfSize - a .threshold)) 0
  let disp := (a .coordinate / 16 - a .quarterDefault / 4) / 2
  let def32 := a .quarterDefault / 8
  let clipped := max (-rad) (min disp rad)
  have heval : entryUpdateExpr.eval a = (clipped + def32) / 2 := by
    simp only [entryUpdateExpr, NumExpr.eval, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_div, rad, disp, def32, clipped, sub_eq_add_neg]
    ring_nf
  have hrad : 32 * U * rad = radius u w := by
    dsimp only [rad]
    rw [radius, ← mul_assoc, show 32 * U * (7 / 8) = 7 * (4 * U) by ring, mul_assoc,
      mul_max_of_nonneg _ _ (by positivity), mul_zero, ← mul_assoc (4 * U),
      show 4 * U * (1 / 2) = 2 * U by ring, mul_sub, hsize, mul_assoc, hthreshold]
  have hdisp : 32 * U * disp = w ν - defaultEntry z ν := by
    dsimp only [disp]
    calc
      _ = U * a .coordinate - 4 * U * a .quarterDefault := by ring
      _ = _ := by rw [hcoord, hdefault]
  have hdef32 : 32 * U * def32 = defaultEntry z ν := by
    dsimp only [def32]
    rw [show 32 * U * (a .quarterDefault / 8) = 4 * U * a .quarterDefault by ring, hdefault]
  have hpos : 0 ≤ 32 * U := by positivity
  rw [heval, show 64 * U * ((clipped + def32) / 2) = 32 * U * clipped + 32 * U * def32 by ring]
  dsimp only [clipped]
  rw [mul_max_of_nonneg _ _ hpos, mul_min_of_nonneg _ _ hpos, mul_neg,
    hrad, hdisp, hdef32, updateEntry, add_comm]

namespace RetentionInputDigits

variable {ι : Type*} (x : RetentionInputDigits ι)

/-- The leaf streams of the default expression. -/
@[expose] def defaultOperand (floor : ℕ → Dig) (pos : ℕ → Option ι) (n K count : ℕ) :
    DefaultDigitInput → ℕ → Dig
  | .oldDefault => x.oldDefault
  | .threshold => x.thresholdDigits floor pos n count
  | .firstRank => rankDigits K count (x.firstRankOperand pos)

/-- The unclamped next default in four times the input unit. -/
@[expose] def defaultQuarterDigits (floor : ℕ → Dig) (pos : ℕ → Option ι) (n K count : ℕ) :
    ℕ → Dig :=
  defaultQuarterExpr.digits (x.defaultOperand floor pos n K count)

/-- The next default in the clamp unit. The shift accounts for both the change of unit and the
quarter factor of `defaultQuarterDigits`. -/
@[expose] def clampedDefaultDigits (floor : ℕ → Dig) (pos : ℕ → Option ι) (n K count d : ℕ) :
    ℕ → Dig :=
  shiftClipDigit (3 * d + 3) (x.defaultQuarterDigits floor pos n K count)

/-- The leaf streams of a coordinate of the entry update. -/
@[expose] def entryUpdateOperand (floor : ℕ → Dig) (pos : ℕ → Option ι) (n K count : ℕ)
    (coordinate : Fin 2 → ℕ → Dig) (ν : Fin 2) : EntryUpdateInput → ℕ → Dig
  | .halfSize => halfSizeDigits coordinate
  | .threshold => x.thresholdDigits floor pos n count
  | .coordinate => coordinate ν
  | .quarterDefault =>
    if ν = 0 then x.defaultQuarterDigits floor pos n K count else fun _ => zeroDig

/-- The unclamped next coordinate `ν` of the entry at `y`, in sixty-four times the input unit. -/
@[expose] def entryUpdateDigits (floor : ℕ → Dig) (pos : ℕ → Option ι) (n K count : ℕ)
    (y : ι) (ν : Fin 2) : ℕ → Dig :=
  entryUpdateExpr.digits (x.entryUpdateOperand floor pos n K count (x.entry y) ν)

/-- The next coordinate `ν` of the entry at `y` in the group's clamp unit. -/
@[expose] def clampedEntryDigits (floor : ℕ → Dig) (pos : ℕ → Option ι) (n K count d : ℕ)
    (y : ι) (ν : Fin 2) : ℕ → Dig :=
  shiftClipDigit (3 * d + 7) (x.entryUpdateDigits floor pos n K count y ν)

/-- The clamp unit of a group times `2 ^ (3 d + (e + 1))` is `2 ^ e` times its input unit. -/
private theorem clampRange_mul_two_pow (b M j e : ℕ) :
    clampRange b M j * (2 : ℝ) ^ (3 * dyadicSlack (groups M) j + (e + 1)) =
      2 ^ e * 2 ^ retentionInputExp b (dyadicSlack (groups M) j) := by
  rw [clampRange, retentionInputExp, ← pow_add, ← pow_add]
  congr 1
  omega

/-- The facts shared by the default and entry updates: the inputs are bounded by the input unit,
the input digits are normalized, and the threshold digits represent the threshold. -/
private theorem update_inputs (floor : ℕ → Dig)
    {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow mask Δ)
    {n K : ℕ → ℕ} {ρ : ℕ → ℝ} {M j : ℕ} (b : ℕ)
    (hn : ∀ i, 0 < n i) (ht : ∀ i < j, X.Tests n K ρ (clampRange b M) i)
    (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) (hρ : |ρ j| ≤ 1) :
    let U : ℝ := 2 ^ retentionInputExp b (dyadicSlack (groups M) j)
    let R := clampRange b M
    let w := CandidateRow.input mask n K ρ R Δ j
    let z := (CandidateRow.state mask n K ρ R Δ j).defaultValue
    (∀ y i, U * streamVal (fun t => (x.entry y i t).val) = w y i) →
    U * streamVal (fun t => (x.oldDefault t).val) = z →
    U * streamVal (fun t => (floor t).val) = ρ j →
    let thr := streamVal (fun t =>
      (x.thresholdDigits floor (X.repPos n j) (n j) (X.count n j) t).val)
    0 < U ∧ (∀ i, 0 ≤ R i) ∧ (∀ y i, |w y i| ≤ U) ∧
      (∀ y i, |streamVal fun t => (x.entry y i t).val| ≤ 1) ∧
      |streamVal fun t => (x.oldDefault t).val| ≤ 1 ∧
      |thr| ≤ 1 ∧ U * thr = CandidateRow.thresholdAt mask n K ρ R Δ j := by
  intro U R w z hw hz hfloor
  have hU : 0 < U := pow_pos two_pos _
  have hR (i : ℕ) : 0 ≤ R i := pow_nonneg zero_le_two _
  obtain ⟨hwB, he, hz1, hf1⟩ := x.input_normalized floor b hΔ hρ hw hz hfloor
  exact ⟨hU, hR, hwB, he, hz1, x.thresholdDigits_spec hU.le he hw floor X hn hR ht rfl hz hfloor
    hz1 hf1⟩

/-- The default expression gives the unclamped next default from the representatives certified
by the earlier retention tests. -/
private theorem defaultQuarterDigits_spec (floor : ℕ → Dig)
    {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow mask Δ)
    {n K : ℕ → ℕ} {ρ : ℕ → ℝ} {M j : ℕ} (b : ℕ)
    (hn : ∀ i, 0 < n i) (hK : 0 < K j)
    (ht : ∀ i < j, X.Tests n K ρ (clampRange b M) i)
    (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) (hρ : |ρ j| ≤ 1) :
    let d := dyadicSlack (groups M) j
    let U : ℝ := 2 ^ retentionInputExp b d
    let R := clampRange b M
    let w := CandidateRow.input mask n K ρ R Δ j
    let z := (CandidateRow.state mask n K ρ R Δ j).defaultValue
    (∀ y i, U * streamVal (fun t => (x.entry y i t).val) = w y i) →
    U * streamVal (fun t => (x.oldDefault t).val) = z →
    U * streamVal (fun t => (floor t).val) = ρ j →
    let value := streamVal (fun t =>
      (x.defaultQuarterDigits floor (X.repPos n j) (n j) (K j) (X.count n j) t).val)
    |value| ≤ 1 ∧ 4 * U * value = newDefault mask (n j) (K j) (ρ j) z w := by
  intro d U R w z hw hz hfloor
  obtain ⟨hU, hR, -, he, hz1, hu1, hth⟩ := x.update_inputs floor X b hn ht hΔ hρ hw hz hfloor
  obtain ⟨hK1, hfirst⟩ := x.firstRankDigits_spec hU.le (pos := X.repPos n j)
    (count := X.count n j) (fun _ _ y _ => (abs_le.mp (he y 0)).2) (fun _ _ y _ => hw y 0) (K j)
  let operand := x.defaultOperand floor (X.repPos n j) (n j) (K j) (X.count n j)
  let a o := streamVal fun t => (operand o t).val
  have hquarterConst : (NumExpr.const 1 4).Valid a := ⟨by decide, by decide⟩
  have hlargeConst : (NumExpr.const 3 4).Valid a := ⟨by decide, by decide⟩
  have hvalid : defaultQuarterExpr.Valid a :=
    ⟨⟨hquarterConst, hu1⟩, ⟨⟨hquarterConst, hz1, hK1⟩, ⟨hlargeConst, hu1⟩⟩⟩
  let u := CandidateRow.thresholdAt mask n K ρ R Δ j
  let first := Finset.kthLargest (K j) (Finset.range (X.count n j))
    (PosList.guarded (X.repPos n j) (fun y => w y 0))
  let next := max u (min (max z first) (3 * u))
  have hcalc : 4 * U * defaultQuarterExpr.eval a = next := by
    simp only [defaultQuarterExpr, NumExpr.eval, Nat.cast_one, Nat.cast_ofNat]
    have hpos : 0 ≤ 4 * U := by positivity
    rw [mul_max_of_nonneg _ _ hpos, mul_min_of_nonneg _ _ hpos]
    have hquarter (v : ℝ) : 4 * U * (1 / 4 * v) = U * v := by ring
    rw [hquarter, hquarter, mul_max_of_nonneg _ _ hU.le,
      show 4 * U * (3 / 4 * a .threshold) = 3 * (U * a .threshold) by ring]
    change max _ (min (max _ _) _) = _
    rw [show U * a .threshold = u from hth, show U * a .oldDefault = z from hz,
      show U * a .firstRank = first from hfirst]
  have hnext : newDefault mask (n j) (K j) (ρ j) z w = next :=
    (X.posList_reps (X.posList hn hR j ht)).newDefault_eq
      (clampedIterate_default_nonneg le_rfl (fun i _ => hR i)) hK
  dsimp only [defaultQuarterDigits]
  rw [NumExpr.streamVal_digits _ hvalid]
  exact ⟨NumExpr.abs_eval_le_one hvalid, hcalc.trans hnext.symm⟩

/-- The default digits represent the default of the next clamped state. -/
theorem clampedDefaultDigits_value (floor : ℕ → Dig)
    {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow mask Δ)
    {n K : ℕ → ℕ} {ρ : ℕ → ℝ} {M j : ℕ} (b : ℕ)
    (hn : ∀ i, 0 < n i) (hK : 0 < K j)
    (ht : ∀ i < j, X.Tests n K ρ (clampRange b M) i)
    (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) (hρ : |ρ j| ≤ 1) :
    let d := dyadicSlack (groups M) j
    let U : ℝ := 2 ^ retentionInputExp b d
    let R := clampRange b M
    let w := CandidateRow.input mask n K ρ R Δ j
    let z := (CandidateRow.state mask n K ρ R Δ j).defaultValue
    (∀ y i, U * streamVal (fun t => (x.entry y i t).val) = w y i) →
    U * streamVal (fun t => (x.oldDefault t).val) = z →
    U * streamVal (fun t => (floor t).val) = ρ j →
    R j * streamVal (fun t =>
      (x.clampedDefaultDigits floor (X.repPos n j) (n j) (K j) (X.count n j) d t).val) =
        (CandidateRow.state mask n K ρ R Δ (j + 1)).defaultValue := by
  intro d U R w z hw hz hfloor
  have hR : 0 ≤ R j := pow_nonneg zero_le_two _
  have hpow : R j * (2 : ℝ) ^ (3 * d + 3) = 4 * U := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using clampRange_mul_two_pow b M j 2
  let quarter := x.defaultQuarterDigits floor (X.repPos n j) (n j) (K j) (X.count n j)
  let next := newDefault mask (n j) (K j) (ρ j) z w
  have hquarter : R j * (2 : ℝ) ^ (3 * d + 3) * streamVal (fun t => (quarter t).val) = next := by
    rw [hpow]
    exact (x.defaultQuarterDigits_spec floor X b hn hK ht hΔ hρ hw hz hfloor).2
  have h := mul_streamVal_shiftClipDigit (x := quarter) _ hR hquarter
  have hnext : 0 ≤ next := newDefault_nonneg
  rw [max_eq_right (le_min (by linarith) (by linarith))] at h
  change _ = min (R j) next
  exact h

/-- The entry digits represent the entries of the next clamped state. -/
theorem clampedEntryDigits_value (floor : ℕ → Dig)
    {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow mask Δ)
    {n K : ℕ → ℕ} {ρ : ℕ → ℝ} {M j : ℕ} (b : ℕ)
    (hn : ∀ i, 0 < n i) (hK : 0 < K j)
    (ht : ∀ i < j, X.Tests n K ρ (clampRange b M) i)
    (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) (hρ : |ρ j| ≤ 1)
    (y : ι) (ν : Fin 2) :
    let d := dyadicSlack (groups M) j
    let U : ℝ := 2 ^ retentionInputExp b d
    let R := clampRange b M
    let w := CandidateRow.input mask n K ρ R Δ j
    let z := (CandidateRow.state mask n K ρ R Δ j).defaultValue
    (∀ y i, U * streamVal (fun t => (x.entry y i t).val) = w y i) →
    U * streamVal (fun t => (x.oldDefault t).val) = z →
    U * streamVal (fun t => (floor t).val) = ρ j →
    R j * streamVal (fun t =>
      (x.clampedEntryDigits floor (X.repPos n j) (n j) (K j) (X.count n j) d y ν t).val) =
        (CandidateRow.state mask n K ρ R Δ (j + 1)).row y ν := by
  intro d U R w z hw hz hfloor
  obtain ⟨hU, hR, hwB, he, -, hu1, hthreshold⟩ :=
    x.update_inputs floor X b hn ht hΔ hρ hw hz hfloor
  obtain ⟨hd1, hdefault⟩ := x.defaultQuarterDigits_spec floor X b hn hK ht hΔ hρ hw hz hfloor
  have hsize := halfSizeDigits_value hU.le (he y) (hw y)
  have hs1 := abs_le_one_of_mul_eq (u := 2 * U) (by positivity) hsize (by
    rw [abs_of_nonneg (entrySize_nonneg _), entrySize]
    exact (max_le (hwB y 0) (hwB y 1)).trans (by linarith))
  let operand := x.entryUpdateOperand floor (X.repPos n j) (n j) (K j) (X.count n j) (x.entry y) ν
  let a i := streamVal fun t => (operand i t).val
  let next := newDefault mask (n j) (K j) (ρ j) z w
  have hdef : |a .quarterDefault| ≤ 1 ∧ 4 * U * a .quarterDefault = defaultEntry next ν := by
    dsimp only [a, operand, entryUpdateOperand]
    by_cases h : ν = 0
    · simpa only [h, ↓reduceIte, defaultEntry, next] using And.intro hd1 hdefault
    · simp [h, defaultEntry, zeroDig, streamVal]
  have hv : entryUpdateExpr.Valid a := entryUpdateExpr_valid a fun i => by
    cases i
    · exact hs1
    · exact hu1
    · exact he y ν
    · exact hdef.1
  let str := x.entryUpdateDigits floor (X.repPos n j) (n j) (K j) (X.count n j) y ν
  have hpow : R j * (2 : ℝ) ^ (3 * d + 7) = 64 * U := by
    simpa only [show (2 : ℝ) ^ 6 = 64 by norm_num] using clampRange_mul_two_pow b M j 6
  have hscaled : R j * (2 : ℝ) ^ (3 * d + 7) * streamVal (fun t => (str t).val) =
      update mask (n j) (K j) (ρ j) z w y ν := by
    rw [hpow]
    change 64 * U * streamVal (fun t => (entryUpdateExpr.digits operand t).val) = _
    rw [NumExpr.streamVal_digits _ hv]
    exact entryUpdateExpr_value a hU.le (w y) ν hsize hthreshold (hw y ν) hdef.2
  exact mul_streamVal_shiftClipDigit (x := str) _ (hR j) hscaled

end RetentionInputDigits

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
