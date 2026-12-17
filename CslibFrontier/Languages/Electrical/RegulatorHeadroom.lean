/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Field.Basic

/-!
# DC headroom rows of a regulator chain, as exact rational interval checks

A power tree is a chain of regulators: a switcher whose output is set by a resistive divider
feeds, through inductors and ferrite beads, linear regulators and loads. Each stage needs
**headroom**: the least voltage that can reach it must exceed what it needs to regulate. The
datasheets give ranges, not values: a reference voltage `V_ref ∈ [a, b]`, resistors within a
tolerance, a dropout at most `V_do` up to a load current, an output accuracy. This module turns
such ranges into exact checks over `ℚ`. Every quantity is monotone in every range, so each check
compares one corner of the box with a bound. On boxes with ordered ranges and nonnegative
resistances and currents (the hypotheses of each result), each check is **exact**: it accepts
exactly when the requirement holds for every admitted value, and when it rejects, the worst corner
is an admitted witness.

## Divider-set outputs

A regulator that holds its feedback pin at `V_ref` behind a divider `R_top` (output to feedback)
and `R_bot` (feedback to ground) has the output `V_out = V_ref (1 + R_top / R_bot)`
(`Cslib.Electrical.dividerOutput`). Over a box `V_ref ∈ [a, b]`, `R_top ∈ [t₁, t₂]`,
`R_bot ∈ [u₁, u₂]` with `a ≥ 0`, `t₁ ≥ 0`, `u₁ > 0` (`Cslib.Electrical.DividerBox`), the output
lies in `[a (1 + t₁ / u₂), b (1 + t₂ / u₁)]` (`DividerBox.output_mem`); for a valid box both ends
are attained at corners. An over-voltage threshold set by a second divider
(`V_trip = V_OVP (1 + R₂ / R₃)`) is the same formula, so "every threshold lies at least `m` above
every output" is `DividerBox.aboveBy`, exact by `DividerBox.aboveBy_iff`. This is a comparison of
two bands: for `m > 0` the bands are strictly separated, `m = 0` allows equality and a negative
`m` allows overlap. How the protection behaves at the threshold is not modelled.

## Headroom rows

A **headroom row** (`Cslib.Electrical.HeadroomRow`) is a stage fed from a rail of voltage
`v_in ≥ v₁` through a series resistance `r ∈ [0, r₂]` (inductor DCR, a bead's DC resistance,
traces) at a load current `i ∈ [0, i₂]`, which needs `v_in - r i - v_do ≥ v_need` with a dropout
`v_do ≤ d₂` and a need `v_need ≤ n₂`. For a linear regulator, `d₂` is the datasheet's maximum
dropout over the load range and `n₂` the upper end of its output band less the slack in the
dropout's definition (a datasheet that defines dropout at `100 mV` below the nominal output
subtracts `0.1 V`); for a plain load `d₂ = 0` and `n₂` is the least voltage the load accepts.
That the dropout stays below `d₂` for every load up to `i₂` is the row's assumption, as is the
current range.

`HeadroomRow.margin` is `v₁ - r₂ i₂ - d₂ - n₂`. A nonnegative margin proves the requirement for
every admitted value, with at least that much to spare (`HeadroomRow.margin_le`); a negative
margin is refuted at the corner (`HeadroomRow.violated_corner`), which is admitted when
`0 ≤ r₂` and `0 ≤ i₂`; under these hypotheses `HeadroomRow.ok_iff` is an equivalence.
`HeadroomRow.ofDivider` feeds a row from a divider-set rail. `HeadroomRow.maxLoad` is the
**signed cutoff** `(v₁ - d₂ - n₂) / r₂` of the load current (`HeadroomRow.ok_iff_le_maxLoad`):
for `r₂ > 0` and a cap `i₂ ≥ 0`, the row holds exactly when `i₂ ≤ maxLoad`. So the largest
admissible cap is `maxLoad` when it is nonnegative; when it is negative, the row fails already at
zero load and no cap is admissible.

## Main definitions

* `Cslib.Electrical.dividerOutput`, `Cslib.Electrical.DividerBox`, `DividerBox.outLo`,
  `DividerBox.outHi`, `DividerBox.aboveBy`, `DividerBox.ofTolerance`.
* `Cslib.Electrical.HeadroomRow`, `HeadroomRow.Admits`, `HeadroomRow.margin`, `HeadroomRow.ok`,
  `HeadroomRow.ofDivider`, `HeadroomRow.maxLoad`.

## Main results

* `DividerBox.output_mem`: the output band.
* `DividerBox.aboveBy_iff`: the separation of two divider bands, exactly.
* `HeadroomRow.margin_le`, `HeadroomRow.violated_corner`, `HeadroomRow.ok_iff`: the headroom
  check is sound and complete.
* `HeadroomRow.ofDivider_ok_iff`: the same for a row fed by a divider-set rail, over both boxes.
* `HeadroomRow.ok_iff_le_maxLoad`: the signed load cutoff.

The proofs do not follow a source.
-/

public section

open Set

namespace Cslib.Electrical

/-! ### Divider-set outputs -/

/-- **The output of a divider-set regulator**: `V_ref (1 + R_top / R_bot)`, with `R_top` from the
output to the feedback pin and `R_bot` from the feedback pin to ground. -/
@[expose] noncomputable def dividerOutput (vref rtop rbot : ℝ) : ℝ := vref * (1 + rtop / rbot)

/-- **Ranges of a divider-set regulator**: `V_ref ∈ [vrefLo, vrefHi]`, `R_top ∈ [rtopLo, rtopHi]`
and `R_bot ∈ [rbotLo, rbotHi]`, each value independent of the others. -/
structure DividerBox where
  /-- The least reference voltage. -/
  vrefLo : ℚ
  /-- The greatest reference voltage. -/
  vrefHi : ℚ
  /-- The least upper resistance. -/
  rtopLo : ℚ
  /-- The greatest upper resistance. -/
  rtopHi : ℚ
  /-- The least lower resistance. -/
  rbotLo : ℚ
  /-- The greatest lower resistance. -/
  rbotHi : ℚ
  deriving DecidableEq, Repr

namespace DividerBox

variable (D : DividerBox)

/-- The values are in the box. -/
@[expose] def Mem (vref rtop rbot : ℝ) : Prop :=
  vref ∈ Icc (D.vrefLo : ℝ) D.vrefHi ∧ rtop ∈ Icc (D.rtopLo : ℝ) D.rtopHi ∧
    rbot ∈ Icc (D.rbotLo : ℝ) D.rbotHi

/-- The box is nonempty and physical: every range is ordered, `0 ≤ vrefLo`, `0 ≤ rtopLo` and
`0 < rbotLo`. -/
@[expose] def valid : Bool :=
  decide (0 ≤ D.vrefLo) && decide (D.vrefLo ≤ D.vrefHi) && decide (0 ≤ D.rtopLo) &&
    decide (D.rtopLo ≤ D.rtopHi) && decide (0 < D.rbotLo) && decide (D.rbotLo ≤ D.rbotHi)

/-- The lower end of the output band, `vrefLo (1 + rtopLo / rbotHi)`. -/
@[expose] def outLo : ℚ := D.vrefLo * (1 + D.rtopLo / D.rbotHi)

/-- The upper end of the output band, `vrefHi (1 + rtopHi / rbotLo)`. -/
@[expose] def outHi : ℚ := D.vrefHi * (1 + D.rtopHi / D.rbotLo)

/-- **A divider with resistor tolerances**: the reference range `[vrefLo, vrefHi]` and the nominal
resistances `rtop`, `rbot`, each within the relative tolerance `tol` (`0.01` for `1 %`). -/
@[expose] def ofTolerance (vrefLo vrefHi rtop rbot tol : ℚ) : DividerBox :=
  ⟨vrefLo, vrefHi, rtop * (1 - tol), rtop * (1 + tol), rbot * (1 - tol), rbot * (1 + tol)⟩

variable {D}

private theorem valid_iff : D.valid = true ↔
    (0 ≤ (D.vrefLo : ℝ) ∧ (D.vrefLo : ℝ) ≤ D.vrefHi) ∧ (0 ≤ (D.rtopLo : ℝ) ∧
      (D.rtopLo : ℝ) ≤ D.rtopHi) ∧ (0 < (D.rbotLo : ℝ) ∧ (D.rbotLo : ℝ) ≤ D.rbotHi) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩
    exact ⟨⟨by exact_mod_cast a, by exact_mod_cast b⟩, ⟨by exact_mod_cast c, by exact_mod_cast d⟩,
      by exact_mod_cast e, by exact_mod_cast f⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩
    exact ⟨⟨⟨⟨⟨by exact_mod_cast a, by exact_mod_cast b⟩, by exact_mod_cast c⟩,
      by exact_mod_cast d⟩, by exact_mod_cast e⟩, by exact_mod_cast f⟩

/-- **The output band**: if `0 ≤ vrefLo`, `0 ≤ rtopLo` and `0 < rbotLo`, every value of the box
gives an output in `[outLo, outHi]`. -/
theorem output_mem (hv0 : (0 : ℝ) ≤ D.vrefLo) (ht0 : (0 : ℝ) ≤ D.rtopLo)
    (hb0 : (0 : ℝ) < D.rbotLo) {vref rtop rbot : ℝ} (hm : D.Mem vref rtop rbot) :
    dividerOutput vref rtop rbot ∈ Icc (D.outLo : ℝ) D.outHi := by
  obtain ⟨⟨hv1, hv2⟩, ⟨ht1, ht2⟩, ⟨hb1, hb2⟩⟩ := hm
  have hb : 0 < rbot := hb0.trans_le hb1
  have hq1 : (D.rtopLo : ℝ) / D.rbotHi ≤ rtop / rbot :=
    (div_le_div_of_nonneg_left ht0 hb hb2).trans (div_le_div_of_nonneg_right ht1 hb.le)
  have hq2 : rtop / rbot ≤ (D.rtopHi : ℝ) / D.rbotLo :=
    (div_le_div_of_nonneg_right ht2 hb.le).trans
      (div_le_div_of_nonneg_left (ht0.trans (ht1.trans ht2)) hb0 hb1)
  have hq0 : 0 ≤ (D.rtopLo : ℝ) / D.rbotHi := div_nonneg ht0 (hb0.le.trans (hb1.trans hb2))
  unfold dividerOutput outLo outHi
  push_cast
  constructor
  · exact mul_le_mul hv1 (by linarith) (by linarith) (hv0.trans hv1)
  · exact mul_le_mul hv2 (by linarith) (by linarith) ((hv0.trans hv1).trans hv2)

/-- The output band of a valid box. -/
private theorem output_mem_of_valid (hD : D.valid = true) {vref rtop rbot : ℝ}
    (hm : D.Mem vref rtop rbot) : dividerOutput vref rtop rbot ∈ Icc (D.outLo : ℝ) D.outHi := by
  obtain ⟨⟨hv0, -⟩, ⟨ht0, -⟩, hb0, -⟩ := valid_iff.1 hD
  exact output_mem hv0 ht0 hb0 hm

/-- The lower end is attained at the corner `(vrefLo, rtopLo, rbotHi)` of an ordered box. -/
private theorem output_outLo (hD : D.valid = true) :
    D.Mem D.vrefLo D.rtopLo D.rbotHi ∧ dividerOutput D.vrefLo D.rtopLo D.rbotHi = D.outLo := by
  obtain ⟨⟨-, a⟩, ⟨-, b⟩, -, c⟩ := valid_iff.1 hD
  exact ⟨⟨⟨le_rfl, a⟩, ⟨le_rfl, b⟩, ⟨c, le_rfl⟩⟩, by simp [dividerOutput, outLo]⟩

/-- The upper end is attained at the corner `(vrefHi, rtopHi, rbotLo)` of an ordered box. -/
private theorem output_outHi (hD : D.valid = true) :
    D.Mem D.vrefHi D.rtopHi D.rbotLo ∧ dividerOutput D.vrefHi D.rtopHi D.rbotLo = D.outHi := by
  obtain ⟨⟨-, a⟩, ⟨-, b⟩, -, c⟩ := valid_iff.1 hD
  exact ⟨⟨⟨a, le_rfl⟩, ⟨b, le_rfl⟩, ⟨le_rfl, c⟩⟩, by simp [dividerOutput, outHi]⟩

/-- **Band separation**: the output band of `E` lies at least `m` above that of `D`,
`outHi D + m ≤ outLo E`. For an over-voltage threshold `E` and `m > 0`, every threshold exceeds
every output by at least `m`; `m = 0` allows equality and a negative `m` allows overlap. What
the protection does at its threshold is not modelled. -/
@[expose] def aboveBy (D E : DividerBox) (m : ℚ) : Bool := decide (D.outHi + m ≤ E.outLo)

/-- **The separation check is exact**: for valid boxes, `aboveBy D E m` holds exactly when every
output of `D` lies at least `m` below every output of `E`, the two boxes' values being
independent. -/
theorem aboveBy_iff {E : DividerBox} (hD : D.valid = true) (hE : E.valid = true) (m : ℚ) :
    aboveBy D E m = true ↔ ∀ vref rtop rbot, D.Mem vref rtop rbot → ∀ vref' rtop' rbot',
      E.Mem vref' rtop' rbot' →
        dividerOutput vref rtop rbot + m ≤ dividerOutput vref' rtop' rbot' := by
  simp only [aboveBy, decide_eq_true_eq]
  constructor
  · intro h _ _ _ hm _ _ _ hm'
    have := (output_mem_of_valid hD hm).2
    have := (output_mem_of_valid hE hm').1
    cast_linarith
  · intro h
    obtain ⟨hm, e⟩ := output_outHi hD
    obtain ⟨hm', e'⟩ := output_outLo hE
    have := h _ _ _ hm _ _ _ hm'
    rw [e, e'] at this
    exact_mod_cast this

end DividerBox

/-! ### Headroom rows -/

/-- **A headroom row**: a stage fed from a rail of voltage at least `vinLo` through a series
resistance in `[0, rHi]`, at a load current in `[0, iHi]`, with a dropout at most `dropHi` and a
need at most `needHi`. It requires `v_in - r i - v_do ≥ v_need`. -/
structure HeadroomRow where
  /-- The least voltage of the feeding rail. -/
  vinLo : ℚ
  /-- The greatest series resistance between the rail and the stage. -/
  rHi : ℚ
  /-- The greatest load current. -/
  iHi : ℚ
  /-- The greatest dropout over the load range (`0` for a plain load). -/
  dropHi : ℚ
  /-- The greatest voltage the stage needs to deliver or accept, less any slack in the dropout's
  definition. -/
  needHi : ℚ
  deriving DecidableEq, Repr

namespace HeadroomRow

variable (H : HeadroomRow)

/-- The values `(v_in, r, i, v_do, v_need)` are admitted by the row. -/
@[expose] def Admits (vin r i vdo need : ℝ) : Prop :=
  (H.vinLo : ℝ) ≤ vin ∧ r ∈ Icc 0 (H.rHi : ℝ) ∧ i ∈ Icc 0 (H.iHi : ℝ) ∧ vdo ≤ H.dropHi ∧
    need ≤ H.needHi

/-- **The margin** at the worst corner, `vinLo - rHi iHi - dropHi - needHi`. -/
@[expose] def margin : ℚ := H.vinLo - H.rHi * H.iHi - H.dropHi - H.needHi

/-- **The headroom check**: the margin is nonnegative. -/
@[expose] def ok : Bool := decide (0 ≤ H.margin)

variable {H}

/-- **Soundness with margin**: for every admitted value, `v_in - r i - v_do - v_need` is at least
the margin. -/
theorem margin_le {vin r i vdo need : ℝ} (h : H.Admits vin r i vdo need) :
    (H.margin : ℝ) ≤ vin - r * i - vdo - need := by
  obtain ⟨h1, ⟨hr0, hr⟩, ⟨hi0, hi⟩, h4, h5⟩ := h
  have : r * i ≤ (H.rHi : ℝ) * H.iHi := mul_le_mul hr hi hi0 (hr0.trans hr)
  simp only [margin]
  push_cast
  linarith

/-- **Completeness**: the worst corner `(vinLo, rHi, iHi, dropHi, needHi)` is admitted (for
`0 ≤ rHi` and `0 ≤ iHi`), and there `v_in - r i - v_do - v_need` is the margin. So a negative
margin is a violation at an admitted value. -/
theorem violated_corner (hr : 0 ≤ H.rHi) (hi : 0 ≤ H.iHi) :
    H.Admits H.vinLo H.rHi H.iHi H.dropHi H.needHi ∧
      (H.vinLo : ℝ) - H.rHi * H.iHi - H.dropHi - H.needHi = H.margin := by
  refine ⟨⟨le_rfl, ⟨by exact_mod_cast hr, le_rfl⟩, ⟨by exact_mod_cast hi, le_rfl⟩, le_rfl,
    le_rfl⟩, ?_⟩
  simp [margin]

/-- **The headroom check is exact**: for `0 ≤ rHi` and `0 ≤ iHi`, it accepts exactly when every
admitted value meets `v_in - r i - v_do ≥ v_need`. -/
theorem ok_iff (hr : 0 ≤ H.rHi) (hi : 0 ≤ H.iHi) :
    H.ok = true ↔ ∀ vin r i vdo need, H.Admits vin r i vdo need → need ≤ vin - r * i - vdo := by
  simp only [ok, decide_eq_true_eq]
  constructor
  · intro h _ _ _ _ _ ha
    have := margin_le ha
    cast_linarith
  · intro h
    obtain ⟨ha, e⟩ := violated_corner hr hi
    have := h _ _ _ _ _ ha
    have : (0 : ℝ) ≤ H.margin := by linarith
    exact_mod_cast this

/-! ### Rows fed by a divider-set rail, and the largest load -/

/-- **A row fed by a divider-set rail**: the rail's least voltage is the lower end of the divider
box's output band. -/
@[expose] def ofDivider (D : DividerBox) (rHi iHi dropHi needHi : ℚ) : HeadroomRow :=
  ⟨D.outLo, rHi, iHi, dropHi, needHi⟩

/-- **The fed row is exact over both boxes**: for a valid divider box, `0 ≤ rHi` and `0 ≤ iHi`,
the check accepts exactly when every output of the divider box, through every admitted series
resistance, load current, dropout and need, meets the requirement. -/
theorem ofDivider_ok_iff {D : DividerBox} (hD : D.valid = true) {rHi iHi dropHi needHi : ℚ}
    (hr : 0 ≤ rHi) (hi : 0 ≤ iHi) :
    (ofDivider D rHi iHi dropHi needHi).ok = true ↔
      ∀ vref rtop rbot, D.Mem vref rtop rbot → ∀ r i vdo need : ℝ,
        r ∈ Icc 0 (rHi : ℝ) → i ∈ Icc 0 (iHi : ℝ) → vdo ≤ (dropHi : ℝ) → need ≤ (needHi : ℝ) →
          need ≤ dividerOutput vref rtop rbot - r * i - vdo := by
  rw [ok_iff hr hi]
  constructor
  · intro h _ _ _ hm _ _ _ _ hr' hi' hd hn
    exact h _ _ _ _ _ ⟨(DividerBox.output_mem_of_valid hD hm).1, hr', hi', hd, hn⟩
  · intro h vin r i vdo need ⟨h1, hr', hi', hd, hn⟩
    obtain ⟨hm, e⟩ := DividerBox.output_outLo hD
    have := h _ _ _ hm r i vdo need hr' hi' hd hn
    rw [e] at this
    change ((D.outLo : ℚ) : ℝ) ≤ vin at h1
    linarith

/-- **The signed load cutoff** of a row with `rHi > 0`: `(vinLo - dropHi - needHi) / rHi`. For a
cap `0 ≤ i`, the row with load range `[0, i]` holds exactly when `i ≤ maxLoad`
(`ok_iff_le_maxLoad`), so `maxLoad` is the largest admissible cap when it is nonnegative. A
negative cutoff means that the row fails already at zero load. -/
@[expose] def maxLoad (H : HeadroomRow) : ℚ := (H.vinLo - H.dropHi - H.needHi) / H.rHi

/-- **The row holds exactly up to the cutoff**: with `rHi > 0`, the row with the cap `i` passes
the check exactly when `i ≤ maxLoad`. The equivalence is algebraic and holds for every rational
`i`; for `0 ≤ i` it is the requirement on the load range `[0, i]` (`ok_iff`). -/
theorem ok_iff_le_maxLoad (hr : 0 < H.rHi) (i : ℚ) :
    ({ H with iHi := i } : HeadroomRow).ok = true ↔ i ≤ H.maxLoad := by
  rw [ok, decide_eq_true_iff, maxLoad, le_div_iff₀ hr, margin]
  constructor <;> intro h <;> linarith

end HeadroomRow

/-! ### Examples (synthetic values) -/

/-- A boost converter set by a divider: reference `[1.225, 1.275] V`, `R_top = 30 kΩ` and
`R_bot = 10 kΩ` at `1 %` (in kΩ). -/
private def boostBox : DividerBox := .ofTolerance (49 / 40) (51 / 40) 30 10 (1 / 100)

/-- Its over-voltage threshold: `[1.4, 1.6] V` at the pin behind `47 kΩ / 10 kΩ` at `1 %`. -/
private def ovpBox : DividerBox := .ofTolerance (7 / 5) (8 / 5) 47 10 (1 / 100)

/-- The output band is `[4.827…, 5.177…] V`, and the threshold lies at least `1 V` above it. -/
private example : boostBox.valid = true ∧ ovpBox.valid = true ∧
    DividerBox.aboveBy boostBox ovpBox 1 = true := by decide +kernel

/-- A `3.3 V` linear regulator at `+2 %` with `0.1 V` slack in the dropout definition, a dropout
of at most `0.4 V` up to `0.5 A`, fed from the boost through at most `0.1 Ω`: it has headroom. -/
private def ldoRow : HeadroomRow :=
  .ofDivider boostBox (1 / 10) (1 / 2) (2 / 5) (3366 / 1000 - 1 / 10)

private example : ldoRow.ok = true := by decide +kernel

/-- Negative clients, each refuted at the worst corner (`HeadroomRow.violated_corner`): through
`1 Ω` instead of `0.1 Ω` the row holds up to `1 A` and fails at `1.2 A` (its `maxLoad` is
`1.16… A`), and with `R_top = 20 kΩ` the boost's band starts at `3.62… V`, too low. -/
private example : ({ ldoRow with rHi := 1, iHi := 1 } : HeadroomRow).ok = true ∧
    ({ ldoRow with rHi := 1, iHi := 6 / 5 } : HeadroomRow).ok = false ∧
    (HeadroomRow.ofDivider (.ofTolerance (49 / 40) (51 / 40) 20 10 (1 / 100)) (1 / 10) (1 / 2)
      (2 / 5) (3366 / 1000 - 1 / 10)).ok = false := by decide +kernel

/-- A negative cutoff: needing `4.6 V` behind the boost, the row fails already at zero load, and
no nonnegative load cap is admissible. -/
private example : ({ ldoRow with needHi := 46 / 10 } : HeadroomRow).maxLoad < 0 ∧
    ({ ldoRow with needHi := 46 / 10, iHi := 0 } : HeadroomRow).ok = false := by decide +kernel

end Cslib.Electrical
