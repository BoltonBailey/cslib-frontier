/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.GroupTheory.Calibration.Affine
import CslibFrontier.Foundations.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two-point calibration of an ADC over the rationals; the field with two elements

Clients of `CslibFrontier.Foundations.GroupTheory.Calibration.Affine`, with exact rational data,
and witnesses that the converses of `Affine.fixingSubgroup_range_eq_bot_iff` and
`Cslib.ForMathlib.OnePoint.fixingSubgroup_range_eq_bot_iff` need their hypothesis that the field
has an element
other than `0` and `1`.

## The data

A 12-bit converter with gain `1640` codes per volt and offset `-3` codes (constructed for this
test, not taken from a datasheet) is calibrated with two references stated as `0.25 V` and
`2.25 V`, read as codes `407` and `3687`.

## The checks

* `twoPoint_adc`, `correct_adc`: the two-point solve, run by the kernel, returns the converter's
  gain and offset, and corrects the code `2048` to `2051/1640 V`.
* `sub_correct_le`: if each reference is only known to within `0.5 mV` of its stated value,
  then for every converter that reads the true references as `407` and `3687` and every input
  read as `2048`, the input is within `0.5 mV` of the corrected value. This applies
  `Affine.abs_sub_correct_le`; the kernel evaluates its bound.
* `not_exists_isSolver_coincident`, `twoPoint_coincident`: with two references at the same
  value no solver exists (two different converters read them alike), and the two-point solve
  degenerates to the ideal instrument, which leaves the code uncorrected.

* `affine_zmod_two_fixingSubgroup`, `affine_zmod_two_exists_isSolver`: over `ZMod 2` the only
  gain is `1`, so two coincident references, that is one point, already identify an affine
  instrument and have a solver.
* `mobius_zmod_two_fixingSubgroup`: over `ZMod 2` the extended line has three points, and a
  Möbius map fixing two of them permutes the third to itself, so three standards with only two
  distinct values already identify.

Every computation on rational data is by `decide +kernel`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Calibration

open Cslib.Calibration Cslib.Calibration.Affine

/-- The stated references, in volts. -/
def refs : Fin 2 → ℚ := ![0.25, 2.25]

/-- Their readings, in codes. -/
def codes : Fin 2 → ℚ := ![407, 3687]

/-- The converter: gain `1640` codes per volt, offset `-3` codes. -/
def adc : ℚ ≃ᵃ[ℚ] ℚ := gainOffset (Units.mk0 1640 (by norm_num)) (-3)

/-- The converter reads the references as `codes`. -/
theorem adc_smul_refs : adc • refs = codes := by
  decide +kernel

/-- The two-point solve returns the converter's gain and offset. -/
theorem twoPoint_adc :
    gain (twoPoint refs codes) = 1640 ∧ offset (twoPoint refs codes) = -3 := by
  decide +kernel

/-- The code `2048` is corrected to `2051/1640 V`. -/
theorem correct_adc : (twoPoint refs codes)⁻¹ • (2048 : ℚ) = 2051 / 1640 := by
  decide +kernel

/-- **A posteriori error**: with each reference within `0.5 mV` of its stated value, every input
read as `2048` by a converter reading the true references as `codes` is within `0.5 mV` of the
corrected value `2051/1640 V`. -/
theorem sub_correct_le {x : Fin 2 → ℚ} (hx : ∀ i, |x i - refs i| ≤ 1 / 2000) {g : ℚ ≃ᵃ[ℚ] ℚ}
    (hg : g • x = codes) {z : ℚ} (hz : g • z = 2048) : |z - 2051 / 1640| ≤ 1 / 2000 := by
  have h0 := abs_le.1 (hx 0)
  have h1 := abs_le.1 (hx 1)
  have hx01 : x 0 ≠ x 1 := by
    norm_num [refs] at h0 h1
    intro h
    linarith [h0.2, h1.1]
  have hb := abs_sub_correct_le hx01 (by decide +kernel : refs 0 ≠ refs 1)
    (r := fun _ => 1 / 2000) hx g z
  rw [hg, hz, correct_adc] at hb
  exact hb.trans (by decide +kernel)

/-- Two references at the same value. -/
def coincident : Fin 2 → ℚ := ![0.5, 0.5]

/-- **No solver for coincident references**: they do not identify the converter. -/
theorem not_exists_isSolver_coincident :
    ¬ ∃ solve : (Fin 2 → ℚ) → ℚ ≃ᵃ[ℚ] ℚ, IsSolver coincident solve := by
  rw [exists_isSolver_iff, fixingSubgroup_range_eq_bot_iff ⟨2, by norm_num, by norm_num⟩]
  decide +kernel

/-- Two different converters read the coincident references alike. -/
theorem smul_coincident :
    adc • coincident = gainOffset (Units.mk0 (3280 : ℚ) (by norm_num)) (-823) • coincident := by
  decide +kernel

/-- With coincident references the two-point solve degenerates to the ideal instrument and
leaves the code `2048` uncorrected. -/
theorem twoPoint_coincident :
    gain (twoPoint coincident (adc • coincident)) = 1 ∧
      (twoPoint coincident (adc • coincident))⁻¹ • (2048 : ℚ) = 2048 := by
  decide +kernel

/-! ### The field with two elements -/

/-- Over `ZMod 2`, **one reference identifies an affine instrument**: its gain is a nonzero
element, hence `1`, and it fixes the reference, so its offset is `0`. -/
theorem affine_zmod_two_fixingSubgroup :
    fixingSubgroup (ZMod 2 ≃ᵃ[ZMod 2] ZMod 2) (Set.range ![(0 : ZMod 2), 0]) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  have h0 : g • (0 : ZMod 2) = 0 := ((mem_fixingSubgroup_iff _).1 hg) 0 ⟨0, rfl⟩
  have ha : gain g = (1 : ZMod 2) := by
    have := gain_ne_zero g
    generalize gain g = a at this
    revert a
    decide
  rw [smul_eq_gain_mul_add, ha, one_mul, zero_add] at h0
  refine AffineEquiv.ext fun x => ?_
  rw [← smul_def, smul_eq_gain_mul_add, ha, h0, one_mul, add_zero]
  rfl

/-- Over `ZMod 2`, coincident references have a solver, unlike over `ℚ`
(`not_exists_isSolver_coincident`): the converse of `Affine.fixingSubgroup_range_eq_bot_iff`
needs a field with an element other than `0` and `1`. -/
theorem affine_zmod_two_exists_isSolver :
    ∃ solve : (Fin 2 → ZMod 2) → ZMod 2 ≃ᵃ[ZMod 2] ZMod 2, IsSolver ![0, 0] solve :=
  exists_isSolver_iff.2 affine_zmod_two_fixingSubgroup

open scoped OnePoint MatrixGroups in
/-- Over `ZMod 2`, **two points identify a Möbius map**: the extended line is `{∞, 0, 1}`, and a
Möbius map fixing `∞` and `0` also fixes `1`, so it is the identity by
`Cslib.ForMathlib.OnePoint.fixingSubgroup_range_eq_bot`. Three standards with values `∞, 0, 0` thus
identify, and the converse of `Cslib.ForMathlib.OnePoint.fixingSubgroup_range_eq_bot_iff` needs a
field with an element
other than `0` and `1`. -/
theorem mobius_zmod_two_fixingSubgroup :
    fixingSubgroup PGL(2, ZMod 2)
      (Set.range ![(∞ : OnePoint (ZMod 2)), ((0 : ZMod 2) : OnePoint (ZMod 2)),
        ((0 : ZMod 2) : OnePoint (ZMod 2))]) = ⊥ := by
  have hp : Function.Injective ![(∞ : OnePoint (ZMod 2)), ((0 : ZMod 2) : OnePoint (ZMod 2)),
      ((1 : ZMod 2) : OnePoint (ZMod 2))] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  have hfix := (mem_fixingSubgroup_iff _).1 hg
  have hinf : g • (∞ : OnePoint (ZMod 2)) = ∞ := hfix _ ⟨0, rfl⟩
  have h0 : g • ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : ZMod 2) : OnePoint (ZMod 2)) :=
    hfix _ ⟨1, rfl⟩
  -- The third point goes to neither `∞` nor `0`, hence to `1`.
  have h1 : g • ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : ZMod 2) : OnePoint (ZMod 2)) := by
    have hneInf : g • ((1 : ZMod 2) : OnePoint (ZMod 2)) ≠ ∞ := by
      rw [← hinf, Ne, smul_left_cancel_iff]
      exact OnePoint.coe_ne_infty _
    have hne0 : g • ((1 : ZMod 2) : OnePoint (ZMod 2)) ≠ ((0 : ZMod 2) : OnePoint (ZMod 2)) := by
      rw [← h0, Ne, smul_left_cancel_iff, OnePoint.coe_eq_coe]
      decide
    generalize g • ((1 : ZMod 2) : OnePoint (ZMod 2)) = y at hneInf hne0 ⊢
    induction y using OnePoint.rec with
    | infty => exact absurd rfl hneInf
    | coe y =>
      rw [Ne, OnePoint.coe_eq_coe] at hne0
      rw [OnePoint.coe_eq_coe]
      clear hneInf
      revert y
      decide
  refine (Subgroup.eq_bot_iff_forall _).1 (Cslib.ForMathlib.OnePoint.fixingSubgroup_range_eq_bot hp)
    g
    ((mem_fixingSubgroup_iff _).2 ?_)
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hinf, h0, h1]

end CslibFrontierTests.Calibration
