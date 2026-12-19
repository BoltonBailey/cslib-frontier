/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Complex.RationalBox
public import CslibFrontier.Languages.Electrical.PortImmittance
public import CslibFrontier.Languages.Electrical.SeriesBranch
import CslibFrontier.Tactic.LinarithCast

/-!
# Impedance bounds of series R–L and R–L–C branches on frequency bands

The impedance of a series R–L branch is `Z (s) = R + L s`, and that of a series R–L–C branch is
`Z (s) = R + L s + 1 / (C s)` (`Cslib.Electrical.seriesRLImpedance`,
`Cslib.Electrical.seriesRLCImpedance`, here with real element values). These are the driving-point
impedances of the branch realizations `Cslib.Electrical.seriesRL` and `Cslib.Electrical.seriesRLC`
(`drivingPointImpedance_seriesRL`, `drivingPointImpedance_seriesRLC`).

At `s = i ω` the resistance is `R` and the reactance is `X = ω L` or `X = ω L - 1 / (ω C)`. For
`ω > 0` and positive element values, `X` increases with `ω`, with `L` and with `C`. So on a band
`ω ∈ [lo, hi]` and for every element value in a box `R ∈ [R₁, R₂]`, `L ∈ [L₁, L₂]`,
`C ∈ [C₁, C₂]` (`Cslib.Electrical.RLBox`, `Cslib.Electrical.RLCBox`), the reactance lies between
its values at the two corners `(lo, L₁, C₁)` and `(hi, L₂, C₂)`, and `|Z|² = R² + X²` lies between
`R₁²` plus the squared distance of that interval from `0` and `R₂²` plus the larger squared end
point. `RLBox.impedanceBounds` and `RLCBox.impedanceBounds` are these bounds as a
`Cslib.Electrical.ImmittanceBounds`, with the modulus bounds rounded outward to rationals
(`Cslib.sqrtBelow`, `Cslib.sqrtAbove`). They hold by a proof, for real element values, with no band
check (`RLBox.impedance_holds`, `RLCBox.impedance_holds`); the admittance bounds follow by
`ImmittanceBounds.inv`. The reactance bounds are attained at the corners, and a sign of the
upper or lower reactance bound is the statement "capacitive on this band" or "inductive on this
band" for every element value of the box.

A band whose lower edge is `0` is allowed: the reactance of an R–L–C branch then has no lower
bound, and the impedance no upper bound, while the admittance bounds stay finite. The statements
are for `ω > 0`, since `1 / (C s)` is the junk value `0` at `s = 0`.

`ImmittanceBounds.covers E E'` checks that each bound of `E'` is implied by one of `E`, so that
a computed enclosure can be stated with rounded, readable bounds (`ImmittanceBounds.Holds.mono`).

## Main definitions

* `Cslib.Electrical.seriesRLImpedance`, `Cslib.Electrical.seriesRLCImpedance`.
* `Cslib.Electrical.RLBox`, `Cslib.Electrical.RLCBox`, their `Mem`, `valid` and
  `impedanceBounds`.
* `ImmittanceBounds.covers`.

## Main results

* `Cslib.Electrical.drivingPointImpedance_seriesRL`,
  `Cslib.Electrical.drivingPointImpedance_seriesRLC`,
  `Cslib.Electrical.drivingPointAdmittance_seriesRL`,
  `Cslib.Electrical.drivingPointAdmittance_seriesRLC`: the link to the branch realizations.
* `Cslib.Electrical.RLBox.impedance_holds`, `Cslib.Electrical.RLCBox.impedance_holds`: the
  bounds on a band, for every element value of the box.
* `Cslib.Electrical.ImmittanceBounds.Holds.mono`.
-/

public section

open Complex Set Cslib.LinearAlgebra

namespace Cslib.Electrical

/-! ### Weaker bounds -/

namespace ImmittanceBounds

/-- Whether a lower bound `a` implies the lower bound `a'`: `a'` is `none`, or both are given
and `a' ≤ a`. -/
@[expose] def loCovers (a a' : Option ℚ) : Bool :=
  a'.all fun y => a.any fun x => decide (y ≤ x)

/-- Whether an upper bound `b` implies the upper bound `b'`. -/
@[expose] def hiCovers (b b' : Option ℚ) : Bool :=
  b'.all fun y => b.any fun x => decide (x ≤ y)

/-- **`E` covers `E'`**: each bound of `E'` is implied by the bound of `E` on the same quantity,
so every value satisfying `E` satisfies `E'` (`Holds.mono`). -/
@[expose] def covers (E E' : ImmittanceBounds) : Bool :=
  loCovers E.reLo E'.reLo && hiCovers E.reHi E'.reHi && loCovers E.imLo E'.imLo &&
    hiCovers E.imHi E'.imHi && loCovers E.absLo E'.absLo && hiCovers E.absHi E'.absHi

private theorem lo_of_loCovers {a a' : Option ℚ} (h : loCovers a a' = true) {t : ℝ}
    (ha : ∀ x ∈ a, (x : ℝ) ≤ t) : ∀ y ∈ a', (y : ℝ) ≤ t := by
  intro y hy
  simp only [loCovers, Option.all_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, hyx⟩ := h y hy
  exact (by exact_mod_cast hyx : (y : ℝ) ≤ x).trans (ha x hx)

private theorem hi_of_hiCovers {b b' : Option ℚ} (h : hiCovers b b' = true) {t : ℝ}
    (hb : ∀ x ∈ b, t ≤ (x : ℝ)) : ∀ y ∈ b', t ≤ (y : ℝ) := by
  intro y hy
  simp only [hiCovers, Option.all_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, hxy⟩ := h y hy
  exact (hb x hx).trans (by exact_mod_cast hxy)

/-- **Weakening**: a value satisfying `E` satisfies every `E'` that `E` covers. -/
theorem Holds.mono {E E' : ImmittanceBounds} {z : ℂ} (h : E.Holds z) (hc : E.covers E' = true) :
    E'.Holds z := by
  simp only [covers, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨lo_of_loCovers c1 h1, hi_of_hiCovers c2 h2, lo_of_loCovers c3 h3, hi_of_hiCovers c4 h4,
    lo_of_loCovers c5 h5, hi_of_hiCovers c6 h6⟩

end ImmittanceBounds

/-! ### Branch impedances -/

/-- The impedance `R + L s` of a series R–L branch at `s`. -/
@[expose] noncomputable def seriesRLImpedance (R L : ℝ) (s : ℂ) : ℂ := R + L * s

/-- The impedance `R + L s + 1 / (C s)` of a series R–L–C branch at `s`. -/
@[expose] noncomputable def seriesRLCImpedance (R L C : ℝ) (s : ℂ) : ℂ := R + L * s + 1 / (C * s)

/-- At `s = i ω` the R–L impedance has resistance `R` and reactance `ω L`. -/
theorem seriesRLImpedance_mul_I (R L ω : ℝ) :
    seriesRLImpedance R L (ω * I) = ⟨R, L * ω⟩ := by
  apply Complex.ext <;> simp [seriesRLImpedance]

/-- At `s = i ω` (with `C ≠ 0` and `ω ≠ 0`) the R–L–C impedance has resistance `R` and reactance
`ω L - 1 / (ω C)`. -/
theorem seriesRLCImpedance_mul_I (R L : ℝ) {C ω : ℝ} (hC : C ≠ 0) (hω : ω ≠ 0) :
    seriesRLCImpedance R L C (ω * I) = ⟨R, L * ω - 1 / (C * ω)⟩ := by
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have h : (1 : ℂ) / (C * (ω * I)) = ((-(1 / (C * ω)) : ℝ) : ℂ) * I := by
    rw [div_eq_iff (mul_ne_zero hC' (mul_ne_zero hω' I_ne_zero))]
    push_cast
    field_simp [hC', hω']
    rw [I_sq]
    ring
  rw [seriesRLCImpedance, h]
  apply Complex.ext <;> simp [sub_eq_add_neg]

/-- **The impedance of the realization `seriesRL R L`** is `R + L s`, wherever `L s + R ≠ 0`
(off the branch pole). -/
theorem drivingPointImpedance_seriesRL (R L : ℚ) (hL : L ≠ 0) {s : ℂ}
    (h : (L : ℂ) * s + R ≠ 0) :
    drivingPointImpedance (seriesRL R L).toSystem s = seriesRLImpedance R L s := by
  rw [drivingPointImpedance, seriesRL_transferFunction R L hL h, seriesRLImpedance, neg_div,
    inv_neg, neg_neg, inv_div, div_one]
  push_cast
  ring

/-- **The impedance of the realization `seriesRLC R L C`** is `R + L s + 1 / (C s)`, at every
`s ≠ 0` away from the branch poles (`L C s² + R C s + 1 ≠ 0`). -/
theorem drivingPointImpedance_seriesRLC (R L C : ℚ) (hL : L ≠ 0) (hC : C ≠ 0) {s : ℂ}
    (hs : s ≠ 0) (h : (L : ℂ) * C * s ^ 2 + R * C * s + 1 ≠ 0) :
    drivingPointImpedance (seriesRLC R L C).toSystem s = seriesRLCImpedance R L C s := by
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC
  rw [drivingPointImpedance, seriesRLC_transferFunction R L C hL hC h, seriesRLCImpedance, neg_div,
    inv_neg, neg_neg, inv_div]
  push_cast
  field_simp
  ring

/-- **The admittance of the realization `seriesRLC R L C`** is `1 / (R + L s + 1 / (C s))`, at
every `s ≠ 0` away from the branch poles (`L C s² + R C s + 1 ≠ 0`). -/
theorem drivingPointAdmittance_seriesRLC (R L C : ℚ) (hL : L ≠ 0) (hC : C ≠ 0) {s : ℂ}
    (hs : s ≠ 0) (h : (L : ℂ) * C * s ^ 2 + R * C * s + 1 ≠ 0) :
    drivingPointAdmittance (seriesRLC R L C).toSystem s = (seriesRLCImpedance R L C s)⁻¹ := by
  rw [← drivingPointImpedance_seriesRLC R L C hL hC hs h, drivingPointImpedance_eq_inv, inv_inv]

/-- **The admittance of the realization `seriesRL R L`** is `1 / (R + L s)`, wherever
`L s + R ≠ 0` (off the branch pole). -/
theorem drivingPointAdmittance_seriesRL (R L : ℚ) (hL : L ≠ 0) {s : ℂ}
    (h : (L : ℂ) * s + R ≠ 0) :
    drivingPointAdmittance (seriesRL R L).toSystem s = (seriesRLImpedance R L s)⁻¹ := by
  rw [← drivingPointImpedance_seriesRL R L hL h, drivingPointImpedance_eq_inv, inv_inv]

/-! ### Boxes of element values and their bounds -/

/-- **Ranges of the element values of a series R–L branch**: `R ∈ [R₁, R₂]`, `L ∈ [L₁, L₂]`. -/
structure RLBox where
  /-- The least resistance. -/
  R₁ : ℚ
  /-- The greatest resistance. -/
  R₂ : ℚ
  /-- The least inductance. -/
  L₁ : ℚ
  /-- The greatest inductance. -/
  L₂ : ℚ
  deriving DecidableEq, Repr

/-- **Ranges of the element values of a series R–L–C branch**: those of an `RLBox`, and
`C ∈ [C₁, C₂]`. -/
structure RLCBox extends RLBox where
  /-- The least capacitance. -/
  C₁ : ℚ
  /-- The greatest capacitance. -/
  C₂ : ℚ
  deriving DecidableEq, Repr

private theorem sq_le_sq_of_le {a x : ℝ} (ha : 0 ≤ a) (h : a ≤ x) : a ^ 2 ≤ x ^ 2 :=
  pow_le_pow_left₀ ha h 2

private theorem normSq_eq (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

namespace RLBox

/-- The element values `R` and `L` are in the box. -/
@[expose] def Mem (P : RLBox) (R L : ℝ) : Prop :=
  R ∈ Icc (P.R₁ : ℝ) P.R₂ ∧ L ∈ Icc (P.L₁ : ℝ) P.L₂

/-- The box has nonnegative element values: `0 ≤ R₁` and `0 ≤ L₁`. -/
@[expose] def valid (P : RLBox) : Bool := decide (0 ≤ P.R₁) && decide (0 ≤ P.L₁)

/-- **The impedance bounds** of a series R–L branch on the band `B` (with `0 ≤ B.lo`): resistance
in `[R₁, R₂]`, reactance in `[lo L₁, hi L₂]`, and modulus between the rounded square roots of
`R₁² + (lo L₁)²` and `R₂² + (hi L₂)²`. -/
@[expose] def impedanceBounds (P : RLBox) (B : FreqBand) : ImmittanceBounds where
  reLo := some P.R₁
  reHi := some P.R₂
  imLo := some (B.lo * P.L₁)
  imHi := B.hi.map (· * P.L₂)
  absLo := some (sqrtBelow (P.R₁ ^ 2 + (B.lo * P.L₁) ^ 2))
  absHi := B.hi.map fun h => sqrtAbove (P.R₂ ^ 2 + (h * P.L₂) ^ 2)

/-- **The R–L bounds hold**: for every element value of a valid box and every `ω ≥ 0` of the band
`B` (with `0 ≤ B.lo`), the impedance `R + i ω L` satisfies `P.impedanceBounds B`. -/
theorem impedance_holds {P : RLBox} (hP : P.valid = true) {B : FreqBand} (hB : 0 ≤ B.lo)
    {R L : ℝ} (hm : P.Mem R L) {ω : ℝ} (h0 : 0 ≤ ω) (hω : B.Mem ω) :
    (P.impedanceBounds B).Holds (seriesRLImpedance R L (ω * I)) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨hR0, hL0⟩ := hP
  obtain ⟨⟨hR1, hR2⟩, ⟨hL1, hL2⟩⟩ := hm
  have hR0' : (0 : ℝ) ≤ P.R₁ := by exact_mod_cast hR0
  have hL0' : (0 : ℝ) ≤ P.L₁ := by exact_mod_cast hL0
  have hB' : (0 : ℝ) ≤ B.lo := by exact_mod_cast hB
  obtain ⟨hlo, hhi⟩ := hω
  rw [abs_of_nonneg h0] at hlo hhi
  have hX1 : (B.lo : ℝ) * P.L₁ ≤ L * ω := by
    rw [mul_comm L]; exact mul_le_mul hlo hL1 hL0' h0
  have hX0 : (0 : ℝ) ≤ B.lo * P.L₁ := mul_nonneg hB' hL0'
  rw [seriesRLImpedance_mul_I]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟩; exact hR1
  · rintro _ ⟨⟩; exact hR2
  · rintro _ ⟨⟩; push_cast; exact hX1
  · intro a ha
    simp only [impedanceBounds, Option.mem_def, Option.map_eq_some_iff] at ha
    obtain ⟨h, hh, rfl⟩ := ha
    push_cast
    rw [mul_comm L]
    exact mul_le_mul (hhi h hh) hL2 (hL0'.trans hL1) ((hB'.trans hlo).trans (hhi h hh))
  · rintro _ ⟨⟩
    refine sqrtBelow_le (norm_nonneg _) ?_
    rw [normSq_eq]
    push_cast
    exact add_le_add (sq_le_sq_of_le hR0' hR1) (sq_le_sq_of_le hX0 hX1)
  · intro a ha
    simp only [impedanceBounds, Option.mem_def, Option.map_eq_some_iff] at ha
    obtain ⟨h, hh, rfl⟩ := ha
    refine le_sqrtAbove ?_
    rw [normSq_eq]
    push_cast
    have hX2 : L * ω ≤ h * P.L₂ := by
      rw [mul_comm L]
      exact mul_le_mul (hhi h hh) hL2 (hL0'.trans hL1) ((hB'.trans hlo).trans (hhi h hh))
    exact add_le_add (sq_le_sq_of_le (hR0'.trans hR1) hR2)
      (sq_le_sq_of_le (hX0.trans hX1) hX2)

end RLBox

namespace RLCBox

/-- The element values `R`, `L` and `C` are in the box. -/
@[expose] def Mem (P : RLCBox) (R L C : ℝ) : Prop :=
  P.toRLBox.Mem R L ∧ C ∈ Icc (P.C₁ : ℝ) P.C₂

/-- The box has nonnegative resistance and inductance and positive capacitance. -/
@[expose] def valid (P : RLCBox) : Bool := P.toRLBox.valid && decide (0 < P.C₁)

/-- The lower reactance bound `lo L₁ - 1 / (lo C₁)` on a band with `lo > 0`; none if `lo = 0`. -/
@[expose] def reactanceLo (P : RLCBox) (B : FreqBand) : Option ℚ :=
  if 0 < B.lo then some (B.lo * P.L₁ - 1 / (B.lo * P.C₁)) else none

/-- The upper reactance bound `hi L₂ - 1 / (hi C₂)`; none on a half-line. -/
@[expose] def reactanceHi (P : RLCBox) (B : FreqBand) : Option ℚ :=
  B.hi.map fun h => h * P.L₂ - 1 / (h * P.C₂)

/-- A lower bound on the distance from `0` of the reactance interval: the larger of the positive
part of the lower bound and the negative part of the upper bound. -/
@[expose] def reactanceGap (P : RLCBox) (B : FreqBand) : ℚ :=
  max ((P.reactanceLo B).elim 0 fun a => max a 0) ((P.reactanceHi B).elim 0 fun b => max (-b) 0)

/-- **The impedance bounds** of a series R–L–C branch on the band `B`: resistance in `[R₁, R₂]`,
reactance between `reactanceLo` and `reactanceHi`, and modulus between the rounded square roots
of `R₁² + reactanceGap²` and of `R₂²` plus the larger squared reactance bound. -/
@[expose] def impedanceBounds (P : RLCBox) (B : FreqBand) : ImmittanceBounds where
  reLo := some P.R₁
  reHi := some P.R₂
  imLo := P.reactanceLo B
  imHi := P.reactanceHi B
  absLo := some (sqrtBelow (P.R₁ ^ 2 + P.reactanceGap B ^ 2))
  absHi := Option.map₂ (fun a b => sqrtAbove (P.R₂ ^ 2 + max (a ^ 2) (b ^ 2)))
    (P.reactanceLo B) (P.reactanceHi B)

/-- The lower reactance bound is at most the reactance, for `ω > 0` above the band's lower edge. -/
private theorem reactanceLo_le {P : RLCBox} {B : FreqBand} (hL0 : (0 : ℝ) ≤ P.L₁)
    (hC0 : (0 : ℝ) < P.C₁) {L C ω : ℝ} (hL1 : (P.L₁ : ℝ) ≤ L) (hC1 : (P.C₁ : ℝ) ≤ C) (h0 : 0 < ω)
    (hlo : (B.lo : ℝ) ≤ ω) : ∀ a ∈ P.reactanceLo B, (a : ℝ) ≤ L * ω - 1 / (C * ω) := by
  intro a ha
  simp only [reactanceLo] at ha
  split_ifs at ha with hpos
  · cases ha
    have h1 : (B.lo : ℝ) * P.L₁ ≤ L * ω := by nlinarith
    have h2 : 1 / (C * ω) ≤ 1 / ((B.lo : ℝ) * P.C₁) :=
      one_div_le_one_div_of_le (mul_pos (by cast_linarith) hC0) (by nlinarith)
    cast_linarith
  · cases ha

/-- The upper reactance bound is at least the reactance, for `ω > 0` below the band's upper edge.
-/
private theorem le_reactanceHi {P : RLCBox} {B : FreqBand} {L C ω : ℝ} (hL : 0 ≤ L) (hC : 0 < C)
    (hL2 : L ≤ P.L₂) (hC2 : C ≤ P.C₂) (h0 : 0 < ω) (hhi : ∀ h ∈ B.hi, ω ≤ (h : ℝ)) :
    ∀ b ∈ P.reactanceHi B, L * ω - 1 / (C * ω) ≤ (b : ℝ) := by
  intro b hb
  simp only [reactanceHi, Option.mem_def, Option.map_eq_some_iff] at hb
  obtain ⟨h, hh, rfl⟩ := hb
  have hωh := hhi h hh
  have h1 : L * ω ≤ h * (P.L₂ : ℝ) := by nlinarith
  have h2 : 1 / ((h : ℝ) * P.C₂) ≤ 1 / (C * ω) :=
    one_div_le_one_div_of_le (mul_pos hC h0) (by nlinarith)
  cast_linarith

/-- The positive part `max (f a) 0` of a bound `a`, if any, lies in `[0, |X|]` when `f a ≤ |X|`. -/
private theorem part_le_abs {o : Option ℚ} {f : ℚ → ℚ} {X : ℝ} (h : ∀ a ∈ o, (f a : ℝ) ≤ |X|) :
    (0 : ℝ) ≤ (o.elim 0 fun a => max (f a) 0 : ℚ) ∧
      ((o.elim 0 fun a => max (f a) 0 : ℚ) : ℝ) ≤ |X| := by
  cases o with
  | none => simp
  | some a =>
    simp only [Option.elim_some, Rat.cast_max, Rat.cast_zero]
    exact ⟨le_max_right _ _, max_le (h a rfl) (abs_nonneg X)⟩

/-- `reactanceGap` is at most the distance from `0` of every reactance between the bounds. -/
private theorem reactanceGap_sq_le {P : RLCBox} {B : FreqBand} {X : ℝ}
    (hXlo : ∀ a ∈ P.reactanceLo B, (a : ℝ) ≤ X) (hXhi : ∀ b ∈ P.reactanceHi B, X ≤ (b : ℝ)) :
    (P.reactanceGap B : ℝ) ^ 2 ≤ X ^ 2 := by
  obtain ⟨u0, u1⟩ := part_le_abs (o := P.reactanceLo B) (f := fun a => a) fun a ha =>
    (hXlo a ha).trans (le_abs_self X)
  obtain ⟨-, v1⟩ := part_le_abs (o := P.reactanceHi B) (f := fun b => -b) fun b hb => by
    cast_linarith [hXhi b hb, neg_abs_le X]
  rw [reactanceGap, Rat.cast_max, ← sq_abs X]
  exact sq_le_sq_of_le (le_max_of_le_left u0) (max_le u1 v1)

/-- **The R–L–C bounds hold**: for every element value of a valid box and every `ω > 0` of the
band `B`, the impedance `R + i (ω L - 1 / (ω C))` satisfies `P.impedanceBounds B`. -/
theorem impedance_holds {P : RLCBox} (hP : P.valid = true) {B : FreqBand}
    {R L C : ℝ} (hm : P.Mem R L C) {ω : ℝ} (h0 : 0 < ω) (hω : B.Mem ω) :
    (P.impedanceBounds B).Holds (seriesRLCImpedance R L C (ω * I)) := by
  simp only [valid, RLBox.valid, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨⟨hR0, hL0⟩, hC0⟩ := hP
  obtain ⟨⟨⟨hR1, hR2⟩, ⟨hL1, hL2⟩⟩, ⟨hC1, hC2⟩⟩ := hm
  have hR0' : (0 : ℝ) ≤ P.R₁ := by exact_mod_cast hR0
  have hL0' : (0 : ℝ) ≤ P.L₁ := by exact_mod_cast hL0
  have hC0' : (0 : ℝ) < P.C₁ := by exact_mod_cast hC0
  obtain ⟨hlo, hhi⟩ := hω
  rw [abs_of_pos h0] at hlo hhi
  have hXlo := reactanceLo_le hL0' hC0' hL1 hC1 h0 hlo
  have hXhi := le_reactanceHi (P := P) (hL0'.trans hL1) (hC0'.trans_le hC1) hL2 hC2 h0 hhi
  rw [seriesRLCImpedance_mul_I _ _ (hC0'.trans_le hC1).ne' h0.ne']
  refine ⟨?_, ?_, hXlo, hXhi, ?_, ?_⟩
  · rintro _ ⟨⟩; exact hR1
  · rintro _ ⟨⟩; exact hR2
  · rintro _ ⟨⟩
    refine sqrtBelow_le (norm_nonneg _) ?_
    rw [normSq_eq]
    push_cast
    exact add_le_add (sq_le_sq_of_le hR0' hR1) (reactanceGap_sq_le hXlo hXhi)
  · intro c hc
    simp only [impedanceBounds, Option.mem_def] at hc
    rcases hlo' : P.reactanceLo B with _ | a <;> rcases hhi' : P.reactanceHi B with _ | b <;>
      simp only [hlo', hhi', Option.map₂_none_left, Option.map₂_none_right, Option.map₂_some_some,
        reduceCtorEq, Option.some.injEq] at hc
    subst hc
    refine le_sqrtAbove ?_
    rw [normSq_eq]
    push_cast
    have hx := abs_le_max_abs_abs (hXlo a hlo') (hXhi b hhi')
    have hX2 : (L * ω - 1 / (C * ω)) ^ 2 ≤ max ((a : ℝ) ^ 2) ((b : ℝ) ^ 2) := by
      rw [← sq_abs (L * ω - 1 / (C * ω)), ← sq_abs (a : ℝ), ← sq_abs (b : ℝ), le_max_iff]
      exact (le_max_iff.1 hx).imp (sq_le_sq_of_le (abs_nonneg _))
        (sq_le_sq_of_le (abs_nonneg _))
    exact add_le_add (sq_le_sq_of_le (hR0'.trans hR1) hR2) hX2

end RLCBox

end Cslib.Electrical
