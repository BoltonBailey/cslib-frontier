/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ImpedanceBox
import CslibFrontier.Foundations.Analysis.Convex.BoxVertices

/-!
# Attenuation and peaking of LC post-filters over a box of element values

A switching regulator's output is often cleaned by an **LC post-filter**: a series inductor (with
its DC resistance `DCR`) from the regulator to the rail, and a bank of capacitors (each with its
`ESR`, `ESL` and capacitance) from the rail to ground. Two requirements are usual: the ripple at
the switching frequency is attenuated by at least `A` dB, and the filter's resonance does not
amplify anything by more than a factor `P` (**peaking**). Both should hold for every element
value of a declared box: inductor tolerance, DC-bias derating of the capacitors, the spread of
the parasitics.

## The divider

With series impedance `z` and shunt admittance `y` (the sum of the capacitor admittances, plus
any load) at one frequency, the phasors satisfy `v_in = v_out + z (y v_out)`, so

  `v_in = (1 + z y) v_out`

and the transfer is `(1 + z y)⁻¹` (`Cslib.Electrical.postFilterGain`). If `|c| ≤ 1`, `γ ≥ 0` and
`1 ≤ γ Re (c (1 + z y))` for a rational direction `c = c_r + c_i i`, then
`‖v_out‖ ≤ γ Re (c (1 + z y)) ‖v_out‖ ≤ γ ‖v_in‖` (`Cslib.Electrical.norm_le_of_dividerProj`).
`Re (c (1 + z y))` is affine in each of `Re z`, `Im z`, `Re y`, `Im y` (`dividerProj`), so on a
product of four intervals it suffices to check the 16 corners (`Cslib.Electrical.dividerOk`).
The admittance form needs no bound on `‖z_c‖`, so it also covers the low band, where the
capacitors' impedance is unbounded.

At high frequencies, every part is inductive: `Re z, Im z ≥ 0` and `Re y ≥ 0 ≥ Im y`. Then
`Re (1 + z y) = 1 + Re z Re y - Im z Im y ≥ 1`, so `‖v_out‖ ≤ ‖v_in‖`
(`Cslib.Electrical.dividerSignOk`). This check needs no upper band edge, so it covers a
half-line `[ω_top, ∞)` and, with the corner checks on `[0, ω_top]`, every frequency.

## Band checks and the post-filter

`Cslib.Electrical.dividerBandCheck` covers a band `[lo, hi]` by pieces (`DPiece`), each with a
direction or the sign check, where the bounds of `z` and `y` on a piece's band are computed by
functions that are sound by hypothesis (`norm_le_of_dividerBandCheck`). For a post-filter
(`Cslib.Electrical.PostFilter`: an `RLBox` for the inductor and one `RLCBox` per capacitor, each
part's values independent) the bounds are those of `RLBox.impedanceBounds`, and the sum of the
reciprocals (`ImmittanceBounds.inv`, `ImmittanceBounds.add`) of `RLCBox.impedanceBounds`
(`PostFilter.bankBounds`). `PostFilter.gain_le` is the attenuation on a band and
`PostFilter.peak_le` the peaking bound for every `ω > 0`, both for every element value of the
box.

The bounds are rectangles, so they lose the correlation between the real and imaginary parts of
each admittance; a rejected check is inconclusive, and a tighter result needs narrower pieces or a
narrower box.

## The lossless filter

Without loss (`DCR = 0` and `ESR = 0`), `1 + z y` vanishes at `ω₀ = 1 / √((L + ESL) C)`:
the divider has a solution with `v_in = 0` and `v_out ≠ 0`, so no peaking bound holds
(`Cslib.Electrical.lossless_not_bounded`). Peaking of a lossless model is therefore **not
established** by any check; the box must bound at least one of the losses away from zero.

## Main definitions

* `Cslib.Electrical.dividerProj`, `Cslib.Electrical.dividerOk`, `Cslib.Electrical.dividerSignOk`.
* `Cslib.Electrical.DPiece`, `Cslib.Electrical.dividerBandCheck`.
* `Cslib.Electrical.bankAdmittance`, `Cslib.Electrical.postFilterGain`,
  `Cslib.Electrical.PostFilter`, `PostFilter.bankBounds`, `PostFilter.Mem`, `RLCBox.MemTriple`.

## Main results

* `Cslib.Electrical.norm_le_of_dividerOk`, `Cslib.Electrical.norm_le_of_dividerSignOk`: one
  frequency.
* `Cslib.Electrical.norm_le_of_dividerBandCheck`: a band.
* `PostFilter.gain_le`, `PostFilter.peak_le`: attenuation and peaking over the box.
* `Cslib.Electrical.lossless_not_bounded`: no peaking bound for a lossless filter.

The proofs do not follow a source.
-/

public section

open Complex Set

namespace Cslib.Electrical

open Cslib.LinearAlgebra

/-! ### The divider at one frequency -/

/-- `Re (c (1 + z y))` for `c = cr + ci i` as a polynomial in `Re z`, `Im z`, `Re y`, `Im y`. -/
@[expose] def dividerProj {K : Type*} [CommRing K] (cr ci zr zx yr yi : K) : K :=
  cr * (1 + (zr * yr - zx * yi)) - ci * (zr * yi + zx * yr)

@[norm_cast] private theorem dividerProj_cast (cr ci zr zx yr yi : ℚ) :
    ((dividerProj cr ci zr zx yr yi : ℚ) : ℝ) =
      dividerProj (cr : ℝ) ci zr zx yr yi := by
  simp only [dividerProj]; push_cast; ring

private theorem re_mul_one_add (cr ci : ℝ) (z y : ℂ) :
    ((⟨cr, ci⟩ : ℂ) * (1 + z * y)).re = dividerProj cr ci z.re z.im y.re y.im := by
  simp only [dividerProj, mul_re, mul_im, add_re, add_im, one_re, one_im]
  ring

/-- **The divider at one frequency**: if `v_in = (1 + z y) v_out`, `0 ≤ γ`, `|c| ≤ 1` and
`1 ≤ γ Re (c (1 + z y))`, then `‖v_out‖ ≤ γ ‖v_in‖`. -/
theorem norm_le_of_dividerProj {z y vin vout : ℂ} (h : vin = (1 + z * y) * vout) {γ : ℝ}
    (hγ : 0 ≤ γ) {cr ci : ℚ} (hc : cr * cr + ci * ci ≤ 1)
    (hD : 1 ≤ γ * ((⟨cr, ci⟩ : ℂ) * (1 + z * y)).re) : ‖vout‖ ≤ γ * ‖vin‖ := by
  rw [h, norm_mul]
  have := mul_le_mul_of_nonneg_left (re_le_norm_of_mul hc (1 + z * y)) hγ
  calc ‖vout‖ = 1 * ‖vout‖ := (one_mul _).symm
    _ ≤ γ * ‖1 + z * y‖ * ‖vout‖ := mul_le_mul_of_nonneg_right (hD.trans this) (norm_nonneg _)
    _ = γ * (‖1 + z * y‖ * ‖vout‖) := by ring

/-- **The corner check of the divider**: `|c| ≤ 1`, `0 ≤ γ`, the bounds `Z` and `Y` give
rectangles, and `1 ≤ γ Re (c (1 + z y))` at their 16 corners. -/
@[expose] def dividerOk (Z Y : ImmittanceBounds) (cr ci γ : ℚ) : Bool :=
  decide (cr * cr + ci * ci ≤ 1) && decide (0 ≤ γ) &&
  match Z.reLo, Z.reHi, Z.imLo, Z.imHi, Y.reLo, Y.reHi, Y.imLo, Y.imHi with
  | some a, some b, some c, some d, some e, some f, some g, some h =>
    [a, b].all fun zr => [c, d].all fun zx => [e, f].all fun yr => [g, h].all fun yi =>
      decide (1 ≤ γ * dividerProj cr ci zr zx yr yi)
  | _, _, _, _, _, _, _, _ => false

private theorem isMultiaffine_dividerProj (cr ci γ : ℝ) :
    IsMultiaffine fun q : Fin 4 → ℝ => γ * dividerProj cr ci (q 0) (q 1) (q 2) (q 3) := by
  intro q i t
  fin_cases i <;> simp [dividerProj] <;> ring

/-- The rectangle `[a, b] × [c, d]` of bounds whose four rectangle fields are given. -/
private theorem holds_rect {E : ImmittanceBounds} {w : ℂ} (h : E.Holds w) {a b c d : ℚ}
    (ha : E.reLo = some a) (hb : E.reHi = some b) (hc : E.imLo = some c)
    (hd : E.imHi = some d) :
    w.re ∈ Icc (a : ℝ) b ∧ w.im ∈ Icc (c : ℝ) d :=
  ⟨⟨h.1 a (by rw [ha]; rfl), h.2.1 b (by rw [hb]; rfl)⟩,
    ⟨h.2.2.1 c (by rw [hc]; rfl), h.2.2.2.1 d (by rw [hd]; rfl)⟩⟩

/-- **The corner check is sound**: if `z` and `y` satisfy the bounds and `dividerOk` accepts,
then `‖v_out‖ ≤ γ ‖v_in‖` for every solution of `v_in = (1 + z y) v_out`. -/
theorem norm_le_of_dividerOk {Z Y : ImmittanceBounds} {cr ci γ : ℚ}
    (h : dividerOk Z Y cr ci γ = true) {z y : ℂ} (hz : Z.Holds z) (hy : Y.Holds y)
    {vin vout : ℂ} (hv : vin = (1 + z * y) * vout) : ‖vout‖ ≤ γ * ‖vin‖ := by
  simp only [dividerOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hγ⟩, h⟩ := h
  split at h
  rotate_left
  · exact absurd h Bool.false_ne_true
  rename_i a b c d e f g h' ha hb hc' hd he hf hg hh
  obtain ⟨hzr, hzx⟩ := holds_rect hz ha hb hc' hd
  obtain ⟨hyr, hyi⟩ := holds_rect hy he hf hg hh
  refine norm_le_of_dividerProj hv (by exact_mod_cast hγ) hc ?_
  rw [re_mul_one_add]
  have mem {x y v : ℚ} (hv : v = x ∨ v = y) : v ∈ [x, y] := by
    rcases hv with rfl | rfl <;> simp
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  refine Cslib.ForMathlib.IsMultiaffine.le_of_rat_corners
    (isMultiaffine_dividerProj cr ci γ) (lo := ![a, c, e, g])
    (hi := ![b, d, f, h']) (u := ![z.re, z.im, y.re, y.im])
    (fun i => by fin_cases i <;> simp [hzr.1, hzr.2, hzx.1, hzx.2, hyr.1, hyr.2, hyi.1, hyi.2])
    fun v hv => ?_
  have := h _ (mem (hv 0)) _ (mem (hv 1)) _ (mem (hv 2)) _ (mem (hv 3))
  dsimp only
  exact_mod_cast this

/-- **The sign check of the divider**: `1 ≤ γ`, `Re z ≥ 0`, `Im z ≥ 0`, `Re y ≥ 0` and
`Im y ≤ 0` (both parts inductive). It needs no upper bounds. -/
@[expose] def dividerSignOk (Z Y : ImmittanceBounds) (γ : ℚ) : Bool :=
  decide (1 ≤ γ) && Z.reLo.any (decide <| 0 ≤ ·) && Z.imLo.any (decide <| 0 ≤ ·) &&
    Y.reLo.any (decide <| 0 ≤ ·) && Y.imHi.any (decide <| · ≤ 0)

/-- **The sign check is sound**: then `Re (1 + z y) ≥ 1`, and `‖v_out‖ ≤ γ ‖v_in‖`. -/
theorem norm_le_of_dividerSignOk {Z Y : ImmittanceBounds} {γ : ℚ}
    (h : dividerSignOk Z Y γ = true) {z y : ℂ} (hz : Z.Holds z) (hy : Y.Holds y)
    {vin vout : ℂ} (hv : vin = (1 + z * y) * vout) : ‖vout‖ ≤ γ * ‖vin‖ := by
  simp only [dividerSignOk, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨hγ, a, ha, ha0⟩, c, hc, hc0⟩, e, he, he0⟩, d, hd, hd0⟩ := h
  have hzr : 0 ≤ z.re := (by exact_mod_cast ha0 : (0 : ℝ) ≤ a).trans (hz.1 a ha)
  have hzx : 0 ≤ z.im := (by exact_mod_cast hc0 : (0 : ℝ) ≤ c).trans (hz.2.2.1 c hc)
  have hyr : 0 ≤ y.re := (by exact_mod_cast he0 : (0 : ℝ) ≤ e).trans (hy.1 e he)
  have hyi : y.im ≤ 0 := (hy.2.2.2.1 d hd).trans (by exact_mod_cast hd0)
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  refine norm_le_of_dividerProj (cr := 1) (ci := 0) hv (by linarith) (by norm_num) ?_
  rw [re_mul_one_add]
  simp only [dividerProj, Rat.cast_one, Rat.cast_zero]
  nlinarith [mul_nonneg hzr hyr, mul_nonneg hzx (neg_nonneg.2 hyi)]

/-! ### Band checks -/

/-- **A piece of a divider band certificate**: the band `[lo, hi]` and a direction `(cr, ci)`,
or `none` for the sign check. -/
structure DPiece where
  /-- The lower edge. -/
  lo : ℚ
  /-- The upper edge. -/
  hi : ℚ
  /-- The direction, or `none` for the sign check. -/
  dir : Option (ℚ × ℚ)
  deriving DecidableEq, Repr

/-- The band of a piece. -/
@[expose] def DPiece.band (p : DPiece) : FreqBand := ⟨p.lo, some p.hi⟩

/-- **A piece is accepted**: `0 ≤ lo ≤ hi`, and the corner check in its direction, or the sign
check, accepts the bounds of its band. -/
@[expose] def DPiece.ok (series shunt : FreqBand → ImmittanceBounds) (γ : ℚ) (p : DPiece) : Bool :=
  decide (0 ≤ p.lo) && decide (p.lo ≤ p.hi) &&
  match p.dir with
  | some (cr, ci) => dividerOk (series p.band) (shunt p.band) cr ci γ
  | none => dividerSignOk (series p.band) (shunt p.band) γ

/-- **The band check** of `‖v_out‖ ≤ γ ‖v_in‖` on `[lo, hi]`: the pieces cover the band and each
is accepted. -/
@[expose] def dividerBandCheck (series shunt : FreqBand → ImmittanceBounds) (γ lo hi : ℚ)
    (ps : List DPiece) : Bool :=
  piecesCover DPiece.lo DPiece.hi ps lo hi && ps.all (DPiece.ok series shunt γ)

/-- One piece's check, at one frequency of its band. -/
private theorem norm_le_of_ok {series shunt : FreqBand → ImmittanceBounds} {γ : ℚ} {B : FreqBand}
    {dir : Option (ℚ × ℚ)}
    (h : (match dir with
      | some (cr, ci) => dividerOk (series B) (shunt B) cr ci γ
      | none => dividerSignOk (series B) (shunt B) γ) = true)
    {z y : ℂ} (hz : (series B).Holds z) (hy : (shunt B).Holds y) {vin vout : ℂ}
    (hv : vin = (1 + z * y) * vout) : ‖vout‖ ≤ γ * ‖vin‖ := by
  rcases dir with _ | ⟨cr, ci⟩
  · exact norm_le_of_dividerSignOk h hz hy hv
  · exact norm_le_of_dividerOk h hz hy hv

/-- **The divider on a band.** Let `z ω` and `y ω` satisfy `series p.band` and `shunt p.band` at
every `ω > 0` of the band of every certificate piece `p`. If the band check accepts, then at every
`ω > 0` of `[lo, hi]` every solution of `v_in = (1 + z ω · y ω) v_out` has
`‖v_out‖ ≤ γ ‖v_in‖`. -/
theorem norm_le_of_dividerBandCheck {series shunt : FreqBand → ImmittanceBounds} {γ lo hi : ℚ}
    {ps : List DPiece} (h : dividerBandCheck series shunt γ lo hi ps = true) {z y : ℝ → ℂ}
    (hz : ∀ p ∈ ps, ∀ ω : ℝ, 0 < ω → p.band.Mem ω → (series p.band).Holds (z ω))
    (hy : ∀ p ∈ ps, ∀ ω : ℝ, 0 < ω → p.band.Mem ω → (shunt p.band).Holds (y ω))
    {ω : ℝ} (h0 : 0 < ω) (hlo : (lo : ℝ) ≤ ω) (hhi : ω ≤ hi) {vin vout : ℂ}
    (hv : vin = (1 + z ω * y ω) * vout) : ‖vout‖ ≤ γ * ‖vin‖ := by
  simp only [dividerBandCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hcov, hps⟩ := h
  obtain ⟨p, hp, hplo, hphi⟩ := exists_mem_of_piecesCover hcov hlo hhi
  have hpk := hps p hp
  simp only [DPiece.ok, Bool.and_eq_true] at hpk
  have hm : p.band.Mem ω := FreqBand.mem_of_nonneg h0.le hplo fun b hb => by
    obtain rfl := Option.mem_some_iff.1 hb
    exact hphi
  exact norm_le_of_ok hpk.2 (hz p hp ω h0 hm) (hy p hp ω h0 hm) hv

/-! ### LC post-filters -/

/-- **The admittance of a capacitor bank**: the sum of `1 / (R + L s + 1 / (C s))` over the parts
`(R, L, C)`. -/
@[expose] noncomputable def bankAdmittance (parts : List (ℝ × ℝ × ℝ)) (s : ℂ) : ℂ :=
  (parts.map fun | (R, L, C) => (seriesRLCImpedance R L C s)⁻¹).sum

/-- **The transfer of an LC post-filter**: `(1 + (R + L s) Y (s))⁻¹` for an inductor `R + L s`
and a bank of admittance `Y`, the ratio `v_out / v_in` of `v_in = (1 + z y) v_out`. -/
@[expose] noncomputable def postFilterGain (R L : ℝ) (parts : List (ℝ × ℝ × ℝ)) (s : ℂ) : ℂ :=
  (1 + seriesRLImpedance R L s * bankAdmittance parts s)⁻¹

/-- **An LC post-filter with declared ranges**: the inductor's `DCR` and inductance, and per
capacitor of the bank its `ESR`, `ESL` and capacitance, each part's values independent. -/
structure PostFilter where
  /-- The inductor's ranges. -/
  inductor : RLBox
  /-- The ranges of each capacitor. -/
  bank : List RLCBox
  deriving DecidableEq, Repr

/-- The values `(R, L, C)` of one capacitor are in its box. -/
@[expose] def RLCBox.MemTriple (P : RLCBox) : ℝ × ℝ × ℝ → Prop
  | (R, L, C) => P.Mem R L C

namespace PostFilter

/-- The bounds `0` of the empty bank. -/
@[expose] def zeroBounds : ImmittanceBounds := ⟨some 0, some 0, some 0, some 0, some 0, some 0⟩

/-- **The bank's admittance bounds** on a band: the sum of the reciprocal bounds of the parts. -/
@[expose] def bankBounds : List RLCBox → FreqBand → ImmittanceBounds
  | [], _ => zeroBounds
  | P :: Ps, B => ((P.impedanceBounds B).inv).add (bankBounds Ps B)

/-- The element values are in the boxes: `(R, L)` for the inductor, one triple per capacitor. -/
@[expose] def Mem (F : PostFilter) (R L : ℝ) (parts : List (ℝ × ℝ × ℝ)) : Prop :=
  F.inductor.Mem R L ∧ List.Forall₂ RLCBox.MemTriple F.bank parts

/-- Every box is valid (`RLBox.valid`, `RLCBox.valid`). -/
@[expose] def valid (F : PostFilter) : Bool := F.inductor.valid && F.bank.all RLCBox.valid

/-- **The bank's bounds are sound**: for valid boxes and values in them, `bankBounds` holds of
the bank's admittance at every `ω > 0` of the band. -/
theorem bankBounds_holds {bank : List RLCBox} (hv : bank.all RLCBox.valid = true)
    {parts : List (ℝ × ℝ × ℝ)} (hm : List.Forall₂ RLCBox.MemTriple bank parts)
    {B : FreqBand} {ω : ℝ} (h0 : 0 < ω) (hω : B.Mem ω) :
    (bankBounds bank B).Holds (bankAdmittance parts (ω * I)) := by
  induction hm with
  | nil =>
    simp only [bankBounds, bankAdmittance, List.map_nil, List.sum_nil, zeroBounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro _ ⟨⟩ <;> simp
  | @cons P q Ps qs hPq _ ih =>
    obtain ⟨R, L, C⟩ := q
    simp only [List.all_cons, Bool.and_eq_true] at hv
    simp only [bankBounds, bankAdmittance, List.map_cons, List.sum_cons]
    exact (RLCBox.impedance_holds hv.1 hPq h0 hω).inv.add (ih hv.2)

/-- The series bounds of a post-filter on a band. -/
@[expose] def seriesBounds (F : PostFilter) (B : FreqBand) : ImmittanceBounds :=
  F.inductor.impedanceBounds B

/-- The shunt bounds of a post-filter on a band. -/
@[expose] def shuntBounds (F : PostFilter) (B : FreqBand) : ImmittanceBounds := bankBounds F.bank B

/-- The band check of a post-filter. -/
@[expose] def check (F : PostFilter) (γ lo hi : ℚ) (ps : List DPiece) : Bool :=
  F.valid && dividerBandCheck F.seriesBounds F.shuntBounds γ lo hi ps

/-- The half-line check from `top` on: the sign check on `[top, ∞)`. -/
@[expose] def tailOk (F : PostFilter) (γ top : ℚ) : Bool :=
  F.valid && decide (0 ≤ top) &&
    dividerSignOk (F.seriesBounds ⟨top, none⟩) (F.shuntBounds ⟨top, none⟩) γ

/-- From a bound on every solution of the divider to the transfer: `1 + z y ≠ 0` and
`‖(1 + z y)⁻¹‖ ≤ γ`. -/
private theorem gain_of_solutions {w : ℂ} {γ : ℝ}
    (h : ∀ vin vout : ℂ, vin = w * vout → ‖vout‖ ≤ γ * ‖vin‖) : w ≠ 0 ∧ ‖w⁻¹‖ ≤ γ := by
  have hw : w ≠ 0 := by
    rintro rfl
    have := h 0 1 (by simp)
    norm_num at this
  refine ⟨hw, ?_⟩
  have := h 1 w⁻¹ (mul_inv_cancel₀ hw).symm
  simpa using this

variable {F : PostFilter}

private theorem series_holds (hF : F.valid = true) {R L : ℝ} (hm : F.inductor.Mem R L)
    {B : FreqBand} (hB : 0 ≤ B.lo) {ω : ℝ} (h0 : 0 < ω) (hω : B.Mem ω) :
    (F.seriesBounds B).Holds (seriesRLImpedance R L (ω * I)) := by
  simp only [valid, Bool.and_eq_true] at hF
  exact RLBox.impedance_holds hF.1 hB hm h0.le hω

private theorem shunt_holds (hF : F.valid = true) {parts : List (ℝ × ℝ × ℝ)}
    (hm : List.Forall₂ RLCBox.MemTriple F.bank parts) {B : FreqBand} {ω : ℝ}
    (h0 : 0 < ω) (hω : B.Mem ω) : (F.shuntBounds B).Holds (bankAdmittance parts (ω * I)) := by
  simp only [valid, Bool.and_eq_true] at hF
  exact bankBounds_holds hF.2 hm h0 hω

/-- **Attenuation over the box**: if the check accepts, then for every element value of the box
and every `ω > 0` of `[lo, hi]`, `1 + z y ≠ 0` and `‖(1 + z y)⁻¹‖ ≤ γ`. -/
theorem gain_le {γ lo hi : ℚ} {ps : List DPiece} (h : F.check γ lo hi ps = true) {R L : ℝ}
    {parts : List (ℝ × ℝ × ℝ)} (hm : F.Mem R L parts) {ω : ℝ} (h0 : 0 < ω) (hlo : (lo : ℝ) ≤ ω)
    (hhi : ω ≤ hi) :
    1 + seriesRLImpedance R L (ω * I) * bankAdmittance parts (ω * I) ≠ 0 ∧
      ‖postFilterGain R L parts (ω * I)‖ ≤ γ := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hF, hc⟩ := h
  have hps : ∀ p ∈ ps, 0 ≤ p.lo := by
    simp only [dividerBandCheck, Bool.and_eq_true, List.all_eq_true] at hc
    intro p hp
    have := hc.2 p hp
    simp only [DPiece.ok, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  exact (gain_of_solutions fun vin vout hv =>
    norm_le_of_dividerBandCheck hc
      (z := fun ω => seriesRLImpedance R L (ω * I)) (y := fun ω => bankAdmittance parts (ω * I))
      (fun p hp ω h0 hω => series_holds hF hm.1 (hps p hp) h0 hω)
      (fun p hp ω h0 hω => shunt_holds hF hm.2 h0 hω) h0 hlo hhi hv)

/-- **The tail**: if `tailOk` accepts, then for every element value of the box and every
`ω ≥ top` (`ω > 0`), `1 + z y ≠ 0` and `‖(1 + z y)⁻¹‖ ≤ γ`. -/
theorem gain_le_of_tailOk {γ top : ℚ} (h : F.tailOk γ top = true) {R L : ℝ}
    {parts : List (ℝ × ℝ × ℝ)} (hm : F.Mem R L parts) {ω : ℝ} (h0 : 0 < ω) (htop : (top : ℝ) ≤ ω) :
    1 + seriesRLImpedance R L (ω * I) * bankAdmittance parts (ω * I) ≠ 0 ∧
      ‖postFilterGain R L parts (ω * I)‖ ≤ γ := by
  simp only [tailOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hF, htop0⟩, hs⟩ := h
  have hω : (⟨top, none⟩ : FreqBand).Mem ω := FreqBand.mem_of_nonneg h0.le htop (by simp)
  exact (gain_of_solutions fun vin vout hv => norm_le_of_dividerSignOk hs
    (series_holds hF hm.1 htop0 h0 hω) (shunt_holds hF hm.2 h0 hω) hv)

/-- **Peaking over the box**: if the check accepts on `[0, top]` and `tailOk` from `top` on, then
for every element value of the box and **every** `ω > 0`, `1 + z y ≠ 0` and `‖(1 + z y)⁻¹‖ ≤ γ`.
-/
theorem peak_le {γ top : ℚ} {ps : List DPiece} (h : F.check γ 0 top ps = true)
    (ht : F.tailOk γ top = true) {R L : ℝ} {parts : List (ℝ × ℝ × ℝ)} (hm : F.Mem R L parts)
    {ω : ℝ} (h0 : 0 < ω) :
    1 + seriesRLImpedance R L (ω * I) * bankAdmittance parts (ω * I) ≠ 0 ∧
      ‖postFilterGain R L parts (ω * I)‖ ≤ γ := by
  rcases le_total ω top with hω | hω
  · exact gain_le h hm h0 (by simpa using h0.le) hω
  · exact gain_le_of_tailOk ht hm h0 hω

end PostFilter

/-! ### The lossless filter -/

/-- **A lossless filter has no peaking bound**: with `DCR = 0`, one capacitor with `ESR = 0`,
`L > 0`, `ESL ≥ 0` and `C > 0`, at `ω₀ = 1 / √((L + ESL) C)` the divider
`v_in = (1 + z y) v_out` has the solution `v_in = 0`, `v_out = 1`. So no `γ` bounds `‖v_out‖` by
`γ ‖v_in‖` at every `ω > 0`. -/
theorem lossless_not_bounded {L esl C : ℝ} (hL : 0 < L) (hesl : 0 ≤ esl) (hC : 0 < C) :
    ¬ ∃ γ : ℝ, ∀ ω : ℝ, 0 < ω → ∀ vin vout : ℂ,
      vin = (1 + seriesRLImpedance 0 L (ω * I) * bankAdmittance [(0, esl, C)] (ω * I)) * vout →
        ‖vout‖ ≤ γ * ‖vin‖ := by
  rintro ⟨γ, hγ⟩
  have hk0 : 0 < (L + esl) * C := mul_pos (by linarith) hC
  set ω₀ : ℝ := 1 / Real.sqrt ((L + esl) * C)
  have h0 : 0 < ω₀ := one_div_pos.2 (Real.sqrt_pos.2 hk0)
  have hsq : ω₀ ^ 2 * ((L + esl) * C) = 1 := by
    simp only [ω₀, div_pow, one_pow, Real.sq_sqrt hk0.le]
    field_simp
  -- `1 / (C ω₀) = ω₀ (L + ESL)`, so the capacitor's impedance is `-i ω₀ L` and `z = i ω₀ L`.
  have hr : 1 / (C * ω₀) = ω₀ * (L + esl) := by
    rw [div_eq_iff (mul_pos hC h0).ne']
    linear_combination -hsq
  have hzc : seriesRLCImpedance 0 esl C (ω₀ * I) = -(L * ω₀ : ℝ) * I := by
    have hc : (1 : ℂ) / ((C : ℂ) * ((ω₀ : ℂ) * I)) = -((ω₀ * (L + esl) : ℝ) : ℂ) * I := by
      rw [← hr, ← mul_assoc, one_div, mul_inv, inv_I]
      push_cast
      ring
    simp only [seriesRLCImpedance, hc]
    push_cast
    ring
  have hne : seriesRLCImpedance 0 esl C (ω₀ * I) ≠ 0 := by
    rw [hzc]
    simp [hL.ne', h0.ne', I_ne_zero]
  have hzero : 1 + seriesRLImpedance 0 L (ω₀ * I) * bankAdmittance [(0, esl, C)] (ω₀ * I) = 0 := by
    have hz : seriesRLImpedance 0 L (ω₀ * I) = -seriesRLCImpedance 0 esl C (ω₀ * I) := by
      rw [hzc, seriesRLImpedance]
      push_cast
      ring
    simp only [bankAdmittance, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hz, neg_mul, mul_inv_cancel₀ hne]
    ring
  have := hγ ω₀ h0 0 1 (by rw [hzero, zero_mul])
  norm_num at this

/-! ### Example (synthetic values) -/

/-- A synthetic post-filter in `Ω`, `µH`, `µF` and `Mrad/s`: `L ∈ [1.76, 2.64]` with
`DCR ∈ [20, 40] mΩ`, and two capacitors with `C ∈ [5, 11]` (derating), `ESR ∈ [3, 10] mΩ`
and `ESL ∈ [0.3, 1] nH`. -/
private def demoFilter : PostFilter :=
  ⟨⟨2 / 100, 4 / 100, 176 / 100, 264 / 100⟩,
    List.replicate 2 ⟨⟨3 / 1000, 1 / 100, 3 / 10000, 1 / 1000⟩, 5, 11⟩⟩

/-- **Peaking at most `30`** (about `29.5 dB`) at every `ω > 0`, for every element value of the
box: thirteen pieces on `[0, 32] Mrad/s`, and the sign check from `32 Mrad/s` on. The pieces and
directions came from an untrusted search. -/
private example {R L : ℝ} {parts : List (ℝ × ℝ × ℝ)} (hm : demoFilter.Mem R L parts) {ω : ℝ}
    (h0 : 0 < ω) : ‖postFilterGain R L parts (ω * I)‖ ≤ 30 :=
  PostFilter.peak_le (γ := 30) (top := 32) (ps := [⟨0, 1/8, some (308/309, -11/309)⟩,
    ⟨1/8, 221/1250, some (107/2500, -999/1000)⟩,
    ⟨221/1250, 1/4, some (303/10000, -4997/5000)⟩,
    ⟨1/4, 1363/5000, some (277/10000, -1999/2000)⟩,
    ⟨1363/5000, 2973/10000, some (127/5000, -2499/2500)⟩,
    ⟨2973/10000, 221/625, some (117/10000, -4999/5000)⟩,
    ⟨221/625, 1/2, some (19/1250, -4999/5000)⟩,
    ⟨1/2, 1, some (21/2500, -9999/10000)⟩,
    ⟨1, 2, some (-100/101, -9/101)⟩,
    ⟨2, 4, some (-63/64, -11/64)⟩,
    ⟨4, 8, some (-61/66, -4/11)⟩,
    ⟨8, 16, some (21/10000, -9999/10000)⟩,
    ⟨16, 32, some (11/10000, -9999/10000)⟩]) (by decide +kernel) (by decide +kernel) hm h0 |>.2

/-- **Attenuation of at least `40 dB`** (`‖H‖ ≤ 1/100`) on `[5, 7.6] Mrad/s`, which contains the
angular frequencies `2 π f` of a `0.8–1.2 MHz` switcher, for every element value of the box. -/
private example {R L : ℝ} {parts : List (ℝ × ℝ × ℝ)} (hm : demoFilter.Mem R L parts) {ω : ℝ}
    (hlo : 5 ≤ ω) (hhi : ω ≤ 38 / 5) :
    ‖postFilterGain R L parts (ω * I)‖ ≤ 1 / 100 := by
  have := PostFilter.gain_le (F := demoFilter) (γ := 1 / 100) (lo := 5) (hi := 38 / 5)
    (ps := [⟨5, 15411/2500, some (-588/625, -847/2500)⟩,
      ⟨15411/2500, 38/5, some (-59/66, -14/33)⟩]) (by decide +kernel) hm (by linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at this
  exact this.2

end Cslib.Electrical
