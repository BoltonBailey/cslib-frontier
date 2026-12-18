/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.SeriesBankBounds
import CslibFrontier.Foundations.Analysis.Convex.BoxVertices

/-!
# Impedance-box elements and the attenuation of an L-section over every impedance in the box

Some parts are specified by a table of impedances rather than by element values: a ferrite bead's
datasheet lists its resistance `R (f)` and reactance `X (f)` at a few frequencies, each with a
tolerance. Such a part is modelled here as an **impedance-box element**: a function `Z : ℝ → ℂ`
of the frequency about which only a table (`Cslib.Electrical.ImpedanceTable`) is known. Each row
of the table is a band and a region (`Cslib.Electrical.ZRegion`), a rectangle
`R ∈ [R₁, R₂]`, `X ∈ [X₁, X₂]` or a disc `|Z - z₀| ≤ r`, and `ImpedanceTable.Holds T Z` says that
`Z f` lies in the region of every row whose band contains `f`. Nothing else is assumed about `Z`:
it need not be continuous, rational or realizable by a network, so a statement proved for every
such `Z` holds for every part that meets the table.

`ImpedanceTable.ofPoints tol pts` builds a rectangle table from a point table of
`ImpedancePoint`s `(f, R, X)`: the row of `[f_k, f_{k+1}]` is the smallest rectangle that
contains `R (1 - tol)`, `R (1 + tol)`, `X (1 - tol)` and `X (1 + tol)` for both end points. That
the impedance stays in this hull between the listed frequencies is an assumption about the part,
stated by the table; it is not proved from the points. When the listed frequencies increase
strictly, the step function of the points meets the table
(`ImpedanceTable.ofPoints_holds_stepImpedance`), so the assumption is not vacuous. A general table
(for example rows that overlap with disjoint regions) can admit no `Z` at all.

## The L-section

A series impedance `z` from the input node to the output node, and at the output node a shunt
impedance `z_c` in parallel with a conductance `g` (for example a decoupling capacitor and a
resistive load). With `i_c` the current of `z_c`, the phasors at one frequency satisfy
(`Cslib.Electrical.LSection`)

  `v_out = z_c i_c`, `v_in = v_out + z (i_c + g v_out)`,

so `v_in = D i_c` with `D = z_c + z (1 + g z_c)`. If `‖z_c‖ ≤ H` and, for a rational direction
`c = c_r + c_i i` with `|c| ≤ 1`, `γ Re (c D) ≥ H` with `γ ≥ 0`, then
`‖v_out‖ ≤ H ‖i_c‖ ≤ γ Re (c D) ‖i_c‖ ≤ γ ‖v_in‖` (`Cslib.Electrical.LSection.norm_le`). No
division appears, so the statement also covers `z_c = 0` and needs no invertibility.

`Re (c D)` is affine in each of `Re z`, `Im z`, `Re z_c` and `Im z_c` separately
(`IsMultiaffine`), so its least value over a product of four intervals is attained at one of
the 16 corners (`IsMultiaffine.le_of_forall_corner`). `Cslib.Electrical.lsectionOk`
evaluates the corners exactly
over `ℚ`, with `z` in a rectangle of the table and `z_c` in the rectangle of an
`ImmittanceBounds` (for example `RLCBox.impedanceBounds` of
`CslibFrontier.Languages.Electrical.SeriesBranchBounds`, which encloses a capacitor with its ESR
and ESL for every element value of a tolerance box and every frequency of a band). For a disc
`|z - z₀| ≤ r`, the corners of the 2-variable function `Re (c (z_c + z₀ (1 + g z_c)))` are
lowered by `r` times a bound on `‖1 + g z_c‖`.

## Band checks

`Cslib.Electrical.lsectionBandCheck` checks a list of pieces (`Cslib.Electrical.LPiece`): bands
`[lo, hi]` with `0 < lo` that cover the band of the statement (`Cslib.LinearAlgebra.piecesCover`),
each naming the table row whose band contains it and a direction. The shunt bounds are computed
from the piece's band by a function `shunt`, sound by hypothesis on the bands of the pieces.
`Cslib.Electrical.norm_le_of_lsectionBandCheck` is the result: for every impedance-box element
meeting the table, every shunt impedance meeting the shunt bounds and every frequency of the band,
`‖v_out‖ ≤ γ ‖v_in‖`.

Tables usually list frequencies in hertz while element impedances are functions of the angular
frequency `ω = 2 π f`; `Cslib.LinearAlgebra.FreqBand.ofHertz` converts a band.

A rejected check is inconclusive. The check bounds `‖z_c‖` by `H` separately from `Re (c D)`, so it
can reject a bound that holds: on the last row of the ferrite-bead example
(`CslibFrontierTests.FerriteBeadFilter`) an untrusted search finds no direction that reaches
`30 dB`, although the reverse
triangle inequality `‖D‖ ≥ ‖z‖ ‖1 + g z_c‖ - ‖z_c‖` shows that the box guarantees it.

## Main definitions

* `Cslib.Electrical.ZRegion`, `Cslib.Electrical.ImpedanceRow`, `Cslib.Electrical.ImpedanceTable`,
  `ImpedanceTable.Holds`, `Cslib.Electrical.ImpedancePoint`, `ImpedanceTable.ofPoints`.
* `Cslib.Electrical.LSection`, `Cslib.Electrical.lsectionOk`, `Cslib.Electrical.LPiece`,
  `Cslib.Electrical.lsectionBandCheck`.

## Main results

* `Cslib.Electrical.ImpedanceTable.ofPoints_holds_stepImpedance`: point tables are met.
* `Cslib.Electrical.LSection.norm_le`, `Cslib.Electrical.norm_le_of_lsectionOk`: one frequency.
* `Cslib.Electrical.norm_le_of_lsectionBandCheck`: a band, for every element of the box.
-/

public section

open Complex Set Real

namespace Cslib.Electrical

open Cslib.LinearAlgebra

/-! ### Impedance regions and tables -/

/-- **A region of the complex plane** known to contain an impedance: a rectangle
`R ∈ [rlo, rhi]`, `X ∈ [xlo, xhi]`, or a disc of center `zr + zi i` and radius `r`. -/
inductive ZRegion where
  /-- The rectangle `Re z ∈ [rlo, rhi]`, `Im z ∈ [xlo, xhi]`. -/
  | box (rlo rhi xlo xhi : ℚ)
  /-- The disc `‖z - (zr + zi i)‖ ≤ r`. -/
  | disc (zr zi r : ℚ)
  deriving DecidableEq, Repr

/-- Membership of an impedance in a region. -/
@[expose] def ZRegion.Mem : ZRegion → ℂ → Prop
  | .box rlo rhi xlo xhi, z => z.re ∈ Icc (rlo : ℝ) rhi ∧ z.im ∈ Icc (xlo : ℝ) xhi
  | .disc zr zi r, z => ‖z - ⟨zr, zi⟩‖ ≤ r

/-- **A row of an impedance table**: a band of frequencies and the region of the impedance on
it. -/
structure ImpedanceRow where
  /-- The band of frequencies. -/
  band : FreqBand
  /-- The region containing the impedance at every frequency of the band. -/
  region : ZRegion

/-- **An impedance table**: a list of rows. -/
abbrev ImpedanceTable := List ImpedanceRow

/-- **A point of a vendor-style impedance table**: the typical resistance `R` and reactance `X`
at the frequency `f`. -/
structure ImpedancePoint where
  /-- The frequency. -/
  f : ℚ
  /-- The typical resistance. -/
  R : ℚ
  /-- The typical reactance. -/
  X : ℚ
  deriving DecidableEq, Repr

namespace ImpedanceTable

/-- **An impedance-box element meets the table**: at every frequency `f ≥ 0` of a row's band, the
impedance `Z f` lies in the row's region. -/
@[expose] def Holds (T : ImpedanceTable) (Z : ℝ → ℂ) : Prop :=
  ∀ r ∈ T, ∀ f : ℝ, 0 ≤ f → r.band.Mem f → r.region.Mem (Z f)

/-- The rectangle of the tolerance boxes of two points: the hull of `R (1 - tol)`, `R (1 + tol)`,
`X (1 - tol)` and `X (1 + tol)` over both, that is of `R ± |R tol|` and `X ± |X tol|`. -/
@[expose] def hullRegion (tol : ℚ) (p q : ImpedancePoint) : ZRegion :=
  .box (min (p.R - |p.R * tol|) (q.R - |q.R * tol|)) (max (p.R + |p.R * tol|) (q.R + |q.R * tol|))
    (min (p.X - |p.X * tol|) (q.X - |q.X * tol|)) (max (p.X + |p.X * tol|) (q.X + |q.X * tol|))

/-- **A rectangle table from a point table**, frequencies increasing: the row of `[f_k, f_{k+1}]`
is the hull of the tolerance rectangles of both end points (`hullRegion`). -/
@[expose] def ofPoints (tol : ℚ) : List ImpedancePoint → ImpedanceTable
  | p :: q :: ps => ⟨⟨p.f, some q.f⟩, hullRegion tol p q⟩ :: ofPoints tol (q :: ps)
  | _ => []

/-- **The step function of a point table**: at `f`, the typical impedance `R + X i` of the last
listed point at or below `f` (of the first point below the table). -/
@[expose] noncomputable def stepImpedance : List ImpedancePoint → ℝ → ℂ
  | p :: q :: ps, f => if (q.f : ℝ) ≤ f then stepImpedance (q :: ps) f else ⟨p.R, p.X⟩
  | [p], _ => ⟨p.R, p.X⟩
  | [], _ => 0

private theorem mem_hullRegion (tol : ℚ) {p q : ImpedancePoint} (r : ImpedancePoint)
    (hr : r = p ∨ r = q) : (hullRegion tol p q).Mem ⟨r.R, r.X⟩ := by
  have h1 := abs_nonneg (r.R * tol)
  have h2 := abs_nonneg (r.X * tol)
  simp only [hullRegion, ZRegion.Mem, Set.mem_Icc]
  norm_cast
  rcases hr with rfl | rfl
  · exact ⟨⟨min_le_of_left_le (by linarith), le_max_of_le_left (by linarith)⟩,
      min_le_of_left_le (by linarith), le_max_of_le_left (by linarith)⟩
  · exact ⟨⟨min_le_of_right_le (by linarith), le_max_of_le_right (by linarith)⟩,
      min_le_of_right_le (by linarith), le_max_of_le_right (by linarith)⟩

private theorem le_lo_of_mem_ofPoints (tol : ℚ) : ∀ {q : ImpedancePoint} {ps : List ImpedancePoint},
    (q :: ps).IsChain (fun a b => a.f < b.f) → ∀ r ∈ ofPoints tol (q :: ps), q.f ≤ r.band.lo
  | _, [], _, r, hr => by simp [ofPoints] at hr
  | q, q' :: ps, hc, r, hr => by
    rw [List.isChain_cons_cons] at hc
    simp only [ofPoints, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact le_rfl
    · exact hc.1.le.trans (le_lo_of_mem_ofPoints tol hc.2 r hr)

/-- **The table of a point table is met** by its step function, when the frequencies increase
strictly (a decidable hypothesis): then hypotheses `ImpedanceTable.Holds (ofPoints tol pts) Z` are
not vacuous. Without it the step function can fail the table: for three points at one frequency
it takes the last point's value there, outside the first row. -/
theorem ofPoints_holds_stepImpedance (tol : ℚ) : ∀ {pts : List ImpedancePoint},
    pts.IsChain (fun a b => a.f < b.f) → (ofPoints tol pts).Holds (stepImpedance pts)
  | [], _ => by simp [Holds, ofPoints]
  | [_], _ => by simp [Holds, ofPoints]
  | p :: q :: ps, hc => by
    intro r hr f hf hfB
    have hc' := List.isChain_cons_cons.1 hc
    simp only [ofPoints, List.mem_cons] at hr
    rcases hr with rfl | hr
    · obtain ⟨-, hhi⟩ := hfB
      have hfq : f ≤ q.f := by
        have := hhi q.f rfl; rwa [abs_of_nonneg hf] at this
      simp only [stepImpedance]
      split_ifs with hq
      · have hfe : f = q.f := le_antisymm hfq hq
        cases ps with
        | nil => exact mem_hullRegion tol q (Or.inr rfl)
        | cons q' ps =>
          have hq' : ¬ ((q'.f : ℝ) ≤ f) := by
            rw [hfe, not_le]; exact_mod_cast (List.isChain_cons_cons.1 hc'.2).1
          simp only [stepImpedance, hq', ite_false]
          exact mem_hullRegion tol q (Or.inr rfl)
      · exact mem_hullRegion tol p (Or.inl rfl)
    · have hlo := le_lo_of_mem_ofPoints tol hc'.2 r hr
      have hqf : (q.f : ℝ) ≤ f := by
        have := hfB.1; rw [abs_of_nonneg hf] at this
        exact (by exact_mod_cast hlo : (q.f : ℝ) ≤ r.band.lo).trans this
      simp only [stepImpedance, hqf, ite_true]
      exact ofPoints_holds_stepImpedance tol hc'.2 r hr f hf hfB

end ImpedanceTable

/-! ### The L-section -/

/-- **The phasors of an L-section** at one frequency: series impedance `z` from the input node to
the output node; at the output, a shunt impedance `zc` carrying the current `ic` in parallel with
the conductance `g`. The series current `ic + g v_out` drops `v_in - v_out` across `z`. -/
@[expose] def LSection (z zc : ℂ) (g : ℚ) (vin vout ic : ℂ) : Prop :=
  vout = zc * ic ∧ vin = vout + z * (ic + g * vout)

/-- The real part of `c D`, `D = z_c + z (1 + g z_c)`, as a polynomial in `R = Re z`,
`X = Im z`, `R_c = Re z_c`, `X_c = Im z_c`. -/
@[expose] def lsectionProj {K : Type*} [CommRing K] (g cr ci R X Rc Xc : K) : K :=
  cr * (Rc + R * (1 + g * Rc) - X * (g * Xc)) - ci * (Xc + R * (g * Xc) + X * (1 + g * Rc))

@[norm_cast] private theorem lsectionProj_cast (g cr ci R X Rc Xc : ℚ) :
    ((lsectionProj g cr ci R X Rc Xc : ℚ) : ℝ) = lsectionProj (g : ℝ) cr ci R X Rc Xc := by
  simp only [lsectionProj]; push_cast; ring

private theorem re_mul_D (g : ℚ) (cr ci : ℝ) (z zc : ℂ) :
    ((⟨cr, ci⟩ : ℂ) * (zc + z * (1 + g * zc))).re =
      lsectionProj (g : ℝ) cr ci z.re z.im zc.re zc.im := by
  simp only [lsectionProj, mul_re, mul_im, add_re, add_im, one_re, one_im, ratCast_re,
    ratCast_im]
  ring

/-- **The attenuation of an L-section at one frequency**: if `‖zc‖ ≤ H`, `0 ≤ γ`, `|c| ≤ 1` and
`H ≤ γ Re (c D)` with `D = zc + z (1 + g zc)`, then `‖v_out‖ ≤ γ ‖v_in‖`. -/
theorem LSection.norm_le {z zc : ℂ} {g : ℚ} {vin vout ic : ℂ} (h : LSection z zc g vin vout ic)
    {H γ : ℝ} (hH : ‖zc‖ ≤ H) (hγ : 0 ≤ γ) {cr ci : ℚ} (hc : cr * cr + ci * ci ≤ 1)
    (hD : H ≤ γ * ((⟨cr, ci⟩ : ℂ) * (zc + z * (1 + g * zc))).re) :
    ‖vout‖ ≤ γ * ‖vin‖ := by
  obtain ⟨h1, h2⟩ := h
  have hvin : vin = (zc + z * (1 + g * zc)) * ic := by rw [h2, h1]; ring
  rw [h1, hvin, norm_mul, norm_mul]
  have := re_le_norm_of_mul hc (zc + z * (1 + g * zc))
  have hi := norm_nonneg ic
  calc ‖zc‖ * ‖ic‖ ≤ H * ‖ic‖ := mul_le_mul_of_nonneg_right hH hi
    _ ≤ γ * ‖zc + z * (1 + g * zc)‖ * ‖ic‖ :=
      mul_le_mul_of_nonneg_right (hD.trans (mul_le_mul_of_nonneg_left this hγ)) hi
    _ = γ * (‖zc + z * (1 + g * zc)‖ * ‖ic‖) := by ring

/-- The upper bound `max |1 + g a| |1 + g b| + |g| max |c| |d|` of `‖1 + g z_c‖` for
`Re z_c ∈ [a, b]`, `Im z_c ∈ [c, d]`. -/
@[expose] def onePlusBound (g a b c d : ℚ) : ℚ :=
  max |1 + g * a| |1 + g * b| + |g| * max |c| |d|

/-- **The corner check of an L-section on one piece**: `|c| ≤ 1`, `0 ≤ γ`, the shunt bounds `E`
give a rectangle and an upper bound `H` of the modulus, and
* for a rectangle region of `z`: `H ≤ γ Re (c D)` at the 16 corners;
* for a disc `|z - z₀| ≤ r`: `H ≤ γ (Re (c (z_c + z₀ (1 + g z_c))) - r M)` at the four corners
  of `z_c`, with `M = onePlusBound`. -/
@[expose] def lsectionOk (Zr : ZRegion) (E : ImmittanceBounds) (g cr ci γ : ℚ) : Bool :=
  decide (cr * cr + ci * ci ≤ 1) && decide (0 ≤ γ) &&
  match E.reLo, E.reHi, E.imLo, E.imHi, E.absHi with
  | some a, some b, some c, some d, some H =>
    match Zr with
    | .box rlo rhi xlo xhi =>
      [rlo, rhi].all fun R => [xlo, xhi].all fun X => [a, b].all fun Rc => [c, d].all fun Xc =>
        decide (H ≤ γ * lsectionProj g cr ci R X Rc Xc)
    | .disc zr zi r =>
      [a, b].all fun Rc => [c, d].all fun Xc =>
        decide (H ≤ γ * (lsectionProj g cr ci zr zi Rc Xc - r * onePlusBound g a b c d))
  | _, _, _, _, _ => false

/-- `‖1 + g z_c‖ ≤ onePlusBound` on the rectangle. -/
private theorem norm_one_add_le {g a b c d : ℚ} {zc : ℂ} (hre : zc.re ∈ Icc (a : ℝ) b)
    (him : zc.im ∈ Icc (c : ℝ) d) : ‖1 + (g : ℂ) * zc‖ ≤ (onePlusBound g a b c d : ℝ) := by
  have h1 : |1 + (g : ℝ) * zc.re| ≤ max |1 + (g : ℝ) * a| |1 + (g : ℝ) * b| := by
    have := hre.1; have := hre.2
    rcases le_total 0 (g : ℝ) with hg | hg
    · exact abs_le_max_abs_abs (by nlinarith) (by nlinarith)
    · rw [max_comm]; exact abs_le_max_abs_abs (by nlinarith) (by nlinarith)
  have h2 : |zc.im| ≤ max |(c : ℝ)| |(d : ℝ)| := abs_le_max_abs_abs him.1 him.2
  calc ‖1 + (g : ℂ) * zc‖ ≤ |(1 + (g : ℂ) * zc).re| + |(1 + (g : ℂ) * zc).im| :=
        norm_le_abs_re_add_abs_im _
    _ = |1 + (g : ℝ) * zc.re| + |(g : ℝ)| * |zc.im| := by
        simp [abs_mul]
    _ ≤ max |1 + (g : ℝ) * a| |1 + (g : ℝ) * b| + |(g : ℝ)| * max |(c : ℝ)| |(d : ℝ)| := by
        gcongr
    _ = (onePlusBound g a b c d : ℝ) := by simp [onePlusBound]

private theorem isMultiaffine_proj₄ (g cr ci γ : ℝ) :
    IsMultiaffine fun q : Fin 4 → ℝ => γ * lsectionProj g cr ci (q 0) (q 1) (q 2) (q 3) := by
  intro q i t
  fin_cases i <;> simp [lsectionProj] <;> ring

private theorem isMultiaffine_proj₂ (g cr ci γ R X : ℝ) :
    IsMultiaffine fun q : Fin 2 → ℝ => γ * lsectionProj g cr ci R X (q 0) (q 1) := by
  intro q i t
  fin_cases i <;> simp [lsectionProj] <;> ring

/-- **The corner check is sound**: if `z` lies in the region, `zc` satisfies the shunt bounds and
`lsectionOk` accepts, then `‖v_out‖ ≤ γ ‖v_in‖` for every phasor solution of the L-section. -/
theorem norm_le_of_lsectionOk {Zr : ZRegion} {E : ImmittanceBounds} {g cr ci γ : ℚ}
    (h : lsectionOk Zr E g cr ci γ = true) {z zc : ℂ} (hz : Zr.Mem z) (hzc : E.Holds zc)
    {vin vout ic : ℂ} (hL : LSection z zc g vin vout ic) : ‖vout‖ ≤ γ * ‖vin‖ := by
  simp only [lsectionOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hγ⟩, h⟩ := h
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := hzc
  rcases ha : E.reLo with _ | a <;> rcases hb : E.reHi with _ | b <;>
    rcases hc' : E.imLo with _ | c <;> rcases hd : E.imHi with _ | d <;>
    rcases hH : E.absHi with _ | H <;> simp only [ha, hb, hc', hd, hH, Bool.false_eq_true] at h
  have hre : zc.re ∈ Icc (a : ℝ) b := ⟨h1 a (by rw [ha]; rfl), h2 b (by rw [hb]; rfl)⟩
  have him : zc.im ∈ Icc (c : ℝ) d := ⟨h3 c (by rw [hc']; rfl), h4 d (by rw [hd]; rfl)⟩
  refine hL.norm_le (h6 H (by rw [hH]; rfl)) (by exact_mod_cast hγ) hc ?_
  rw [re_mul_D]
  have mem {x y v : ℚ} (hv : v = x ∨ v = y) : v ∈ [x, y] := by
    rcases hv with rfl | rfl <;> simp
  cases Zr with
  | box rlo rhi xlo xhi =>
    obtain ⟨hR, hX⟩ := hz
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    refine Cslib.ForMathlib.IsMultiaffine.le_of_rat_corners
      (isMultiaffine_proj₄ g cr ci γ) (lo := ![rlo, xlo, a, c])
      (hi := ![rhi, xhi, b, d]) (u := ![z.re, z.im, zc.re, zc.im])
      (fun i => by fin_cases i <;> simp [hR.1, hR.2, hX.1, hX.2, hre.1, hre.2, him.1, him.2])
      fun v hv => ?_
    have := h _ (mem (hv 0)) _ (mem (hv 1)) _ (mem (hv 2)) _ (mem (hv 3))
    dsimp only
    exact_mod_cast this
  | disc zr zi r =>
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    set M : ℚ := onePlusBound g a b c d
    have hcorner : (H : ℝ) + γ * r * M ≤ γ * lsectionProj (g : ℝ) cr ci zr zi zc.re zc.im := by
      refine Cslib.ForMathlib.IsMultiaffine.le_of_rat_corners
        (isMultiaffine_proj₂ g cr ci γ zr zi) (lo := ![a, c])
        (hi := ![b, d]) (u := ![zc.re, zc.im])
        (fun i => by fin_cases i <;> simp [hre.1, hre.2, him.1, him.2]) fun v hv => ?_
      have := h _ (mem (hv 0)) _ (mem (hv 1))
      have : H + γ * r * M ≤ γ * lsectionProj g cr ci zr zi (v 0) (v 1) := by linarith
      dsimp only
      exact_mod_cast this
    have hsplit : lsectionProj (g : ℝ) cr ci z.re z.im zc.re zc.im =
        lsectionProj (g : ℝ) cr ci zr zi zc.re zc.im +
          ((⟨cr, ci⟩ : ℂ) * ((z - ⟨zr, zi⟩) * (1 + g * zc))).re := by
      simp only [lsectionProj, mul_re, mul_im, add_re, add_im, sub_re, sub_im, one_re, one_im,
        ratCast_re, ratCast_im]
      ring
    have hlow : -((r : ℝ) * M) ≤ ((⟨cr, ci⟩ : ℂ) * ((z - ⟨zr, zi⟩) * (1 + g * zc))).re := by
      have h0 := re_le_norm_of_mul hc (-((z - ⟨zr, zi⟩) * (1 + g * zc)))
      rw [mul_neg, neg_re, norm_neg, norm_mul] at h0
      have : ‖z - ⟨zr, zi⟩‖ * ‖1 + (g : ℂ) * zc‖ ≤ r * M :=
        mul_le_mul hz (norm_one_add_le hre him) (norm_nonneg _) ((norm_nonneg _).trans hz)
      linarith
    rw [hsplit, mul_add]
    nlinarith [mul_le_mul_of_nonneg_left hlow (by exact_mod_cast hγ : (0 : ℝ) ≤ γ)]

/-! ### Band checks -/

/-- **A piece of an L-section band certificate**: the band `[lo, hi]`, the index of the table row
whose band contains it, and the direction `c = cr + ci i`. -/
structure LPiece where
  /-- The lower edge. -/
  lo : ℚ
  /-- The upper edge. -/
  hi : ℚ
  /-- The table row. -/
  row : ℕ
  /-- The real part of the direction. -/
  cr : ℚ
  /-- The imaginary part of the direction. -/
  ci : ℚ
  deriving DecidableEq, Repr

/-- The band of a piece. -/
@[expose] def LPiece.band (p : LPiece) : FreqBand := ⟨p.lo, some p.hi⟩

/-- **A piece is accepted**: `0 < lo ≤ hi`, its table row exists and its band contains the piece,
and `lsectionOk` accepts the row's region with the shunt bounds of the piece's band. -/
@[expose] def LPiece.ok (T : ImpedanceTable) (shunt : FreqBand → ImmittanceBounds) (g γ : ℚ)
    (p : LPiece) : Bool :=
  decide (0 < p.lo) && decide (p.lo ≤ p.hi) &&
  match T[p.row]? with
  | some r => p.band.within r.band && lsectionOk r.region (shunt p.band) g p.cr p.ci γ
  | none => false

/-- **The band check** of `‖v_out‖ ≤ γ ‖v_in‖` on `[lo, hi]`: the pieces cover the band and each
is accepted. -/
@[expose] def lsectionBandCheck (T : ImpedanceTable) (shunt : FreqBand → ImmittanceBounds)
    (g γ lo hi : ℚ) (ps : List LPiece) : Bool :=
  piecesCover LPiece.lo LPiece.hi ps lo hi && ps.all (LPiece.ok T shunt g γ)

/-- **The attenuation of an L-section with an impedance-box element, on a band.** Let `Z` be any
impedance-box element meeting the table `T`, and `Zc` any shunt impedance satisfying
`shunt p.band` at every frequency of the band of every certificate piece `p` (the check makes
`0 < p.lo`, so this premise may assume it). If the band check accepts, then at
every frequency `f ∈ [lo, hi]` every phasor solution of the L-section with series impedance
`Z f`, shunt impedance `Zc f` and conductance `g` has `‖v_out‖ ≤ γ ‖v_in‖`. -/
theorem norm_le_of_lsectionBandCheck {T : ImpedanceTable} {shunt : FreqBand → ImmittanceBounds}
    {g γ lo hi : ℚ} {ps : List LPiece} (h : lsectionBandCheck T shunt g γ lo hi ps = true)
    {Z Zc : ℝ → ℂ} (hZ : T.Holds Z)
    (hZc : ∀ p ∈ ps, 0 < p.lo → ∀ f : ℝ, 0 ≤ f → p.band.Mem f → (shunt p.band).Holds (Zc f))
    {f : ℝ} (hlo : (lo : ℝ) ≤ f) (hhi : f ≤ hi) {vin vout ic : ℂ}
    (hL : LSection (Z f) (Zc f) g vin vout ic) : ‖vout‖ ≤ γ * ‖vin‖ := by
  simp only [lsectionBandCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hcov, hps⟩ := h
  obtain ⟨p, hp, hplo, hphi⟩ := exists_mem_of_piecesCover hcov hlo hhi
  have hpk := hps p hp
  simp only [LPiece.ok, Bool.and_eq_true, decide_eq_true_eq] at hpk
  obtain ⟨⟨hp0, -⟩, hpk⟩ := hpk
  rcases hr : T[p.row]? with _ | r
  · simp [hr] at hpk
  simp only [hr, Bool.and_eq_true] at hpk
  obtain ⟨hsub, hok⟩ := hpk
  have hp0' : (0 : ℝ) < p.lo := by exact_mod_cast hp0
  have hf0 : 0 ≤ f := hp0'.le.trans hplo
  have hfm : p.band.Mem f := FreqBand.mem_of_nonneg hf0 hplo fun b hb => by
    obtain rfl := Option.mem_some_iff.1 hb
    exact hphi
  exact norm_le_of_lsectionOk hok (hZ r (List.mem_of_getElem? hr) f hf0 (hfm.of_within hsub))
    (hZc p hp hp0 f hf0 hfm) hL

end Cslib.Electrical
