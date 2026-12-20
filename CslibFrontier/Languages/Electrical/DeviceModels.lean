/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import Cslib.Init
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Device laws of ngspice: the junction diode and the level-1 MOSFET

The DC laws of two semiconductor devices as exact real functions, with ngspice's equations, for
the model parameters that the netlist reader of
`CslibFrontier.Languages.Electrical.NetlistDevices` supports, at the nominal temperature.

## The diode

ngspice's junction diode (§7.2.2 of [Vogt2026], Eq. (7.1), p. 137) carries the current

* `IS (exp (v / (N V_T)) - 1) + GMIN v` for `v ≥ -3 N V_T` (the Shockley law), and
* `-IS (1 + (3 N V_T / (v e))³) + GMIN v` for `v < -3 N V_T`,

from the anode through the diode to the cathode, where `IS` is the saturation current (after
the area scaling `IS · AREA · M` of the same page), `N` the emission coefficient, `V_T = k T / q`
the thermal voltage and `GMIN` the conductance ngspice adds in parallel with every junction. The
third branch of Eq. (7.1), breakdown, is absent because the breakdown voltage `BV` defaults to
`∞` (the parameter table of §7.2.1, p. 134), and the reader rejects `BV`. This is
`Cslib.Electrical.Device.diodeCurrent`, with the Shockley branch
`Cslib.Electrical.Device.shockley`. The source of ngspice-46 (`src/spicelib/devices/dio/
dioload.c`, `DIOload`) has the same branches, with the forward branch for `vd >= -3*vte`.

## The level-1 MOSFET

The manual gives the instance line (§7.6.1, p. 159), the level-1 model's name
("Shichman–Hodges", §7.6.2.1, p. 160) and its parameters with their defaults (the table of
§7.6.2.5, pp. 163–164: `VTO = 0`, `KP = 2·10⁻⁵`, `GAMMA = 0`, `PHI = 0.6`, `LAMBDA = 0`,
`IS = 10⁻¹⁴`), but not the equations. These are taken from the source of ngspice-46 (tag
`ngspice-46`, `src/spicelib/devices/mos1/mos1load.c`, `MOS1load`), read for this module; with
`GAMMA = 0` the threshold `von` is `type · VTO` (`mos1temp.c`, `MOS1temp`, at the nominal
temperature, where `tVbi = VTO`). With `vgs`, `vds` the gate–source and drain–source voltages
multiplied by the polarity `type` (`1` for NMOS, `-1` for PMOS) and `β = KP · M · W / L`:

* **mode**: normal if `vds ≥ 0`; otherwise drain and source exchange roles, the law is evaluated
  at `vgd = vgs - vds` and `-vds`, and its current is negated;
* **cutoff**, `vgst = vgs - von ≤ 0`: no current;
* **saturation**, `0 < vgst ≤ vds`: `β (1 + LAMBDA vds) vgst² / 2`;
* **linear (triode)**, `vds < vgst`: `β (1 + LAMBDA vds) vds (vgst - vds / 2)`.

This is `Cslib.Electrical.Device.mos1Channel`, with the normal-mode law
`Cslib.Electrical.Device.mos1Ids`. The bulk–drain and bulk–source junctions of the same routine
carry `IS (exp (v / V_T) - 1) + GMIN v` for `v > -3 V_T` and `GMIN v - IS` otherwise
(`Cslib.Electrical.Device.mos1Junction`), with `IS · M` for `IS`. This law is not the diode's:
it jumps by `IS e⁻³` at `v = -3 V_T`. `MOS1load` evaluates this exponential as
`exp(MIN(MAX_EXP_ARG, vbs/vt))` with `MAX_EXP_ARG = 709` (`src/include/ngspice/defines.h`), an
overflow guard; `mos1Junction` uses the unclamped `exp`, so the two differ only for a forward
junction bias above `709 V_T` (about 18.3 V at 300.15 K). The diode routine `DIOload` has no
such clamp.

## Constants

`V_T = CONSTKoverQ · T` with `CONSTKoverQ = CONSTboltz / CHARGE`, `CONSTboltz = 1.38064852e-23`
and `CHARGE = 1.6021766208e-19` (`src/include/ngspice/const.h` and the definition of
`CONSTKoverQ` in ngspice-46's source), and `T = 300.15 K`, ngspice's default temperature
`TEMP = 27 °C` (§11.1.1, p. 317; `REFTEMP` in `const.h`), which is also the default nominal
temperature `TNOM`, so that no parameter is temperature-adjusted. `GMIN = 10⁻¹²` is the default of
§11.1.2 (p. 317). These are `Cslib.Electrical.Device.vtNominal` and
`Cslib.Electrical.Device.gminDefault`.

## Derivative facts

* The Shockley law and the whole diode law: closed forms of `g′` everywhere
  (`hasDerivAt_diodeCurrent`; the two branches of Eq. (7.1) meet with equal values and slopes at
  `-3 N V_T`, so the law is `C¹`) and of `g″` on the forward branch
  (`hasDerivAt_shockleyConductance`); strict monotonicity (`strictMono_diodeCurrent`).
* The level-1 MOSFET: the symmetric closed form
  `β/2 (1 + LAMBDA |vds|) (max (vgs - von) 0² - max (vgd - von) 0²)` of ngspice's region-wise
  law (`mos1Channel_eq`), so the law is jointly continuous across all region boundaries
  (`continuous_mos1Channel`) and continuously differentiable in `vgs`
  (`hasDerivAt_mos1Channel_vgs`), with the region-wise values of the transconductance and its
  derivative; the output conductance in saturation and in the triode region; monotonicity in
  `vgs` for `vds ≥ 0`, strict in saturation (`strictMonoOn_mos1Channel_sat`).

## References

* [Vogt2026]: H. Vogt, G. Atkinson, D. Warning, P. Nenzi, *Ngspice User's Manual, Version 46*,
  March 31st, 2026: §7.2.1 (p. 134), §7.2.2 (Eq. (7.1) and the parameter scaling, p. 137),
  §7.6.1 (p. 159), §7.6.2.1 (p. 160), §7.6.2.5 (pp. 162–164), §11.1.1 (p. 317), §11.1.2
  (p. 317), §11.1.5 (p. 320).
* ngspice-46 source, tag `ngspice-46` of `https://git.code.sf.net/p/ngspice/ngspice` (commit
  `ebdaf58ec76a06ffaac7e0f138360dd1cf5ee4b6`): `src/spicelib/devices/mos1/mos1load.c`,
  `mos1temp.c`, `mos1set.c`, `src/spicelib/devices/dio/dioload.c`, `diotemp.c`,
  `src/include/ngspice/const.h`.
-/

@[expose] public section

open Real Set Filter Topology

namespace Cslib.Electrical.Device

/-! ### Constants -/

/-- ngspice's `CONSTKoverQ = CONSTboltz / CHARGE = 1.38064852e-23 / 1.6021766208e-19`, in
volts per kelvin. -/
def kOverQ : ℚ := 138064852 / 1602176620800

/-- ngspice's default circuit and nominal temperature, `27 °C = 300.15 K`. -/
def tNominal : ℚ := 6003 / 20

/-- The thermal voltage `CONSTKoverQ · T` at the nominal temperature (about `25.86 mV`). -/
def vtNominal : ℚ := kOverQ * tNominal

/-- ngspice's default `GMIN = 10⁻¹²` siemens. -/
def gminDefault : ℚ := 1 / 10 ^ 12

theorem vtNominal_pos : 0 < vtNominal := by norm_num [vtNominal, kOverQ, tNominal]

theorem gminDefault_pos : 0 < gminDefault := by norm_num [gminDefault]

/-! ### Derivatives of piecewise functions -/

/-- A piecewise function `if a ≤ x then h x else g x` whose branches and derivatives agree at `a`
is differentiable everywhere, with the corresponding piecewise derivative. -/
private theorem hasDerivAt_ite_le {f g h : ℝ → ℝ} {g' h' : ℝ → ℝ} {a x : ℝ}
    (hg : x ≤ a → HasDerivAt g (g' x) x) (hh : a ≤ x → HasDerivAt h (h' x) x)
    (hval : h a = g a) (hder : g' a = h' a)
    (hfg : ∀ y < a, f y = g y) (hfh : ∀ y, a ≤ y → f y = h y) :
    HasDerivAt f (if a ≤ x then h' x else g' x) x := by
  rcases lt_trichotomy x a with hx | rfl | hx
  · rw [ite_eq_right (not_le.2 hx)]
    exact (hg hx.le).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hx) hfg)
  · rw [ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici]
    exact (((hg le_rfl).congr_deriv hder).hasDerivWithinAt.congr
      (fun y hy => (lt_or_eq_of_le hy).elim (hfg y) fun e => e ▸ (hfh x le_rfl).trans hval)
      ((hfh x le_rfl).trans hval)).union
      ((hh le_rfl).hasDerivWithinAt.congr hfh (hfh x le_rfl))
  · rw [ite_eq_left hx.le]
    exact (hh hx.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => hfh y hy.le)

/-! ### The diode -/

/-- **The Shockley law** `IS (exp (v / NV) - 1)`, with `NV = N V_T`. -/
noncomputable def shockley (is nvt v : ℝ) : ℝ := is * (exp (v / nvt) - 1)

/-- ngspice's reverse-bias diode branch `-IS (1 + (3 NV / (v e))³)` (Eq. (7.1)). -/
noncomputable def diodeReverse (is nvt v : ℝ) : ℝ := -is * (1 + (3 * nvt / (v * exp 1)) ^ 3)

/-- **ngspice's diode law** (Eq. (7.1) of [Vogt2026] without breakdown): the current from anode
to cathode at the voltage `v`, with saturation current `is`, `nvt = N V_T` and `gmin`. -/
noncomputable def diodeCurrent (is nvt gmin v : ℝ) : ℝ :=
  (if -3 * nvt ≤ v then shockley is nvt v else diodeReverse is nvt v) + gmin * v

/-- The derivative of `diodeCurrent` (`hasDerivAt_diodeCurrent`). -/
noncomputable def diodeConductance (is nvt gmin v : ℝ) : ℝ :=
  (if -3 * nvt ≤ v then is / nvt * exp (v / nvt) else 3 * is * (3 * nvt / exp 1) ^ 3 / v ^ 4) +
    gmin

/-- The derivative of the Shockley law, `IS / NV · exp (v / NV)`, for `NV ≠ 0`. -/
theorem hasDerivAt_shockley (is : ℝ) {nvt : ℝ} (hnvt : nvt ≠ 0) (v : ℝ) :
    HasDerivAt (shockley is nvt) (is / nvt * exp (v / nvt)) v :=
  (((((hasDerivAt_id' v).div_const nvt).exp).sub_const 1).const_mul is).congr_deriv
    (by field_simp [hnvt])

/-- The second derivative of the Shockley law, `IS / NV² · exp (v / NV)`, for `NV ≠ 0`. -/
theorem hasDerivAt_shockleyConductance (is : ℝ) {nvt : ℝ} (hnvt : nvt ≠ 0) (v : ℝ) :
    HasDerivAt (fun x => is / nvt * exp (x / nvt)) (is / nvt ^ 2 * exp (v / nvt)) v :=
  ((((hasDerivAt_id' v).div_const nvt).exp).const_mul (is / nvt)).congr_deriv
    (by field_simp [hnvt])

theorem hasDerivAt_diodeReverse (is nvt : ℝ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (diodeReverse is nvt) (3 * is * (3 * nvt / exp 1) ^ 3 / v ^ 4) v := by
  have h := (((((hasDerivAt_const v (3 * nvt)).div ((hasDerivAt_id' v).mul_const (exp 1))
    (mul_ne_zero hv (exp_ne_zero 1))).pow 3).const_add 1).const_mul (-is))
  refine h.congr_deriv ?_
  have := exp_ne_zero 1
  simp only [Pi.div_apply, div_pow, mul_pow, Nat.reduceSub, Nat.cast_ofNat]
  field_simp
  ring

/-- The two branches of Eq. (7.1) meet at `-3 NV`. -/
theorem shockley_eq_diodeReverse (is : ℝ) {nvt : ℝ} (h : nvt ≠ 0) :
    shockley is nvt (-3 * nvt) = diodeReverse is nvt (-3 * nvt) := by
  have := exp_ne_zero 1
  simp only [shockley, diodeReverse, mul_div_cancel_right₀ _ h, exp_neg,
    show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, exp_natCast_mul]
  field_simp
  ring

/-- The slopes of the two branches of Eq. (7.1) agree at `-3 NV`. -/
theorem diodeReverse_slope_eq (is : ℝ) {nvt : ℝ} (h : nvt ≠ 0) :
    3 * is * (3 * nvt / exp 1) ^ 3 / (-3 * nvt) ^ 4 = is / nvt * exp (-3 * nvt / nvt) := by
  have := exp_ne_zero 1
  simp only [mul_div_cancel_right₀ _ h, exp_neg,
    show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, exp_natCast_mul]
  field_simp

/-- **The diode law is differentiable**, with derivative `diodeConductance`: on each branch its
closed form, and at the boundary `-3 NV` both (they agree, so the law is `C¹`). -/
theorem hasDerivAt_diodeCurrent (is gmin : ℝ) {nvt : ℝ} (hnvt : 0 < nvt) (v : ℝ) :
    HasDerivAt (diodeCurrent is nvt gmin) (diodeConductance is nvt gmin v) v := by
  have key := hasDerivAt_ite_le (a := -3 * nvt) (x := v)
    (f := fun x => if -3 * nvt ≤ x then shockley is nvt x else diodeReverse is nvt x)
    (g' := fun x => 3 * is * (3 * nvt / exp 1) ^ 3 / x ^ 4)
    (h' := fun x => is / nvt * exp (x / nvt))
    (fun hv => hasDerivAt_diodeReverse is nvt (by linarith))
    (fun _ => hasDerivAt_shockley is hnvt.ne' v)
    (shockley_eq_diodeReverse is hnvt.ne') (diodeReverse_slope_eq is hnvt.ne')
    (fun y hy => ite_eq_right (not_le.2 hy)) (fun y hy => ite_eq_left hy)
  exact (key.fun_add ((hasDerivAt_id' v).const_mul gmin)).congr_deriv (by simp [diodeConductance])

theorem diodeConductance_pos {is gmin nvt : ℝ} (his : 0 < is) (hg : 0 ≤ gmin) (hnvt : 0 < nvt)
    (v : ℝ) : 0 < diodeConductance is nvt gmin v := by
  unfold diodeConductance
  split_ifs
  · positivity
  · have : v ≠ 0 := by linarith
    positivity

/-- **The diode law is strictly increasing** (for `IS > 0`, `GMIN ≥ 0`, `N V_T > 0`). -/
theorem strictMono_diodeCurrent {is gmin nvt : ℝ} (his : 0 < is) (hg : 0 ≤ gmin)
    (hnvt : 0 < nvt) : StrictMono (diodeCurrent is nvt gmin) :=
  strictMono_of_deriv_pos fun v => by
    rw [(hasDerivAt_diodeCurrent is gmin hnvt v).deriv]
    exact diodeConductance_pos his hg hnvt v

theorem continuous_diodeCurrent (is gmin : ℝ) {nvt : ℝ} (hnvt : 0 < nvt) :
    Continuous (diodeCurrent is nvt gmin) :=
  continuous_iff_continuousAt.2 fun v => (hasDerivAt_diodeCurrent is gmin hnvt v).continuousAt

/-- On the forward branch the diode law is the Shockley law plus `GMIN v`. -/
theorem diodeCurrent_of_le {is nvt gmin v : ℝ} (hv : -3 * nvt ≤ v) :
    diodeCurrent is nvt gmin v = shockley is nvt v + gmin * v := by
  rw [diodeCurrent, ite_eq_left hv]

/-! ### The level-1 MOSFET -/

/-- **ngspice's level-1 (Shichman–Hodges) drain current in normal mode** (`vds ≥ 0`), with
`β = KP · M · W / L`, channel-length modulation `lambda` and threshold `vth`: cutoff,
saturation and linear region, as in `MOS1load`. -/
noncomputable def mos1Ids (beta lambda vth vgs vds : ℝ) : ℝ :=
  if vgs - vth ≤ 0 then 0
  else if vgs - vth ≤ vds then beta * (1 + lambda * vds) * (vgs - vth) ^ 2 / 2
  else beta * (1 + lambda * vds) * vds * (vgs - vth - vds / 2)

/-- **ngspice's level-1 channel current** from drain to source, in both modes: for `vds < 0`
the drain and source exchange roles (`MOS1mode = -1`). The voltages are those of an n-channel
device; a p-channel device evaluates it at the negated voltages and negates the current. -/
noncomputable def mos1Channel (beta lambda vth vgs vds : ℝ) : ℝ :=
  if 0 ≤ vds then mos1Ids beta lambda vth vgs vds
  else -mos1Ids beta lambda vth (vgs - vds) (-vds)

/-- ngspice's level-1 bulk junction law `IS (exp (v / V_T) - 1) + GMIN v` for `v > -3 V_T` and
`GMIN v - IS` otherwise (`MOS1load`). -/
noncomputable def mos1Junction (is vt gmin v : ℝ) : ℝ :=
  if v ≤ -3 * vt then gmin * v - is else shockley is vt v + gmin * v

theorem mos1Ids_eq (beta lambda vth vgs : ℝ) {vds : ℝ} (h : 0 ≤ vds) :
    mos1Ids beta lambda vth vgs vds = beta / 2 * (1 + lambda * vds) *
      (max (vgs - vth) 0 ^ 2 - max (vgs - vds - vth) 0 ^ 2) := by
  grind [mos1Ids]

/-- **The symmetric closed form** of ngspice's region-wise level-1 law:
`β/2 (1 + λ |vds|) (max (vgs - vth) 0² - max (vgd - vth) 0²)` with `vgd = vgs - vds`, in both
modes and all regions. -/
theorem mos1Channel_eq (beta lambda vth vgs vds : ℝ) :
    mos1Channel beta lambda vth vgs vds = beta / 2 * (1 + lambda * |vds|) *
      (max (vgs - vth) 0 ^ 2 - max (vgs - vds - vth) 0 ^ 2) := by
  unfold mos1Channel
  split_ifs with h
  · rw [mos1Ids_eq _ _ _ _ h, abs_of_nonneg h]
  · rw [mos1Ids_eq _ _ _ _ (by linarith), abs_of_neg (not_le.1 h), sub_neg_eq_add, sub_add_cancel]
    ring

/-- **Continuity across the region boundaries**: the level-1 law is jointly continuous in
`(vgs, vds)`. -/
theorem continuous_mos1Channel (beta lambda vth : ℝ) :
    Continuous fun p : ℝ × ℝ => mos1Channel beta lambda vth p.1 p.2 := by
  simp only [mos1Channel_eq]
  fun_prop

/-- Cutoff: no current when `vgs ≤ vth` and `vgs - vds ≤ vth`. -/
theorem mos1Channel_of_cutoff {beta lambda vth vgs vds : ℝ} (h1 : vgs ≤ vth)
    (h2 : vgs - vds ≤ vth) : mos1Channel beta lambda vth vgs vds = 0 := by
  simp [mos1Channel_eq, sub_nonpos.2 h1, sub_nonpos.2 h2]

/-- Saturation: `β/2 (1 + λ vds) (vgs - vth)²` when `vth ≤ vgs ≤ vth + vds`. -/
theorem mos1Channel_of_sat {beta lambda vth vgs vds : ℝ} (h1 : vth ≤ vgs)
    (h2 : vgs ≤ vth + vds) :
    mos1Channel beta lambda vth vgs vds = beta / 2 * (1 + lambda * vds) * (vgs - vth) ^ 2 := by
  grind [mos1Channel_eq, abs_eq_max_neg]

/-- The linear (triode) region: `β (1 + λ vds) vds (vgs - vth - vds/2)` when
`0 ≤ vds ≤ vgs - vth`. -/
theorem mos1Channel_of_triode {beta lambda vth vgs vds : ℝ} (h1 : 0 ≤ vds)
    (h2 : vth + vds ≤ vgs) : mos1Channel beta lambda vth vgs vds =
      beta * (1 + lambda * vds) * vds * (vgs - vth - vds / 2) := by
  rw [mos1Channel_eq, max_eq_left (by linarith), max_eq_left (by linarith), abs_of_nonneg h1]
  ring

private theorem hasDerivAt_max_sq (x : ℝ) : HasDerivAt (fun y => max y 0 ^ 2) (2 * max x 0) x := by
  have h := hasDerivAt_ite_le (a := 0) (x := x) (f := fun y => max y 0 ^ 2)
    (g := fun _ => (0 : ℝ)) (h := fun y => y ^ 2) (g' := fun _ => 0) (h' := fun y => 2 * y)
    (fun _ => hasDerivAt_const x 0) (fun _ => (hasDerivAt_pow 2 x).congr_deriv (by ring))
    (by norm_num) (by norm_num)
    (fun y hy => by simp [hy.le]) (fun y hy => by rw [max_eq_left hy])
  exact h.congr_deriv (by grind)

/-- The transconductance `∂i/∂vgs` of the level-1 law, `β (1 + λ |vds|) (max (vgs - vth) 0 -
max (vgs - vds - vth) 0)` (`hasDerivAt_mos1Channel_vgs`). -/
noncomputable def mos1Gm (beta lambda vth vgs vds : ℝ) : ℝ :=
  beta * (1 + lambda * |vds|) * (max (vgs - vth) 0 - max (vgs - vds - vth) 0)

/-- **The transconductance in closed form**: the level-1 law is differentiable in `vgs`
everywhere, with derivative `mos1Gm`, which is continuous. -/
theorem hasDerivAt_mos1Channel_vgs (beta lambda vth vds vgs : ℝ) :
    HasDerivAt (fun x => mos1Channel beta lambda vth x vds) (mos1Gm beta lambda vth vgs vds)
      vgs := by
  simp only [mos1Channel_eq, mos1Gm]
  have h1 := (hasDerivAt_max_sq (vgs - vth)).comp vgs ((hasDerivAt_id' vgs).sub_const vth)
  have h2 := (hasDerivAt_max_sq (vgs - vds - vth)).comp vgs
    (((hasDerivAt_id' vgs).sub_const vds).sub_const vth)
  exact ((h1.sub h2).const_mul (beta / 2 * (1 + lambda * |vds|))).congr_deriv (by ring)

theorem mos1Gm_of_cutoff {beta lambda vth vgs vds : ℝ} (h1 : vgs ≤ vth) (h2 : vgs - vds ≤ vth) :
    mos1Gm beta lambda vth vgs vds = 0 := by
  simp [mos1Gm, sub_nonpos.2 h1, sub_nonpos.2 h2]

/-- In saturation the transconductance is `β (1 + λ vds) (vgs - vth)`. -/
theorem mos1Gm_of_sat {beta lambda vth vgs vds : ℝ} (h1 : vth ≤ vgs) (h2 : vgs ≤ vth + vds) :
    mos1Gm beta lambda vth vgs vds = beta * (1 + lambda * vds) * (vgs - vth) := by
  grind [mos1Gm, abs_eq_max_neg]

/-- In the triode region the transconductance is `β (1 + λ vds) vds`. -/
theorem mos1Gm_of_triode {beta lambda vth vgs vds : ℝ} (h1 : 0 ≤ vds) (h2 : vth + vds ≤ vgs) :
    mos1Gm beta lambda vth vgs vds = beta * (1 + lambda * vds) * vds := by
  rw [mos1Gm, max_eq_left (by linarith), max_eq_left (by linarith), abs_of_nonneg h1]
  ring

/-- `∂²i/∂vgs²` in the interior of saturation: `β (1 + λ vds)`. -/
theorem hasDerivAt_mos1Gm_sat {beta lambda vth vgs vds : ℝ} (h1 : vth < vgs)
    (h2 : vgs < vth + vds) :
    HasDerivAt (fun x => mos1Gm beta lambda vth x vds) (beta * (1 + lambda * vds)) vgs :=
  ((((hasDerivAt_id' vgs).sub_const vth).const_mul _).congr_deriv (mul_one _)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds h1 h2) fun _ hx => mos1Gm_of_sat hx.1.le hx.2.le)

/-- `∂²i/∂vgs² = 0` in the interior of the triode and cutoff regions. -/
theorem hasDerivAt_mos1Gm_eq_zero {beta lambda vth vgs vds : ℝ}
    (h : vgs < vth ∧ vgs - vds < vth ∨ 0 < vds ∧ vth + vds < vgs) :
    HasDerivAt (fun x => mos1Gm beta lambda vth x vds) 0 vgs := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (hasDerivAt_const vgs 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds (lt_min h1 (by linarith : vgs < vth + vds)))
        fun _ hx => mos1Gm_of_cutoff (lt_min_iff.1 hx).1.le (by linarith [(lt_min_iff.1 hx).2]))
  · exact (hasDerivAt_const vgs _).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds h2) fun _ hx => mos1Gm_of_triode h1.le hx.le)

/-- The output conductance `∂i/∂vds` in the interior of saturation: `λ β (vgs - vth)² / 2`. -/
theorem hasDerivAt_mos1Channel_vds_sat {beta lambda vth vgs vds : ℝ} (h1 : vth < vgs)
    (h2 : vgs < vth + vds) :
    HasDerivAt (fun y => mos1Channel beta lambda vth vgs y) (lambda * beta * (vgs - vth) ^ 2 / 2)
      vds :=
  ((((((hasDerivAt_id' vds).const_mul lambda).const_add 1).const_mul (beta / 2)).mul_const
      ((vgs - vth) ^ 2)).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : vgs - vth < vds))
      fun _ hy => mos1Channel_of_sat h1.le (by linarith [mem_Ioi.1 hy]))

/-- The output conductance in the interior of the triode region:
`β (1 + λ vds) (vgs - vth - vds) + λ β vds (vgs - vth - vds/2)`, as in `MOS1load`. -/
theorem hasDerivAt_mos1Channel_vds_triode {beta lambda vth vgs vds : ℝ} (h1 : 0 < vds)
    (h2 : vth + vds < vgs) :
    HasDerivAt (fun y => mos1Channel beta lambda vth vgs y)
      (beta * (1 + lambda * vds) * (vgs - vth - vds) +
        lambda * beta * vds * (vgs - vth - vds / 2)) vds := by
  have h := ((((((hasDerivAt_id' vds).const_mul lambda).const_add 1).const_mul beta).mul
    (hasDerivAt_id' vds)).mul (((hasDerivAt_id' vds).div_const 2).const_sub (vgs - vth)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds h1 (by linarith : vds < vgs - vth))
      fun _ hy => mos1Channel_of_triode hy.1.le (by linarith [hy.2]))
  simp only [Pi.mul_apply]
  ring

/-- **Monotonicity in `vgs`** for `vds ≥ 0`, `β ≥ 0` and `1 + λ vds ≥ 0`. -/
theorem monotone_mos1Channel_vgs {beta lambda vth vds : ℝ} (hb : 0 ≤ beta) (hvds : 0 ≤ vds)
    (hl : 0 ≤ 1 + lambda * vds) : Monotone fun x => mos1Channel beta lambda vth x vds := by
  refine monotone_of_deriv_nonneg
    (fun x => (hasDerivAt_mos1Channel_vgs beta lambda vth vds x).differentiableAt) fun x => ?_
  rw [(hasDerivAt_mos1Channel_vgs beta lambda vth vds x).deriv, mos1Gm, abs_of_nonneg hvds]
  exact mul_nonneg (by positivity) (sub_nonneg.2 (max_le_max (by linarith) le_rfl))

/-- **Strict monotonicity in `vgs` in saturation** (`vth ≤ vgs ≤ vth + vds`), for `β > 0` and
`1 + λ vds > 0`. -/
theorem strictMonoOn_mos1Channel_sat {beta lambda vth vds : ℝ} (hb : 0 < beta)
    (hl : 0 < 1 + lambda * vds) :
    StrictMonoOn (fun x => mos1Channel beta lambda vth x vds) (Icc vth (vth + vds)) := by
  intro a ha b hb' hab
  simp only [mos1Channel_of_sat ha.1 ha.2, mos1Channel_of_sat hb'.1 hb'.2]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (by linarith [ha.1]) two_ne_zero)
    (by positivity)

end Cslib.Electrical.Device
