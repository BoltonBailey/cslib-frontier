/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests: step bands of the charge-pump PLL pilot)

import CslibFrontier.Algorithms.LinearAlgebra.StepBandCertificate
import CslibFrontierTests.PLLBanerjee

/-! # The PLL's frequency step, by step bands on the netlist realization

Row R5 of #9894 (milestone 1, "R5 by a step band"): the linear lock time of Banerjee's
second-order charge-pump PLL (`CslibFrontierTests.PLLBanerjee`; *PLL Performance, Simulation,
and Design*, 5th ed., TI SNAA106C, Chapter 38, Appendix A, pp. 342–343), certified by the
step-band checker of #9372 (`Cslib.LinearAlgebra.StepBandCert.check`) on the checked realization
of the netlist text `pll2Text`, rather than by the decay envelope of `pll2_R5`.

The input is the requested output frequency `IREF` (in hertz) and the output the VCO frequency
`f_VCO`, the probe `fv`. A step of `Δ` from lock moves `f_VCO` by `Δ` times the unit-step
response `pllStep` of the realization (`pll2_fv_eq`), so one band for the unit step gives the
response to every step.

## What is certified

At the nominal loop gain, for the circuit read from `pll2Text` (`pll2_step`, `pll2_R5_step`,
`pll2_fv_abs_le`):

| claim | certified | untrusted simulation |
|---|---|---|
| final value of `pllStep` | `1` (tendsto) | |
| peak of `pllStep` | in `[1.28, 1.3]` | `1.2882` at `46.6 µs` |
| `|f_VCO - Δ| ≤ 1 kHz` for `|Δ| ≤ 10 MHz` | from `200 µs` on | from `190 µs` |

So R5 (`500 µs`) holds at the nominal gain with a lock time of `200 µs`, against the `500 µs`
of the envelope in `pll2_R5`, and along the transient `|f_VCO| ≤ 1.3 |Δ|`: the VCO frequency,
and so the tuning voltage `f_VCO / KVCO`, overshoots the new frequency by at most `30 %` of the
step, in the direction of the step.

At the ends `κ = 0.6` and `κ = 1.4` of the loop-gain box, for the box model `boxSystem κ`
(`boxLo_R5`, `boxHi_R5`): `|f_VCO - Δ| ≤ 1 kHz` from `500 µs` on at `κ = 0.6` (numerically,
untrusted, from `465 µs`) and from `300 µs` on at `κ = 1.4` (numerically from `265 µs`). These
are two more points of the box, like the R4 and R6 checks `boxAt_R4_R6`; R5 with `500 µs` for
every `κ` of the box is not certified (`box_R5` gives `1 ms`).

## The certificates

An untrusted exact generator (Python `fractions`, `numpy` for a modal basis; not part of the
repository) built each certificate: a Lyapunov matrix `P = Wᵀ D W` from a real modal basis `W`
of the state matrix, with one weight per mode block, at the decay rate `α = 50 000 s⁻¹`
(nominal; slowest pole `-54 797 s⁻¹`), `19 000 s⁻¹` (`κ = 0.6`; `-20 457 s⁻¹`) and
`30 000 s⁻¹` (`κ = 1.4`; `-33 022 s⁻¹`), using integer-scaled Taylor steps
(`StepBandCert.rowsOkZ`) on compact grids of 87, 12 and 13 rows.

## Kernel cost

`decide +kernel` over integer-scaled Taylor steps (`StepBandCert.rowsOkZ`): the 87-row (86-step)
nominal band `pllStep_check` is checked in 6 `stepsOkZ` chunks (14 steps each plus the 16-step
tail), `boxLoStep_check` checks 12 rows (11 steps, `expTerms = 1`), and `boxHiStep_check` checks
13 rows (12 steps), bringing total file elaboration to ~14 s. A step costs little (`n = 3`); most
of the nominal grid's 86 steps are short ones around the peak, where the band must stay below
`1.3`.

`StepBand.settles` also asks the row whose interval ends at `Ts` to be within the tolerance, so
each grid was generated to settle from just before the claimed time (from `199 µs`, `499 µs` and
`299 µs`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PLLStepBand

open Set Filter Topology Matrix Mathlib.Tactic.Matrix
open Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.PLLBanerjee
open Cslib.ForMathlib.LTISystem (stepResponse stepResponse_smul)

/-! ### A step of the input, from the unit step -/

/-- **The output after a step `Δ` from rest is `Δ` times the unit-step response**, for a
single-input, single-output system without direct feedthrough. -/
theorem output_eq_mul_stepResponse {n : ℕ} {S : LTISystem (Fin n) (Fin 1) (Fin 1)}
    (hD : S.D = 0) {Δ : ℝ} {x : ℝ → Fin n → ℝ} (hx : S.IsSolutionOn (fun _ => ![Δ]) x (Ici 0))
    (h0 : x 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    (S.C *ᵥ x t) 0 = Δ * stepResponse S (realOfList 1 [1]) t 0 := by
  have h := congrFun (Cslib.ForMathlib.LTISystem.IsSolutionOn.output_eq_stepResponse hx h0 ht) 0
  have e : (![Δ] : Fin 1 → ℝ) = Δ • realOfList 1 [1] := by
    ext j; fin_cases j; simp [realOfList, ofList_apply]
  rw [hD, zero_mulVec, add_zero, e, stepResponse_smul] at h
  simpa using h

/-- **Settling after a step, from a step band.** If `c` certifies a band for the unit step of
`G`, and the band settles within `ε` of `1` from `Ts` on, then every
solution from rest after a step `|Δ| ≤ D` has `|C x t - Δ| ≤ D ε` for `t ≥ Ts`. -/
theorem abs_output_sub_le_of_settles {n : ℕ} {G : RatLTI n 1 1} {c : StepBandCert}
    {band : StepBand} (hG : G.check = true) (hc : c.check G [1] 0 band = true) {ε Ts : ℚ}
    (hs : band.settles 1 ε Ts = true) {Δ D : ℝ} (hΔ : |Δ| ≤ D) {x : ℝ → Fin n → ℝ}
    (hx : G.toSystem.IsSolutionOn (fun _ => ![Δ]) x (Ici 0)) (h0 : x 0 = 0) {t : ℝ}
    (ht : (Ts : ℝ) ≤ t) :
    |(G.toSystem.C *ᵥ x t) 0 - Δ| ≤ D * ε := by
  have hTs : (0 : ℝ) ≤ Ts := by
    simp only [StepBand.settles, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact_mod_cast hs.1.1
  have h1 := (StepBandCert.encloses hc).abs_sub_le_of_settles hs ht
  rw [output_eq_mul_stepResponse (G.toSystem_D hG) hx h0 (hTs.trans ht)]
  rw [show Δ * stepResponse G.toSystem (realOfList 1 [1]) t 0 - Δ =
    Δ * (stepResponse G.toSystem (realOfList 1 [1]) t 0 - 1) by ring, abs_mul]
  push_cast at h1
  exact mul_le_mul hΔ h1 (abs_nonneg _) ((abs_nonneg Δ).trans hΔ)

/-! ### The nominal loop, from netlist text -/

/-- The band of `pllStep`: 87 rows. -/
def pllStepBand : StepBand where
  rows := [
    ⟨0, (-106359/100000 : ℚ), (11047/10000 : ℚ)⟩,
    ⟨(3/1000000 : ℚ), (-87433/100000 : ℚ), (105771/100000 : ℚ)⟩,
    ⟨(3/500000 : ℚ), (-32283/50000 : ℚ), (26621/25000 : ℚ)⟩,
    ⟨(9/1000000 : ℚ), (-40127/100000 : ℚ), (27601/25000 : ℚ)⟩,
    ⟨(3/250000 : ℚ), (-3157/20000 : ℚ), (57973/50000 : ℚ)⟩,
    ⟨(3/200000 : ℚ), (3667/50000 : ℚ), (61001/50000 : ℚ)⟩,
    ⟨(9/500000 : ℚ), (14259/50000 : ℚ), (127833/100000 : ℚ)⟩,
    ⟨(21/1000000 : ℚ), (59777/100000 : ℚ), (58521/50000 : ℚ)⟩,
    ⟨(23/1000000 : ℚ), (69777/100000 : ℚ), (24307/20000 : ℚ)⟩,
    ⟨(1/40000 : ℚ), (4923/6250 : ℚ), (31363/25000 : ℚ)⟩,
    ⟨(27/1000000 : ℚ), (43377/50000 : ℚ), (128779/100000 : ℚ)⟩,
    ⟨(29/1000000 : ℚ), (102081/100000 : ℚ), (60527/50000 : ℚ)⟩,
    ⟨(3/100000 : ℚ), (52413/50000 : ℚ), (122801/100000 : ℚ)⟩,
    ⟨(31/1000000 : ℚ), (26841/25000 : ℚ), (3887/3125 : ℚ)⟩,
    ⟨(1/31250 : ℚ), (109701/100000 : ℚ), (125809/100000 : ℚ)⟩,
    ⟨(33/1000000 : ℚ), (55921/50000 : ℚ), (3177/2500 : ℚ)⟩,
    ⟨(17/500000 : ℚ), (56897/50000 : ℚ), (32051/25000 : ℚ)⟩,
    ⟨(7/200000 : ℚ), (23113/20000 : ℚ), (4037/3125 : ℚ)⟩,
    ⟨(9/250000 : ℚ), (59167/50000 : ℚ), (804/625 : ℚ)⟩,
    ⟨(23/625000 : ℚ), (59723/50000 : ℚ), (12929/10000 : ℚ)⟩,
    ⟨(47/1250000 : ℚ), (120457/100000 : ℚ), (64929/50000 : ℚ)⟩,
    ⟨(3/78125 : ℚ), (12241/10000 : ℚ), (2583/2000 : ℚ)⟩,
    ⟨(39/1000000 : ℚ), (30751/25000 : ℚ), (16189/12500 : ℚ)⟩,
    ⟨(99/2500000 : ℚ), (123547/100000 : ℚ), (16229/12500 : ℚ)⟩,
    ⟨(201/5000000 : ℚ), (124993/100000 : ℚ), (129043/100000 : ℚ)⟩,
    ⟨(203/5000000 : ℚ), (125279/100000 : ℚ), (64617/50000 : ℚ)⟩,
    ⟨(41/1000000 : ℚ), (25109/20000 : ℚ), (4044/3125 : ℚ)⟩,
    ⟨(207/5000000 : ℚ), (125791/100000 : ℚ), (32391/25000 : ℚ)⟩,
    ⟨(209/5000000 : ℚ), (126019/100000 : ℚ), (129703/100000 : ℚ)⟩,
    ⟨(211/5000000 : ℚ), (31557/25000 : ℚ), (5193/4000 : ℚ)⟩,
    ⟨(213/5000000 : ℚ), (6321/5000 : ℚ), (32483/25000 : ℚ)⟩,
    ⟨(43/1000000 : ℚ), (127419/100000 : ℚ), (129137/100000 : ℚ)⟩,
    ⟨(27/625000 : ℚ), (31873/25000 : ℚ), (32297/25000 : ℚ)⟩,
    ⟨(217/5000000 : ℚ), (3189/2500 : ℚ), (32309/25000 : ℚ)⟩,
    ⟨(109/2500000 : ℚ), (15953/12500 : ℚ), (808/625 : ℚ)⟩,
    ⟨(219/5000000 : ℚ), (31921/25000 : ℚ), (3233/2500 : ℚ)⟩,
    ⟨(11/250000 : ℚ), (6387/5000 : ℚ), (129357/100000 : ℚ)⟩,
    ⟨(221/5000000 : ℚ), (7987/6250 : ℚ), (129389/100000 : ℚ)⟩,
    ⟨(111/2500000 : ℚ), (799/625 : ℚ), (64709/50000 : ℚ)⟩,
    ⟨(223/5000000 : ℚ), (25577/20000 : ℚ), (32361/25000 : ℚ)⟩,
    ⟨(7/156250 : ℚ), (5117/4000 : ℚ), (64733/50000 : ℚ)⟩,
    ⟨(9/200000 : ℚ), (63981/50000 : ℚ), (32371/25000 : ℚ)⟩,
    ⟨(113/2500000 : ℚ), (31999/25000 : ℚ), (129499/100000 : ℚ)⟩,
    ⟨(227/5000000 : ℚ), (5121/4000 : ℚ), (129511/100000 : ℚ)⟩,
    ⟨(57/1250000 : ℚ), (32013/25000 : ℚ), (129519/100000 : ℚ)⟩,
    ⟨(229/5000000 : ℚ), (64037/50000 : ℚ), (32381/25000 : ℚ)⟩,
    ⟨(23/500000 : ℚ), (64047/50000 : ℚ), (64763/50000 : ℚ)⟩,
    ⟨(231/5000000 : ℚ), (12811/10000 : ℚ), (32381/25000 : ℚ)⟩,
    ⟨(29/625000 : ℚ), (64061/50000 : ℚ), (1619/1250 : ℚ)⟩,
    ⟨(233/5000000 : ℚ), (128131/100000 : ℚ), (129513/100000 : ℚ)⟩,
    ⟨(117/2500000 : ℚ), (64067/50000 : ℚ), (25901/20000 : ℚ)⟩,
    ⟨(47/1000000 : ℚ), (128133/100000 : ℚ), (64747/50000 : ℚ)⟩,
    ⟨(59/1250000 : ℚ), (12813/10000 : ℚ), (129481/100000 : ℚ)⟩,
    ⟨(237/5000000 : ℚ), (32031/25000 : ℚ), (16183/12500 : ℚ)⟩,
    ⟨(119/2500000 : ℚ), (25623/20000 : ℚ), (32361/25000 : ℚ)⟩,
    ⟨(239/5000000 : ℚ), (64051/50000 : ℚ), (64711/50000 : ℚ)⟩,
    ⟨(3/62500 : ℚ), (128087/100000 : ℚ), (129397/100000 : ℚ)⟩,
    ⟨(241/5000000 : ℚ), (128069/100000 : ℚ), (129369/100000 : ℚ)⟩,
    ⟨(121/2500000 : ℚ), (31847/25000 : ℚ), (8123/6250 : ℚ)⟩,
    ⟨(61/1250000 : ℚ), (63673/50000 : ℚ), (129887/100000 : ℚ)⟩,
    ⟨(123/2500000 : ℚ), (31823/25000 : ℚ), (25959/20000 : ℚ)⟩,
    ⟨(31/625000 : ℚ), (127229/100000 : ℚ), (129693/100000 : ℚ)⟩,
    ⟨(1/20000 : ℚ), (25431/20000 : ℚ), (64791/50000 : ℚ)⟩,
    ⟨(63/1250000 : ℚ), (3971/3125 : ℚ), (64731/50000 : ℚ)⟩,
    ⟨(127/2500000 : ℚ), (3159/2500 : ℚ), (32473/25000 : ℚ)⟩,
    ⟨(257/5000000 : ℚ), (25243/20000 : ℚ), (129667/100000 : ℚ)⟩,
    ⟨(13/250000 : ℚ), (2509/2000 : ℚ), (129951/100000 : ℚ)⟩,
    ⟨(33/625000 : ℚ), (62609/50000 : ℚ), (64791/50000 : ℚ)⟩,
    ⟨(67/1250000 : ℚ), (6219/5000 : ℚ), (64837/50000 : ℚ)⟩,
    ⟨(273/5000000 : ℚ), (124031/100000 : ℚ), (1033/800 : ℚ)⟩,
    ⟨(139/2500000 : ℚ), (30911/25000 : ℚ), (4017/3125 : ℚ)⟩,
    ⟨(283/5000000 : ℚ), (61611/50000 : ℚ), (127937/100000 : ℚ)⟩,
    ⟨(9/156250 : ℚ), (60103/50000 : ℚ), (8081/6250 : ℚ)⟩,
    ⟨(149/2500000 : ℚ), (58483/50000 : ℚ), (12959/10000 : ℚ)⟩,
    ⟨(313/5000000 : ℚ), (28407/25000 : ℚ), (128569/100000 : ℚ)⟩,
    ⟨(333/5000000 : ℚ), (104691/100000 : ℚ), (129981/100000 : ℚ)⟩,
    ⟨(373/5000000 : ℚ), (18939/20000 : ℚ), (31901/25000 : ℚ)⟩,
    ⟨(7/78125 : ℚ), (94241/100000 : ℚ), (28873/25000 : ℚ)⟩,
    ⟨(137/1250000 : ℚ), (97521/100000 : ℚ), (26309/25000 : ℚ)⟩,
    ⟨(81/625000 : ℚ), (49473/50000 : ℚ), (10157/10000 : ℚ)⟩,
    ⟨(187/1250000 : ℚ), (3983/4000 : ℚ), (100441/100000 : ℚ)⟩,
    ⟨(53/312500 : ℚ), (19951/20000 : ℚ), (100219/100000 : ℚ)⟩,
    ⟨(199/1000000 : ℚ), (9999/10000 : ℚ), 1⟩,
    ⟨(201/1000000 : ℚ), (9999/10000 : ℚ), (100003/100000 : ℚ)⟩,
    ⟨(51/250000 : ℚ), (9999/10000 : ℚ), (20001/20000 : ℚ)⟩,
    ⟨(13/62500 : ℚ), (99991/100000 : ℚ), (50003/50000 : ℚ)⟩,
    ⟨(213/1000000 : ℚ), (99991/100000 : ℚ), (100009/100000 : ℚ)⟩
  ]

private def pllStepZ : StepBandCert.IntData where
  A := [
    [0, 0, -1471015575000],
    [0, -22203125000000, 22203125000000],
    [6628024200000000, 138731250000000, -138731250000000]
  ]
  a := 961063509
  P := [
    [584392852255118595194880, 18004858893746084773888, -4755214575234023686144],
    [18004858893746084773888, 581139171540693265995, -134042233769083001961],
    [-4755214575234023686144, -134042233769083001961, 47296776151994355846]
  ]
  p := 536870912

private def pllStepPts : List StepBandCert.GridPointZ := [
    ⟨[0, -1, -1], 60000000, 0, (5672459/8 : ℚ)⟩,
    ⟨[21744925, -4799190019, -4606357913],
      288230376151711744, (5809/70368744177664 : ℚ), (9764661/16 : ℚ)⟩,
    ⟨[41864037, -4771032060, -4120408914],
      288230376151711744, (9245/70368744177664 : ℚ), (4202261/8 : ℚ)⟩,
    ⟨[59341022, -4706168671, -3473611672],
      288230376151711744, (7317/35184372088832 : ℚ), (7233839/16 : ℚ)⟩,
    ⟨[73660708, -4599580706, -2758049244],
      288230376151711744, (19671/70368744177664 : ℚ), (6226223/16 : ℚ)⟩,
    ⟨[84664337, -4451771809, -2038048901], 288230376151711744, (11421/35184372088832 : ℚ), 334935⟩,
    ⟨[92437237, -4266763010, -1356550805],
      288230376151711744, (25889/70368744177664 : ℚ), (1153125/4 : ℚ)⟩,
    ⟨[97222898, -4050606263, -740275477],
      288230376151711744, (27557/70368744177664 : ℚ), (3970015/16 : ℚ)⟩,
    ⟨[98917896, -3892642741, -373288592],
      288230376151711744, (3567/8796093022208 : ℚ), (1796109/8 : ℚ)⟩,
    ⟨[99546899, -3726094688, -44045522],
      288230376151711744, (33657/70368744177664 : ℚ), (1625187/8 : ℚ)⟩,
    ⟨[99226828, -3553074491, 246753041],
      288230376151711744, (33683/70368744177664 : ℚ), (735265/4 : ℚ)⟩,
    ⟨[98075052, -3375605561, 499469984],
      288230376151711744, (37345/70368744177664 : ℚ), (2661181/16 : ℚ)⟩,
    ⟨[97223356, -3285801173, 611889067],
      288230376151711744, (21329/35184372088832 : ℚ), (1265697/8 : ℚ)⟩,
    ⟨[96206529, -3195584237, 715279311], 288230376151711744, (22223/35184372088832 : ℚ), 150496⟩,
    ⟨[95038211, -3105167691, 809879618],
      288230376151711744, (47463/70368744177664 : ℚ), (572625/4 : ℚ)⟩,
    ⟨[93731656, -3014753841, 895955230],
      288230376151711744, (25701/35184372088832 : ℚ), (2178791/16 : ℚ)⟩,
    ⟨[92299695, -2924534060, 973793033],
      288230376151711744, (56965/70368744177664 : ℚ), (1036265/8 : ℚ)⟩,
    ⟨[90754705, -2834688591, 1043697316],
      288230376151711744, (15249/17592186044416 : ℚ), (492863/4 : ℚ)⟩,
    ⟨[89108589, -2745386449, 1105985938],
      288230376151711744, (32879/35184372088832 : ℚ), (1875303/16 : ℚ)⟩,
    ⟨[87726567, -2674442331, 1150553724],
      288230376151711744, (8403/8796093022208 : ℚ), (1801771/16 : ℚ)⟩,
    ⟨[86292740, -2604022754, 1190628602],
      288230376151711744, (72069/70368744177664 : ℚ), (1731123/16 : ℚ)⟩,
    ⟨[84812505, -2534198799, 1226383866],
      288230376151711744, (38597/35184372088832 : ℚ), (415811/4 : ℚ)⟩,
    ⟨[83674998, -2482261937, 1250470489],
      288230376151711744, (40221/35184372088832 : ℚ), (201761/2 : ℚ)⟩,
    ⟨[82516413, -2430724122, 1272299218],
      288230376151711744, (21103/17592186044416 : ℚ), (1566385/16 : ℚ)⟩,
    ⟨[81338790, -2379610435, 1291943784],
      288230376151711744, (86145/70368744177664 : ℚ), (1520091/16 : ℚ)⟩,
    ⟨[80544108, -2345782039, 1303863066],
      288230376151711744, (43369/35184372088832 : ℚ), (1489991/16 : ℚ)⟩,
    ⟨[79742410, -2312159411, 1314866014],
      288230376151711744, (87087/70368744177664 : ℚ), (1460487/16 : ℚ)⟩,
    ⟨[78934251, -2278748988, 1324974258], 288230376151711744, (92483/70368744177664 : ℚ), 89473⟩,
    ⟨[78120171, -2245556949, 1334209330],
      288230376151711744, (2965/2199023255552 : ℚ), (1403221/16 : ℚ)⟩,
    ⟨[77300699, -2212589218, 1342592644],
      288230376151711744, (47927/35184372088832 : ℚ), (1375435/16 : ℚ)⟩,
    ⟨[76476350, -2179851468, 1350145489],
      288230376151711744, (50351/35184372088832 : ℚ), (168525/2 : ℚ)⟩,
    ⟨[75647625, -2147349126, 1356889009], 288230376151711744, (103249/70368744177664 : ℚ), 82594⟩,
    ⟨[75231775, -2131187862, 1359963837],
      288230376151711744, (6593/4398046511104 : ℚ), (654177/8 : ℚ)⟩,
    ⟨[74815014, -2115087374, 1362844191],
      288230376151711744, (108439/70368744177664 : ℚ), (161917/2 : ℚ)⟩,
    ⟨[74397400, -2099048273, 1365532669],
      288230376151711744, (28369/17592186044416 : ℚ), (1282447/16 : ℚ)⟩,
    ⟨[73978992, -2083071154, 1368031856],
      288230376151711744, (59397/35184372088832 : ℚ), (1269687/16 : ℚ)⟩,
    ⟨[73559848, -2067156598, 1370344327],
      288230376151711744, (119361/70368744177664 : ℚ), (1257053/16 : ℚ)⟩,
    ⟨[73140024, -2051305172, 1372472645],
      288230376151711744, (62043/35184372088832 : ℚ), (1244545/16 : ℚ)⟩,
    ⟨[72719577, -2035517428, 1374419359],
      288230376151711744, (126881/70368744177664 : ℚ), (616081/8 : ℚ)⟩,
    ⟨[72298561, -2019793903, 1376187009],
      288230376151711744, (130133/70368744177664 : ℚ), (609951/8 : ℚ)⟩,
    ⟨[71877031, -2004135121, 1377778119],
      288230376151711744, (66517/35184372088832 : ℚ), (1207763/16 : ℚ)⟩,
    ⟨[71455041, -1988541592, 1379195201],
      288230376151711744, (33559/17592186044416 : ℚ), (597873/8 : ℚ)⟩,
    ⟨[71032643, -1973013811, 1380440754],
      288230376151711744, (138833/70368744177664 : ℚ), (147981/2 : ℚ)⟩,
    ⟨[70609890, -1957552260, 1381517262],
      288230376151711744, (139303/70368744177664 : ℚ), (1172069/16 : ℚ)⟩,
    ⟨[70186833, -1942157407, 1382427197],
      288230376151711744, (17475/8796093022208 : ℚ), (580203/8 : ℚ)⟩,
    ⟨[69763523, -1926829708, 1383173016],
      288230376151711744, (35805/17592186044416 : ℚ), (287215/4 : ℚ)⟩,
    ⟨[69340009, -1911569603, 1383757162],
      288230376151711744, (36315/17592186044416 : ℚ), (1137429/16 : ℚ)⟩,
    ⟨[68916341, -1896377521, 1384182063],
      288230376151711744, (147411/70368744177664 : ℚ), (1126111/16 : ℚ)⟩,
    ⟨[68492567, -1881253876, 1384450132],
      288230376151711744, (74921/35184372088832 : ℚ), (557453/8 : ℚ)⟩,
    ⟨[68068734, -1866199071, 1384563768],
      288230376151711744, (19361/8796093022208 : ℚ), (1103813/16 : ℚ)⟩,
    ⟨[67644890, -1851213494, 1384525352],
      288230376151711744, (155257/70368744177664 : ℚ), (546415/8 : ℚ)⟩,
    ⟨[67221081, -1836297522, 1384337253],
      288230376151711744, (39661/17592186044416 : ℚ), (270489/4 : ℚ)⟩,
    ⟨[66797352, -1821451519, 1384001823],
      288230376151711744, (79865/35184372088832 : ℚ), (535595/8 : ℚ)⟩,
    ⟨[66373748, -1806675836, 1383521398],
      288230376151711744, (161511/70368744177664 : ℚ), (265133/4 : ℚ)⟩,
    ⟨[65950313, -1791970811, 1382898299],
      288230376151711744, (163883/70368744177664 : ℚ), (1049979/16 : ℚ)⟩,
    ⟨[65527090, -1777336772, 1382134829],
      288230376151711744, (5155/2199023255552 : ℚ), (259883/4 : ℚ)⟩,
    ⟨[65104122, -1762774033, 1381233276],
      288230376151711744, (82509/35184372088832 : ℚ), (257297/4 : ℚ)⟩,
    ⟨[64681451, -1748282896, 1380195912],
      288230376151711744, (83529/35184372088832 : ℚ), (254737/4 : ℚ)⟩,
    ⟨[64259118, -1733863653, 1379024991],
      288230376151711744, (168249/70368744177664 : ℚ), (1008809/16 : ℚ)⟩,
    ⟨[63415627, -1705241951, 1376291416],
      288230376151711744, (173193/70368744177664 : ℚ), (988833/16 : ℚ)⟩,
    ⟨[62573966, -1676911022, 1373050252],
      288230376151711744, (88491/35184372088832 : ℚ), (969253/16 : ℚ)⟩,
    ⟨[61734441, -1648872780, 1369318929],
      288230376151711744, (180969/70368744177664 : ℚ), (237515/4 : ℚ)⟩,
    ⟨[60897346, -1621128962, 1365114604], 288230376151711744, (183243/70368744177664 : ℚ), 58203⟩,
    ⟨[60062965, -1593681133, 1360454151],
      288230376151711744, (23427/8796093022208 : ℚ), (114101/2 : ℚ)⟩,
    ⟨[59231573, -1566530689, 1355354162],
      288230376151711744, (188383/70368744177664 : ℚ), (894733/16 : ℚ)⟩,
    ⟨[57990664, -1526365272, 1346915653],
      288230376151711744, (188417/70368744177664 : ℚ), (434145/8 : ℚ)⟩,
    ⟨[56757921, -1486875195, 1337578667],
      288230376151711744, (191849/70368744177664 : ℚ), (210657/4 : ℚ)⟩,
    ⟨[55128345, -1435276860, 1323822059],
      288230376151711744, (48839/17592186044416 : ℚ), (202397/4 : ℚ)⟩,
    ⟨[53516473, -1384888223, 1308681270],
      288230376151711744, (191/68719476736 : ℚ), (194461/4 : ℚ)⟩,
    ⟨[51528990, -1323606601, 1287984316],
      288230376151711744, (98085/35184372088832 : ℚ), (184977/4 : ℚ)⟩,
    ⟨[49574565, -1264217849, 1265520194],
      288230376151711744, (389/137438953472 : ℚ), (351911/8 : ℚ)⟩,
    ⟨[47655746, -1206716733, 1241493153],
      288230376151711744, (51053/17592186044416 : ℚ), (83687/2 : ℚ)⟩,
    ⟨[45774775, -1151093602, 1216096355],
      288230376151711744, (51481/17592186044416 : ℚ), (636845/16 : ℚ)⟩,
    ⟨[42133930, -1045422707, 1161911648],
      288230376151711744, (103641/35184372088832 : ℚ), (576241/16 : ℚ)⟩,
    ⟨[36996959, -900544072, 1074573425],
      288230376151711744, (105615/35184372088832 : ℚ), (495975/16 : ℚ)⟩,
    ⟨[30789898, -731647473, 952532709],
      288230376151711744, (53409/17592186044416 : ℚ), (203035/8 : ℚ)⟩,
    ⟨[20611997, -468545441, 713070106],
      288230376151711744, (218519/70368744177664 : ℚ), (272197/16 : ℚ)⟩,
    ⟨[8604329, -181145228, 358140162],
      288230376151711744, (224727/70368744177664 : ℚ), (128579/16 : ℚ)⟩,
    ⟨[2018096, -37988524, 109453873], 288230376151711744, (253089/70368744177664 : ℚ), 2957⟩,
    ⟨[256101, -3827284, 23017503], 288230376151711744, (263435/70368744177664 : ℚ), (17435/16 : ℚ)⟩,
    ⟨[-36792, 840995, 1743939], 288230376151711744, (133731/35184372088832 : ℚ), (6463/16 : ℚ)⟩,
    ⟨[-29464, 406240, -995888], 288230376151711744, (135125/35184372088832 : ℚ), 152⟩,
    ⟨[-119, -92383, -246605], 288230376151711744, (143393/35184372088832 : ℚ), 38⟩,
    ⟨[572, -98402, -205728], 288230376151711744, (145309/35184372088832 : ℚ), (555/16 : ℚ)⟩,
    ⟨[1390, -103714, -151818], 288230376151711744, (295763/70368744177664 : ℚ), (121/4 : ℚ)⟩,
    ⟨[2132, -105219, -93006], 288230376151711744, (148689/35184372088832 : ℚ), (101/4 : ℚ)⟩,
    ⟨[2622, -100668, -38273], 288230376151711744, (297501/70368744177664 : ℚ), 0⟩
  ]

/-- The certificate of `pllStepBand`. -/
def pllStepCert : StepBandCert where
  decay := {
    α := 50000, lo := 4043309056, hi := 1099511627776000
    γ := (5677927/8 : ℚ), β := 715520
    P := [[1088516511498240, 33536663081024, (-8857277362112)], [33536663081024,
        (581139171540693265995/536870912 : ℚ), (-134042233769083001961/536870912 : ℚ)],
        [(-8857277362112), (-134042233769083001961/536870912 : ℚ),
        (23648388075997177923/268435456 : ℚ)]]
    decayW := ⟨[[1], [(2774424453594815013129145037/87646556625068562236697477120 : ℚ), 1],
        [(-17589957320266812128450281567/2147340637314179774799088189440 : ℚ),
        (150793414401353460093998510182863151353825161326170038
        / 349215128605458948488982150714773876960113394587178959 : ℚ), 1]],
        [(386213061499904000000/29 : ℚ),
        (182625258581936439898574849225838379532712361965233894375
        / 360512871595948926197409811705822061789184 : ℚ), ((24386938048774 * 10 ^ 60
        + 809095388210259896389171937431352230100988432066932270421875)
        / 418489831648683111280894797334736837494088986105880873271296 : ℚ)]⟩
    loW := ⟨[[1], [(524010360641/17008007315456 : ℚ), 1], [(-138394958783/17008007315456 : ℚ),
        (808679244877217872452943577/1573054510319498651093887845 : ℚ), 1]], [1088512468189184,
        (1573054510319498651093887845/34832398982053888 : ℚ),
        (39384221425765631491772711833758937279908319/844527209580942652195545364970864640 : ℚ)]⟩
    hiW := ⟨[[1], [(-524010360641/171798691840 : ℚ), 1], [(138394958783/171798691840 : ℚ),
        (18297650857905393867427/668496624469178477574786 : ℚ), 1]], [10995116277760,
        (334248312234589238787393/335544320 : ℚ),
        (195875265263769957232078614729411711899710808195/179448196223844682573173454012416 : ℚ)]⟩
    outputW := ⟨[[1], [(524010360641/17008070492160 : ℚ), 1], [(-138394958783/17008070492160 : ℚ),
        (3211821814/6807875477 : ℚ), 1]], [772564661322708418560,
        (18562608060257751219469714247/531502202880 : ℚ),
        (20097944047009248009885/55834574848 : ℚ)]⟩
    inputW := ⟨[[1]], [(2144558848/300125 : ℚ)]⟩ }
  xinf := [0, (1/60000000 : ℚ), (1/60000000 : ℚ)]
  g := (452292913245/536870912 : ℚ)
  order := 10
  expTerms := 24
  points := pllStepPts.map StepBandCert.GridPointZ.toGridPoint

private def stepsOkZ (c : StepBandCert) {n m p : ℕ} (G : RatLTI n m p) (v : List ℚ) (o : Fin p)
    (z : StepBandCert.IntData) : ℕ → List BandRow → List StepBandCert.GridPointZ → Bool
  | 0, _, _ => true
  | k + 1, b :: b' :: bs, q :: q' :: qs =>
    c.stepOkZ G v o z b b' q q' && stepsOkZ c G v o z k (b' :: bs) (q' :: qs)
  | _ + 1, _, _ => false

private theorem rowsOkZ_of_stepsOkZ (c : StepBandCert) {n m p : ℕ} (G : RatLTI n m p) (v : List ℚ)
    (o : Fin p) (z : StepBandCert.IntData) : ∀ (k : ℕ) (rows : List BandRow)
    (pts : List StepBandCert.GridPointZ),
    stepsOkZ c G v o z k rows pts = true →
      c.rowsOkZ G v o z (rows.drop k) (pts.drop k) = true → c.rowsOkZ G v o z rows pts = true
  | 0, _, _, _, hr => by simpa using hr
  | k + 1, b :: b' :: bs, q :: q' :: qs, hs, hr => by
    simp only [stepsOkZ, Bool.and_eq_true] at hs
    simp only [StepBandCert.rowsOkZ, hs.1, Bool.true_and]
    exact rowsOkZ_of_stepsOkZ c G v o z k _ _ hs.2 (by simpa using hr)
  | _ + 1, [], _, hs, _ | _ + 1, [_], _, hs, _ | _ + 1, _ :: _ :: _, [], hs, _
  | _ + 1, _ :: _ :: _, [_], hs, _ => by simp [stepsOkZ] at hs

private theorem check_of_rowsOkZ {n m p : ℕ} {c : StepBandCert} {G : RatLTI n m p} {v : List ℚ}
    {o : Fin p} {band : StepBand} {z : StepBandCert.IntData} {pts : List StepBandCert.GridPointZ}
    (hpts : c.points = pts.map StepBandCert.GridPointZ.toGridPoint)
    (hhead : c.decay.check G = true ∧
      sumIsZero n (rowsMulVec n n G.A c.xinf) (rowsMulVec n m G.B v) = true ∧
      decide (0 ≤ c.g) = true ∧ decide (c.decay.γ ≤ c.g ^ 2) = true ∧
      c.headOk n band.rows c.points = true ∧ z.ok c G = true)
    (hrows : c.rowsOkZ G v o z band.rows pts = true) :
    c.check G v o band = true := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, hz⟩ := hhead
  rw [StepBandCert.check_eq, h₁, h₂, h₃, h₄, h₅, hpts]
  simpa only [Bool.true_and] using StepBandCert.rowsOk_of_rowsOkZ hz band.rows pts hrows

private theorem pllStep_steps1 :
    stepsOkZ pllStepCert pllLTI [1] 0 pllStepZ 14 pllStepBand.rows pllStepPts = true := by
  decide +kernel

private theorem pllStep_steps2 :
    stepsOkZ pllStepCert pllLTI [1] 0 pllStepZ 14 (pllStepBand.rows.drop 14)
      (pllStepPts.drop 14) = true := by
  decide +kernel

private theorem pllStep_steps3 :
    stepsOkZ pllStepCert pllLTI [1] 0 pllStepZ 14 (pllStepBand.rows.drop 28)
      (pllStepPts.drop 28) = true := by
  decide +kernel

private theorem pllStep_steps4 :
    stepsOkZ pllStepCert pllLTI [1] 0 pllStepZ 14 (pllStepBand.rows.drop 42)
      (pllStepPts.drop 42) = true := by
  decide +kernel

private theorem pllStep_steps5 :
    stepsOkZ pllStepCert pllLTI [1] 0 pllStepZ 14 (pllStepBand.rows.drop 56)
      (pllStepPts.drop 56) = true := by
  decide +kernel

private theorem pllStep_steps6 :
    pllStepCert.rowsOkZ pllLTI [1] 0 pllStepZ (pllStepBand.rows.drop 70)
      (pllStepPts.drop 70) = true := by
  decide +kernel

/-- **The band `pllStepBand` is accepted** for the unit step of `pllLTI` at its probe `fv`. -/
theorem pllStep_check : pllStepCert.check pllLTI [1] 0 pllStepBand = true :=
  check_of_rowsOkZ rfl (by decide +kernel)
    (rowsOkZ_of_stepsOkZ _ _ _ _ _ 14 _ _ pllStep_steps1 (by simpa using (rowsOkZ_of_stepsOkZ _ _
      _ _ _ 14 _ _ pllStep_steps2 (by simpa using (rowsOkZ_of_stepsOkZ _ _ _ _ _ 14 _ _
      pllStep_steps3 (by simpa using (rowsOkZ_of_stepsOkZ _ _ _ _ _ 14 _ _ pllStep_steps4 (by
      simpa using (rowsOkZ_of_stepsOkZ _ _ _ _ _ 14 _ _ pllStep_steps5 (by simpa using
      pllStep_steps6))))))))))

/-- The final value of the certificate is `1`: a step of the requested frequency moves the VCO
frequency by the same amount. -/
theorem pllStep_yinf : pllStepCert.yinf pllLTI 0 = 1 := by decide +kernel

/-- The band claims: `|y| ≤ 1.3` throughout, a row with `y ≥ 1.28`, and `|y - 1| ≤ 10⁻⁴` from
`200 µs` on. -/
theorem pllStepBand_claims :
    pllStepBand.settles 0 (13 / 10) 0 = true ∧
      (∃ r ∈ pllStepBand.rows, 128 / 100 ≤ r.lo) ∧
      pllStepBand.settles 1 (1 / 10000) (1 / 5000) = true := by
  decide +kernel

/-- The unit-step response of the checked realization of `pll2Text`, from `IREF` to the VCO
frequency `f_VCO` (both in hertz). -/
noncomputable def pllStep (t : ℝ) : ℝ :=
  stepResponse (pll2Parsed.netlist.sparseRealization pll2Cert.dec pll2Cert.real pll2Parsed.probes)
    (realOfList 1 [1]) t 0

/-- `pllStep` through the rational model `pllLTI`. -/
theorem pllStep_eq (t : ℝ) : pllStep t = stepResponse pllLTI.toSystem (realOfList 1 [1]) t 0 := by
  rw [pllStep, pll2_realization]
  rfl

/-- **The certified step response of the PLL** read from `pll2Text`. The band `pllStepBand`
encloses the unit-step response from `IREF` to `f_VCO` on `[0, ∞)`; the response tends to `1`;
it stays within `±1.3`, reaches at least `1.28` (so its overshoot is between `28 %` and `30 %`),
and stays within `10⁻⁴` of `1` from `200 µs` on. -/
theorem pll2_step :
    (∀ t, 0 ≤ t → pllStepBand.lo t ≤ pllStep t ∧ pllStep t ≤ pllStepBand.hi t) ∧
      Tendsto pllStep atTop (𝓝 1) ∧
      (∀ t, 0 ≤ t → |pllStep t| ≤ 13 / 10) ∧
      (∃ t, 0 ≤ t ∧ 128 / 100 ≤ pllStep t) ∧
      (∀ t, 1 / 5000 ≤ t → |pllStep t - 1| ≤ 1 / 10000) := by
  have he := StepBandCert.encloses pllStep_check
  have hy : pllStep = fun t => stepResponse pllLTI.toSystem (realOfList 1 [1]) t 0 :=
    funext pllStep_eq
  obtain ⟨h₁, h₂, h₃⟩ := pllStepBand_claims
  rw [hy]
  refine ⟨fun t ht => he.lo_le_and_le_hi ht, ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · simpa [pllStep_yinf] using StepBandCert.tendsto_stepResponse pllStep_check
  · simpa using he.abs_sub_le_of_settles h₁ (by push_cast; exact ht)
  · obtain ⟨r, hr, hlo⟩ := h₂
    have hmem := he.mem_rows r hr
    have hlo' : ((128 / 100 : ℚ) : ℝ) ≤ r.lo := by exact_mod_cast hlo
    push_cast at hlo'
    exact ⟨r.t, hmem.1, hlo'.trans hmem.2.1⟩
  · simpa using he.abs_sub_le_of_settles h₃ (by push_cast; exact ht)

/-- **The VCO frequency after a step is the step times `pllStep`.** For every trajectory of the
closed loop read from `pll2Text` that starts locked (its differential state is that of the
operating point) and whose requested output frequency `IREF` steps by `Δ` at time `0`, the VCO
frequency `f_VCO`, the potential of the probed node `fv` (`φ t 3`), is `Δ pllStep t` for
`t ≥ 0`. Frequencies are deviations from the frequency before the step. -/
theorem pll2_fv_eq {Δ : ℝ} {φ : ℝ → Fin 4 → ℝ} {i : ℝ → Fin 8 → ℝ}
    (h : pll2Parsed.netlist.IsTrajectoryOn (fun _ => ![Δ]) φ i (Ici 0))
    (h₀ : realOfSparse pll2Cert.dec.k pll2Parsed.netlist.size pll2Cert.dec.Uᵢ *ᵥ
      (Fin.append (φ 0) (i 0) - realOfList pll2Parsed.netlist.size pll2Cert.z₀) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    φ t 3 = Δ * pllStep t := by
  obtain ⟨hc, hd, he, hz⟩ := pll2_checks
  have hsol := ((Netlist.isTrajectoryOn_iff_sparseRealization hc hd he hz pll2Parsed.probes
    (uniqueDiffOn_Ici 0)).1 h).2
  have hout := congrFun (h.probe_sub_eq_sparse hc hd he hz pll2Parsed.probes
    (uniqueDiffOn_Ici 0) (show t ∈ Ici (0 : ℝ) from ht)) 0
  rw [Pi.add_apply] at hout
  rw [pll2_realization] at hsol hout
  have hD0 : pllLTI.toSystem.D = 0 := pllLTI.toSystem_D (by decide +kernel)
  have key := output_eq_mul_stepResponse hD0 hsol h₀ ht
  rw [hD0, zero_mulVec, Pi.zero_apply, add_zero] at hout
  refine Eq.trans ?_ ((hout.trans key).trans (by rw [pllStep_eq]))
  simp [pll2Parsed, pll2Cert, Probe.eval, potential, realOfList, Netlist.size]

/-- **#9894 R5 at the nominal gain, by a step band: a lock time of `200 µs`.** For every
trajectory of the closed loop read from `pll2Text` that starts locked and whose requested output
frequency steps by `|Δ| ≤ 10 MHz`, the VCO frequency is within `1 kHz` of the new frequency
from `200 µs` on (R5 asks for `500 µs`). -/
theorem pll2_R5_step {Δ : ℝ} (hΔ : |Δ| ≤ 10 ^ 7) {φ : ℝ → Fin 4 → ℝ} {i : ℝ → Fin 8 → ℝ}
    (h : pll2Parsed.netlist.IsTrajectoryOn (fun _ => ![Δ]) φ i (Ici 0))
    (h₀ : realOfSparse pll2Cert.dec.k pll2Parsed.netlist.size pll2Cert.dec.Uᵢ *ᵥ
      (Fin.append (φ 0) (i 0) - realOfList pll2Parsed.netlist.size pll2Cert.z₀) = 0)
    {t : ℝ} (ht : 1 / 5000 ≤ t) :
    |φ t 3 - Δ| ≤ 1000 := by
  rw [pll2_fv_eq h h₀ (le_trans (by norm_num) ht),
    show Δ * pllStep t - Δ = Δ * (pllStep t - 1) by ring, abs_mul]
  calc |Δ| * |pllStep t - 1| ≤ 10 ^ 7 * (1 / 10000) :=
        mul_le_mul hΔ (pll2_step.2.2.2.2 t ht) (abs_nonneg _) (by norm_num)
    _ = 1000 := by norm_num

/-- **The VCO frequency excursion along a step.** For every trajectory of the closed loop read
from `pll2Text` that starts locked and whose requested output frequency steps by `Δ`,
`|f_VCO (t)| ≤ 1.3 |Δ|` for all `t ≥ 0`. Frequencies are deviations from the frequency before
the step, so the VCO frequency, and the tuning voltage `f_VCO / KVCO`, overshoot the new value by
at most `30 %` of the step, in the direction of the step; this is not a bound of `0.3 |Δ|` on the
tracking error `|f_VCO - Δ|`, which is `|Δ|` at `t = 0`. -/
theorem pll2_fv_abs_le {Δ : ℝ} {φ : ℝ → Fin 4 → ℝ} {i : ℝ → Fin 8 → ℝ}
    (h : pll2Parsed.netlist.IsTrajectoryOn (fun _ => ![Δ]) φ i (Ici 0))
    (h₀ : realOfSparse pll2Cert.dec.k pll2Parsed.netlist.size pll2Cert.dec.Uᵢ *ᵥ
      (Fin.append (φ 0) (i 0) - realOfList pll2Parsed.netlist.size pll2Cert.z₀) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    |φ t 3| ≤ 13 / 10 * |Δ| := by
  rw [pll2_fv_eq h h₀ ht, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (pll2_step.2.2.1 t ht) (abs_nonneg _)

/-! ### The ends of the loop-gain box -/

/-- The band of `boxLoStep`: 12 rows. -/
def boxLoStepBand : StepBand where
  rows := [
    ⟨0, (-2), 2⟩,
    ⟨(11/500000 : ℚ), (-1), 3⟩,
    ⟨(47/1000000 : ℚ), (-1), 4⟩,
    ⟨(77/1000000 : ℚ), (-2), 4⟩,
    ⟨(117/1000000 : ℚ), (-3), 5⟩,
    ⟨(177/1000000 : ℚ), (-3), 5⟩,
    ⟨(237/1000000 : ℚ), (-2), 4⟩,
    ⟨(287/1000000 : ℚ), (-3), 5⟩,
    ⟨(347/1000000 : ℚ), (-2), 4⟩,
    ⟨(397/1000000 : ℚ), (-3), 5⟩,
    ⟨(457/1000000 : ℚ), (-2), 4⟩,
    ⟨(499/1000000 : ℚ), (9999/10000 : ℚ), (10001/10000 : ℚ)⟩
  ]

private def boxLoStepZ : StepBandCert.IntData where
  A := [
    [0, 0, -1471015575000],
    [0, -22203125000000, 22203125000000],
    [3976814520000000, 138731250000000, -138731250000000]
  ]
  a := 961063509
  P := [
    [2983355025552898363752448, 110965906614426022182912, -51787317588371930349568],
    [110965906614426022182912, 5537875739023939631040, -1833117871699076589816],
    [-51787317588371930349568, -1833117871699076589816, 1455053207577429004153]
  ]
  p := 17179869184

private def boxLoStepPts : List StepBandCert.GridPointZ := [
    ⟨[0, -1, -1], 60000000, 0, 112741⟩,
    ⟨[120583658, -4263417591, -1889208199],
      288230376151711744, (114477/70368744177664 : ℚ), 112741⟩,
    ⟨[132183357, -2468071719, 883121651], 288230376151711744, (84595/35184372088832 : ℚ), 112741⟩,
    ⟨[68772483, -527341172, 1513071839], 288230376151711744, (6623/2199023255552 : ℚ), 112741⟩,
    ⟨[1060417, 414185759, 612687438], 288230376151711744, (76847/17592186044416 : ℚ), 112741⟩,
    ⟨[-9884409, 133482961, -136943085], 288230376151711744, (42659/8796093022208 : ℚ), 112741⟩,
    ⟨[250526, -40182776, -47885196], 288230376151711744, (472811/70368744177664 : ℚ), 112741⟩,
    ⟨[1033680, -15987669, 11490553], 288230376151711744, (501627/70368744177664 : ℚ), 112741⟩,
    ⟨[20450, 3590955, 5679129], 288230376151711744, (630617/70368744177664 : ℚ), 112741⟩,
    ⟨[-105523, 1847463, -872248], 288230376151711744, (329139/35184372088832 : ℚ), 112741⟩,
    ⟨[-7054, -301460, -652109], 288230376151711744, (47815/4398046511104 : ℚ), 112741⟩,
    ⟨[10842, -255184, -1558], 288230376151711744, (767669/70368744177664 : ℚ), 0⟩
  ]

/-- The certificate of `boxLoStepBand`. -/
def boxLoStepCert : StepBandCert where
  decay := {
    α := 19000, lo := 31406948352, hi := 175921860444160
    γ := (14396527/128 : ℚ), β := 114144
    P := [[173654117711872, 6459065865168, (-3014418621802)], [6459065865168,
        (86529308422249056735/268435456 : ℚ), (-229139733962384573727/2147483648 : ℚ)],
        [(-3014418621802), (-229139733962384573727/2147483648 : ℚ),
        (1455053207577429004153/17179869184 : ℚ)]]
    decayW := ⟨[[1], [(24458208422725389180294922177/575011681538988344302012203008 : ℚ), 1],
        [(-6811703846133287823961860072951/225404579163283430966388783579136 : ℚ),
        ((-105270369912850303750605574074645315187323213735599642569)
        / 1794595549152501219195677961568846091014926561177101681272 : ℚ), 1]],
        [(532093631513997056000/29 : ℚ),
        (4005793636501118792847495449930460024586889645484601967125
        / 15767808076371482450926774834007349766651904 : ℚ), ((150626352121140345883 * 10 ^ 60
        + 722976117565142487908144679415046875804178235934841113557875) / (843032 * 10 ^ 60
        + 880501563637051858591975046432711966299948152576498577965056) : ℚ)]⟩
    loW := ⟨[[1], [(403691616573/10851419422720 : ℚ), 1], [(-1507209310901/86811355381760 : ℚ),
        (839577017673776908198547/7817095716183135261801832 : ℚ), 1]], [173622710763520,
        (8794232680706027169527061/173622710763520 : ℚ),
        (3088876149131401792754534386795054992969033/8393542612677065974045816618221568 : ℚ)]⟩
    hiW := ⟨[[1], [(-134563872191/47244640256 : ℚ), 1], [(1507209310901/1133871366144 : ℚ),
        (6416764317211049292659/116046545906477221115258 : ℚ), 1]], [2267742732288,
        (58023272953238610557629/369098752 : ℚ),
        (256210166656588171993969111431480801435076552433/1495248358446247017776981269807104 : ℚ)]⟩
    outputW := ⟨[[1], [(57670230939/1550483193856 : ℚ), 1], [(-215315615843/12403865550848 : ℚ),
        (245225021/3714780102 : ℚ), 1]], [19531376517969870848,
        (14317510913892633964900922847/1550483193856 : ℚ),
        (4354748525562141722671437/12094627905536 : ℚ)]⟩
    inputW := ⟨[[1]], [(243320096/214375 : ℚ)]⟩ }
  xinf := [0, (1/60000000 : ℚ), (1/60000000 : ℚ)]
  g := (180050261917/536870912 : ℚ)
  order := 16
  expTerms := 1
  points := boxLoStepPts.map StepBandCert.GridPointZ.toGridPoint

private theorem boxLoStep_rows : boxLoStepCert.rowsOkZ (boxAt (3 / 5)) [1] 0 boxLoStepZ
    boxLoStepBand.rows boxLoStepPts = true := by decide +kernel

/-- **The band `boxLoStepBand` is accepted** for the unit step of the closed loop at `κ = 0.6`,
and it settles within `10⁻⁴` of `1` from `500 µs` on. -/
theorem boxLoStep_check :
    boxLoStepCert.check (boxAt (3 / 5)) [1] 0 boxLoStepBand = true ∧
      boxLoStepBand.settles 1 (1 / 10000) (1 / 2000) = true :=
  ⟨check_of_rowsOkZ rfl (by decide +kernel) boxLoStep_rows, by decide +kernel⟩

/-- **#9894 R5 at `κ = 0.6`, by a step band.** Every solution of the closed-loop model
`ẋ = A (0.6) x + B Δ` that starts locked after a step `|Δ| ≤ 10 MHz` has its VCO frequency within
`1 kHz` of `Δ` from `500 µs` on. -/
theorem boxLo_R5 {Δ : ℝ} (hΔ : |Δ| ≤ 10 ^ 7) {x : ℝ → Fin 3 → ℝ}
    (hx : (boxSystem (3 / 5)).IsSolutionOn (fun _ => ![Δ]) x (Ici 0)) (h0 : x 0 = 0) {t : ℝ}
    (ht : 1 / 2000 ≤ t) :
    |((boxSystem (3 / 5)).C *ᵥ x t) 0 - Δ| ≤ 1000 := by
  obtain ⟨hc, hs⟩ := boxLoStep_check
  have e : ((3 / 5 : ℚ) : ℝ) = 3 / 5 := by norm_num
  rw [← e, ← boxAt_toSystem] at hx ⊢
  have h := abs_output_sub_le_of_settles (by decide +kernel) hc hs hΔ hx h0
    (by push_cast; exact ht)
  norm_num at h
  exact h

/-- The band of `boxHiStep`: 13 rows. -/
def boxHiStepBand : StepBand where
  rows := [
    ⟨0, (-3), 4⟩,
    ⟨(1/40000 : ℚ), (-2), 5⟩,
    ⟨(1/20000 : ℚ), (-3), 5⟩,
    ⟨(1/12500 : ℚ), (-3), 5⟩,
    ⟨(23/200000 : ℚ), (-4), 6⟩,
    ⟨(31/200000 : ℚ), (-5), 7⟩,
    ⟨(41/200000 : ℚ), (-6), 8⟩,
    ⟨(53/200000 : ℚ), (-3), 5⟩,
    ⟨(299/1000000 : ℚ), (49999/50000 : ℚ), (100009/100000 : ℚ)⟩,
    ⟨(151/500000 : ℚ), (49999/50000 : ℚ), (12501/12500 : ℚ)⟩,
    ⟨(61/200000 : ℚ), (49999/50000 : ℚ), (100007/100000 : ℚ)⟩,
    ⟨(77/250000 : ℚ), (49999/50000 : ℚ), (100007/100000 : ℚ)⟩,
    ⟨(311/1000000 : ℚ), (12499/12500 : ℚ), (12501/12500 : ℚ)⟩
  ]

private def boxHiStepZ : StepBandCert.IntData where
  A := [
    [0, 0, -1471015575000],
    [0, -22203125000000, 22203125000000],
    [9279233880000000, 138731250000000, -138731250000000]
  ]
  a := 961063509
  P := [
    [94980957069957174183067648, 1896930285627699349159936, -629710804005584566747136],
    [1896930285627699349159936, 47535338189970495277312, -9327810188399240218304],
    [-629710804005584566747136, -9327810188399240218304, 9669906382596511224685]
  ]
  p := 274877906944

private def boxHiStepPts : List StepBandCert.GridPointZ := [
    ⟨[0, -1, -1], 60000000, 0, 224858⟩,
    ⟨[76437192, -3437861415, 834867028], 288230376151711744, (64233/70368744177664 : ℚ), 224858⟩,
    ⟨[30249495, -1402810940, 919545138], 288230376151711744, (76307/70368744177664 : ℚ), 224858⟩,
    ⟨[9402838, -494810109, 186228840], 288230376151711744, (117543/70368744177664 : ℚ), 224858⟩,
    ⟨[3229332, -160422635, 69670209], 288230376151711744, (2847/1099511627776 : ℚ), 224858⟩,
    ⟨[842571, -42455292, 18199925], 288230376151711744, (234333/70368744177664 : ℚ), 224858⟩,
    ⟨[162520, -8161035, 3509342], 288230376151711744, (45063/8796093022208 : ℚ), 224858⟩,
    ⟨[22373, -1124618, 483024], 288230376151711744, (27785/4398046511104 : ℚ), 224858⟩,
    ⟨[7285, -366043, 157088], 288230376151711744, (444943/70368744177664 : ℚ), (241/8 : ℚ)⟩,
    ⟨[6598, -331523, 142299], 288230376151711744, (446191/70368744177664 : ℚ), (443/16 : ℚ)⟩,
    ⟨[5976, -300257, 128895], 288230376151711744, (447043/70368744177664 : ℚ), (407/16 : ℚ)⟩,
    ⟨[5412, -271938, 116755], 288230376151711744, (28123/4398046511104 : ℚ), (187/8 : ℚ)⟩,
    ⟨[4902, -246290, 105745], 288230376151711744, (452665/70368744177664 : ℚ), 0⟩
  ]

/-- The certificate of `boxHiStepBand`. -/
def boxHiStepCert : StepBandCert where
  decay := {
    α := 30000, lo := 13354663936, hi := 349644697632768
    γ := (3597571/16 : ℚ), β := 227136
    P := [[345538708897792, 6900992177644, (-2290874559569)], [6900992177644,
        (185684914804572247177/1073741824 : ℚ), (-145747034193738128411/4294967296 : ℚ)],
        [(-2290874559569), (-145747034193738128411/4294967296 : ℚ),
        (9669906382596511224685/274877906944 : ℚ)]]
    decayW := ⟨[[1], [(106274963084599149584722307953/6187722956066083410319773794304 : ℚ), 1],
        [(-134930245226914331244116917654903/19404699190223237574762810618937344 : ℚ),
        (474457123660559107593664341167859509069362229990729115153793
        / 348621020025266633827934048948571953128304125967427790583360 : ℚ), 1]],
        [(681652399876481920000/29 : ℚ),
        (486357449812034924425131206680485425681227854307237431059375
        / 1018067957226979045326783671332982293750874112 : ℚ),
        ((29750083895832012286877280 * 10 ^ 60
        + 882590454253355311102281951783356967839059416428880441394875) / (51357934673 * 10 ^ 60
        + 939168108804752279729004553399651174938458557639431089553408) : ℚ)]⟩
    loW := ⟨[[1], [(1725248044411/86381338558464 : ℚ), 1], [(-2290874559569/345525354233856 : ℚ),
        (2196501621662730194633515/4041419070514406704082716 : ℚ), 1]], [345525354233856,
        (120232217347803599446460801/5528405667741696 : ℚ),
        (58688398739112223051114578611692988592034123/277724203796641515054054638381694976 : ℚ)]⟩
    hiW := ⟨[[1], [(-1725248044411/1026497183744 : ℚ), 1], [(2290874559569/4105988734976 : ℚ),
        (41532920781871162392803/3612769368682600886975776 : ℚ), 1]], [4105988734976,
        (338697128313993833153979/1002438656 : ℚ),
        (10808538972254055195407989694529617094764131618587
        / 31033452572964674827563100528443392 : ℚ)]⟩
    outputW := ⟨[[1], [(1725248044411/86384677224448 : ℚ), 1],
        [(-2290874559569/345538708897792 : ℚ), (1586368051631/4712564683120 : ℚ), 1]],
        [77693752406758653952, (21309983505412660918290400935/2699521163264 : ℚ),
        (3268436339131946173444224519/9081966045429760 : ℚ)]⟩
    inputW := ⟨[[1]], [(3405814592/1500625 : ℚ)]⟩ }
  xinf := [0, (1/60000000 : ℚ), (1/60000000 : ℚ)]
  g := (63643576689/134217728 : ℚ)
  order := 16
  expTerms := 24
  points := boxHiStepPts.map StepBandCert.GridPointZ.toGridPoint

private theorem boxHiStep_rows : boxHiStepCert.rowsOkZ (boxAt (7 / 5)) [1] 0 boxHiStepZ
    boxHiStepBand.rows boxHiStepPts = true := by decide +kernel

/-- **The band `boxHiStepBand` is accepted** for the unit step of the closed loop at `κ = 1.4`,
and it settles within `10⁻⁴` of `1` from `300 µs` on. -/
theorem boxHiStep_check :
    boxHiStepCert.check (boxAt (7 / 5)) [1] 0 boxHiStepBand = true ∧
      boxHiStepBand.settles 1 (1 / 10000) (3 / 10000) = true :=
  ⟨check_of_rowsOkZ rfl (by decide +kernel) boxHiStep_rows, by decide +kernel⟩

/-- **#9894 R5 at `κ = 1.4`, by a step band.** Every solution of the closed-loop model
`ẋ = A (1.4) x + B Δ` that starts locked after a step `|Δ| ≤ 10 MHz` has its VCO frequency within
`1 kHz` of `Δ` from `300 µs` on. -/
theorem boxHi_R5 {Δ : ℝ} (hΔ : |Δ| ≤ 10 ^ 7) {x : ℝ → Fin 3 → ℝ}
    (hx : (boxSystem (7 / 5)).IsSolutionOn (fun _ => ![Δ]) x (Ici 0)) (h0 : x 0 = 0) {t : ℝ}
    (ht : 3 / 10000 ≤ t) :
    |((boxSystem (7 / 5)).C *ᵥ x t) 0 - Δ| ≤ 1000 := by
  obtain ⟨hc, hs⟩ := boxHiStep_check
  have e : ((7 / 5 : ℚ) : ℝ) = 7 / 5 := by norm_num
  rw [← e, ← boxAt_toSystem] at hx ⊢
  have h := abs_output_sub_le_of_settles (by decide +kernel) hc hs hΔ hx h0
    (by push_cast; exact ht)
  norm_num at h
  exact h

/-! ### A rejected claim -/

/-- Settling `1 µs` before the time the band was generated for is not accepted. -/
example : pllStepBand.settles 1 (1 / 10000) (198 / 1000000) = false := by decide +kernel

end CslibFrontierTests.PLLStepBand
