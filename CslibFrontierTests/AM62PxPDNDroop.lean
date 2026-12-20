/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `AM62PxPDN` has no public section: this reads its private models and lemmas (`lumpParsed`,
-- `lumpCert`, `lumpLTI`, `lump_realization`, `pdnParsed`, `pdnCert`, `pdnLTI`, `pdn_realization`,
-- `pdn_transferFunction_eq`, `pdnLTI_isExponentiallyStable`, `band₁`, `lt_inv_of_sq_eq`).
import all CslibFrontierTests.AM62PxPDN
import CslibFrontier.Algorithms.LinearAlgebra.StepBandCertificate
import CslibFrontier.Foundations.Analysis.ODE.Feedback

/-! # The rail droop of the AM62Px PDN after a load-current step

Part of the pilot #9376 (milestone 6, first item), after `CslibFrontierTests.AM62PxPDN`: the
`VDD_CORE` power-delivery network of TI's AM62Px with the baseline decoupling of SPRAC76H
Table 7-9 (p. 37) and the branch models of that file, at the nominal (maximum) loop inductance
`1.5 nH`. For a load-current step `ΔI` at the processor port, the rail voltage changes by
`ΔV = -Z * i`, the response of the port impedance `Z (s)` to the load current `i (t)`. This
file certifies a band for that response on `[0, ∞)`.

## The load current: a step with a rise time

The port impedance of the model is improper: every branch is inductive at high frequency, so `Z (s)
≈ L_par s` as `s → ∞`, with `L_par = 483/5693900000000 H ≈ 0.085 nH` the parallel inductance of the
five branches. For an ideal current step the response `Z (s) ΔI / s` is therefore not a function: it
contains the impulse `L_par ΔI δ (t)`, an unbounded droop for zero time. A droop with a finite peak
needs a load current with a finite slope. Here the load current is the step `ΔI` through a
first-order lag, `i (t) = ΔI (1 - e^{-t/τ})` with `τ = 100 ns` (`loadTau`; a `10–90 %` rise time of
about `220 ns`). This stands for the filtering of the processor's current edge by its package and
on-die decoupling, which the board model does not contain. The value of `τ` is an **assumption**:
SPRAC76H gives no load-current waveform, and no `ΔI` either (its Eq. 3, p. 11, defines `Z_TARGET`
from a maximum current that Table 7-9 does not list). The results below are for every `ΔI ≥ 0`, in
amperes, and are linear in it.

The droop `-ΔV` is thus the step response of `W (s) = Z (s) / (1 + τ s)` to the constant input
`ΔI`, and `W` is proper with `W (∞) = L_par / τ`.

## The realization and its tie to the netlist

`droopLTI` is a 9-state rational realization of `W`: the load current behind its lag, the
currents of the four capacitor branches into the load node and the four capacitor voltages, with
the regulator current eliminated by Kirchhoff's current law at the load node. It is written down
by an untrusted generator; the kernel checks that its transfer function is `W`:

* `droop_transferFunction`: for every real `s > 0`, the transfer function of `droopLTI` at `s`
  is `(1 + τ s)⁻¹ Z (s)`, with `Z` the driving-point impedance of the checked realization of
  `lumpText` (`AM62PxPDN.lumpText_check`). The check compares the Faddeev–LeVerrier numerators
  and characteristic polynomials of both realizations as polynomials (`droop_checks`), and
  Sturm checks that the denominators have no root on `[0, ∞)`.
* `droop_transferFunction_pdn`: the same for the flattened 49-state netlist `pdnText`, one
  branch per capacitor, through the parallel sum of `AM62PxPDN.pdn_transferFunction_eq`.
* `droop_unique`: any linear system, of any state dimension, with transfer function
  `(1 + τ s)⁻¹ Z (s)` at real `s > ω` has the same step response as `droopLTI`. The step
  response is the output of the solution started at rest
  (`Cslib.ForMathlib.LTISystem.IsSolutionOn.output_eq_stepResponse`), and the transfer function
  determines that output
  (`Cslib.ForMathlib.LTISystem.IsSolutionOn.output_eq_of_transferFunction_eq`, by Lerch's theorem).
  So the
  droop below is a property of the impedance of the netlist, not of the realization.

## Stability of the droop realization

The decay certificate of the step band proves internal exponential stability of the nine-state
realization `droopLTI` (`droop_stable`). The time-domain bounds follow from
`StepBandCert.encloses`. The comparison `droop_lt_heuristic` uses a frequency-domain estimate
of the impedance `Z` from `AM62PxPDN`.

## What is certified

For every `ΔI ≥ 0` (amperes), with `droop ΔI t = -ΔV (t)` (volts):

* `droop_zero`: `droop ΔI 0 = ΔI · L_par / τ ≈ 0.85 mV/A`, exactly; the jump `L_par di/dt` at the
  start of the edge.
* `droop_bounds`: `0.5 mV/A · ΔI ≤ droop ΔI t ≤ 8 mV/A · ΔI` for every `t ≥ 0`. In
  particular the rail never rises above its value before the step.
* `droop_peak`: at some `t ≤ 1 µs`, `droop ΔI t ≥ 7.2 mV/A · ΔI`. The **maximum droop** is
  thus between `7.2` and `8 mV/A`.
* `droop_settles`: `|droop ΔI t - ΔI · 5 mΩ| ≤ ΔI · 1 mV/A` for `t ≥ 1.3 µs`, and
  `≤ ΔI · 0.5 mV/A` for `t ≥ 2.2 µs`.
* `droop_tendsto`: the final value is `ΔI · R_DC` with `R_DC = 5 mΩ = 2 mΩ + 3 mΩ`, the
  regulator resistance and the static path `R_eff`: the capacitors block DC.
* `droop_lt_heuristic`: the **frequency-domain heuristic** `|ΔV| ≤ ΔI · max |Z|` (SPRAC76H
  Eq. 2, p. 11) overstates this droop: `|Z| > 10.6 mΩ` at `ω = 3 · 10⁶ rad/s` (about `477 kHz`,
  in the `12 mΩ` band), so `droop ΔI t < ΔI · |Z (3 · 10⁶ i)| ≤ ΔI · max |Z|` for `ΔI > 0`. On the
  `12 mΩ` band the certified bound of `AM62PxPDN.lump_impedance_le` is `10.7 mΩ`, and on the
  whole Table 7-9 range up to `50 MHz` the model reaches about `26.2 mΩ` at `50 MHz` (untrusted
  scan), so the heuristic reads `10.6–10.7 mV/A` on the first band and `26.2 mV/A` over all
  three, against a certified peak of at most `8 mV/A`.

An untrusted simulation of the same model gives the peak droop `7.52 mV/A` at `0.81 µs`. The rise
time matters near `t = 0` only through `droop ΔI 0 = ΔI L_par / τ`: for `τ` up to about `10 ns` this
initial `L_par di/dt` spike is the peak (untrusted: `8.5 mV/A` at `τ = 10 ns`, `85 mV/A` at `τ = 1
ns`), and the heuristic `ΔI · max |Z|` over `[0, 50 MHz]` stops being an upper bound at about `τ =
L_par / 26.2 mΩ ≈ 3.2 ns`.

## The band

`droopBand` has 47 rows: a grid of dyadic times from `0` to about `2.41 µs`, and the tail after
it. Each step is `k · 2⁻²⁷ s` with `k ∈ {2, …, 12}` (about `15–89 ns`): the untrusted generator
takes the longest step whose row still meets the claims below, so the steps are short where the
certified slope bound is large or the claims are tight. The certificate `droopCert` uses Taylor
order 10, `Real.expLower` with 16 terms, and a decay certificate with rate `α = 10⁶ /s`. An
untrusted semidefinite program chose the Lyapunov matrix to reduce the certified slope bound,
which sets the widths of the rows.
The band is for the strictly proper part `droopLTI₀` of the realization (the step-band checker
requires no feedthrough), and `droop_eq` adds the feedthrough `L_par / τ` back.

The steps are checked in integer arithmetic (`StepBandCert.rowsOkZ`): `droopZ` writes `A` and
`P` as integer matrices over one denominator each, and `droopPts` the centers as integer vectors
over powers of two, so the Taylor sums are integer multiply-adds over a shared denominator
instead of normalized rationals. `StepBandCert.rowsOk_of_rowsOkZ` turns the accepted integer
steps into the rational check `StepBandCert.check` that the soundness theorem uses.

The tail cannot start much earlier: settling within `0.5 mV/A` from `2.2 µs` needs the energy
bound `g ‖x (t) - x∞‖_P` of the tail below `0.5 mV/A`, and for this Lyapunov matrix that holds
only from about `2.4 µs` on (untrusted: `0.61 mV/A` at `2.2 µs`).

## Not covered

* The loop-inductance box of #9822: the step-band checker of #9372 is for one rational model,
  so it gives no band over a box of models. Time-domain bands over parameter boxes are a client
  of #10449 (milestone 2 and its time-domain comment), not done here.
* The worst case over all load waveforms with `|i (t)| ≤ I` (the `L¹` bound, milestone 6, second
  item).
* The composed route (#9019 milestone 5): the realization here is of the whole network.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AM62PxPDNDroop

open Set Filter Topology Matrix Polynomial Real Mathlib.Tactic.Matrix Cslib.LinearAlgebra
  Cslib.RealRoot Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.AM62PxPDN
open Cslib.ForMathlib.LTISystem (stepResponse stepResponse_def)

/-! ### The droop realization -/

/-- The time constant `τ = 100 ns` of the load current's rise, `i (t) = ΔI (1 - e^{-t/τ})`. An
assumption: SPRAC76H gives no load-current waveform. -/
def loadTau : ℚ := 1 / 10000000

/-- A realization of the droop transfer function `W (s) = Z (s) / (1 + τ s)` of the lumped
baseline `lumpText`, from the load current to `-ΔV`. The state is the load current `i_L` behind
its lag, the currents `i_1, ..., i_4` of the `0.1`, `1`, `2.2` and `10 µF` branches into the load
node, and their capacitor voltages `v_1, ..., v_4`; the regulator current is `i_L - Σ i_k`. The
feedthrough is `L_par / τ` with `L_par = 483/5693900000000 H` the parallel inductance of the five
branches. -/
def droopLTI : RatLTI 9 1 1 where
  A := [[(-10000000), 0, 0, 0, 0, 0, 0, 0, 0],
    [(-94500000000/56939 : ℚ), (-923530000000/56939 : ℚ), (88750000000/56939 : ℚ),
        (52500000000/56939 : ℚ), (22050000000/56939 : ℚ), (112160000000000/56939 : ℚ),
        (-92000000000000/56939 : ℚ), (-5250000000000/56939 : ℚ), (-9660000000000/56939 : ℚ)],
    [(-288000000000/56939 : ℚ), (656000000000/56939 : ℚ), (-271800000000/56939 : ℚ),
        (160000000000/56939 : ℚ), (67200000000/56939 : ℚ), (-92000000000000/56939 : ℚ),
        (153440000000000/56939 : ℚ), (-16000000000000/56939 : ℚ), (-29440000000000/56939 : ℚ)],
    [(-378000000000/1309597 : ℚ), (861000000000/1309597 : ℚ), (355000000000/1309597 : ℚ),
        (-8330850000000/1309597 : ℚ), (88200000000/1309597 : ℚ), (-5250000000000/56939 : ℚ),
        (-16000000000000/56939 : ℚ), (548390000000000/1309597 : ℚ), (-1680000000000/56939 : ℚ)],
    [(-30240000000/56939 : ℚ), (68880000000/56939 : ℚ), (28400000000/56939 : ℚ),
        (16800000000/56939 : ℚ), (-220700000000/56939 : ℚ), (-9660000000000/56939 : ℚ),
        (-29440000000000/56939 : ℚ), (-1680000000000/56939 : ℚ), (42460000000000/56939 : ℚ)],
    [0, (-20000000/9 : ℚ), 0, 0, 0, 0, 0, 0, 0],
    [0, 0, (-625000/9 : ℚ), 0, 0, 0, 0, 0, 0],
    [0, 0, 0, (-50000000/99 : ℚ), 0, 0, 0, 0, 0],
    [0, 0, 0, 0, (-500000/9 : ℚ), 0, 0, 0, 0]]
  B := [[10000000],
    [(120750000000/56939 : ℚ)],
    [(368000000000/56939 : ℚ)],
    [(21000000000/56939 : ℚ)],
    [(38640000000/56939 : ℚ)],
    [0],
    [0],
    [0],
    [0]]
  C := [[(-189/284695 : ℚ), (861/569390 : ℚ), (71/113878 : ℚ), (21/56939 : ℚ), (441/2846950 : ℚ),
      (-12075/56939 : ℚ), (-36800/56939 : ℚ), (-2100/56939 : ℚ), (-3864/56939 : ℚ)]]

  D := [[(483/569390 : ℚ)]]

/-- The strictly proper part of `droopLTI`: the same `A`, `B` and `C`, without feedthrough. -/
def droopLTI₀ : RatLTI 9 1 1 := { droopLTI with D := [[0]] }

/-- The droop transfer function `Z (s) / (1 + τ s)` of `lumpText` as an immittance: the
impedance `χ / (-num)` of the checked realization `lumpLTI`, with `1 + τ s` multiplied into its
denominator. -/
def droopImm : Immittance :=
  ⟨lumpLTI.charCoeffs, CoeffList.mul (CoeffList.neg (lumpLTI.numCoeffs 0 0)) [1, loadTau]⟩

/-- **The transfer function of `droopLTI` is `Z / (1 + τ s)` as rational functions**: both
resolvent checks accept, the cross products of `num / χ` of `droopLTI` and of `droopImm` have
the same coefficients, and the three denominators `χ` of `droopLTI`, `χ` of `lumpLTI` and
`-num` of `lumpLTI` are positive on `[0, ∞)` (Sturm checks). -/
theorem droop_checks : droopLTI.resolventOk = true ∧ lumpLTI.resolventOk = true ∧
    (⟨droopLTI.numCoeffs 0 0, droopLTI.charCoeffs⟩ : Immittance).sameAs droopImm = true ∧
    posOn droopLTI.charCoeffs 0 none = true ∧ posOn lumpLTI.charCoeffs 0 none = true ∧
    posOn (CoeffList.neg (lumpLTI.numCoeffs 0 0)) 0 none = true := by
  decide +kernel

/-- A coefficient list accepted by `posOn cs 0 none` has no root at a real `s ≥ 0`, read in `ℂ`. -/
theorem aeval_ofReal_ne_zero {cs : List ℚ} (h : posOn cs 0 none = true) {s : ℝ} (hs : 0 ≤ s) :
    aeval (s : ℂ) (ofCoeffList cs) ≠ 0 := by
  have hp := eval_pos_of_posOn h (x := s) ⟨by simpa using hs, by simp⟩
  have e := Polynomial.aeval_algebraMap_apply (R := ℚ) (A := ℝ) (B := ℂ) s (ofCoeffList cs)
  rw [Complex.coe_algebraMap] at e
  rw [e]
  exact_mod_cast hp.ne'

/-- The transfer function of `G` is `(1 + τ s)⁻¹ Z (s)`, with `Z` the driving-point impedance
of `L`, at every real `s > 0`, from the checks of `droop_checks` stated for any `G`, `L` and
`τ ≥ 0`. Stated for variables, so that the kernel checks this proof once, without unfolding the
models. -/
theorem transferFunction_eq_of_checks {n n' : ℕ} {G : RatLTI n 1 1} {L : RatLTI n' 1 1} {τ : ℚ}
    (hτ : 0 ≤ τ) (hD : G.resolventOk = true) (hL : L.resolventOk = true)
    (hsame : (⟨G.numCoeffs 0 0, G.charCoeffs⟩ : Immittance).sameAs
      ⟨L.charCoeffs, CoeffList.mul (CoeffList.neg (L.numCoeffs 0 0)) [1, τ]⟩ = true)
    (hpD : posOn G.charCoeffs 0 none = true) (hpL : posOn L.charCoeffs 0 none = true)
    (hpN : posOn (CoeffList.neg (L.numCoeffs 0 0)) 0 none = true) {s : ℝ} (hs : 0 < s) :
    G.toSystem.transferFunction (s : ℂ) 0 0 =
      (1 + ((τ : ℚ) : ℂ) * s)⁻¹ * drivingPointImpedance L.toSystem s := by
  have h₁ := aeval_ofReal_ne_zero hpD hs.le
  have h₂ := aeval_ofReal_ne_zero hpL hs.le
  have h₃ := aeval_ofReal_ne_zero hpN hs.le
  have h₄ : (1 + ((τ : ℚ) : ℂ) * s) ≠ 0 := by
    have h : (0 : ℝ) < 1 + (τ : ℝ) * s := by
      have : (0 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      positivity
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ratCast_re,
      Complex.ofReal_re, Complex.ratCast_im, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.zero_re] at this
    linarith
  have hτ : aeval (s : ℂ) (ofCoeffList [1, τ]) = 1 + ((τ : ℚ) : ℂ) * s := by
    simp only [Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil, mul_zero, add_zero,
      map_add, map_mul, aeval_C, aeval_X, map_one, eq_ratCast]
    ring
  have e := congrArg (fun l => aeval (s : ℂ) (ofCoeffList l)) (of_decide_eq_true hsame)
  simp only [CoeffList.ofCoeffList_mul, map_mul, hτ] at e
  simp only [CoeffList.ofCoeffList_neg, map_neg] at h₃ e
  rw [G.transferFunction_apply_eq hD h₁]
  unfold drivingPointImpedance
  rw [L.transferFunction_apply_eq hL h₂]
  have h0 : ((0 : Fin 1) : ℕ) = 0 := rfl
  simp only [h0]
  have hne : -aeval (s : ℂ) (ofCoeffList (L.numCoeffs 0 0)) * (1 + ((τ : ℚ) : ℂ) * s)
      ≠ 0 := mul_ne_zero h₃ h₄
  have hn : aeval (s : ℂ) (ofCoeffList (G.numCoeffs 0 0)) =
      aeval (s : ℂ) (ofCoeffList L.charCoeffs) *
        aeval (s : ℂ) (ofCoeffList G.charCoeffs) /
        (-aeval (s : ℂ) (ofCoeffList (L.numCoeffs 0 0)) *
          (1 + ((τ : ℚ) : ℂ) * s)) := by
    rw [eq_div_iff hne]
    exact e
  have h₃' : aeval (s : ℂ) (ofCoeffList (L.numCoeffs 0 0)) ≠ 0 := fun h => h₃ (by simp [h])
  rw [hn]
  field_simp

/-- The droop realization has transfer function `Z (s) / (1 + τ s)` at every real `s > 0`, with
`Z` the driving-point impedance of the rational model `lumpLTI`. -/
theorem droop_transferFunction_lump {s : ℝ} (hs : 0 < s) :
    droopLTI.toSystem.transferFunction (s : ℂ) 0 0 =
      (1 + ((loadTau : ℚ) : ℂ) * s)⁻¹ * drivingPointImpedance lumpLTI.toSystem s := by
  obtain ⟨hD, hL, hsame, hpD, hpL, hpN⟩ := droop_checks
  exact transferFunction_eq_of_checks (by norm_num [loadTau]) hD hL hsame hpD hpL hpN hs

/-- **The droop realization has transfer function `Z (s) / (1 + τ s)`**, at every real `s > 0`,
where `Z` is the driving-point impedance of the checked realization of `lumpText`
(`AM62PxPDN.lumpText_check`). -/
theorem droop_transferFunction {s : ℝ} (hs : 0 < s) :
    droopLTI.toSystem.transferFunction (s : ℂ) 0 0 =
      (1 + ((loadTau : ℚ) : ℂ) * s)⁻¹ * drivingPointImpedance
        (lumpParsed.netlist.sparseRealization lumpCert.dec lumpCert.real lumpParsed.probes) s := by
  rw [lump_realization]
  exact droop_transferFunction_lump hs

/-- At a real `s` with `χ (s) ≠ 0`, `s I - A` is invertible, for an accepted resolvent. -/
theorem isUnit_of_charCoeffs {n : ℕ} {G : RatLTI n 1 1} (hc : G.resolventOk = true) {s : ℂ}
    (hs : aeval s (ofCoeffList G.charCoeffs) ≠ 0) :
    IsUnit (s • (1 : Matrix (Fin n) (Fin n) ℂ) - G.toSystem.A.map (algebraMap ℝ ℂ)) := by
  have hA : G.toSystem.A.map (algebraMap ℝ ℂ) = (ofLists n n G.A).map (algebraMap ℚ ℂ) := by
    ext i j
    simp [RatLTI.toSystem]
  rw [hA, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, smul_one_eq_diagonal,
    ← Matrix.scalar_apply, ← Matrix.eval_charpoly, Matrix.charpoly_map,
    Polynomial.eval_map_algebraMap, ← G.ofCoeffList_charCoeffs hc]
  exact hs

/-- **The same for the flattened netlist**: at every real `s > 0`, the transfer function of
`droopLTI` is `(1 + τ s)⁻¹ Z (s)` with `Z` the driving-point impedance of the checked realization
of `pdnText` (49 states, one branch per capacitor; `AM62PxPDN.pdnText_guarantee`). -/
theorem droop_transferFunction_pdn {s : ℝ} (hs : 0 < s) :
    droopLTI.toSystem.transferFunction (s : ℂ) 0 0 =
      (1 + ((loadTau : ℚ) : ℂ) * s)⁻¹ * drivingPointImpedance
        (pdnParsed.netlist.sparseRealization pdnCert.dec pdnCert.real pdnParsed.probes) s := by
  obtain ⟨-, hL, -, -, hpL, -⟩ := droop_checks
  have e : drivingPointImpedance pdnLTI.toSystem s = drivingPointImpedance lumpLTI.toSystem s := by
    unfold drivingPointImpedance
    rw [pdn_transferFunction_eq (Cslib.ForMathlib.LTISystem.isUnit_smul_one_sub_map_of_isHurwitz
      (Matrix.isHurwitz_iff_isExponentiallyStable.2 pdnLTI_isExponentiallyStable)
      (by simpa using hs.le)) (isUnit_of_charCoeffs hL (aeval_ofReal_ne_zero hpL hs.le))]
  rw [droop_transferFunction_lump hs, pdn_realization]
  exact congrArg _ e.symm

/-! ### The droop is determined by the impedance -/

/-- **The droop is a property of the netlist's impedance.** Every single-input single-output
system whose transfer function is `(1 + τ s)⁻¹ Z (s)` at every real `s > ω`, with `Z` the
driving-point impedance of `lumpText`, has the step response of `droopLTI`. -/
theorem droop_unique {n : Type*} [Fintype n] [DecidableEq n] {S : LTISystem n (Fin 1) (Fin 1)}
    {ω : ℝ} (h : ∀ s : ℝ, ω < s → S.transferFunction s 0 0 =
      (1 + ((loadTau : ℚ) : ℂ) * s)⁻¹ * drivingPointImpedance
        (lumpParsed.netlist.sparseRealization lumpCert.dec lumpCert.real lumpParsed.probes) s)
    (v : Fin 1 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    stepResponse S v t = stepResponse droopLTI.toSystem v t := by
  have hH : ∀ s : ℝ, max ω 0 < s →
      S.transferFunction s = droopLTI.toSystem.transferFunction s := fun s hs => by
    ext i j
    fin_cases i
    fin_cases j
    exact (h s (lt_of_le_of_lt (le_max_left _ _) hs)).trans
      (droop_transferFunction (lt_of_le_of_lt (le_max_right _ _) hs)).symm
  have hx := S.isSolutionOn_Ici (u := fun _ => v) 0 continuousOn_const
  have hx' := droopLTI.toSystem.isSolutionOn_Ici (u := fun _ => v) 0 continuousOn_const
  rw [← Cslib.ForMathlib.LTISystem.IsSolutionOn.output_eq_stepResponse hx (by simp) ht,
    ← Cslib.ForMathlib.LTISystem.IsSolutionOn.output_eq_stepResponse hx' (by simp) ht]
  exact Cslib.ForMathlib.LTISystem.IsSolutionOn.output_eq_of_transferFunction_eq hH hx (by simp)
    hx' (by simp) continuousOn_const ht

/-! ### The step band -/

/-- The band of `droop`: 47 rows. -/
def droopBand : StepBand where
  rows := [⟨0, (-11/32768 : ℚ), (491/1048576 : ℚ)⟩,
    ⟨(1/67108864 : ℚ), (-209/1048576 : ℚ), (763/1048576 : ℚ)⟩,
    ⟨(1/33554432 : ℚ), (-67/262144 : ℚ), (787/524288 : ℚ)⟩,
    ⟨(1/16777216 : ℚ), (227/1048576 : ℚ), (2047/1048576 : ℚ)⟩,
    ⟨(3/33554432 : ℚ), (289/524288 : ℚ), (809/262144 : ℚ)⟩,
    ⟨(17/134217728 : ℚ), (827/524288 : ℚ), (2047/524288 : ℚ)⟩,
    ⟨(11/67108864 : ℚ), (1285/524288 : ℚ), (4857/1048576 : ℚ)⟩,
    ⟨(27/134217728 : ℚ), (3387/1048576 : ℚ), (2771/524288 : ℚ)⟩,
    ⟨(1/4194304 : ℚ), (2063/524288 : ℚ), (5981/1048576 : ℚ)⟩,
    ⟨(37/134217728 : ℚ), (2241/524288 : ℚ), (6523/1048576 : ℚ)⟩,
    ⟨(43/134217728 : ℚ), (4949/1048576 : ℚ), (6719/1048576 : ℚ)⟩,
    ⟨(49/134217728 : ℚ), (5213/1048576 : ℚ), (3415/524288 : ℚ)⟩,
    ⟨(55/134217728 : ℚ), (5389/1048576 : ℚ), (6881/1048576 : ℚ)⟩,
    ⟨(61/134217728 : ℚ), (2695/524288 : ℚ), (7053/1048576 : ℚ)⟩,
    ⟨(17/33554432 : ℚ), (345/65536 : ℚ), (1781/262144 : ℚ)⟩,
    ⟨(75/134217728 : ℚ), (2783/524288 : ℚ), (3679/524288 : ℚ)⟩,
    ⟨(83/134217728 : ℚ), (1469/262144 : ℚ), (7383/1048576 : ℚ)⟩,
    ⟨(45/67108864 : ℚ), (3083/524288 : ℚ), (7395/1048576 : ℚ)⟩,
    ⟨(3/4194304 : ℚ), (6325/1048576 : ℚ), (7473/1048576 : ℚ)⟩,
    ⟨(51/67108864 : ℚ), (3307/524288 : ℚ), (7325/1048576 : ℚ)⟩,
    ⟨(53/67108864 : ℚ), (6743/1048576 : ℚ), (3623/524288 : ℚ)⟩,
    ⟨(109/134217728 : ℚ), (3375/524288 : ℚ), (7241/1048576 : ℚ)⟩,
    ⟨(7/8388608 : ℚ), (841/131072 : ℚ), (1807/262144 : ℚ)⟩,
    ⟨(115/134217728 : ℚ), (3145/524288 : ℚ), (7493/1048576 : ℚ)⟩,
    ⟨(61/67108864 : ℚ), (5957/1048576 : ℚ), (3697/524288 : ℚ)⟩,
    ⟨(65/67108864 : ℚ), (5119/1048576 : ℚ), (7339/1048576 : ℚ)⟩,
    ⟨(71/67108864 : ℚ), (4993/1048576 : ℚ), (6425/1048576 : ℚ)⟩,
    ⟨(75/67108864 : ℚ), (4399/1048576 : ℚ), (6073/1048576 : ℚ)⟩,
    ⟨(5/4194304 : ℚ), (4211/1048576 : ℚ), (1355/262144 : ℚ)⟩,
    ⟨(21/16777216 : ℚ), (953/262144 : ℚ), (645/131072 : ℚ)⟩,
    ⟨(89/67108864 : ℚ), (1809/524288 : ℚ), (2401/524288 : ℚ)⟩,
    ⟨(47/33554432 : ℚ), (3603/1048576 : ℚ), (4455/1048576 : ℚ)⟩,
    ⟨(49/33554432 : ℚ), (3409/1048576 : ℚ), (2191/524288 : ℚ)⟩,
    ⟨(103/67108864 : ℚ), (429/131072 : ℚ), (4147/1048576 : ℚ)⟩,
    ⟨(107/67108864 : ℚ), (423/131072 : ℚ), (4047/1048576 : ℚ)⟩,
    ⟨(111/67108864 : ℚ), (839/262144 : ℚ), (1983/524288 : ℚ)⟩,
    ⟨(115/67108864 : ℚ), (419/131072 : ℚ), (1953/524288 : ℚ)⟩,
    ⟨(119/67108864 : ℚ), (3307/1048576 : ℚ), (1973/524288 : ℚ)⟩,
    ⟨(31/16777216 : ℚ), (3343/1048576 : ℚ), (249/65536 : ℚ)⟩,
    ⟨(129/67108864 : ℚ), (1711/524288 : ℚ), (1015/262144 : ℚ)⟩,
    ⟨(67/33554432 : ℚ), (3535/1048576 : ℚ), (65/16384 : ℚ)⟩,
    ⟨(139/67108864 : ℚ), (1835/524288 : ℚ), (4269/1048576 : ℚ)⟩,
    ⟨(9/4194304 : ℚ), (963/262144 : ℚ), (1077/262144 : ℚ)⟩,
    ⟨(37/16777216 : ℚ), (1959/524288 : ℚ), (2223/524288 : ℚ)⟩,
    ⟨(153/67108864 : ℚ), (4039/1048576 : ℚ), (4523/1048576 : ℚ)⟩,
    ⟨(79/33554432 : ℚ), (2087/524288 : ℚ), (4537/1048576 : ℚ)⟩,
    ⟨(81/33554432 : ℚ), (1917/524288 : ℚ), (609/131072 : ℚ)⟩]

/-- The integer data of `droopCert`: `A = Â / a` and `P = P̂ / p`. -/
def droopZ : StepBandCert.IntData where
  A := [[-1296501030000000, 0, 0, 0, 0, 0, 0, 0, 0], [-215176500000000, -2102877810000000,
      202083750000000, 119542500000000, 50207850000000, 255388320000000000, -209484000000000000,
      -11954250000000000, -21995820000000000], [-655776000000000, 1493712000000000,
      -618888600000000, 364320000000000, 153014400000000, -209484000000000000, 349382880000000000,
      -36432000000000000, -67034880000000000], [-37422000000000, 85239000000000, 35145000000000,
      -824754150000000, 8731800000000, -11954250000000000, -36432000000000000, 54290610000000000,
      -3825360000000000], [-68856480000000, 156839760000000, 64666800000000, 38253600000000,
      -502533900000000, -21995820000000000, -67034880000000000, -3825360000000000,
      96681420000000000], [0, -288111340000000, 0, 0, 0, 0, 0, 0, 0], [0, 0, -9003479375000, 0, 0,
      0, 0, 0, 0], [0, 0, 0, -65479850000000, 0, 0, 0, 0, 0], [0, 0, 0, 0, -7202783500000, 0, 0,
      0, 0]]
  a := 129650103
  P := [[712, -809, -770, -806, -785, 1589, 10315, 535, 17618], [-809, 2050, 928, 1003, 883,
      -5735, -29695, -3706, -25580], [-770, 928, 1041, 1027, 886, 1732, -22517, -4984, -32163],
      [-806, 1003, 1027, 1443, 911, -529, -6921, -5960, -40816], [-785, 883, 886, 911, 1434, 96,
      701, 637, -46070], [1589, -5735, 1732, -529, 96, 1323067, -544105, -37072, -255115], [10315,
      -29695, -22517, -6921, 701, -544105, 8575263, 412672, -1331197], [535, -3706, -4984, -5960,
      637, -37072, 412672, 389037, 843], [17618, -25580, -32163, -40816, -46070, -255115,
      -1331197, 843, 8276918]]
  p := 8388608

/-- The grid data of `droopCert`, with integer centers. -/
def droopPts : List StepBandCert.GridPointZ :=
  [⟨[-200, 0, 0, 0, 0, 1, 1, 1, 1], 200, 0, (1475529333/32768 : ℚ)⟩,
    ⟨[-3700368203, 101365173, 400555303, 23611447, 44514899, 19571300, 21266312, 21386544,
        21456689], 4294967296, (1/4294967296 : ℚ), (2907410477/65536 : ℚ)⟩,
    ⟨[-3188085937, 105876633, 800721929, 49566700, 96582967, 15868266, 20645003, 21113145,
        21398967], 4294967296, (1/2147483648 : ℚ), (2864407875/65536 : ℚ)⟩,
    ⟨[-2366465503, -18927414, 1484886354, 105924795, 225534265, 13100383, 18226707, 19941537,
        21135682], 4294967296, (121/1073741824 : ℚ), (1390150689/32768 : ℚ)⟩,
    ⟨[-1756589718, 26608858, 1759250197, 154746351, 371976158, 13930643, 14799540, 17968095,
        20643557], 4294967296, (835/4294967296 : ℚ), (2698664467/65536 : ℚ)⟩,
    ⟨[-1210272135, 81547558, 1805011354, 211375101, 601020387, 7820071, 10169440, 14525695,
        19648136], 4294967296, (3285/4294967296 : ℚ), (1299990459/32768 : ℚ)⟩,
    ⟨[-833864975, 15340119, 1712248977, 257879650, 877985159, 4334117, 5565343, 10071814,
        18121239], 4294967296, (5185/4294967296 : ℚ), (2504905985/65536 : ℚ)⟩,
    ⟨[-574524337, 52983680, 1393007714, 272577637, 1157442202, 1684605, 1524137, 5030037,
        16013598], 4294967296, (6573/4294967296 : ℚ), (2413307709/65536 : ℚ)⟩,
    ⟨[-395841322, 27846939, 1072871915, 256813125, 1419978983, -2176762, -1655831, 2555,
        13341065], 4294967296, (7513/4294967296 : ℚ), (1162529479/32768 : ℚ)⟩,
    ⟨[-272730574, 15845171, 752156124, 209754960, 1630360261, -3506059, -4021331, -4433606,
        10172542], 4294967296, (4081/2147483648 : ℚ), (2240037247/65536 : ℚ)⟩,
    ⟨[-174417101, 18504825, 423935785, 126443874, 1782369950, -5669592, -5810033, -8257587,
        5910756], 4294967296, (11211/4294967296 : ℚ), (1071052521/32768 : ℚ)⟩,
    ⟨[-111543509, 3487374, 213938121, 39656525, 1809588032, -6455841, -6780526, -10118880,
        1422994], 4294967296, (13325/4294967296 : ℚ), (2048454337/65536 : ℚ)⟩,
    ⟨[-71334487, 7390544, 89337033, -28094455, 1709619000, -7137327, -7223504, -10192549,
        -2971463], 4294967296, (7393/2147483648 : ℚ), (1958897947/65536 : ℚ)⟩,
    ⟨[-45619947, 726298, 54130675, -60879613, 1503137320, -7443515, -7431265, -9118243, -6980536],
        4294967296, (7895/2147483648 : ℚ), (936628437/32768 : ℚ)⟩,
    ⟨[-27080243, 4577578, 70135357, -54787844, 1166470961, -7814030, -7638573, -7499606,
        -10866492], 4294967296, (9495/2147483648 : ℚ), (444515717/16384 : ℚ)⟩,
    ⟨[-16074976, 3758186, 124677399, -16483081, 782623051, -8230347, -7987933, -6518415,
        -13694816], 4294967296, (20951/4294967296 : ℚ), (1687706373/65536 : ℚ)⟩,
    ⟨[-8857082, 5956462, 185921919, 33913059, 355619117, -8938671, -8634904, -6803871, -15566624],
        4294967296, (25479/4294967296 : ℚ), (1590050515/65536 : ℚ)⟩,
    ⟨[-5257611, 5921167, 214797530, 60838679, 40216460, -9611824, -9371718, -8103187, -16122866],
        4294967296, (13005/2147483648 : ℚ), (1509248315/65536 : ℚ)⟩,
    ⟨[-3362356, 5330537, 206482198, 64101484, -166858324, -10190670, -10034213, -9548115,
        -15952542], 4294967296, (26079/4294967296 : ℚ), (1443265477/65536 : ℚ)⟩,
    ⟨[-2150299, 3424100, 162504165, 51000122, -310541803, -10625946, -10616632, -10873542,
        -15346802], 4294967296, (26127/4294967296 : ℚ), (1380167343/65536 : ℚ)⟩,
    ⟨[-1596133, 1930587, 113238542, 36053696, -373131013, -10806182, -10904514, -11533147,
        -14777392], 4294967296, (26129/4294967296 : ℚ), (1339642025/65536 : ℚ)⟩,
    ⟨[-1276429, 424452, 67322506, 23102647, -404673926, -10865870, -11045554, -11867942,
        -14293200], 4294967296, (13065/2147483648 : ℚ), (163753857/8192 : ℚ)⟩,
    ⟨[-1020762, -1240730, 15032167, 9605328, -424868471, -10845727, -11110206, -12052706,
        -13777073], 4294967296, (26131/4294967296 : ℚ), (640537103/32768 : ℚ)⟩,
    ⟨[-816304, -2880829, -42098453, -3707325, -435606713, -10743178, -11089707, -12085519,
        -13241943], 4294967296, (6533/1073741824 : ℚ), (1252757607/65536 : ℚ)⟩,
    ⟨[-484562, -6750027, -182905945, -31054585, -434991190, -10186392, -10682896, -11612856,
        -11973881], 4294967296, (26197/4294967296 : ℚ), (1189095749/65536 : ℚ)⟩,
    ⟨[-266987, -10579400, -329396666, -52578287, -415158377, -9024493, -9611532, -10326186,
        -10564704], 4294967296, (26345/4294967296 : ℚ), (1120291029/65536 : ℚ)⟩,
    ⟨[-109194, -13378584, -456198452, -66290904, -400768910, -6564180, -7101934, -7570571,
        -8554607], 4294967296, (15091/2147483648 : ℚ), (256119069/16384 : ℚ)⟩,
    ⟨[-60164, -13540853, -461932702, -66550681, -415193953, -4755109, -5181245, -5556816,
        -7208669], 4294967296, (31173/4294967296 : ℚ), (965196943/65536 : ℚ)⟩,
    ⟨[-28560, -11496395, -399839310, -59713851, -449573071, -2656727, -2926345, -3158585,
        -5421325], 4294967296, (35375/4294967296 : ℚ), (895897817/65536 : ℚ)⟩,
    ⟨[-15736, -9502794, -322065899, -49661477, -472575904, -1266257, -1428557, -1503976,
        -3890980], 4294967296, (36127/4294967296 : ℚ), (844058429/65536 : ℚ)⟩,
    ⟨[-7470, -6833217, -226242389, -34261421, -473478260, 76916, -16790, 78362, -1919401],
        4294967296, (39521/4294967296 : ℚ), (391728399/32768 : ℚ)⟩,
    ⟨[-3546, -4570301, -155116095, -20486996, -431229379, 1023720, 956422, 1095290, -31731],
        4294967296, (1411/134217728 : ℚ), (727206243/65536 : ℚ)⟩,
    ⟨[-1954, -3823366, -118865564, -13413350, -368303786, 1580995, 1517408, 1595036, 1298131],
        4294967296, (23155/2147483648 : ℚ), (685127877/65536 : ℚ)⟩,
    ⟨[-928, -2793687, -92816961, -10060214, -266749426, 2126355, 2058479, 2020240, 2618143],
        4294967296, (51357/4294967296 : ℚ), (635937149/65536 : ℚ)⟩,
    ⟨[-511, -2384289, -78202641, -9962641, -180255075, 2461294, 2412027, 2318986, 3357828],
        4294967296, (26107/2147483648 : ℚ), (74892489/8192 : ℚ)⟩,
    ⟨[-282, -1721950, -62783157, -9917584, -99759996, 2735714, 2704935, 2620485, 3818687],
        4294967296, (26313/2147483648 : ℚ), (282235945/32768 : ℚ)⟩,
    ⟨[-155, -1085974, -42527737, -8357864, -31875279, 2923621, 2924833, 2900443, 4032566],
        4294967296, (26413/2147483648 : ℚ), (531809887/65536 : ℚ)⟩,
    ⟨[-85, -237304, -16738818, -4846726, 20541561, 3011874, 3049295, 3103770, 4046995],
        4294967296, (26461/2147483648 : ℚ), (501037835/65536 : ℚ)⟩,
    ⟨[-40, 870260, 20696985, 1384695, 65441864, 2959514, 3040405, 3172630, 3861858], 4294967296,
        (26667/2147483648 : ℚ), (465064535/65536 : ℚ)⟩,
    ⟨[-19, 1899312, 57377855, 7722810, 93024422, 2726228, 2836431, 2998424, 3529194], 4294967296,
        (53993/4294967296 : ℚ), (107918531/16384 : ℚ)⟩,
    ⟨[-9, 2722321, 85752921, 12443555, 110397037, 2340550, 2461184, 2612193, 3105750], 4294967296,
        (27623/2147483648 : ℚ), (200340591/32768 : ℚ)⟩,
    ⟨[-4, 3123654, 101025816, 14835498, 122679467, 1854651, 1971753, 2091464, 2622125],
        4294967296, (28673/2147483648 : ℚ), (371913613/65536 : ℚ)⟩,
    ⟨[-2, 2954863, 102779666, 15058810, 131612286, 1339509, 1439274, 1523059, 2094640],
        4294967296, (30557/2147483648 : ℚ), (172605841/32768 : ℚ)⟩,
    ⟨[-1, 2943757, 96191720, 14054975, 135653364, 946731, 1025625, 1082787, 1651210], 4294967296,
        (61837/4294967296 : ℚ), (325237405/65536 : ℚ)⟩,
    ⟨[0, 2477813, 82789125, 11970818, 135115114, 497344, 560945, 591177, 1088372], 4294967296,
        (65065/4294967296 : ℚ), (150943601/32768 : ℚ)⟩,
    ⟨[0, 1834504, 67832819, 9605355, 126921480, 127402, 171715, 185416, 543329], 4294967296,
        (70175/4294967296 : ℚ), (280213851/65536 : ℚ)⟩,
    ⟨[0, 1785656, 56346149, 7843708, 114790853, -121648, -84597, -76516, 141882], 4294967296,
        (35629/2147483648 : ℚ), 0⟩]

/-- The certificate of `droopBand`. -/
def droopCert : StepBandCert where
  decay := {
    α := 1000000, lo := (51/8388608 : ℚ), hi := (18570965/8388608 : ℚ)
    γ := (550393867377/549755813888 : ℚ), β := 2025312626
    P := [[(89/1048576 : ℚ), (-809/8388608 : ℚ), (-385/4194304 : ℚ), (-403/4194304 : ℚ),
        (-785/8388608 : ℚ), (1589/8388608 : ℚ), (10315/8388608 : ℚ), (535/8388608 : ℚ),
        (8809/4194304 : ℚ)], [(-809/8388608 : ℚ), (1025/4194304 : ℚ), (29/262144 : ℚ),
        (1003/8388608 : ℚ), (883/8388608 : ℚ), (-5735/8388608 : ℚ), (-29695/8388608 : ℚ),
        (-1853/4194304 : ℚ), (-6395/2097152 : ℚ)], [(-385/4194304 : ℚ), (29/262144 : ℚ),
        (1041/8388608 : ℚ), (1027/8388608 : ℚ), (443/4194304 : ℚ), (433/2097152 : ℚ),
        (-22517/8388608 : ℚ), (-623/1048576 : ℚ), (-32163/8388608 : ℚ)], [(-403/4194304 : ℚ),
        (1003/8388608 : ℚ), (1027/8388608 : ℚ), (1443/8388608 : ℚ), (911/8388608 : ℚ),
        (-529/8388608 : ℚ), (-6921/8388608 : ℚ), (-745/1048576 : ℚ), (-2551/524288 : ℚ)],
        [(-785/8388608 : ℚ), (883/8388608 : ℚ), (443/4194304 : ℚ), (911/8388608 : ℚ),
        (717/4194304 : ℚ), (3/262144 : ℚ), (701/8388608 : ℚ), (637/8388608 : ℚ),
        (-23035/4194304 : ℚ)], [(1589/8388608 : ℚ), (-5735/8388608 : ℚ), (433/2097152 : ℚ),
        (-529/8388608 : ℚ), (3/262144 : ℚ), (1323067/8388608 : ℚ), (-544105/8388608 : ℚ),
        (-2317/524288 : ℚ), (-255115/8388608 : ℚ)], [(10315/8388608 : ℚ), (-29695/8388608 : ℚ),
        (-22517/8388608 : ℚ), (-6921/8388608 : ℚ), (701/8388608 : ℚ), (-544105/8388608 : ℚ),
        (8575263/8388608 : ℚ), (403/8192 : ℚ), (-1331197/8388608 : ℚ)], [(535/8388608 : ℚ),
        (-1853/4194304 : ℚ), (-623/1048576 : ℚ), (-745/1048576 : ℚ), (637/8388608 : ℚ),
        (-2317/524288 : ℚ), (403/8192 : ℚ), (389037/8388608 : ℚ), (843/8388608 : ℚ)],
        [(8809/4194304 : ℚ), (-6395/2097152 : ℚ), (-32163/8388608 : ℚ), (-2551/524288 : ℚ),
        (-23035/4194304 : ℚ), (-255115/8388608 : ℚ), (-1331197/8388608 : ℚ), (843/8388608 : ℚ),
        (4138459/4194304 : ℚ)]]
    decayW := ⟨[[1], [(18521449127/6141643884 : ℚ), 1], [(30577409675/98266302144 : ℚ),
        (455370657916116637439/1502935930115900226416 : ℚ), 1], [(-26203225007/67558082724 : ℚ),
        (6266799614691710423/93933495632243764151 : ℚ),
        (436039401881365888155523/4197456943925674580685644 : ℚ), 1],
        [(-1133275397/12283287768 : ℚ), (40730662931081986507/187866991264487528302 : ℚ),
        (232331646546143243770287/763173989804668105579208 : ℚ),
        (380615996150394307758841420375/7478711476806254180750975037698 : ℚ), 1],
        [(50356867621/341202438 : ℚ), (2844918485063274971754/93933495632243764151 : ℚ),
        (22968250395060520373132295/381586994902334052789604 : ℚ),
        (15562380642240141182167071914031/3739355738403127090375487518849 : ℚ),
        (106989378953727337477374202249894429/6243560541947974558952510607224131 : ℚ), 1],
        [(1935440985/37911382 : ℚ), (768234483454339011330/93933495632243764151 : ℚ),
        (-8812105878141639569354977/381586994902334052789604 : ℚ),
        (58471352470760666926176915104647/3739355738403127090375487518849 : ℚ),
        (152023721767057645751289934134489631/6243560541947974558952510607224131 : ℚ),
        (13428817331823016489209745279712040077501/16632942199283401848017297599926298727975 : ℚ),
        1], [(-831321950/170601219 : ℚ), (-121547750373189809928/93933495632243764151 : ℚ),
        (-2225454863039801258150685/95396748725583513197401 : ℚ),
        (-33868458287128659993995505783188/3739355738403127090375487518849 : ℚ),
        (91239372057893299550027786142694445/6243560541947974558952510607224131 : ℚ),
        (52802136221398016230365304251669588163/665317687971336073920691903997051949119 : ℚ),
        ((-18756397986476563878700127945610451376051351875)
        / 64983321467416034310145591033335026920785857238 : ℚ), 1], [(-12148952104/170601219 : ℚ),
        (-1990225958288970545352/93933495632243764151 : ℚ),
        (-18227290616915301193639277/381586994902334052789604 : ℚ),
        (-34788153784006953102574218589029/3739355738403127090375487518849 : ℚ),
        (-277497940851258024345305811320416524/6243560541947974558952510607224131 : ℚ),
        (366176493183876492775762339564043098680/665317687971336073920691903997051949119 : ℚ),
        ((-5947139194514394280527568310871908281308710150)
        / 32491660733708017155072795516667513460392928619 : ℚ),
        ((-22053082006585253184397931430305921191230868510016579)
        / 65658411964475158813533716514179476681762159669455040 : ℚ), 1]],
        [(2665644046875/21456437248 : ℚ), (1467710869253808814859375/4744000677477923684352 : ℚ),
        (1490574198837242393709390625/221616920511170183786397696 : ℚ),
        (58427433412548860787116992482015625/435733908630947006762585954451456 : ℚ),
        (97555633467937102483632978237877046875/8822247036191544131814526201270370304 : ℚ),
        (259889721863803153875270274998848417624609375
        / 14730407412375688585038422465581463371776 : ℚ),
        (2256365328729723413546721910879688434749508931875
        / 10900564999722370235116616155087699134365696 : ℚ),
        (16029885733514443069710380008344598799258339763050546875
        / 299443145321853086101150883481607804050981230152704 : ℚ), ((81 * 10 ^ 60
        + 588594073982872279092273032659804777505923053793787427590625)
        / 860597937300768801600749129094653236763192979219481100288 : ℚ)]⟩
    loW := ⟨[[1], [(-809/661 : ℚ), 1], [(-770/661 : ℚ), (-1587/111143 : ℚ), 1], [(-806/661 : ℚ),
        (3643/222286 : ℚ), (1227093/1289537 : ℚ), 1], [(-785/661 : ℚ), (-8567/111143 : ℚ),
        (-1642593/5158148 : ℚ), (-43328120/837871103 : ℚ), 1], [(1589/661 : ℚ),
        (-1252667/333429 : ℚ), (49026686/1289537 : ℚ), (-4867586288/837871103 : ℚ),
        (4553165615506/728047491783 : ℚ), 1], [(10315/661 : ℚ), (-5641780/333429 : ℚ),
        (-1194207801/10316296 : ℚ), (41680402528/837871103 : ℚ),
        (10109547298341/485364994522 : ℚ), (-272634538024203365/1664075701596031026 : ℚ), 1],
        [(535/661 : ℚ), (-2016851/666858 : ℚ), (-489512179/10316296 : ℚ),
        (-2750744575/837871103 : ℚ), (-469798445685/485364994522 : ℚ),
        (166083044629700269/1664075701596031026 : ℚ),
        (-765267304919804064521141/58493873675949547216436191 : ℚ), 1], [(17618/661 : ℚ),
        (-1327709/333429 : ℚ), (-1300053535/10316296 : ℚ), (-20985120836/837871103 : ℚ),
        (-99211598698079/1456094983566 : ℚ), (393163094491999699/1664075701596031026 : ℚ),
        (-19595226580638771876506357/58493873675949547216436191 : ℚ),
        (-40278293361753916234122809083166/9010504367327194253487694775505 : ℚ), 1]],
        [(661/8388608 : ℚ), (333429/2772434944 : ℚ), (1289537/116541882368 : ℚ),
        (837871103/21634840788992 : ℚ), (728047491783/14057144475189248 : ℚ),
        (277345950266005171/2035768337983602688 : ℚ),
        (58493873675949547216436191/83755672458084471797710848 : ℚ),
        (9010504367327194253487694775505/490682176669059779376174363312128 : ℚ),
        (1338608734803158890817987639070026527/37792794509897920166180452147679723520 : ℚ)]⟩
    hiW := ⟨[[1], [(809/18570253 : ℚ), 1], [(770/18570253 : ℚ), (-8616908857/172414724415507 : ℚ),
        1], [(62/1428481 : ℚ), (-18626615813/344829448831014 : ℚ),
        (-88542163578437983/1600864157687687050451 : ℚ), 1], [(785/18570253 : ℚ),
        (-8199084232/172414724415507 : ℚ), (-76386333423832984/1600864157687687050451 : ℚ),
        (-2917193210672749803678238/59454563923028387027590789323 : ℚ), 1], [(-1589/18570253 : ℚ),
        (17750281076/57471574805169 : ℚ), (-149280762153302895/1600864157687687050451 : ℚ),
        (242088615730238654939066/8493509131861198146798684189 : ℚ),
        (-5690798164886001899258254104559/1104043358218953503679111620878408124 : ℚ), 1],
        [(-10315/18570253 : ℚ), (91908667945/57471574805169 : ℚ),
        (3882591974912399799/3201728315375374100902 : ℚ),
        (22169718580044104726035774/59454563923028387027590789323 : ℚ),
        (-10370920630153203185626224729437/276010839554738375919777905219602031 : ℚ),
        (600706507701148732398542515576878180938504
        / 19042424928962478585880306147778673521949209 : ℚ), 1], [(-535/18570253 : ℚ),
        (22940596811/114943149610338 : ℚ), (859350745684204215/3201728315375374100902 : ℚ),
        (19083898677454026974803579/59454563923028387027590789323 : ℚ),
        (-37829206780541909031571920772007/1104043358218953503679111620878408124 : ℚ),
        (40928103074845334550674544120815260957009
        / 19042424928962478585880306147778673521949209 : ℚ),
        ((-15761641645221876639744256921919406417190289952001)
        / 380027958701130361383200934307547676869871928840537 : ℚ), 1], [(-17618/18570253 : ℚ),
        (11310507731/8210224972167 : ℚ), (5545721160168509019/3201728315375374100902 : ℚ),
        (130694311231382413894052932/59454563923028387027590789323 : ℚ),
        (684849673186890768365150814260731/276010839554738375919777905219602031 : ℚ),
        (281649923377931300024881074574768267133236
        / 19042424928962478585880306147778673521949209 : ℚ),
        (50388018237957073745851941611091884464024061527381
        / 380027958701130361383200934307547676869871928840537 : ℚ),
        (1562680972443657446663663515699756877209287273489772198
        / 531006624894336649358481876205566697275052626626836915849 : ℚ), 1]],
        [(18570253/8388608 : ℚ), (172414724415507/77889286438912 : ℚ),
        (1600864157687687050451/723159768274858672128 : ℚ),
        (59454563923028387027590789323/26858043760184386185819324416 : ℚ),
        (276010839554738375919777905219602031/124685257640306827911686079010308096 : ℚ),
        (19042424928962478585880306147778673521949209
        / 9261386947102379112590625175793581416251392 : ℚ),
        (380027958701130361383200934307547676869871928840537
        / 319478876196988159130688446387410725871222620422144 : ℚ),
        (6903086123626376441660264390672367064575684146148879906037
        / 3187905574583971758542010423139768902572022621247159402496 : ℚ), ((103 * 10 ^ 60
        + 284685942530773483394695171482266490209861406582587556225305) / (85 * 10 ^ 60
        + 661661954646760990418383357558200794136243541209560903581696) : ℚ)]⟩
    outputW := ⟨[[1], [(-440917890373902808023257/390094595332798294308936 : ℚ), 1],
        [(-633242072843774052810515/585141892999197441463404 : ℚ),
        (565612144378345227822870586/11859107507035302776170335189 : ℚ), 1],
        [(-221384119857926188896035/195047297666399147154468 : ℚ),
        (314700586906804129409207794/3953035835678434258723445063 : ℚ),
        (1787914936208117078741487867897/2438693338138568784326901135181 : ℚ), 1],
        [(-719763294959581150338839/650157658887997157181560 : ℚ),
        (-18474424705706837456273817/3953035835678434258723445063 : ℚ),
        (436951128581843724143265718932/2438693338138568784326901135181 : ℚ),
        (-37138416213367375207669249717571/2509959766606508813252573527775735 : ℚ), 1],
        [(225457870285422997708325/390094595332798294308936 : ℚ),
        (-9076820463572015151025693283/3953035835678434258723445063 : ℚ),
        (40394279504075091072923830658470/2438693338138568784326901135181 : ℚ),
        (-2073385468450451095362007964231589/501991953321301762650514705555147 : ℚ),
        (123338130207073921540464420238353155/389737207214843716662373781360750128 : ℚ), 1],
        [(11102861548275337695844625/1170283785998394882926808 : ℚ),
        (-146516341774879533725212001255/11859107507035302776170335189 : ℚ),
        (-132879922292007809628938053977423/2438693338138568784326901135181 : ℚ),
        (1725133512364716362655532180382569/59057876861329619135354671241782 : ℚ),
        (34824989290412166337026243454601099785/1753817432466796724980682016123375576 : ℚ),
        (-7230742017015551355022132973327633740214/4235102916557273045954449658021577632447 : ℚ),
        1], [(181660696261737919414375/390094595332798294308936 : ℚ),
        (-10061700651572301896063148889/3953035835678434258723445063 : ℚ),
        (-50966673359384122986906351040480/2438693338138568784326901135181 : ℚ),
        (-5103368648029077755898326999777487/1003983906642603525301029411110294 : ℚ),
        (22284752387880317535834742667916658765/7015269729867186899922728064493502304 : ℚ),
        ((-55417185797791890085757931426857568753655)
        / 1024894905806860077120976817241221787052174 : ℚ),
        ((-8752689190986670206723600891680120921785286147)
        / 84028404163924834515252012217290105339977528899 : ℚ), 1],
        [(4747539430246810047216665/195047297666399147154468 : ℚ),
        (-2624857814325175307045564098/564719405096919179817635009 : ℚ),
        (-152996069686250807036667445784783/2438693338138568784326901135181 : ℚ),
        (-1601328675232219522752790385860215/59057876861329619135354671241782 : ℚ),
        (-310905115114739864561350226908422775265/7015269729867186899922728064493502304 : ℚ),
        ((-259860775089893615033876720175066525579629)
        / 1024894905806860077120976817241221787052174 : ℚ),
        ((-167049804688288443222298376448664500274585360637)
        / 84028404163924834515252012217290105339977528899 : ℚ),
        ((-21531425266827918897734846901228818675988303703657633847)
        / 10150068866423833793772277091071008715495869420583262379 : ℚ), 1]],
        [(3949707777744582729877977/46722860529319105665381171200 : ℚ),
        (80582469684404611489438708419458052213/599664597053451887379927323038773095170048 : ℚ),
        (447413952574870947843137513203400687630079
        / 18230160093740660515334600561665836035134717952 : ℚ),
        (276293292580645737021263722850107783077739419
        / 5623243985362825921748716840337923963119114125312 : ℚ),
        (120661294916075096325629430058652269055813123019
        / 1808616619136641632132023661720911962783622994329600 : ℚ),
        (94015978477003975410619817722226098546706198722587933
        / 898672814686816229144694263971531092684817784536825856 : ℚ),
        (5138746481922244437331587566228394882758439059666265647547
        / 39061929813776457121936213551698318057345463754301611442176 : ℚ), ((294028 * 10 ^ 60
        + 192501784016071652076094854322202433930455990207779648395257) / (9871374 * 10 ^ 60
        + 23717490822558606865479862482466028120801489254209348960256) : ℚ),
        ((11300672180 * 10 ^ 60 + 190861118138370119133366471825235163774077187119601708461291)
        / (1950372111556 * 10 ^ 60
        + 746692790501834903274387402854019739129352932520491151785984) : ℚ)]⟩
    inputW := ⟨[[1]], [(102154971911/51872795536 : ℚ)]⟩ }
  xinf := [1, 0, 0, 0, 0, (-1/200 : ℚ), (-1/200 : ℚ), (-1/200 : ℚ), (-1/200 : ℚ)]
  g := (8393475/8388608 : ℚ)
  order := 10
  expTerms := 16
  points := droopPts.map StepBandCert.GridPointZ.toGridPoint

/-- The first `k` steps of `StepBandCert.rowsOkZ`: each consecutive pair of rows with its grid
data passes the integer step check `StepBandCert.stepOkZ`. -/
def stepsOkZ (c : StepBandCert) {n m p : ℕ} (G : RatLTI n m p) (v : List ℚ) (o : Fin p)
    (z : StepBandCert.IntData) : ℕ → List BandRow → List StepBandCert.GridPointZ → Bool
  | 0, _, _ => true
  | k + 1, b :: b' :: bs, q :: q' :: qs =>
    c.stepOkZ G v o z b b' q q' && stepsOkZ c G v o z k (b' :: bs) (q' :: qs)
  | _ + 1, _, _ => false

/-- `StepBandCert.rowsOkZ` in two parts: the first `k` steps, and the rest of the rows. This
splits the band check into several kernel checks. -/
theorem rowsOkZ_of_stepsOkZ (c : StepBandCert) {n m p : ℕ} (G : RatLTI n m p) (v : List ℚ)
    (o : Fin p) (z : StepBandCert.IntData) : ∀ (k : ℕ) (rows : List BandRow)
    (pts : List StepBandCert.GridPointZ),
    stepsOkZ c G v o z k rows pts = true →
      c.rowsOkZ G v o z (rows.drop k) (pts.drop k) = true → c.rowsOkZ G v o z rows pts = true
  | 0, _, _, _, hr => by simpa using hr
  | k + 1, b :: b' :: bs, q :: q' :: qs, hs, hr => by
    simp only [stepsOkZ, Bool.and_eq_true] at hs
    simp only [StepBandCert.rowsOkZ, hs.1, Bool.true_and]
    exact rowsOkZ_of_stepsOkZ c G v o z k _ _ hs.2 (by simpa using hr)
  | _ + 1, [], _, hs, _ => by simp [stepsOkZ] at hs
  | _ + 1, [_], _, hs, _ => by simp [stepsOkZ] at hs
  | _ + 1, _ :: _ :: _, [], hs, _ => by simp [stepsOkZ] at hs
  | _ + 1, _ :: _ :: _, [_], hs, _ => by simp [stepsOkZ] at hs

/-- The decay certificate of the band, the final state, the gain and the integer data are
accepted. -/
theorem droop_check_head : droopCert.decay.check droopLTI₀ = true ∧
    sumIsZero 9 (rowsMulVec 9 9 droopLTI₀.A droopCert.xinf) (rowsMulVec 9 1 droopLTI₀.B [1]) =
      true ∧ decide (0 ≤ droopCert.g) = true ∧ decide (droopCert.decay.γ ≤ droopCert.g ^ 2) =
      true ∧ droopCert.headOk 9 droopBand.rows droopCert.points = true ∧
      droopZ.ok droopCert droopLTI₀ = true := by
  decide +kernel

/-- Steps 1–12 of the band, in integer arithmetic. -/
theorem droop_steps₁ : stepsOkZ droopCert droopLTI₀ [1] 0 droopZ 12 droopBand.rows droopPts =
    true := by
  decide +kernel

/-- Steps 13–24 of the band. -/
theorem droop_steps₂ : stepsOkZ droopCert droopLTI₀ [1] 0 droopZ 12 (droopBand.rows.drop 12)
    (droopPts.drop 12) = true := by
  decide +kernel

/-- Steps 25–36 of the band. -/
theorem droop_steps₃ : stepsOkZ droopCert droopLTI₀ [1] 0 droopZ 12 (droopBand.rows.drop 24)
    (droopPts.drop 24) = true := by
  decide +kernel

/-- Steps 37–46 of the band and its last row. -/
theorem droop_steps₄ : stepsOkZ droopCert droopLTI₀ [1] 0 droopZ 10 (droopBand.rows.drop 36)
    (droopPts.drop 36) = true ∧
    droopCert.rowsOkZ droopLTI₀ [1] 0 droopZ (droopBand.rows.drop 46) (droopPts.drop 46) =
      true := by
  decide +kernel

/-- **The band is accepted** for the step response of `droopLTI₀` to the input `1`, from the
five checks above: the integer steps are rational steps (`StepBandCert.rowsOk_of_rowsOkZ`). -/
theorem droop_check : droopCert.check droopLTI₀ [1] 0 droopBand = true := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, hz⟩ := droop_check_head
  simp only [StepBandCert.check_eq, h₁, h₂, h₃, h₄, h₅, Bool.true_and]
  refine StepBandCert.rowsOk_of_rowsOkZ hz _ droopPts ?_
  refine rowsOkZ_of_stepsOkZ _ _ _ _ _ 12 _ _ droop_steps₁ ?_
  refine rowsOkZ_of_stepsOkZ _ _ _ _ _ 12 _ _ droop_steps₂ ?_
  refine rowsOkZ_of_stepsOkZ _ _ _ _ _ 12 _ _ droop_steps₃ ?_
  refine rowsOkZ_of_stepsOkZ _ _ _ _ _ 10 _ _ droop_steps₄.1 ?_
  exact droop_steps₄.2

/-- The state matrix of the nine-state realization `droopLTI` is exponentially stable, as
certified by the decay certificate of the step band. -/
theorem droop_stable : (toEuclideanCLM (𝕜 := ℝ) droopLTI.toSystem.A).IsExponentiallyStable := by
  have h := droop_check
  simp only [StepBandCert.check_eq, Bool.and_eq_true] at h
  exact (DecayCert.decayInequalities h.1.1.1.1.1).isExponentiallyStable

/-- The feedthrough `L_par / τ` of `droopLTI`, in ohms. -/
def droopD : ℚ := 483 / 569390

/-- The step response of `droopLTI₀` to the input `1`. -/
noncomputable def droop₀ (t : ℝ) : ℝ := stepResponse droopLTI₀.toSystem (realOfList 1 [1]) t 0

/-- The band encloses `droop₀` on `[0, ∞)`. -/
theorem droop₀_encloses : droopBand.Encloses droop₀ :=
  droopCert.encloses droop_check

/-- The **rail droop** `-ΔV (t)`, in volts, `t` seconds after the start of a load step of `ΔI`
amperes with rise time constant `τ`: the step response of `droopLTI`, whose transfer function is
`Z (s) / (1 + τ s)` (`droop_transferFunction`). -/
noncomputable def droop (ΔI t : ℝ) : ℝ := stepResponse droopLTI.toSystem (fun _ => ΔI) t 0

/-- The droop is `ΔI` times the feedthrough plus the step response of the strictly proper part. -/
theorem droop_eq (ΔI t : ℝ) : droop ΔI t = ΔI * (droopD + droop₀ t) := by
  have hv : (fun _ : Fin 1 => ΔI) = ΔI • realOfList 1 [1] := by
    funext i
    fin_cases i
    simp [realOfList, ofList_apply]
  have hD0 : droopLTI₀.toSystem.D = 0 := droopLTI₀.toSystem_D (by decide +kernel)
  have hK : droopLTI.toSystem.responseKernel = droopLTI₀.toSystem.responseKernel := by
    funext t
    rw [LTISystem.responseKernel_eq, LTISystem.responseKernel_eq]
    rfl
  have hD : (droopLTI.toSystem.D *ᵥ realOfList 1 [1]) 0 = droopD := by
    simp [RatLTI.toSystem, droopLTI, droopD, mulVec, dotProduct, realOfList, ofLists_apply,
      ofList_apply]
  simp only [droop, droop₀, stepResponse_def, hv, mulVec_smul,
    intervalIntegral.integral_smul, hD0, zero_mulVec, zero_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hD, Pi.zero_apply]
  rw [hK]
  ring

/-- **The droop at the start of the edge** is `ΔI · L_par / τ`, exactly: the inductive jump
`L_par di/dt` with `di/dt = ΔI / τ` at `t = 0`. -/
theorem droop_zero (ΔI : ℝ) : droop ΔI 0 = ΔI * (483 / 569390) := by
  rw [droop_eq, droop₀, stepResponse_def, droopLTI₀.toSystem_D (by decide +kernel)]
  simp [droopD]

/-- **Bounds on `[0, ∞)`**: for `ΔI ≥ 0`, `0.5 mV/A · ΔI ≤ droop ΔI t ≤ 8 mV/A · ΔI` at every
`t ≥ 0`. The upper estimate bounds the maximum droop. The lower one says the rail never
rises above its value before the step. -/
theorem droop_bounds {ΔI : ℝ} (hI : 0 ≤ ΔI) {t : ℝ} (ht : 0 ≤ t) :
    ΔI * (1 / 2000) ≤ droop ΔI t ∧ droop ΔI t ≤ ΔI * (8 / 1000) := by
  have hs : droopBand.settles (17 / 4000 - droopD) (15 / 4000) 0 = true := by decide +kernel
  have h := droop₀_encloses.abs_sub_le_of_settles hs (by simpa using ht)
  rw [droop_eq]
  rw [abs_le] at h
  push_cast [droopD] at h ⊢
  constructor <;> nlinarith [h.1, h.2]

/-- **A lower bound on the peak**: for `ΔI ≥ 0`, at some `t ≤ 1 µs` the droop is at least
`7.2 mV/A · ΔI`. With `droop_bounds`, the maximum droop lies in `[7.2, 8] mV/A · ΔI`. -/
theorem droop_peak {ΔI : ℝ} (hI : 0 ≤ ΔI) :
    ∃ t ∈ Icc (0 : ℝ) (1 / 1000000), ΔI * (9 / 1250) ≤ droop ΔI t := by
  have h : droopBand.rows.any (fun r => decide (r.t ≤ 1 / 1000000) &&
      decide (9 / 1250 - droopD ≤ r.lo)) = true := by decide +kernel
  obtain ⟨r, hr, hp⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨h0, hlo, -⟩ := droop₀_encloses.mem_rows r hr
  have h1 := (Rat.cast_le (K := ℝ)).2 hp.1
  have h2 := (Rat.cast_le (K := ℝ)).2 hp.2
  push_cast at h1
  refine ⟨r.t, ⟨h0, h1⟩, ?_⟩
  rw [droop_eq]
  push_cast [droopD] at h2 ⊢
  nlinarith

/-- **Settling**: for `ΔI ≥ 0`, the droop stays within `1 mV/A · ΔI` of its final value
`ΔI · 5 mΩ` from `1.3 µs` on, and within `0.5 mV/A · ΔI` from `2.2 µs` on. -/
theorem droop_settles {ΔI : ℝ} (hI : 0 ≤ ΔI) {t : ℝ} :
    (13 / 10000000 ≤ t → |droop ΔI t - ΔI * (1 / 200)| ≤ ΔI * (1 / 1000)) ∧
      (11 / 5000000 ≤ t → |droop ΔI t - ΔI * (1 / 200)| ≤ ΔI * (1 / 2000)) := by
  have hs₁ : droopBand.settles (1 / 200 - droopD) (1 / 1000) (13 / 10000000) = true := by
    decide +kernel
  have hs₂ : droopBand.settles (1 / 200 - droopD) (1 / 2000) (11 / 5000000) = true := by
    decide +kernel
  have key : ∀ t, droop ΔI t - ΔI * (1 / 200) = ΔI * (droop₀ t - ((1 / 200 - droopD : ℚ) : ℝ)) :=
    fun t => by rw [droop_eq]; push_cast; ring
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have ht' : ((13 / 10000000 : ℚ) : ℝ) ≤ t := by push_cast; linarith
    have h := droop₀_encloses.abs_sub_le_of_settles hs₁ ht'
    rw [key, abs_mul, abs_of_nonneg hI]
    push_cast at h ⊢
    exact mul_le_mul_of_nonneg_left h hI
  · have ht' : ((11 / 5000000 : ℚ) : ℝ) ≤ t := by push_cast; linarith
    have h := droop₀_encloses.abs_sub_le_of_settles hs₂ ht'
    rw [key, abs_mul, abs_of_nonneg hI]
    push_cast at h ⊢
    exact mul_le_mul_of_nonneg_left h hI

/-- **The final value** is `ΔI · R_DC` with `R_DC = 5 mΩ`, the regulator's `2 mΩ` plus the
static path's `3 mΩ`: the capacitors block DC. -/
theorem droop_tendsto (ΔI : ℝ) : Tendsto (droop ΔI) atTop (𝓝 (ΔI * (1 / 200))) := by
  have h := droopCert.tendsto_stepResponse droop_check
  have hy : droopCert.yinf droopLTI₀ 0 = 1 / 200 - droopD := by decide +kernel
  rw [hy] at h
  have e : droop ΔI = fun t => ΔI * (droopD + droop₀ t) := funext (droop_eq ΔI)
  rw [e]
  simp only [droop₀]
  convert (h.const_add (droopD : ℝ)).const_mul ΔI using 2
  push_cast
  ring

/-! ### Against the frequency-domain heuristic -/

/-- The admittance of `lumpLTI` at `ω = 3 · 10⁶ rad/s` is small: `|Y|² < (1 / 10.6 mΩ)²`. -/
theorem lump_point : lumpLTI.pointOk band₁ 3000000 = true ∧ 0 < lumpLTI.sqGainAt 0 0 3000000 ∧
    lumpLTI.sqGainAt 0 0 3000000 < (1 / (53 / 5000 : ℚ)) ^ 2 := by
  decide +kernel

/-- **The impedance exceeds `10.6 mΩ` in the first band**: at `ω = 3 · 10⁶ rad/s`, below
`2π · 1 MHz`, the driving-point impedance of the checked realization of `lumpText` has modulus
above `10.6 mΩ`. -/
theorem impedance_gt :
    (3000000 : ℝ) < 2 * π * 10 ^ 6 ∧ 53 / 5000 < ‖drivingPointImpedance
      (lumpParsed.netlist.sparseRealization lumpCert.dec lumpCert.real lumpParsed.probes)
      ((((3000000 : ℚ) : ℝ) : ℂ) * Complex.I)‖ := by
  refine ⟨by nlinarith [Real.pi_gt_d4], ?_⟩
  obtain ⟨hp, h0, h1⟩ := lump_point
  have hx := (lumpLTI.sq_norm_eq_sqGainAt hp 0 0).2.2
  have h0' := (Rat.cast_pos (K := ℝ)).2 h0
  have h1' := (Rat.cast_lt (K := ℝ)).2 h1
  push_cast at h1'
  rw [lump_realization]
  unfold drivingPointImpedance
  rw [norm_neg, norm_inv]
  exact lt_inv_of_sq_eq (norm_nonneg _) hx h0' h1' (by norm_num)

/-- **The heuristic `ΔI · max |Z|` overstates the droop**: for `ΔI > 0`, at every `t ≥ 0` the
droop is below `ΔI` times the impedance modulus at `ω = 3 · 10⁶ rad/s`, so below
`ΔI · max |Z|` on the first Table 7-9 band. -/
theorem droop_lt_heuristic {ΔI : ℝ} (hI : 0 < ΔI) {t : ℝ} (ht : 0 ≤ t) :
    droop ΔI t < ΔI * ‖drivingPointImpedance
      (lumpParsed.netlist.sparseRealization lumpCert.dec lumpCert.real lumpParsed.probes)
      ((((3000000 : ℚ) : ℝ) : ℂ) * Complex.I)‖ := by
  have h1 := (droop_bounds hI.le ht).2
  have h2 := impedance_gt.2
  calc droop ΔI t ≤ ΔI * (8 / 1000) := h1
    _ < _ := mul_lt_mul_of_pos_left (by linarith) hI

/-! ### What the band does not show -/

/-- The band does not certify settling within `0.5 mV/A` from `2 µs` on: the rows around `2 µs`
are too wide. (The untrusted simulation puts that settling time at about `2.0 µs`.) -/
theorem droop_settles_rejected :
    droopBand.settles (1 / 200 - droopD) (1 / 2000) (2 / 1000000) = false := by
  decide +kernel

end CslibFrontierTests.AM62PxPDNDroop
