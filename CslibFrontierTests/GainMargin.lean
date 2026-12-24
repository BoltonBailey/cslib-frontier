/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the gain-margin checks and of loops named in a netlist)

import CslibFrontier.Languages.Electrical.ReturnRatio
import CslibFrontierTests.PLLBanerjee
import CslibFrontier.Tactic.DecideParse
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Tests for kernel-checked gain margins and loops named in netlist text

A `module` client of `CslibFrontier.Algorithms.LinearAlgebra.GainMarginCertificate` and
`CslibFrontier.Languages.Electrical.ReturnRatio`: every acceptance and rejection is closed by
`decide +kernel`, and the real statements come from the public soundness theorems. Frequencies
are angular, in rad/s, except where a statement says hertz.

* **Infinite gain margin** of the type II lead loop of `CslibFrontierTests.MarginCertificate`.
* **Banerjee's loop named in netlist text** (`pll2Text`), in the encoding of #9894: the return
  ratio of the VCO element `GVCO` has the characteristic polynomial and numerator of the
  hand-written loop of `CslibFrontierTests.MarginCertificate`, the rows R2 and R3 of #9894 hold
  for it over the loop-gain box, and its gain margin is infinite, because `T2 > T1` (Banerjee,
  *PLL Performance, Simulation, and Design*, 5th ed., TI SNAA106C, Table 14.2, p. 107).
* **A third-order charge-pump loop** (`pll3Text`) with a finite gain margin: for every gain
  factor `K ∈ [1/2, 3/2]` (`KVCO ∈ [10, 30] MHz/V`), the gain margin is at least `6`
  (`15.56 dB`) and the phase margin at least `arctan 0.85 > 40°`; a gain margin of `8`
  (`18.06 dB`) is refuted at `K = 3/2`. Numerically (untrusted, floating point): the phase
  crossover is at `489 kHz` for every `K`, with gain margins `26.7`, `20.7` and `17.2 dB` at
  `K = 1/2, 1, 3/2`, and phase margins `57.0°`, `50.2°` and `42.8°`.
* **The TIPD118 op-amp loop** (`CslibFrontierTests.TIPD118.tipdText`, repeated here as
  `tipdText`), named by the transconductance `G1` of the OPA1611 macromodel: phase margin
  `≥ 45°` with the crossover in `7.59–8.21 MHz`, the margin TI's guide calls "roughly 45°"
  (SLAU518 §2.1, p. 3). Numerically (untrusted): the crossover is at `7.90 MHz` with `46.05°`.
  This moves the phase margin of that pilot from numerical to certified, for the macromodel.
* **Rejections**: a resistor, a missing element, or another element's certificate does not name
  a loop; partitions that do not cover `(0, ∞)` are rejected.

A margin is not a stability proof (see the module documentation of the checkers); the stability
of the nominal TIPD118 circuit is `CslibFrontierTests.TIPD118.tipdText_check`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GainMargin

open Complex Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.PLLBanerjee

/-! ### Infinite gain margins of hand-written loops -/

/-- `L (s) = 27 (1 + s) / (s³ + 9 s²)` in controllable canonical form, as in
`CslibFrontierTests.MarginCertificate`. -/
def lead : RatLTI 3 1 1 :=
  ⟨[[0, 1, 0], [0, 0, 1], [0, 0, -9]], [[0], [0], [1]], [[27, 27, 0]], [[0]]⟩

/-- The type II loop with a lead network, `L (s) = 27 (1 + s) / (s² (s + 9))`, has no phase
crossover: `arg (-L (i ω)) = arctan ω - arctan (ω / 9) ∈ (0, π / 2)`. -/
theorem lead_noCrossover :
    lead.noPhaseCrossover 0 0 [⟨0, .noCrossover⟩] = true := by
  decide +kernel

/-! ### Banerjee's second-order loop, named in netlist text

The text `pll2Text`, its reading, the loop certificate `pll2Loop` of `GVCO` and the loop gain
`pll2L` are in `CslibFrontierTests.PLLBanerjee`, the pilot of #9894. -/

/-- The return ratio of `GVCO` is Banerjee's open loop `L₀ (s) = g (1 + s T2) / (s³ + s² / T1)`:
the characteristic polynomial and the numerator are exactly those of the hand-written model
`CslibFrontierTests.MarginCertificate.pll`. -/
example : (pll2L.charCoeffs == [0, 0, 3284375000000 / 19613541, 1] &&
    pll2L.numCoeffs 0 0 == [78125000000000000000000 / 320354503, 15000000000000 / 1421]) =
      true := by
  decide +kernel

/-- A gain bound is rejected where there is no phase crossover to bound: `|L| → ∞` as `ω → 0`. -/
example : pll2L.gainMarginGe 0 0 [⟨0, .gainBound⟩] 1 1 1 = false := by decide +kernel

/-- An empty partition, and one whose first band does not start at `0`, are rejected. -/
example : pll2L.noPhaseCrossover 0 0 [] = false := by decide +kernel
example : pll2L.noPhaseCrossover 0 0 [⟨1, .noCrossover⟩] = false := by decide +kernel

/-- #9894 R2 and R3 for the netlist loop, with the bands of
`CslibFrontierTests.MarginCertificate.pll_margin`. -/
theorem pll2_margin :
    pll2L.phaseMarginGe 0 0 (204204 / 5) (169641 / 2) (3 / 5) (7 / 5) 1 = true := by
  decide +kernel

/-- No phase crossover: the infinite gain margin of the netlist loop. -/
theorem pll2_noCrossover : pll2L.noPhaseCrossover 0 0 [⟨0, .noCrossover⟩] = true := by
  decide +kernel

/-- **#9894 R2 and R3 about the netlist.** For every loop gain `κ K₀`, `κ ∈ [0.6, 1.4]`, and every
frequency `f > 0` in hertz at which the return ratio `T` of `GVCO` in `pll2Text` crosses unity
gain: `6.5 kHz ≤ f ≤ 13.5 kHz` and the phase margin there is at least `45°`. -/
theorem pll2_R2_R3 {κ f : ℝ} (hκ₁ : 3 / 5 ≤ κ) (hκ₂ : κ ≤ 7 / 5) (hf : 0 < f)
    (hc : ‖(κ : ℂ) * pll2Parsed.netlist.returnRatio 2 pll2Loop ((2 * Real.pi * f : ℝ) * I)‖ = 1) :
    6500 ≤ f ∧ f ≤ 13500 ∧
      Real.pi / 4 ≤
        arg (-((κ : ℂ) *
          pll2Parsed.netlist.returnRatio 2 pll2Loop ((2 * Real.pi * f : ℝ) * I))) := by
  have := Real.pi_gt_d4
  have := Real.pi_lt_d4
  rw [← LoopCert.transferFunction_loopLTI] at hc ⊢
  have h := pll2L.phaseMargin_of_phaseMarginGe pll2_margin (K := κ) (by push_cast; linarith)
    (by push_cast; linarith) (by positivity) hc
  simp only [Rat.cast_one, Real.arctan_one] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  push_cast at h₁ h₂
  exact ⟨by nlinarith, by nlinarith, h₃⟩

/-- **Infinite gain margin about the netlist**: for every gain `c > 0` and every `ω > 0`, the
return difference `1 + c T (i ω)` of `GVCO` does not vanish. -/
theorem pll2_infinite_gainMargin {c ω : ℝ} (hc : 0 < c) (h0 : 0 < ω) :
    1 + (c : ℂ) * pll2Parsed.netlist.returnRatio 2 pll2Loop (ω * I) ≠ 0 := by
  rw [← LoopCert.transferFunction_loopLTI]
  exact pll2L.one_add_ne_zero_of_noPhaseCrossover pll2_noCrossover hc h0

/-! ### A third-order charge-pump loop with a finite gain margin -/

/-- A synthetic third-order type II charge-pump loop in the encoding of `pll2Text`, with round
values: `ICP = 2 mA`, `KVCO = 20 MHz/V`, `N = 50` (the value of `CE`), and the filter `C1 = 470 pF`
from the charge-pump node to ground, `C2 = 10 nF` in series with `R2 = 1 kΩ` to ground, and
`R3 = 1 kΩ` into `C3 = 220 pF` at the tuning node. -/
def pll3Text : String := ".title Third-order charge-pump PLL in error coordinates
IREF 0 te dc 0 ac 1
CE te 0 50
GVCO te 0 tune 0 20meg
GCP 0 cp te 0 2m
C1 cp 0 470p
C2 cp n2 10n
R2 n2 0 1k
R3 cp tune 1k
C3 tune 0 220p
.probe v tune
.end
"

/-- The netlist that `pll3Text` describes. -/
abbrev pll3Parsed : ParsedNetlist where
  netlist := { nodes := 4, inputs := 1
               branches := [
                 ⟨0, 1, .currentSource 0 (some 0)⟩,
                 ⟨1, 0, .capacitor 50⟩,
                 ⟨1, 0, .vccs 20000000 2 0⟩,
                 ⟨0, 3, .vccs (1/500) 1 0⟩,
                 ⟨3, 0, .capacitor (47/100000000000)⟩,
                 ⟨3, 4, .capacitor (1/100000000)⟩,
                 ⟨4, 0, .resistor 1000⟩,
                 ⟨3, 2, .resistor 1000⟩,
                 ⟨2, 0, .capacitor (11/50000000000)⟩] }
  probes := [.voltage 2 0]
  nodeNames := ["te".toList, "tune".toList, "cp".toList, "n2".toList]
  branchNames := ["IREF".toList, "CE".toList, "GVCO".toList, "GCP".toList, "C1".toList, "C2".toList,
    "R2".toList, "R3".toList, "C3".toList]

/-- **The reading of the third-order text.** -/
theorem pll3Text_parse : parse pll3Text = .ok pll3Parsed := by
  decide_parse

/-- The loop certificate of `GVCO` in `pll3Text`. -/
def pll3Loop : LoopCert where
  dec := {
    k := 4
    r := 9
    T := [[(5, 1)], [(9, 1)], [(12, 1)], [(8, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)],
      [(4, 1)], [(6, 1)], [(7, 1)], [(10, 1)], [(11, 1)]]
    Tᵢ := [[(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(0, 1)], [(9, 1)], [(10, 1)],
      [(3, 1)], [(1, 1)], [(11, 1)], [(12, 1)], [(2, 1)]]
    U := [[(0, 1)], [(2, 1)], [(3, 1)], [(1, 1)], [(8, 1)], [(4, 1)], [(9, 1)], [(10, 1)],
      [(6, 1)], [(7, 1)], [(11, 1)], [(12, 1)], [(5, 1)]]
    Uᵢ := [[(0, 1)], [(3, 1)], [(1, 1)], [(2, 1)], [(5, 1)], [(12, 1)], [(8, 1)], [(9, 1)],
      [(4, 1)], [(6, 1)], [(7, 1)], [(10, 1)], [(11, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]
    UE := [[(0, 50)], [(1, (-1/100000000 : ℚ)), (3, (1/100000000 : ℚ))], [(2, (11/50000000000
      : ℚ))], [(3, (47/100000000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
      [(8, 1)]]
    UF := [[(0, (-1)), (4, 1), (5, (-1))], [(1, (-1)), (8, 1)], [(2, (-1)), (3, (-1)), (6, 1),
      (8, (-1))], [(3, 1), (7, (-1))], [(4, (-1))], [(5, (-1))], [(6, (-1))], [(7, (-1000))],
      [(8, (-1000))]]
    K := [[], [(2, (1/1000 : ℚ)), (3, (-1/1000 : ℚ))], [(0, (-1/500 : ℚ)), (1, (1/1000 : ℚ)),
      (2, (-1/1000 : ℚ)), (3, (1/1000 : ℚ))], [(1, (-1/1000 : ℚ))], [], [], [(0, (-1/500 :
      ℚ))], [(1, (-1/1000 : ℚ))], [(2, (1/1000 : ℚ)), (3, (-1/1000 : ℚ))]]
    A := [[0, 0, 0, 0], [(200000000/47 : ℚ), (-104700000/47 : ℚ), (100000000/47 : ℚ),
      (-100000000/47 : ℚ)], [0, 0, (-50000000/11 : ℚ), (50000000/11 : ℚ)], [(200000000/47 :
      ℚ), (-100000000/47 : ℚ), (100000000/47 : ℚ), (-100000000/47 : ℚ)]] }
  real := {
    W := [[(0, (-1)), (1, 1)], [], [], [], [(0, (-1))], [(1, (-1))], [], [], []]
    B := [[(0, (1/50 : ℚ)), (1, (-1/50 : ℚ))], [], [], []] }

/-- **The loop named by `GVCO` is accepted.** -/
theorem pll3_loop : loopText pll3Text "GVCO" pll3Loop = true := by decide +kernel

/-- The loop gain of the margin checks: the return ratio of `GVCO` (branch `2`). -/
abbrev pll3L : RatLTI 4 1 1 := pll3Loop.loopLTI pll3Parsed.netlist 2

/-- **Gain margin `≥ 6` (15.56 dB) for every `KVCO ∈ [10, 30] MHz/V`**, that is every gain factor
`K ∈ [1/2, 3/2]`: no phase crossover below `3 Mrad/s`, and `|K T| ≤ 1/6` above. -/
theorem pll3_gainMargin :
    pll3L.gainMarginGe 0 0 [⟨0, .noCrossover⟩, ⟨3000000, .gainBound⟩] (1 / 2) (3 / 2) 6 =
      true := by
  decide +kernel

/-- **Gain margin `≥ 8` (18.06 dB) is refuted at `KVCO = 30 MHz/V`**: a phase crossover in
`[3.06, 3.09] Mrad/s` has `|K T| > 1/8`. -/
theorem pll3_gainMargin_refuted :
    pll3L.gainMarginRefuted 0 0 3060000 3090000 (3 / 2) 8 = true := by
  decide +kernel

/-- **Phase margin `≥ arctan 0.85 > 40°` over the box**, with every crossover in
`[360, 950] krad/s`. -/
theorem pll3_phaseMargin :
    pll3L.phaseMarginGe 0 0 360000 950000 (1 / 2) (3 / 2) (17 / 20) = true := by
  decide +kernel

/-- **The gain margin about the netlist**: for every `K ∈ [1/2, 3/2]`, every factor `c ∈ (0, 6)` and
every `ω > 0`, `1 + c K T (i ω) ≠ 0` for the return ratio `T` of `GVCO`. -/
theorem pll3_one_add_ne_zero {K c ω : ℝ} (hK₁ : 1 / 2 ≤ K) (hK₂ : K ≤ 3 / 2) (hc₀ : 0 < c)
    (hc : c < 6) (h0 : 0 < ω) :
    1 + (c : ℂ) * ((K : ℂ) * pll3Parsed.netlist.returnRatio 2 pll3Loop (ω * I)) ≠ 0 := by
  rw [← LoopCert.transferFunction_loopLTI]
  exact pll3L.one_add_ne_zero_of_gainMarginGe pll3_gainMargin (by push_cast; linarith)
    (by push_cast; linarith) hc₀ (by push_cast; linarith) h0

/-- **The refutation about the netlist**: at `K = 3/2`, some `ω ∈ [3.06, 3.09] Mrad/s` and some
factor `c ∈ (0, 8)` give `1 + c K T (i ω) = 0`. -/
theorem pll3_exists_one_add_eq_zero :
    ∃ ω : ℝ, 3060000 ≤ ω ∧ ω ≤ 3090000 ∧ ∃ c : ℝ, 0 < c ∧ c < 8 ∧
      1 + (c : ℂ) * (((3 / 2 : ℝ) : ℂ) * pll3Parsed.netlist.returnRatio 2 pll3Loop (ω * I)) =
        0 := by
  obtain ⟨ω, h₁, h₂, c, hc₀, hc, h⟩ := pll3L.exists_one_add_eq_zero_of_gainMarginRefuted
    pll3_gainMargin_refuted
  refine ⟨ω, by exact_mod_cast h₁, by exact_mod_cast h₂, c, hc₀, by exact_mod_cast hc, ?_⟩
  rw [← LoopCert.transferFunction_loopLTI]
  have e : (((3 / 2 : ℚ) : ℝ) : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e] at h
  exact h

/-! ### The TIPD118 op-amp loop, named by the macromodel's transconductance -/

/-- TIPD118 (SLAU518, Figure A-1) with the OPA1611 macromodel, the text of
`CslibFrontierTests.tipdText` (`C2 = 1200 pF`, `C9 = 68 nF`, `R4 = 8.2 Ω`). -/
def tipdText : String := ".title TIPD118 with an OPA1611 macromodel
V1 vin 0 dc 0 ac 1
R3 vin 0 49.9
C1 vin n1 1u
R1 n1 inm 100k
R2 inm vout 1k
C2 inm opout 1200p
R5 vcm 0 1k
C10 vcm 0 0.1u
G1 0 u1p vcm inm 1m
RP1 u1p 0 3.162278g
CP1 u1p 0 3.979p
E1 u1e 0 u1p 0 1
RO1 u1e u1z 0.722
LO1 u1z opout 893n
RL1 u1z opout 58.8
R4 opout vout 8.2
C9 vout 0 68n
.probe v vout
.end
"

/-- The netlist that `tipdText` describes. -/
abbrev tipdParsed : ParsedNetlist where
  netlist := { nodes := 9, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 0, .resistor (499/10)⟩,
                 ⟨1, 2, .capacitor (1/1000000)⟩,
                 ⟨2, 3, .resistor 100000⟩,
                 ⟨3, 4, .resistor 1000⟩,
                 ⟨3, 5, .capacitor (3/2500000000)⟩,
                 ⟨6, 0, .resistor 1000⟩,
                 ⟨6, 0, .capacitor (1/10000000)⟩,
                 ⟨0, 7, .vccs (1/1000) 6 3⟩,
                 ⟨7, 0, .resistor 3162278000⟩,
                 ⟨7, 0, .capacitor (3979/1000000000000000)⟩,
                 ⟨8, 0, .vcvs 1 7 0⟩,
                 ⟨8, 9, .resistor (361/500)⟩,
                 ⟨9, 5, .inductor (893/1000000000)⟩,
                 ⟨9, 5, .resistor (294/5)⟩,
                 ⟨5, 4, .resistor (41/5)⟩,
                 ⟨4, 0, .capacitor (17/250000000)⟩] }
  probes := [.voltage 4 0]
  nodeNames := ["vin".toList, "n1".toList, "inm".toList, "vout".toList, "opout".toList,
    "vcm".toList, "u1p".toList, "u1e".toList, "u1z".toList]
  branchNames := ["V1".toList, "R3".toList, "C1".toList, "R1".toList, "R2".toList, "C2".toList,
    "R5".toList, "C10".toList, "G1".toList, "RP1".toList, "CP1".toList, "E1".toList, "RO1".toList,
    "LO1".toList, "RL1".toList, "R4".toList, "C9".toList]

/-- **The reading of the TIPD118 text.** -/
theorem tipdText_parse : parse tipdText = .ok tipdParsed := by
  decide_parse

/-- The loop certificate of `G1` in `tipdText`. -/
def tipdLoop : LoopCert where
  dec := {
    k := 6
    r := 20
    T := [[(19, 1)], [(22, 1)], [(25, 1)], [(14, 1)], [(11, 1)], [(16, 1)], [(18, 1)], [(15, 1)],
    [(0, 1)], [(10, 1)], [(1, 1)], [(3, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(9, 1)], [(17, 1)],
    [(20, 1)], [(12, 1)], [(13, 1)], [(21, 1)], [(8, 1)], [(23, 1)], [(24, 1)], [(4, 1)], [(2, 1)]]
    Tᵢ := [[(8, 1)], [(10, 1)], [(25, 1)], [(11, 1)], [(24, 1)], [(12, 1)], [(13, 1)], [(14, 1)],
    [(21, 1)], [(15, 1)], [(9, 1)], [(4, 1)], [(18, 1)], [(19, 1)], [(3, 1)], [(7, 1)], [(5, 1)],
    [(16, 1)], [(6, 1)], [(0, 1)], [(17, 1)], [(20, 1)], [(1, 1)], [(22, 1)], [(23, 1)], [(2, 1)]]
    U := [[(4, 1), (15, 1)], [(15, 1)], [(3, 1), (24, 1)], [(2, 1)], [(24, 1)], [(5, 1)], [(0,
    1)], [(17, 1)], [(21, 1)], [(8, 1)], [(9, 1)], [(10, 1)], [(18, 1)], [(19, 1)], [(25, 1)],
    [(7, 1)], [(12, 1)], [(16, 1)], [(6, 1)], [(13, 1)], [(14, 1)], [(20, 1)], [(1, 1)], [(22,
    1)], [(23, 1)], [(11, 1)]]
    Uᵢ := [[(6, 1)], [(22, 1)], [(3, 1)], [(2, 1), (4, (-1))], [(0, 1), (1, (-1))], [(5, 1)],
    [(18, 1)], [(15, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(25, 1)], [(16, 1)], [(19, 1)], [(20,
    1)], [(1, 1)], [(17, 1)], [(7, 1)], [(12, 1)], [(13, 1)], [(21, 1)], [(8, 1)], [(23, 1)],
    [(24, 1)], [(4, 1)], [(14, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)]]
    UE := [[(0, (3979/1000000000000000 : ℚ))], [(1, (893/1000000000 : ℚ))], [(2,
    (17/250000000 : ℚ))], [(3, (3/2500000000 : ℚ))], [(4, (1/1000000 : ℚ))], [(5,
    (1/10000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(1, (1/1000 : ℚ)), (6,
    1)], [(0, (1/3162278000 : ℚ)), (7, 1)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(9, (-1)),
    (12, 1)], [(13, 1)], [(11, (-1)), (14, 1)], [(14, (-500/361 : ℚ)), (15, 1)], [(15,
    (-361/500 : ℚ)), (16, 1)], [(17, 1)], [(16, (-500/29761 : ℚ)), (17, (5/41 : ℚ)), (18, 1)],
    [(12, (-1/100000 : ℚ)), (13, (1/1000 : ℚ)), (18, (123240301/16930500000 : ℚ)), (19, 1)]]
    UF := [[(0, (-3162278000))], [(1, (-1000))], [(2, (-1)), (3, (-1)), (4, (-1))], [(3,
    (-499/10 : ℚ)), (9, 1)], [(4, 1), (12, (-1))], [(5, (-1)), (13, 1), (17, 1)], [(6, (-1))],
    [(7, (-1)), (10, 1)], [(8, (-1)), (14, (-1))], [(9, (-1))], [(10, (-1))], [(11, (-1))], [(12,
    (-100000)), (18, (-1))], [(13, (-1000)), (18, 1)], [(14, (-361/500 : ℚ)), (15, (-1))], [(15,
    (-500/361 : ℚ)), (16, (-1))], [(16, (-29761/500 : ℚ)), (18, (-1))], [(17, (-41/5 : ℚ)), (18,
    1)], [(18, (-169305/1220201 : ℚ)), (19, 1)], [(19, (-17053740301/16930500000 : ℚ))]]
    K := [[(0, (-1/3162278000 : ℚ))], [(5, (-1/1000 : ℚ))], [(0, (-20500/17053740301 : ℚ)), (1,
    (-1205400/17053740301 : ℚ)), (2, (-150025201/17053740301000 : ℚ)), (3,
    (-169305/17053740301 : ℚ)), (4, (-170525201/17053740301000 : ℚ))], [], [(0,
    (20500/17053740301 : ℚ)), (1, (1205400/17053740301 : ℚ)), (2,
    (150025201/17053740301000 : ℚ)), (3, (169305/17053740301 : ℚ)), (4,
    (170525201/17053740301000 : ℚ))], [(0, (-252050000/17053740301 : ℚ)), (1,
    (-14820540000/17053740301 : ℚ)), (2, (252200025201/17053740301000 : ℚ)), (3,
    (-1901195/17053740301 : ℚ)), (4, (150025201/17053740301000 : ℚ))], [(5, (1/1000 : ℚ))], [(0,
    (1/3162278000 : ℚ))], [(0, (252070500/17053740301 : ℚ)), (1, (14821745400/17053740301 : ℚ)),
    (2, (-252050000/17053740301 : ℚ)), (3, (2070500/17053740301 : ℚ)), (4,
    (20500/17053740301 : ℚ))], [(4, 1)], [], [(0, (-1))], [(0, (20500/17053740301 : ℚ)), (1,
    (1205400/17053740301 : ℚ)), (2, (150025201/17053740301000 : ℚ)), (3,
    (169305/17053740301 : ℚ)), (4, (170525201/17053740301000 : ℚ))], [(0,
    (-2050000/17053740301 : ℚ)), (1, (-120540000/17053740301 : ℚ)), (2,
    (2051220201/17053740301000 : ℚ)), (3, (-16930500/17053740301 : ℚ)), (4,
    (1220201/17053740301000 : ℚ))], [(0, (-252070500/17053740301 : ℚ)), (1,
    (-14821745400/17053740301 : ℚ)), (2, (252050000/17053740301 : ℚ)), (3,
    (-2070500/17053740301 : ℚ)), (4, (-20500/17053740301 : ℚ))], [(0,
    (-887986600/897565279 : ℚ)), (1, (2816131626/4487826395 : ℚ)), (2, (-9577900/897565279 : ℚ)),
    (3, (78679/897565279 : ℚ)), (4, (779/897565279 : ℚ))], [(0, (-252070500/17053740301 : ℚ)),
    (1, (2231994901/17053740301 : ℚ)), (2, (252050000/17053740301 : ℚ)), (3,
    (-2070500/17053740301 : ℚ)), (4, (-20500/17053740301 : ℚ))], [(0,
    (-250000000/17053740301 : ℚ)), (1, (-14700000000/17053740301 : ℚ)), (2,
    (250148805/17053740301 : ℚ)), (3, (15029305/17053740301 : ℚ)), (4,
    (148805/17053740301 : ℚ))], [(0, (-2050000000/17053740301 : ℚ)), (1,
    (-120540000000/17053740301 : ℚ)), (2, (-15002520100/17053740301 : ℚ)), (3,
    (123240301/17053740301 : ℚ)), (4, (1220201/17053740301 : ℚ))], [(0,
    (2070500/17053740301 : ℚ)), (1, (121745400/17053740301 : ℚ)), (2,
    (-1901195/17053740301 : ℚ)), (3, (17099805/17053740301 : ℚ)), (4, (169305/17053740301 : ℚ))]]
    A := [[(-500000000000/6291352081 : ℚ), 0, 0, 0, 0, 0],
    [(14821745400000000000/15228990088793 : ℚ), (-131241300178800000000/15228990088793 : ℚ),
    (-14820540000000000000/15228990088793 : ℚ), (121745400000000000/15228990088793 : ℚ),
    (1205400000000000/15228990088793 : ℚ), 0], [(63012500000000000/289913585117 : ℚ),
    (3705135000000000000/289913585117 : ℚ), (-63050006300250000/289913585117 : ℚ),
    (27958750000000/17053740301 : ℚ), (-37506300250000/289913585117 : ℚ), 0],
    [(-5176250000000000/51161220903 : ℚ), (-101454500000000000/17053740301 : ℚ),
    (4752987500000000/51161220903 : ℚ), (-14249837500000000/17053740301 : ℚ),
    (-141087500000000/17053740301 : ℚ), 0], [(-20500000000/17053740301 : ℚ),
    (-1205400000000/17053740301 : ℚ), (-150025201000/17053740301 : ℚ),
    (-169305000000/17053740301 : ℚ), (-170525201000/17053740301 : ℚ), 0], [0, 0, 0, 0, 0, -10000]] }
  real := { W := [[], [], [(0, (170622495085299/8509816410199000 : ℚ))], [(0, (-10/499 : ℚ))],
    [(0, (-170525201/17053740301000 : ℚ))], [(0, (-150025201/17053740301000 : ℚ))], [], [(1,
    (-1))], [(0, (-20500/17053740301 : ℚ))], [(0, (-1))], [(1, (-1))], [], [(0,
    (-170525201/17053740301000 : ℚ))], [(0, (-1220201/17053740301000 : ℚ))], [(0,
    (20500/17053740301 : ℚ))], [(0, (-779/897565279 : ℚ))], [(0, (20500/17053740301 : ℚ))], [(0,
    (-148805/17053740301 : ℚ))], [(0, (-1220201/17053740301 : ℚ))], [(0,
    (-169305/17053740301 : ℚ))]]
            B := [[(1, (1000000000000000/3979 : ℚ))], [(0,
    (-1205400000000000/15228990088793 : ℚ))], [(0, (37506300250000/289913585117 : ℚ))], [(0,
    (141087500000000/17053740301 : ℚ))], [(0, (170525201000/17053740301 : ℚ))], []] }

/-- **The loop named by `G1` in the TIPD118 text is accepted.** -/
theorem tipd_loop : loopText tipdText "G1" tipdLoop = true := by decide +kernel

/-- The loop gain of the margin checks: the return ratio of `G1` (branch `8`). -/
abbrev tipdL : RatLTI 6 1 1 := tipdLoop.loopLTI tipdParsed.netlist 8

/-- **TI's "roughly 45°" (SLAU518 §2.1, p. 3), certified for the macromodel**: phase margin
`≥ 45°` with the crossover in `[47.7, 51.6] Mrad/s` (`7.59–8.21 MHz`). -/
theorem tipd_phaseMargin : tipdL.phaseMarginGe 0 0 47700000 51600000 1 1 1 = true := by
  decide +kernel

/-- **The phase margin about the netlist**: every gain crossover `ω > 0` of the return ratio `T` of
`G1` in TIPD118 lies in `[47.7, 51.6] Mrad/s` and has `π / 4 ≤ arg (-T (i ω))`. -/
theorem tipd_phaseMargin_ge {ω : ℝ} (h0 : 0 < ω)
    (hc : ‖tipdParsed.netlist.returnRatio 8 tipdLoop (ω * I)‖ = 1) :
    47700000 ≤ ω ∧ ω ≤ 51600000 ∧
      Real.pi / 4 ≤ arg (-tipdParsed.netlist.returnRatio 8 tipdLoop (ω * I)) := by
  rw [← LoopCert.transferFunction_loopLTI] at hc ⊢
  have h := tipdL.phaseMargin_of_phaseMarginGe tipd_phaseMargin (K := 1) (by simp) (by simp)
    h0 (by rw [ofReal_one, one_mul]; exact hc)
  simp only [ofReal_one, one_mul, Rat.cast_one, Real.arctan_one] at h
  push_cast at h
  exact h

/-! ### Elements that do not name a loop -/

/-- A resistor does not name a loop, and neither does a missing element. -/
example : loopText pll3Text "R2" pll3Loop = false := by decide +kernel
example : loopText pll3Text "G9" pll3Loop = false := by decide +kernel

/-- A certificate for one loop is not accepted for another: the certificate of `GVCO` is rejected
for the charge-pump transconductance `GCP`. -/
example : loopText pll3Text "GCP" pll3Loop = false := by decide +kernel

end CslibFrontierTests.GainMargin
