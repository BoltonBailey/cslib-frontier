/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.DCThreshold
import CslibFrontier.Tactic.DecideParse

/-!
# Tests for DC thresholds of a netlist

Synthetic clients of `CslibFrontier.Languages.Electrical.DCThreshold`.

* `senseText` is a sense network with two resistors in series above the comparator input and two in
  parallel below it, and a filter capacitor, which is open at DC. The four resistors have `1 %`
  tolerance. `sense` requires the comparator to turn on between `7.8 V` and `8.9 V` and to turn off
  between `6.9 V` and `8 V`: accepted, so `sense_switches` holds for every admitted instance.
* `tightSense` asks for a turn-on by `8.5 V`: rejected, and `tightSense_violated` gives an admitted
  instance whose comparator input reaches an admitted reference only at a supply above `8.5 V`.
* On a two-resistor divider every corner crossing is `vref (1 + R1 / R2) + pinCurrent R1`
  (`pair_crossings`), also for a pin current that dominates the divider current.
* Data outside the scope is rejected: two elements that share one parameter, and an unknown node.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DCThreshold

open Cslib.Electrical Cslib.Electrical.Text

/-- Two resistors in series above the input `sense`, two in parallel below it, and a capacitor. -/
def senseText : String := "Sense network
R1 vin mid 47k
R2 mid sense 12k
R3 sense 0 27k
R4 sense 0 68k
C1 sense 0 10n
.end
"

/-- The netlist read from `senseText`. -/
def senseNet : ParsedNetlist where
  netlist := { nodes := 3, inputs := 0, branches := [⟨1, 2, .resistor 47000⟩,
    ⟨2, 3, .resistor 12000⟩, ⟨3, 0, .resistor 27000⟩, ⟨3, 0, .resistor 68000⟩,
    ⟨3, 0, .capacitor (1 / 10 ^ 8)⟩] }
  probes := []
  nodeNames := ["vin".toList, "mid".toList, "sense".toList]
  branchNames := ["R1".toList, "R2".toList, "R3".toList, "R4".toList, "C1".toList]

theorem senseText_parse : parse senseText = .ok senseNet := by decide_parse

/-- One element of nominal value `r` with relative tolerance `1 %`: the parameter is the factor. -/
def onePercent (n : String) (r : ℚ) : Tolerance := ⟨[(n.toList, r)], 99 / 100, 101 / 100⟩

/-- The threshold requirement: references `[2.0, 2.1] V` (rising) and `[1.8, 1.9] V` (falling),
and a pin current within `±1 µA`. -/
def sense : DCThreshold where
  tol := [onePercent "R1" 47000, onePercent "R2" 12000, onePercent "R3" 27000,
    onePercent "R4" 68000]
  nominal := [1, 1, 1, 1]
  supply := "vin".toList
  pin := "sense".toList
  rising := ⟨2, 21 / 10, -1 / 10 ^ 6, 1 / 10 ^ 6, 39 / 5, 89 / 10⟩
  falling := ⟨9 / 5, 19 / 10, -1 / 10 ^ 6, 1 / 10 ^ 6, 69 / 10, 8⟩

theorem sense_check : sense.check senseNet = true := by decide +kernel

/-- **The accepted case.** At every operating point of every netlist obtained from `senseText`
within the tolerances, with a pin current within `±1 µA`: an off comparator with a rising reference
in `[2.0, 2.1] V` turns on at any supply from `8.9 V` and not below `7.8 V`, and an on comparator
with a falling reference in `[1.8, 1.9] V` turns off at any supply up to `6.9 V` and not above
`8 V`. -/
theorem sense_switches {θ : List ℚ} (hθ : sense.tol.Admits θ) {V I : Fin 2 → ℝ}
    (h : sense.Behavior senseNet θ V I) (hi : |I 1| ≤ 1 / 10 ^ 6) :
    (∀ vr ∈ Set.Icc (2 : ℝ) (21 / 10), (89 / 10 ≤ V 0 → TurnsOn vr (V 1)) ∧
      (V 0 < 39 / 5 → ¬ TurnsOn vr (V 1))) ∧
    (∀ vf ∈ Set.Icc (9 / 5 : ℝ) (19 / 10), (V 0 ≤ 69 / 10 → TurnsOff vf (V 1)) ∧
      (8 < V 0 → ¬ TurnsOff vf (V 1))) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hi
  obtain ⟨hr, hf⟩ := DCThreshold.switches_of_check sense_check hθ h
  refine ⟨fun vr hv => ?_, fun vf hv => ?_⟩
  · have := (hr vr ⟨by simpa [sense] using hv, by constructor <;> simp [sense] <;> linarith⟩).2
    simpa [sense] using this
  · have := (hf vf ⟨by simpa [sense] using hv, by constructor <;> simp [sense] <;> linarith⟩).2
    simpa [sense] using this

/-- The same network with a turn-on required by `8.5 V`. -/
def tightSense : DCThreshold :=
  { sense with rising := { sense.rising with supplyHi := 17 / 2 } }

/-- **The rejected case**: the data are well posed, and at the corner with `R1`, `R2` high, `R3`,
`R4` low, the greatest reference and the greatest pin current the band is violated. -/
theorem tightSense_check : tightSense.check senseNet = false ∧
    tightSense.wellPosed senseNet = true ∧
    ∃ w ∈ tightSense.violations senseNet tightSense.rising,
      (w.θ = [101 / 100, 101 / 100, 99 / 100, 99 / 100] ∧ w.vref = 21 / 10 ∧
        w.pinCurrent = 1 / 10 ^ 6) ∧ 17 / 2 < w.supply := by
  decide +kernel

/-- **The requirement fails**: some admitted instance, reference and pin current have an operating
point whose input is just at the reference and whose supply is above `8.5 V`. -/
theorem tightSense_violated : ∃ θ, tightSense.tol.Admits θ ∧ ∃ V I,
    tightSense.Behavior senseNet θ V I ∧ tightSense.rising.Admits (V 1) (-I 1) ∧ 17 / 2 < V 0 := by
  obtain ⟨-, hw, w, hm, -, hs⟩ := tightSense_check
  obtain ⟨hθ, ha, ⟨I₀, hb⟩, -⟩ := DCThreshold.exists_of_mem_violations hw (by simp) hm
  exact ⟨w.θ, hθ, _, _, hb, by simpa using ha, by
    simpa using show ((17 / 2 : ℚ) : ℝ) < w.supply from Rat.cast_lt.2 hs⟩

/-! ### The two-resistor divider -/

/-- A two-resistor divider. -/
def pairNet : ParsedNetlist where
  netlist := { nodes := 2, inputs := 0, branches := [⟨1, 2, .resistor 39000⟩,
    ⟨2, 0, .resistor 15000⟩] }
  probes := []
  nodeNames := ["vin".toList, "sense".toList]
  branchNames := ["R1".toList, "R2".toList]

/-- The divider with pin currents in `[lo, hi]`. -/
def pair (lo hi : ℚ) : DCThreshold where
  tol := [onePercent "R1" 39000, onePercent "R2" 15000]
  nominal := [1, 1]
  supply := "vin".toList
  pin := "sense".toList
  rising := ⟨2, 21 / 10, lo, hi, 0, 10⟩
  falling := ⟨2, 21 / 10, lo, hi, 0, 10⟩

/-- Every corner crossing is `vref (1 + R1 / R2) + pinCurrent R1`, for a pin current of
`±1 µA`, and for one in `[-1, -0.5] mA`, which exceeds the current of the lower resistor. -/
theorem pair_crossings : ∀ q ∈
    [((-1 / 10 ^ 6, 1 / 10 ^ 6) : ℚ × ℚ), (-1 / 10 ^ 3, -1 / (2 * 10 ^ 3))],
    (pair q.1 q.2).wellPosed pairNet = true ∧
    ((pair q.1 q.2).crossings pairNet (pair q.1 q.2).rising).length = 16 ∧
    ((pair q.1 q.2).crossings pairNet (pair q.1 q.2).rising).all (fun w =>
      let r₁ := w.θ.getD 0 0 * 39000
      let r₂ := w.θ.getD 1 0 * 15000
      decide (w.supply = w.vref * (1 + r₁ / r₂) + w.pinCurrent * r₁)) = true := by
  decide +kernel

/-! ### Data outside the scope -/

/-- One parameter that sets two resistors, and a comparator input that is not a node: both are
rejected as not well posed. -/
theorem outOfScope : ({ sense with
      tol := [⟨[("R1".toList, 47000), ("R2".toList, 12000)], 99 / 100, 101 / 100⟩]
      nominal := [1] } : DCThreshold).wellPosed senseNet = false ∧
    ({ sense with pin := "sens".toList } : DCThreshold).wellPosed senseNet = false := by
  decide +kernel

end CslibFrontierTests.DCThreshold
