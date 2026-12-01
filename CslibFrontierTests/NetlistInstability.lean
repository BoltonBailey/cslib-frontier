/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Control.Except
import CslibFrontier.Languages.Electrical.NetlistInstability

/-! # Tests for the end-to-end circuit instability checker

Every certificate below was produced by an untrusted exact generator and is checked by the
kernel (`decide +kernel`), together with the reading of the text.

* **Negative-resistance oscillator** (`oscText`): a tank of `C = 1 µF` and `L = 1 mH` with a
  `1 kΩ` loss resistor and a VCCS of `1.5 mS` that feeds the tank voltage back into the tank,
  a negative conductance of `-1.5 mS`. The net conductance is `-0.5 mS`, so the reduced matrix
  is `A = [[500, -10⁶], [1000, 0]]` in the state `(v, i_L)`, with eigenvalues
  `250 ± i √(10⁹ - 250²)`. The instability certificate at the rate `ε = 125 s⁻¹`, with the
  exact solution `P` of `(A - ε)ᵀ P + P (A - ε) = -1` (negative definite) and `x₀ = (1, 0)`, is
  accepted end to end: some trajectory of the circuit with zero input is unbounded
  (`osc_unbounded`). Consequently no stability certificate is accepted for this text
  (`osc_checkText_eq_false`).
* **The damped tank** (`dampedText`): the same circuit with a `0.5 mS` VCCS, so the net
  conductance is `+0.5 mS` and `A = [[-500, -10⁶], [1000, 0]]`. Its stability certificate is
  accepted, so every instability certificate with a nonnegative rate is rejected
  (`damped_checkInstabilityText_eq_false`). A negative rate is not refuted: the certificate at
  `ε = -1000 s⁻¹` is accepted and bounds below how fast the tank settles.
* **Corrupted certificates** of the oscillator are rejected: the rate `1000 s⁻¹` (above the
  spectral abscissa `250 s⁻¹`), a zero `x₀`, and a decoupling with another state matrix.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.NetlistInstability

open Set Filter Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

/-! ### Negative-resistance oscillator -/

/-- An LC tank with a loss resistor and a VCCS of negative conductance. -/
def oscText : String := ".title Negative-resistance LC oscillator
C1 /tank 0 1u
L1 /tank 0 1m
R1 /tank 0 1k
G1 0 /tank /tank 0 1.5m
.end
"

/-- The netlist that `oscText` describes. -/
abbrev oscParsed : ParsedNetlist where
  netlist := { nodes := 1, inputs := 0
               branches := [⟨1, 0, .capacitor (1/1000000)⟩, ⟨1, 0, .inductor (1/1000)⟩,
                 ⟨1, 0, .resistor 1000⟩, ⟨0, 1, .vccs (3/2000) 1 0⟩] }
  probes := []
  nodeNames := ["/tank".toList]
  branchNames := ["C1".toList, "L1".toList, "R1".toList, "G1".toList]

/-- **The reading of the text.** -/
theorem oscText_parse : parse oscText = .ok oscParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The decoupling of the oscillator: the state is the tank voltage and the inductor current. -/
def oscDec : SparseDecouplingCert where
  k := 2
  r := 3
  T := [[(1, 1)], [(2, 1)], [(0, 1)], [(3, 1)], [(4, 1)]]
  Tᵢ := [[(2, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(4, 1)]]
  U := [[(0, 1)], [(2, 1)], [(1, 1)], [(3, 1)], [(4, 1)]]
  Uᵢ := [[(0, 1)], [(2, 1)], [(1, 1)], [(3, 1)], [(4, 1)]]
  LE := [[(0, 1)], [(1, 1)]]
  UE := [[(0, (1/1000000 : ℚ))], [(1, (1/1000 : ℚ))]]
  LF := [[(0, 1)], [(1, 1)], [(2, 1)]]
  UF := [[(0, (-1)), (1, (-1)), (2, 1)], [(1, (-1000))], [(2, (-1))]]
  K := [[(0, (-1/2000 : ℚ)), (1, 1)], [(0, (-1/1000 : ℚ))], [(0, (-3/2000 : ℚ))]]
  A := [[500, (-1000000)], [1000, 0]]

/-- The instability certificate of `oscText` at the rate `125 s⁻¹`. -/
def oscCert : NetlistInstabilityCert where
  dec := oscDec
  z₀ := [0, 0, 0, 0, 0]
  P := [[(-32031/15999250 : ℚ), (2006/7999625 : ℚ)],
    [(2006/7999625 : ℚ), (-32032003/15999250 : ℚ)]]
  inst := ⟨125, [1, 0], ⟨[[1], [0, 1]], [1, 1]⟩⟩

/-- **The certificate is accepted against the text.** -/
theorem oscText_check : checkInstabilityText oscText oscCert = true := by decide +kernel

/-- **The oscillator has an unbounded trajectory.** The text parses to a netlist with a
trajectory with zero input whose node potentials and branch currents tend to infinity. -/
theorem osc_unbounded : ∃ P, parse oscText = .ok P ∧ ∃ φ i,
    P.netlist.IsTrajectoryOn 0 φ i (Ici 0) ∧
      Tendsto (fun t => ‖WithLp.toLp 2 (Fin.append (φ t) (i t))‖) atTop atTop := by
  obtain ⟨P, hP, g⟩ := exists_parse_of_checkInstabilityText oscText_check
  exact ⟨P, hP, g.exists_tendsto_norm_atTop (by decide)⟩

/-- **No stability certificate is accepted for the oscillator.** -/
theorem osc_checkText_eq_false (stab : NetlistCert) : checkText oscText stab = false := by
  rcases h : checkText oscText stab
  · rfl
  · have := checkInstabilityText_eq_false_of_checkText (cert := oscCert) h (by decide)
    rw [oscText_check] at this
    exact absurd this.symm Bool.false_ne_true

/-! ### Corrupted certificates -/

/-- A rate above the spectral abscissa `250 s⁻¹` is rejected. -/
example : checkInstabilityText oscText
    { oscCert with inst := { oscCert.inst with rate := 1000 } } = false := by
  decide +kernel

/-- A zero initial state is rejected. -/
example : checkInstabilityText oscText
    { oscCert with inst := { oscCert.inst with x₀ := [0, 0] } } = false := by
  decide +kernel

/-- A decoupling with another state matrix is rejected. -/
example : checkInstabilityText oscText
    { oscCert with dec := { oscDec with A := [[400, (-1000000)], [1000, 0]] } } = false := by
  decide +kernel

/-! ### The damped tank -/

/-- The same tank with a weaker VCCS: the net conductance is positive. -/
def dampedText : String := ".title Damped LC tank
C1 /tank 0 1u
L1 /tank 0 1m
R1 /tank 0 1k
G1 0 /tank /tank 0 0.5m
.end
"

/-- The decoupling of the damped tank. -/
def dampedDec : SparseDecouplingCert :=
  { oscDec with
    K := [[(0, (1/2000 : ℚ)), (1, 1)], [(0, (-1/1000 : ℚ))], [(0, (-1/2000 : ℚ))]]
    A := [[(-500), (-1000000)], [1000, 0]] }

/-- The stability certificate of `dampedText`. -/
def dampedCert : NetlistCert where
  dec := dampedDec
  real := ⟨[[], [], []], [[], []]⟩
  z₀ := [0, 0, 0, 0, 0]
  P := [[(1001/1000000 : ℚ), (1/2000000 : ℚ)], [(1/2000000 : ℚ), (4004001/4000000 : ℚ)]]
  lyap := ⟨⟨[[1], [(1/2002 : ℚ), 1]], [(1001/1000000 : ℚ), (801601/800800 : ℚ)]⟩,
    ⟨[[1], [0, 1]], [1, 1]⟩⟩

/-- **The damped tank is certified stable.** -/
theorem dampedText_check : checkText dampedText dampedCert = true := by decide +kernel

/-- **Every instability certificate with a nonnegative rate is rejected for the damped tank.** -/
theorem damped_checkInstabilityText_eq_false (cert : NetlistInstabilityCert)
    (h : 0 ≤ cert.inst.rate) : checkInstabilityText dampedText cert = false :=
  checkInstabilityText_eq_false_of_checkText dampedText_check h

/-- **A settling lower bound for the damped tank.** At the rate `-1000 s⁻¹` the certificate is
accepted: some trajectory with zero input decays no faster than `C exp (-1000 t)`. -/
theorem dampedText_checkInstability_neg : checkInstabilityText dampedText
    { dec := dampedDec, z₀ := [0, 0, 0, 0, 0]
      P := [[(-401/1200600 : ℚ), (-1999/6003000 : ℚ)],
        [(-1999/6003000 : ℚ), (-4004003/12006000 : ℚ)]]
      inst := ⟨-1000, [1, 0], ⟨[[1], [0, 1]], [1, 1]⟩⟩ } = true := by
  decide +kernel

end CslibFrontierTests.NetlistInstability
