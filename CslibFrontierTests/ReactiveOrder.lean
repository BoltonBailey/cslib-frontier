/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.ReactiveOrder

/-! # Tests for the reactive-element bound on the transfer degree of an index-one circuit

The decouplings below were produced by an untrusted exact generator (row reduction of `E`, then
the index-one completion) and are checked by the kernel (`decide +kernel`).

* **Two-capacitor RC ladder** (`ladder`): a source, `R = 1 Ω`, `C = 1 F`, `R = 1 Ω`, `C = 1 F`.
  The transfer function from the source to the last capacitor voltage is `1 / (s² + 3 s + 1)`,
  and its degree is exactly `2 = #C`: the bound of `Netlist.exists_transferFunction_eq_div` is
  attained, and no representation `P / Q` has `max (deg P) (deg Q) < 2`.
* **A capacitor-only loop** (`loop`): a source and `R = 1 Ω` feeding two `1 F` capacitors in
  parallel. The accepted decoupling has one state (`k = rank E = 1`), so every transfer function
  has degree **at most** `1`, below `#C = 2`: the plain bound `#C + #L` is not tight, and the state
  dimension `rank E` is the sharper count. The degree can be lower still: the probe from ground to
  ground has the zero transfer function.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ReactiveOrder

open Matrix Mathlib.Tactic.Matrix Polynomial Cslib.LinearAlgebra Cslib.Electrical
open Cslib.ForMathlib.LTISystem (numerator)

/-! ### A two-capacitor RC ladder: degree exactly two -/

/-- A source (input port 0) at node 1, `R = 1 Ω` from node 1 to node 2, `C = 1 F` from node 2 to
ground, `R = 1 Ω` from node 2 to node 3 and `C = 1 F` from node 3 to ground. -/
abbrev ladder : Netlist where
  nodes := 3
  inputs := 1
  branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1⟩, ⟨2, 0, .capacitor 1⟩,
    ⟨2, 3, .resistor 1⟩, ⟨3, 0, .capacitor 1⟩]

/-- The decoupling of `ladder`. -/
abbrev ladderDec : DecouplingCert where
  k := 2
  r := 6
  P₁ := [[0, 1, 0, 1, 1, 1, -1, 0], [0, 0, 1, 0, 0, 0, 1, 1]]
  P₂ := [[0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0]]
  P₁' := [[0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [1, 0], [0, 0], [0, 1]]
  P₂' := [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0], [0, -1, -1, 0, 1, -1], [0, 0, 0, 0, 1, 0], [-1, 0, 0, 0, -1, 0]]
  Q₁ := [[0, 0], [1, 0], [0, 1], [1, 0], [-1, 0], [-2, 1], [1, -1], [1, -1]]
  Q₂ := [[0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 1, -1, 0, 0],
    [0, -1, -1, 0, 0, 0], [0, -1, -1, 0, 1, -1], [0, 0, 0, 0, -1, 0], [-1, 0, 0, 0, -1, 0]]
  Q₁' := [[0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]]
  Q₂' := [[0, 0, 0, 0, 0, 0, 1, -1], [-1, 0, 0, 0, 0, 0, 0, 0], [1, -1, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, -1, -1, 0, 0, 0], [0, 1, -1, 0, 0, 0, -1, 0], [0, 0, 0, 0, 1, -1, -1, 0]]
  A := [[-2, 1], [1, -1]]

theorem ladderDec_check : ladderDec.check ladder.size ladder.eRows ladder.fRows = true := by
  decide +kernel

theorem ladder_reactiveCount : ladder.reactiveCount = 2 := rfl

/-- The probe: the voltage of the last capacitor. -/
def ladderProbes : List Probe := [.voltage 3 0]

theorem ladder_rows :
    ladderDec.reducedB ladder.size ladder.inputs ladder.gRows = [[1], [0]] ∧
    ladderDec.outputC ladder.size ladderProbes.length (ladder.probeRows ladderProbes) = [[0, 1]] ∧
    ladderDec.feedthroughD ladder.size ladderProbes.length ladder.inputs
      (ladder.probeRows ladderProbes) ladder.gRows = [[0]] := by
  decide +kernel

/-- The index of the only probe. -/
def o₀ : Fin ladderProbes.length := ⟨0, by decide⟩

/-- The checked realization of the ladder. -/
noncomputable abbrev ladderSys := ladder.realization ladderDec ladderProbes

/-- The numerator of the ladder's transfer function is `1`. -/
theorem ladder_numerator : numerator ladderSys o₀ 0 = 1 := by
  obtain ⟨hB, hC, hD⟩ := ladder_rows
  have hA : ladderSys.A = !![-2, 1; 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Netlist.realization, ofLists_apply, ofList_apply]
  have hB' : ladderSys.B = !![1; 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Netlist.realization, hB, ofLists_apply, ofList_apply]
  have hC0 : ladderSys.C o₀ 0 = 0 := by
    simp [Netlist.realization, hC, o₀, ofLists_apply, ofList_apply]
  have hC1 : ladderSys.C o₀ 1 = 1 := by
    simp [Netlist.realization, hC, o₀, ofLists_apply, ofList_apply]
  have hD' : ladderSys.D o₀ 0 = 0 := by
    simp [Netlist.realization, hD, o₀, ofLists_apply, ofList_apply]
  rw [numerator, hA, hB', hD', charpoly_fin_two, charpoly_fin_two]
  simp [trace_fin_two, det_fin_two, Matrix.mul_apply, hC0, hC1]

/-- **The ladder's transfer function has degree exactly two.** The bound `#C + #L = 2` is
attained: whenever `H = P / Q` off the roots of `Q ≠ 0`, `max (deg P) (deg Q) ≥ 2`. -/
theorem ladder_degree (P Q : ℝ[X]) (hQ : Q ≠ 0)
    (h : ∀ s : ℂ, aeval s Q ≠ 0 → ladderSys.transferFunction s o₀ 0 = aeval s P / aeval s Q) :
    2 ≤ max P.natDegree Q.natDegree := by
  set χ := ladderSys.A.charpoly
  have hχ : χ.natDegree = 2 := by
    simp only [χ, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hχ0 : χ ≠ 0 := (charpoly_monic _).ne_zero
  have hroots := (finite_setOfPred_isRoot (p := (Q * χ).map (algebraMap ℝ ℂ))
    ((Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 (mul_ne_zero hQ hχ0)))
  have heq : P * χ = Q := by
    refine map_injective _ (algebraMap ℝ ℂ).injective (eq_of_infinite_eval_eq _ _
      (hroots.infinite_compl.mono fun s hs => ?_))
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, IsRoot, Polynomial.map_mul, eval_mul,
      mul_eq_zero, not_or, eval_map_algebraMap] at hs ⊢
    have h1 := h s hs.1
    rw [Cslib.ForMathlib.LTISystem.transferFunction_eq_div ladderSys hs.2, ladder_numerator,
      map_one] at h1
    field_simp [hs.1, hs.2] at h1
    rw [h1.symm]
    exact div_mul_cancel₀ _ hs.2
  have hP : P ≠ 0 := by rintro rfl; exact hQ (by simp [← heq])
  rw [← heq, natDegree_mul hP hχ0, hχ]
  omega

/-- The ladder meets the bound: its transfer function is `P / Q` with degree at most `2`, here
through the decoupling of the accepted certificate. -/
example : ∃ P Q : ℝ[X], Q = ladderSys.A.charpoly ∧ max P.natDegree Q.natDegree ≤ 2 ∧
    ∀ s : ℂ, aeval s Q ≠ 0 → ladderSys.transferFunction s o₀ 0 = aeval s P / aeval s Q := by
  have he : ladderSys =
      (DecouplingCert.toDecoupling (m := ladder.inputs) (G := ladder.gRows) (b := ladder.bList)
        ladderDec_check).realization
        (realOfRows ladderProbes.length ladder.size (ladder.probeRows ladderProbes)) :=
    (DecouplingCert.realization_toDecoupling ladderDec_check _ _).symm
  rw [he]
  exact ladder_reactiveCount ▸ ladder.exists_transferFunction_eq_div _ _ o₀ 0

/-! ### A capacitor-only loop: the plain bound is not tight -/

/-- A source (input port 0) at node 1, `R = 1 Ω` from node 1 to node 2, and two `1 F` capacitors
in parallel from node 2 to ground (a capacitor-only loop). -/
abbrev loop : Netlist where
  nodes := 2
  inputs := 1
  branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1⟩, ⟨2, 0, .capacitor 1⟩,
    ⟨2, 0, .capacitor 1⟩]

/-- The decoupling of `loop`. -/
def loopDec : DecouplingCert where
  k := 1
  r := 5
  P₁ := [[0, 1/2, 1/2, 1/2, 1/2, 1/2]]
  P₂ := [[0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1]]
  P₁' := [[0], [0], [0], [0], [1], [1]]
  P₂' := [[0, 0, 0, 1, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0],
    [-1/2, -1/2, -1/2, 0, -1/2], [-1/2, -1/2, -1/2, 0, 1/2]]
  Q₁ := [[0], [1], [1], [-1], [-1/2], [-1/2]]
  Q₂ := [[0, -1, 0, 0, 0], [0, 0, 0, 0, 0], [0, 1, 1, -1, 0], [0, -1, -1, 0, 0],
    [-1/2, -1/2, -1/2, 0, -1/2], [-1/2, -1/2, -1/2, 0, 1/2]]
  Q₁' := [[0, 1, 0, 0, 0, 0]]
  Q₂' := [[0, 0, 0, 1, -1, -1], [-1, 0, 0, 0, 0, 0], [1, -1, 0, -1, 0, 0], [0, 0, -1, -1, 0, 0],
    [0, 0, 0, 0, -1, 1]]
  A := [[-1/2]]

theorem loopDec_check : loopDec.check loop.size loop.eRows loop.fRows = true := by
  decide +kernel

theorem loop_reactiveCount : loop.reactiveCount = 2 := rfl

/-- `rank E = 1` for the capacitor-only loop, below its two capacitors. -/
theorem loop_rank : loop.mna.E.rank = 1 := by
  have h := Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling.card_eq_rank
    (DecouplingCert.toDecoupling (m := loop.inputs) (G := loop.gRows) (b := loop.bList)
      loopDec_check)
  rw [Fintype.card_fin] at h
  exact h.symm

/-- **The capacitor-only loop has one state.** Every transfer function of the loop, from the
source to any probe, has degree at most `1 < 2 = #C` (at most: a probe can see the zero transfer
function). -/
example (probes : List Probe) (o : Fin probes.length) :
    ∃ P Q : ℝ[X], Q = (loop.realization loopDec probes).A.charpoly ∧
      max P.natDegree Q.natDegree ≤ 1 ∧ 1 < loop.reactiveCount ∧ ∀ s : ℂ, aeval s Q ≠ 0 →
        (loop.realization loopDec probes).transferFunction s o 0 = aeval s P / aeval s Q := by
  obtain ⟨P, Q, hQ, hP, hQd, h⟩ :=
    loop.exists_transferFunction_eq_div_of_check loopDec_check probes o 0
  rw [loop_rank] at hP hQd
  exact ⟨P, Q, hQ, by omega, by decide, h⟩

/-- The probe from ground to ground. -/
def groundProbes : List Probe := [.voltage 0 0]

/-- **The bound is only an upper bound.** With the same certificate, the probe from ground to
ground has the zero transfer function. -/
theorem loop_ground_transferFunction (s : ℂ) :
    (loop.realization loopDec groundProbes).transferFunction s ⟨0, by decide⟩ 0 = 0 := by
  have hrows :
      loopDec.outputC loop.size groundProbes.length (loop.probeRows groundProbes) = [[0]] ∧
      loopDec.feedthroughD loop.size groundProbes.length loop.inputs
        (loop.probeRows groundProbes) loop.gRows = [[0]] := by
    decide +kernel
  have hC : (loop.realization loopDec groundProbes).C = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [Netlist.realization, hrows.1, ofLists_apply, ofList_apply]
  have hD : (loop.realization loopDec groundProbes).D = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [Netlist.realization, hrows.2, ofLists_apply, ofList_apply]
  simp [LTISystem.transferFunction, hC, hD]

end CslibFrontierTests.ReactiveOrder
