/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Computability/Circuit/Simulation.lean`)

public import CslibFrontier.Computability.Circuit.CompositionDepth
public import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Computability.Circuit.FanIn

/-!
# The depth of a simulation

Replacing every gate of a program by a circuit computing its operation (`Program.simulate`) makes
each wire at most as deep as its depth in the original program when an operation `op` costs the
depth of its replacement circuit (`Program.wireDepths_simulateRenaming_le`). So a circuit over one
basis is simulated by a circuit over another basis whose depth is bounded by the original depth
with these costs (`Circuit.depth_simulate_le`), at most the original depth times the largest depth
of a replacement.

## Main results

* `Cslib.Circuits.Program.wireDepthsWith_simulateRenaming_le`: weighted depths of simulated wires.
* `Cslib.Circuits.Program.wireDepths_simulateRenaming_le`: depths of simulated wires.
* `Cslib.Circuits.Circuit.depthWith_simulate_le`: weighted depth of a simulated circuit.
* `Cslib.Circuits.Circuit.depth_simulate_le`: the depth of a simulated circuit.
* `Cslib.Circuits.Circuit.exists_simulation_depth_le`: simulation with bounds on size and depth.
* `Cslib.Circuits.Circuit.exists_simulation_of_fanInAtMost`: simulation of a fan-in-bounded circuit
  with size and depth bounds conditioned on the fan-in bound.
-/

public section

namespace Cslib.Circuits

universe v w u

variable {σ : Signature.{v}} {τ : Signature.{w}} {U : Type u} {n g m : ℕ}

/-- **Weighted depth of a simulation**: under any target cost function `cost₂`, a wire of the
simulating program has `cost₂`-depth at most its original depth when every operation `op` costs
`(impl op).depthWith cost₂`. -/
theorem Program.wireDepthsWith_simulateRenaming_le (cost₂ : τ.Op → ℕ) (p : Program σ n g)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) (w : Wire n g) :
    (p.simulateProgram impl).wireDepthsWith cost₂ (p.simulateRenaming impl w) ≤
      p.wireDepthsWith (fun op => (impl op).depthWith cost₂) w := by
  induction p with
  | empty => cases w with
    | input i => exact le_rfl
    | gate j => exact j.elim0
  | gate q line ih =>
    dsimp only [simulateProgram, simulateRenaming, simulate, cost_gate] at ih ⊢
    set cost₁ : σ.Op → ℕ := fun op => (impl op).depthWith cost₂
    refine Wire.lastCases ?_ (fun w => ?_) w
    · simp only [Wire.Renaming.apply_gate, Wire.Renaming.skipLast_gates_last]
      rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
      have hc := line.cost_le_depthWith cost₁ (q.wireDepthsWith cost₁)
      have hD (a : Fin (σ.Arity line.op)) :
          (q.simulate impl).1.wireDepthsWith cost₂ (((q.simulate impl).2 ∘ line.wires) a) ≤
            line.depthWith cost₁ (q.wireDepthsWith cost₁) - (impl line.op).depthWith cost₂ := by
        have := ih (line.wires a)
        have := line.wireDepth_add_le_depthWith cost₁ (q.wireDepthsWith cost₁) a
        dsimp only [Function.comp_apply, cost₁] at *
        omega
      have h := Program.wireDepthsWith_append_appendedWire_le _ _ cost₂ hD (impl line.op).program
        ((impl line.op).outputs 0)
      have ho := (impl line.op).wireDepthsWith_outputs_le_depthWith cost₂ 0
      dsimp only [cost₁] at hc ho h ⊢
      omega
    · rw [Wire.Renaming.skipLast_castSucc, Program.wireDepthsWith_gate_castSucc]
      have hold := (Program.wireDepthsWith_append_castAdd (q.simulate impl).1
        ((q.simulate impl).2 ∘ line.wires) cost₂ (impl line.op).program
        ((q.simulate impl).2 w)).trans_le (ih w)
      cases w <;> exact hold

/-- **The depth of a simulation**: a wire of the simulating program is at most as deep as the
original wire, when every operation costs the depth of the circuit replacing it. -/
theorem Program.wireDepths_simulateRenaming_le (p : Program σ n g)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) (w : Wire n g) :
    (p.simulateProgram impl).wireDepths (p.simulateRenaming impl w) ≤
      p.wireDepthsWith (fun op => (impl op).depth) w := by
  simpa only [Program.wireDepthsWith_one, Circuit.depthWith_one] using
    Program.wireDepthsWith_simulateRenaming_le 1 p impl w

/-- The simulated circuit has `cost₂`-depth at most the original circuit's depth when every
operation costs the `cost₂`-depth of its replacement. -/
theorem Circuit.depthWith_simulate_le (cost₂ : τ.Op → ℕ) (c : Circuit σ n m)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) :
    (c.simulate impl).depthWith cost₂ ≤ c.depthWith fun op => (impl op).depthWith cost₂ :=
  (Circuit.depthWith_le_iff cost₂ _).2 fun j =>
    (c.program.wireDepthsWith_simulateRenaming_le cost₂ impl (c.outputs j)).trans
      (c.wireDepthsWith_outputs_le_depthWith _ j)

/-- The simulated circuit is at most as deep as the original circuit when every operation costs
the depth of its replacement. -/
theorem Circuit.depth_simulate_le (c : Circuit σ n m)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) :
    (c.simulate impl).depth ≤ c.depthWith fun op => (impl op).depth := by
  simpa only [Circuit.depthWith_one] using Circuit.depthWith_simulate_le 1 c impl

/-- **Simulation with bounds on size and depth**: if every operation of `I` is computed under `J`
by a circuit with at most `size op` gates and depth at most `depth op`, then every circuit over
`σ` has an equivalent circuit over `τ` with at most `c.program.cost size` gates and depth at most
`c.depthWith depth`. -/
theorem Circuit.exists_simulation_depth_le {I : Interpretation σ U} {J : Interpretation τ U}
    (c : Circuit σ n m) (size depth : σ.Op → ℕ)
    (h : ∀ op, ∃ d : Circuit τ (σ.Arity op) 1,
      d.Computes J (single (I op)) ∧ d.size ≤ size op ∧ d.depth ≤ depth op) :
    ∃ d : Circuit τ n m, d.eval J = c.eval I ∧ d.size ≤ c.program.cost size ∧
      d.depth ≤ c.depthWith depth := by
  choose impl himpl hsize hdepth using h
  exact ⟨c.simulate impl, c.eval_simulate impl himpl,
    (c.size_simulate impl).trans_le (c.program.cost_mono hsize),
    (c.depth_simulate_le impl).trans (c.depthWith_mono hdepth)⟩

/-- **Fan-in-bounded simulation**: if `c` has fan-in at most `F`, and every operation of `σ` of
arity at most `F` is computed under `J` by a circuit `impl op` of size at most `S` (when
`0 < c.size`) and depth at most `D`, then `c` has an equivalent circuit over `τ` with at most
`c.size * S` gates and depth at most `D * c.depth`. -/
theorem Circuit.exists_simulation_of_fanInAtMost {I : Interpretation σ U} {J : Interpretation τ U}
    (c : Circuit σ n m) {F S D : ℕ} (hF : c.FanInAtMost F)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (himpl : ∀ op, (impl op).Computes J (single (I op)))
    (hsize : ∀ op, σ.Arity op ≤ F → 0 < c.size → (impl op).size ≤ S)
    (hdepth : ∀ op, σ.Arity op ≤ F → (impl op).depth ≤ D) :
    ∃ d : Circuit τ n m, d.eval J = c.eval I ∧ d.size ≤ c.size * S ∧ d.depth ≤ D * c.depth := by
  refine ⟨c.simulate impl, c.eval_simulate impl himpl, ?_,
    (c.depth_simulate_le impl).trans
      (c.depthWith_le_mul_depth fun k => hdepth _ (Program.fanInAtMost_iff.1 hF k))⟩
  obtain ⟨prog, outs⟩ := c
  cases prog with
  | empty => exact Nat.zero_le _
  | gate p line =>
    exact Program.cost_le_mul_of_fanInAtMost hF fun op hop => hsize op hop (Nat.succ_pos _)

end Cslib.Circuits
