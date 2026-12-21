/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Fault

/-!
# Faulty runs with a fault map per cycle

`Cslib.Digital.Netlist.faultyRun` runs a netlist (`Cslib.Digital.Netlist`) with a list of faults.
Here the run takes any **fault map per cycle** `m : ℕ → ℕ → Bool → Bool`: in cycle `t` the value
`v` of signal `j` becomes `m t j v` as soon as it is computed, as in
`Cslib.Digital.Netlist.faultySignals`. The states of the run are
`Cslib.Digital.Netlist.faultyStates` and the signals of each cycle
`Cslib.Digital.Netlist.faultyTrace`; with the map of a list of faults (`Cslib.Digital.Fault.tamper`)
they are `faultyRun` and `faultyValue` (`Cslib.Digital.Netlist.faultyRun_eq_faultyStates`), with
the identity they are `run` and `value`. Flipped nets, a predicate `F` on signal numbers, are the
map `Cslib.Digital.Netlist.flipMap F`.

## Main definitions

* `Cslib.Digital.Netlist.flipMap`, `Cslib.Digital.Netlist.faultyStates`,
  `Cslib.Digital.Netlist.faultyTrace`.

## Main results

* `Cslib.Digital.Netlist.faultyRun_eq_faultyStates`, `Cslib.Digital.Netlist.faultyStates_id`.
* `Cslib.Digital.Netlist.faultyStates_eq_of_fixed`: a fixed point is kept.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

/-- **Flipped nets**: the value of signal `j` is xored with `F j`. -/
def flipMap (F : ℕ → Bool) : ℕ → Bool → Bool := fun j v => v ^^ F j

@[simp] theorem flipMap_false : flipMap (fun _ => false) = fun _ v => v := by
  funext j v
  simp [flipMap]

variable (N : Netlist)

/-! ### Runs with a fault map per cycle -/

/-- **The states of a run** with the inputs `us t` and the fault map `m t` in cycle `t`, from the
state `x`. -/
def faultyStates (m : ℕ → ℕ → Bool → Bool) (us : ℕ → BitString N.inputs) (x : BitString N.regs) :
    ℕ → BitString N.regs
  | 0 => x
  | t + 1 => N.faultyStep (m t) (us t) (faultyStates m us x t)

/-- **The signals of cycle `t`** of a run with a fault map per cycle. -/
def faultyTrace (m : ℕ → ℕ → Bool → Bool) (us : ℕ → BitString N.inputs) (x : BitString N.regs)
    (t : ℕ) : List Bool :=
  N.faultySignals (m t) (us t) (N.faultyStates m us x t)

@[simp] theorem faultyStates_zero (m : ℕ → ℕ → Bool → Bool) (us : ℕ → BitString N.inputs)
    (x : BitString N.regs) : N.faultyStates m us x 0 = x := rfl

theorem faultyStates_succ (m : ℕ → ℕ → Bool → Bool) (us : ℕ → BitString N.inputs)
    (x : BitString N.regs) (t : ℕ) :
    N.faultyStates m us x (t + 1) = N.faultyStep (m t) (us t) (N.faultyStates m us x t) := rfl

/-- **The run with a list of faults** is the run with its map. -/
theorem faultyRun_eq_faultyStates (F : List Fault) (us : ℕ → BitString N.inputs)
    (x : BitString N.regs) : N.faultyRun F us x = N.faultyStates (Fault.tamper F) us x := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (N.faultyStep _ _) ih

/-- The faulty values of a list of faults are the signals of the run with its map. -/
theorem faultyValue_eq_faultyTrace (F : List Fault) (us : ℕ → BitString N.inputs)
    (x : BitString N.regs) (t j : ℕ) :
    N.faultyValue F us x t j = (N.faultyTrace (Fault.tamper F) us x t).getD j false := by
  rw [faultyValue, faultyTrace, faultyRun_eq_faultyStates]

/-- **The run without faults** is the netlist's run. -/
theorem faultyStates_id (us : ℕ → BitString N.inputs) (x : BitString N.regs) :
    N.faultyStates (fun _ _ v => v) us x = N.run us x := by
  rw [← faultyRun_nil, faultyRun_eq_faultyStates]
  rfl

/-- The signals of the run without faults are the netlist's. -/
theorem faultyTrace_id (us : ℕ → BitString N.inputs) (x : BitString N.regs) (t : ℕ) :
    N.faultyTrace (fun _ _ v => v) us x t = N.signals (us t) (N.run us x t) := by
  rw [faultyTrace, faultyStates_id, faultySignals_id]

/-- **A fixed point is kept**: if from cycle `T` on the inputs and maps do not change and the
state of cycle `T` is a fixed point of the step, the state stays the same forever. -/
theorem faultyStates_eq_of_fixed {m : ℕ → ℕ → Bool → Bool} {us : ℕ → BitString N.inputs}
    {x : BitString N.regs} {T : ℕ} (hm : ∀ t, T ≤ t → m t = m T) (hu : ∀ t, T ≤ t → us t = us T)
    (hfix : N.faultyStep (m T) (us T) (N.faultyStates m us x T) = N.faultyStates m us x T) :
    ∀ t, T ≤ t → N.faultyStates m us x t = N.faultyStates m us x T := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, faultyStates_succ, ih (by omega), hm _ (by omega), hu _ (by omega), hfix]

/-- With a kept fixed point, the signals stay those of cycle `T`. -/
theorem faultyTrace_eq_of_fixed {m : ℕ → ℕ → Bool → Bool} {us : ℕ → BitString N.inputs}
    {x : BitString N.regs} {T : ℕ} (hm : ∀ t, T ≤ t → m t = m T) (hu : ∀ t, T ≤ t → us t = us T)
    (hfix : N.faultyStep (m T) (us T) (N.faultyStates m us x T) = N.faultyStates m us x T) :
    ∀ t, T ≤ t → N.faultyTrace m us x t = N.faultyTrace m us x T := by
  intro t ht
  rw [faultyTrace, faultyTrace, N.faultyStates_eq_of_fixed hm hu hfix t ht, hm t ht, hu t ht]

/-! ### Clients -/

/-- Two inputs, two flip-flops; the first flip-flop stores `s₀ ∧ s₁` (gate `s₄`), the second
stores `s₄ ⊕ s₃` (gate `s₅`, reading the second flip-flop's output). -/
private def demo : Netlist := ⟨2, [4, 5], [(.and, [0, 1]), (.xor, [4, 3])]⟩

/-- A single flip of the first flip-flop's output, in cycle `0`, is the list of one fault. -/
private example (us : ℕ → BitString 2) (x : BitString 2) :
    demo.faultyRun [⟨2, 0, .flip⟩] us x = demo.faultyStates (Fault.tamper [⟨2, 0, .flip⟩]) us x :=
  demo.faultyRun_eq_faultyStates _ _ _

end Cslib.Digital.Netlist
