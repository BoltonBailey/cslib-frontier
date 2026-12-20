/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Fault

/-!
# Release safety of faults

`Cslib.Digital.Netlist.Detected` asks for an alert at or before every cycle at which an observed
signal is corrupted. A circuit whose output is read only when it is *released* (a valid signal,
or a pattern of signals) needs less: an alert at or before every cycle at which the faulty run
releases a wrong output.

**Release safety.** With a release condition `valid` on the signal values of a cycle and the
`view` of them that a reader takes, the faults `F` are *release safe*
(`Cslib.Digital.Netlist.ReleaseSafe`) when, at every cycle below the horizon at which the faulty
run releases with no alert so far, a reference run without faults, on inputs of its own, releases
too, with the same view. `Cslib.Digital.Netlist.FaultReleaseSafe k` asks it of every list of at
most `k` allowed faults.

**Detection and release safety.** Detection gives release safety against the same inputs when the
release condition and the view read only observed signals
(`Cslib.Digital.Netlist.FaultDetected.faultReleaseSafe`). The converse fails: a fault that delays
the release, or changes an observed signal outside a release, is release safe without an alert.
The clients below show both, on a register with a valid flag and a duplicated datapath.

**Single faults by evaluation.** `Cslib.Digital.Netlist.checkReleaseSafe` runs the netlist without
faults and once with each allowed fault, as `Cslib.Digital.Netlist.checkSingle` does, and tests
release safety; it accepts exactly when single faults are release safe
(`Cslib.Digital.Netlist.checkReleaseSafe_iff`). The run without faults is tested too, since the
reference run may take other inputs.

## Main definitions

* `Cslib.Digital.Netlist.ReleaseSafe`, `Cslib.Digital.Netlist.FaultReleaseSafe`.
* `Cslib.Digital.Netlist.checkReleaseSafe`.

## Main results

* `Cslib.Digital.Netlist.FaultDetected.faultReleaseSafe`: detection gives release safety.
* `Cslib.Digital.Netlist.checkReleaseSafe_iff`: the single-fault checker is sound and complete.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

variable {N : Netlist} (P : FaultSpec) (us : ℕ → BitString N.inputs) (x : BitString N.regs)
  {α : Type*} (valid : (ℕ → Bool) → Bool) (view : (ℕ → Bool) → α)
  (us₀ : ℕ → BitString N.inputs)

/-- **Release safety** of the faults `F`: at every cycle `t` below the horizon at which the faulty
run (inputs `us`) *releases*, `valid` holding on its signal values, with no alert at the cycles
`s ≤ t`, the reference run without faults (inputs `us₀`) releases at cycle `t` too, with the same
`view` of the signals. The reference run may take inputs other than the faulty run's: a caller that
reacts to the circuit drives the two runs differently. -/
def ReleaseSafe (F : List Fault) : Prop :=
  ∀ t < P.horizon, valid (N.faultyValue F us x t) = true →
    (∀ s ≤ t, ¬Alerted P us x F s) →
      valid (N.value us₀ x t) = true ∧ view (N.faultyValue F us x t) = view (N.value us₀ x t)

/-- **Release safety of `k` faults**: every list of at most `k` allowed faults is release safe. -/
def FaultReleaseSafe (k : ℕ) : Prop :=
  ∀ F, Admissible P k F → ReleaseSafe P us x valid view us₀ F

/-- Whether the faults `F` are release safe: `Cslib.Digital.Netlist.ReleaseSafe` as a `Bool`. -/
def releaseSafe [DecidableEq α] (F : List Fault) : Bool :=
  (List.range P.horizon).all fun t =>
    !(valid (N.faultyValue F us x t) &&
        (List.range (t + 1)).all fun s => !N.faultyValue F us x s P.alert) ||
      valid (N.value us₀ x t) && decide (view (N.faultyValue F us x t) = view (N.value us₀ x t))

/-- The Boolean test of release safety is release safety. -/
theorem releaseSafe_eq_true_iff [DecidableEq α] (F : List Fault) :
    releaseSafe P us x valid view us₀ F = true ↔ ReleaseSafe P us x valid view us₀ F := by
  simp only [releaseSafe, ReleaseSafe, Alerted, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true, decide_eq_true_eq]
  refine forall₂_congr fun t _ => ?_
  by_cases hv : valid (N.faultyValue F us x t) = true <;> simp [hv, or_iff_not_imp_left]

/-- **The single-fault release checker**: the run without faults and each allowed fault, alone,
are release safe. -/
def checkReleaseSafe [DecidableEq α] : Bool :=
  releaseSafe P us x valid view us₀ [] &&
    P.allowed.all fun f => releaseSafe P us x valid view us₀ [f]

/-- **The single-fault release checker is sound and complete**: it accepts exactly when single
faults are release safe. -/
theorem checkReleaseSafe_iff [DecidableEq α] :
    checkReleaseSafe P us x valid view us₀ = true ↔ FaultReleaseSafe P us x valid view us₀ 1 := by
  simp only [checkReleaseSafe, Bool.and_eq_true, List.all_eq_true, releaseSafe_eq_true_iff]
  refine ⟨fun ⟨h₀, h⟩ F ⟨hlen, hF⟩ => ?_,
    fun h => ⟨h [] ⟨by simp, by simp⟩, fun f hf => h [f] ⟨le_rfl, by simpa using hf⟩⟩⟩
  match F, hlen with
  | [], _ => exact h₀
  | [f], _ => exact h f (hF f (by simp))

variable {valid view}

/-- **Detection gives release safety** against the same inputs, when the release condition and
the view read only observed signals. -/
theorem Detected.releaseSafe
    (hv : ∀ f g : ℕ → Bool, (∀ j ∈ P.obs, f j = g j) → valid f = valid g)
    (hw : ∀ f g : ℕ → Bool, (∀ j ∈ P.obs, f j = g j) → view f = view g) {F : List Fault}
    (h : Detected P us x F) : ReleaseSafe P us x valid view us F := by
  intro t ht hrel hal
  have heq : ∀ j ∈ P.obs, N.faultyValue F us x t j = N.value us x t j := fun j hj => by
    by_contra hne
    obtain ⟨s, hs, ha⟩ := h t ht ⟨j, hj, hne⟩
    exact hal s hs ha
  exact ⟨hv _ _ heq ▸ hrel, hw _ _ heq⟩

/-- **Detection of `k` faults gives release safety of `k` faults**, when the release condition
and the view read only observed signals. -/
theorem FaultDetected.faultReleaseSafe
    (hv : ∀ f g : ℕ → Bool, (∀ j ∈ P.obs, f j = g j) → valid f = valid g)
    (hw : ∀ f g : ℕ → Bool, (∀ j ∈ P.obs, f j = g j) → view f = view g) {k : ℕ}
    (h : FaultDetected P us x k) : FaultReleaseSafe P us x valid view us k :=
  fun F hF => Detected.releaseSafe P us x hv hw (h F hF)

/-! ### Clients: a valid flag and a duplicated datapath -/

/-- A register with a valid flag: signal `0` is the data input `d`; flip-flop `0` (signal `1`) is
the valid flag, which loads `1` (signal `4`) at every cycle; flip-flops `1` and `2` (signals `2`
and `3`) are two copies of the datapath, each loading `d`; the alert (signal `5`) is raised when
the copies disagree. -/
private def dup : Netlist where
  inputs := 1
  next := [4, 0, 0]
  gates := [(.xnor, [1, 1]), (.xor, [2, 3])]

/-- The initial state: not valid, both copies holding `c`. -/
private def dupInit (c : Bool) : BitString dup.regs := fun i => decide (i.val ≠ 0) && c

/-- Released when the valid flag is `1`. -/
private abbrev dupValid : (ℕ → Bool) → Bool := fun f => f 1

/-- The reader takes the first copy. -/
private abbrev dupView : (ℕ → Bool) → Bool := fun f => f 2

/-- The valid flag and the first copy are observed over three cycles, with every fault at the
copies and the alert. -/
private def dupSpec : FaultSpec := ⟨[1, 2], 5, 3, Fault.grid [2, 3, 5] 3⟩

/-- **Detection gives release safety**: single faults at the copies and the alert are detected,
so they are release safe, for every constant input and both consistent states. -/
private example (d c : Bool) :
    FaultReleaseSafe (N := dup) dupSpec (fun _ _ => d) (dupInit c) dupValid dupView
      (fun _ _ => d) 1 := by
  refine FaultDetected.faultReleaseSafe _ _ _ (fun _ _ h => h 1 (by simp [dupSpec]))
    (fun _ _ h => h 2 (by simp [dupSpec])) ?_
  rw [← checkSingle_iff]
  revert d c
  decide +kernel

/-- The same, with the valid flag also stuck at `0` at any one cycle: a fault that delays the
release. -/
private def dupDelaySpec : FaultSpec :=
  { dupSpec with allowed := dupSpec.allowed ++ (List.range 3).map (⟨1, ·, .stuck false⟩) }

/-- **The converse fails**: a fault that delays the release is release safe, but it corrupts the
observed valid flag with no alert, so single faults are not detected. -/
private example (d c : Bool) :
    FaultReleaseSafe (N := dup) dupDelaySpec (fun _ _ => d) (dupInit c) dupValid dupView
        (fun _ _ => d) 1 ∧
      ¬FaultDetected (N := dup) dupDelaySpec (fun _ _ => d) (dupInit c) 1 := by
  rw [← checkReleaseSafe_iff, ← checkSingle_iff]
  revert d c
  decide +kernel

/-- Release safety is not vacuous: the valid flag stuck at `1` at cycle `0` releases the datapath
early, with no alert. -/
private example (d c : Bool) :
    ¬ReleaseSafe (N := dup) dupSpec (fun _ _ => d) (dupInit c) dupValid dupView (fun _ _ => d)
      [⟨1, 0, .stuck true⟩] := by
  rw [← releaseSafe_eq_true_iff]
  revert d c
  decide +kernel

/-- The reference run takes its own inputs: without faults, a reference run on other data releases
another view. -/
private example :
    ¬ReleaseSafe (N := dup) dupSpec (fun _ _ => true) (dupInit true) dupValid dupView
      (fun _ _ => false) [] := by
  rw [← releaseSafe_eq_true_iff]
  decide +kernel

end Cslib.Digital.Netlist
