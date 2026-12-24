/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Netlist

/-!
# Runs of a netlist and the cone of influence

A netlist (`Cslib.Digital.Netlist`) runs over an input sequence `us : ℕ → BitString inputs`: from
the state `x`, the state at cycle `t + 1` is the step from the state at cycle `t` with the inputs
`us t` (`Cslib.Digital.Netlist.run`), and every signal has a value at every cycle
(`Cslib.Digital.Netlist.value`).

**The cone of influence.** The *fan-in* of a signal (`Cslib.Digital.Netlist.fanin`) is the list of
signals its value is computed from within one cycle: none for an input, the input `D` for a
flip-flop's output (its value at the next cycle), and the operands for a gate. A set of signals
is *closed* (`Cslib.Digital.Netlist.isClosed`) when it contains the fan-in of each of its signals.
The values of a closed set at every cycle depend only on its inputs, at every cycle, and on its
flip-flops, at the start (`Cslib.Digital.Netlist.value_eq_of_isClosed`). The backward cone of a
list of target signals (`Cslib.Digital.Netlist.cone`) is computed by a search over fan-ins.

**Secret independence.** `Cslib.Digital.Netlist.secretFree secret targets` checks that the
computed cone contains the targets, is closed, and contains none of the input numbers `secret`:
no path through gates and flip-flops leads from a secret input to a target. It is a `Bool`, so
`decide +kernel` checks it on a concrete netlist. Its soundness theorem
(`Cslib.Digital.Netlist.value_eq_of_secretFree`) says that the targets then have the same value at
every cycle in two runs whose inputs differ only in secret inputs, from states that agree on the
cone's flip-flops: the targets' sequences are a function of the cone's flip-flops at the start
(for a delay block, the seed) and of the non-secret inputs (the generator's or injected bits),
and not of the secret.

The search runs on a fuel of one unit per worklist entry popped: the targets, plus the fan-in of
every flip-flop and every gate, each pushed at most once since each signal enters the cone once.
This bound is not proved, since only the closure check carries the soundness theorem: a search
that ran out of fuel gives a cone that fails the check.

## Main definitions

* `Cslib.Digital.Netlist.run`, `Cslib.Digital.Netlist.value`.
* `Cslib.Digital.Netlist.fanin`, `Cslib.Digital.Netlist.isClosed`, `Cslib.Digital.Netlist.cone`.
* `Cslib.Digital.Netlist.secretFree`.

## Main results

* `Cslib.Digital.Netlist.value_eq_of_isClosed`.
* `Cslib.Digital.Netlist.value_eq_of_secretFree`.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

variable (N : Netlist)

/-- **The run** over the input sequence `us` from the state `x`: the state at each cycle. -/
def run (us : ℕ → BitString N.inputs) (x : BitString N.regs) : ℕ → BitString N.regs
  | 0 => x
  | t + 1 => N.step (us t) (run us x t)

/-- The run from the step at cycle `0` is the run over the shifted inputs. -/
theorem run_succ' (us : ℕ → BitString N.inputs) (x : BitString N.regs) (t : ℕ) :
    N.run us x (t + 1) = N.run (fun s => us (s + 1)) (N.step (us 0) x) t := by
  induction t with
  | zero => simp [run]
  | succ t ih => rw [run, ih]; rfl

/-- Tail-recursive cycle fold over a materialized `Vector Bool N.regs` flip-flop state,
evaluating `N.signals` once per clock cycle. -/
private def runVecLoop (N : Netlist) (us : ℕ → BitString N.inputs) (nextVec : Vector ℕ N.regs) :
    ℕ → ℕ → Vector Bool N.regs → Vector Bool N.regs
  | 0, _, st => st
  | rem + 1, k, st =>
    let sigs := (N.signals (us k) st.get).toArray
    let st' : Vector Bool N.regs :=
      Vector.ofFn fun i : Fin N.regs => sigs.getD nextVec[i] false
    runVecLoop N us nextVec rem (k + 1) st'

private theorem get_runVecLoop (N : Netlist) (us : ℕ → BitString N.inputs)
    (hnext : N.next.toArray.size = N.regs) :
    ∀ (rem k : ℕ) (st : Vector Bool N.regs),
      (runVecLoop N us ⟨N.next.toArray, hnext⟩ rem k st).get =
        N.run (fun s => us (k + s)) st.get rem
  | 0, _, _ => rfl
  | rem + 1, k, st => by
    rw [runVecLoop, get_runVecLoop N us hnext rem (k + 1), N.run_succ']
    have hstep :
        (Vector.ofFn fun i : Fin N.regs =>
          (N.signals (us k) st.get).toArray.getD
            (⟨N.next.toArray, hnext⟩ : Vector ℕ N.regs)[i] false).get =
          N.step (us k) st.get := by
      funext i
      simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
      change (N.signals (us k) st.get).toArray.getD N.next[i.val] false =
        (N.signals (us k) st.get).getD (N.next.getD i 0) false
      simp only [Array.getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt,
        Option.getD_some]
      split_ifs with h
      · rw [List.getElem?_eq_getElem (by simpa [List.size_toArray] using h)]
        rfl
      · rw [List.getElem?_eq_none (by simpa [List.size_toArray] using Nat.le_of_not_lt h)]
        rfl
    rw [hstep]
    have hshift : (fun s => us (k + 1 + s)) = (fun s => us (k + (s + 1))) := by
      funext s
      exact congrArg us (by omega)
    rw [hshift, Nat.add_zero]

private theorem get_vector_ofFn {n : ℕ} (x : BitString n) : (Vector.ofFn x).get = x := by
  funext i
  simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
  rfl

/-- Materialized flip-flop state vector after `t` clock cycles over `us` from `x`. -/
@[no_expose] def runVec (us : ℕ → BitString N.inputs) (x : BitString N.regs)
    (t : ℕ) : Vector Bool N.regs :=
  match t with
  | 0 => Vector.ofFn x
  | _ + 1 =>
    runVecLoop N us ⟨N.next.toArray, by simp only [List.size_toArray, regs]⟩ t 0 (Vector.ofFn x)

/-- Compiler implementation of `Netlist.run` that binds the materialized `Netlist.runVec` state
before projecting flip-flop indices, preventing per-register multi-cycle recomputation under arity
lifting. -/
@[macro_inline] def runVecImpl (us : ℕ → BitString N.inputs) (x : BitString N.regs)
    (t : ℕ) : BitString N.regs :=
  have st : Vector Bool N.regs := N.runVec us x t
  fun i => st[i.val]

/-- Proved compiler replacement of `Netlist.run` by `Netlist.runVecImpl`. -/
@[csimp] theorem run_eq_runVecImpl : @Netlist.run = @Netlist.runVecImpl := by
  funext N us x t i
  cases t with
  | zero =>
    simp only [run, runVecImpl, runVec, Vector.getElem_ofFn]
  | succ t =>
    change N.run us x (t + 1) i = (N.runVec us x (t + 1)).get i
    simp only [runVec, get_runVecLoop, Nat.zero_add, get_vector_ofFn]

/-- The value of signal `j` at cycle `t` of the run over `us` from `x`. -/
def value (us : ℕ → BitString N.inputs) (x : BitString N.regs) (t j : ℕ) : Bool :=
  (N.signals (us t) (N.run us x t)).getD j false

/-- The signals that signal `j` is computed from within one cycle: none for an input, the input
`D` for a flip-flop, the operands for a gate, and none beyond the last signal. -/
def fanin (j : ℕ) : List ℕ :=
  if j < N.inputs then []
  else if j < N.inputs + N.regs then [N.next.getD (j - N.inputs) 0]
  else (N.gates.getD (j - (N.inputs + N.regs)) (.not, [])).2

/-- **Closure**: the list `C` contains the fan-in of each of its signals. -/
def isClosed (C : List ℕ) : Bool := C.all fun j => (N.fanin j).all C.contains

/-- The search for the cone: pop the signals of `todo` in turn, adding each new one to `C` and
its fan-in to `todo`, for at most `fuel` pops. -/
def coneAux : ℕ → List ℕ → List ℕ → List ℕ
  | 0, C, _ => C
  | _ + 1, C, [] => C
  | fuel + 1, C, j :: todo =>
    if C.contains j then coneAux fuel C todo else coneAux fuel (j :: C) (N.fanin j ++ todo)

/-- **The backward cone** of the signals `targets`: every signal from which a path through
gates and flip-flops leads to a target, the targets included. -/
def cone (targets : List ℕ) : List ℕ :=
  N.coneAux (targets.length + N.regs + (N.gates.map fun g => g.2.length).sum) [] targets

/-- **Secret independence by the cone of influence**: the cone of `targets` contains them, is
closed, and contains none of the input numbers `secret`. -/
def secretFree (secret targets : List ℕ) : Bool :=
  let C := N.cone targets
  targets.all C.contains && N.isClosed C && C.all fun j => !secret.contains j

variable {N}

/-- A closed list contains the fan-in of each of its signals. -/
private theorem mem_of_isClosed {C : List ℕ} (hC : N.isClosed C = true) {j w : ℕ} (hj : j ∈ C)
    (hw : w ∈ N.fanin j) : w ∈ C := by
  have := List.all_eq_true.1 (List.all_eq_true.1 hC j hj) w hw
  simpa using this

/-- **One cycle**: on a closed list `C`, the signals depend only on the inputs and flip-flops in
`C`. -/
theorem getD_signals_congr {C : List ℕ} (hC : N.isClosed C = true)
    {u u' : BitString N.inputs} {x x' : BitString N.regs}
    (hu : ∀ i : Fin N.inputs, (i : ℕ) ∈ C → u i = u' i)
    (hx : ∀ i : Fin N.regs, N.inputs + i ∈ C → x i = x' i) :
    ∀ j ∈ C, (N.signals u x).getD j false = (N.signals u' x').getD j false := by
  refine getD_signals_congr_of_closed (· ∈ C) (fun i g hg hi w hw => ?_) hu hx
  refine mem_of_isClosed hC hi ?_
  simp only [fanin, Nat.add_sub_cancel_left, show ¬ N.inputs + N.regs + i < N.inputs by omega,
    show ¬ N.inputs + N.regs + i < N.inputs + N.regs by omega, ↓reduceIte]
  rw [List.getD_eq_getElem?_getD, hg]
  exact hw

/-- **The values of a closed list of signals** depend only on its inputs, at every cycle, and on
its flip-flops, at the start. -/
theorem value_eq_of_isClosed {C : List ℕ} (hC : N.isClosed C = true)
    {us us' : ℕ → BitString N.inputs} {x x' : BitString N.regs}
    (hu : ∀ t (i : Fin N.inputs), (i : ℕ) ∈ C → us t i = us' t i)
    (hx : ∀ i : Fin N.regs, N.inputs + i ∈ C → x i = x' i) (t : ℕ) :
    ∀ j ∈ C, N.value us x t j = N.value us' x' t j := by
  induction t with
  | zero => exact getD_signals_congr hC (hu 0) hx
  | succ t ih =>
    refine getD_signals_congr hC (hu (t + 1)) fun i hi => ?_
    exact ih (N.next.getD i 0) (mem_of_isClosed hC hi (by simp [fanin]))

/-- **Soundness of the cone check**: if `secretFree secret targets`, then in two runs whose
inputs agree except on the secret inputs, from states that agree on the flip-flops of the cone,
every target has the same value at every cycle. -/
theorem value_eq_of_secretFree {secret targets : List ℕ}
    (h : N.secretFree secret targets = true) {us us' : ℕ → BitString N.inputs}
    {x x' : BitString N.regs} (hu : ∀ t (i : Fin N.inputs), (i : ℕ) ∉ secret → us t i = us' t i)
    (hx : ∀ i : Fin N.regs, N.inputs + i ∈ N.cone targets → x i = x' i) (t : ℕ) :
    ∀ j ∈ targets, N.value us x t j = N.value us' x' t j := by
  simp only [secretFree, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨htarget, hC⟩, hsecret⟩ := h
  intro j hj
  refine value_eq_of_isClosed hC (fun t i hi => hu t i ?_) hx t j (htarget j hj)
  simpa using hsecret i hi

end Cslib.Digital.Netlist
