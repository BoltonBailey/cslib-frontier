/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Cone
import Batteries.Data.Vector.Lemmas
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Fault injection into synchronous netlists

Fault-hardened hardware, such as a cryptographic core with redundant registers, is meant to raise
an alert whenever an injected fault (a laser pulse, a clock or voltage glitch) would change what
it outputs. This module states that property for the synchronous netlists of
`Cslib.Digital.Netlist` over a multi-cycle run, and checks it by evaluation for single faults.

**Faults.** A fault (`Cslib.Digital.Fault`) has a location, the number of a signal, a clock cycle
and an effect (`Cslib.Digital.FaultEffect`): a transient bit flip, or the signal stuck at `0` or
at `1`, for that cycle only. At a flip-flop output (signal `inputs + i`) a flip is an upset of
flip-flop `i` during the cycle: everything reading `Q` in that cycle sees the flipped value, and
the flip-flop loads its input `D` again at the end of the cycle. At a gate output the faulty value
is what every later gate and every flip-flop `D` reads. At an input it is the value the netlist
reads. A list of faults `F` changes the value `v` of signal `j` at cycle `t` by the effect of its
first fault at `(j, t)`, if any (`Cslib.Digital.Fault.tamper`): one signal takes one faulty value in
one cycle, and a later fault at the same signal and cycle has no effect. The empty list changes
nothing.

**Faulty runs.** `Cslib.Digital.Netlist.faultySignals m u x` evaluates the gates as
`Cslib.Digital.Netlist.signals` does, passing the value of every signal `j` through `m j` as soon
as it is computed, so that later gates read the faulty value. The faulty run
(`Cslib.Digital.Netlist.faultyRun`) and the faulty value of a signal at a cycle
(`Cslib.Digital.Netlist.faultyValue`) follow `Cslib.Digital.Netlist.run` and
`Cslib.Digital.Netlist.value`, with the faults of `F` at cycle `t` applied at cycle `t`; with no
fault they are the fault-free run and values (`Cslib.Digital.Netlist.faultyRun_nil`,
`Cslib.Digital.Netlist.faultyValue_nil`).

**The property.** A fault specification (`Cslib.Digital.FaultSpec`) names the observed signals
`obs`, the alert signal `alert` (raised when it is `1`), the horizon `horizon` and the list of
allowed faults. Fix the inputs `us` and the initial state `x`. The run with the faults `F` is
*corrupted* at cycle `t` when some observed signal differs from its fault-free value at `t`, and
*alerted* at cycle `s` when its alert signal is `1` at `s`. The faults are

* *detected* (`Cslib.Digital.Netlist.Detected`) when, at every cycle `t < horizon` at which the
  run is corrupted, the alert was raised at some cycle `s ≤ t`. Equivalently
  (`Cslib.Digital.Netlist.detected_iff_first`): either the observations agree with the fault-free
  ones at every cycle below the horizon, or the alert is raised at or before the first cycle at
  which they differ;
* *silent* (`Cslib.Digital.Netlist.Silent`) when the run is corrupted at some cycle `t < horizon`
  without any alert at the cycles `s ≤ t`: an attacker sees a wrong output before the circuit
  reacts. Silent corruption is exactly the negation of detection
  (`Cslib.Digital.Netlist.not_detected_iff`).

`Cslib.Digital.Netlist.FaultDetected k` says that every list of at most `k` allowed faults is
detected, and a *silent witness* is a list of at most `k` allowed faults that is silent:
`Cslib.Digital.Netlist.not_faultDetected_iff` says that the property fails exactly when there is
a silent witness. The alert of the faulty run is the one that counts, so a fault that also
silences the alert circuit is not detected. The property is stated for one input sequence and
one initial state; a statement for every initial state quantifies over them.

**Single faults by evaluation.** `Cslib.Digital.Netlist.checkSingle` runs the netlist once with
each allowed fault and tests for silent corruption, so it is a `Bool` that `decide +kernel`
evaluates on a small netlist; it accepts exactly when single faults are detected
(`Cslib.Digital.Netlist.checkSingle_iff`). `Cslib.Digital.Fault.grid` lists every effect at a
list of locations and every cycle below the horizon.

SYNFI [Nasahl et al.][NasahlOsorioVogelSchaffnerTrippelRizzoMangard2022] asks the same question
of a SAT solver, for one pair of states and with the flip-flops removed, and its verdicts are not
certified. Here the property is a statement about the cycle-by-cycle semantics, and the
checker's verdict is a theorem.

## Main definitions

* `Cslib.Digital.FaultEffect`, `Cslib.Digital.Fault`, `Cslib.Digital.Fault.tamper`,
  `Cslib.Digital.Fault.grid`.
* `Cslib.Digital.Netlist.faultySignals`, `Cslib.Digital.Netlist.faultyRun`,
  `Cslib.Digital.Netlist.faultyValue`.
* `Cslib.Digital.FaultSpec`, `Cslib.Digital.Netlist.Detected`, `Cslib.Digital.Netlist.Silent`,
  `Cslib.Digital.Netlist.FaultDetected`.
* `Cslib.Digital.Netlist.checkSingle`.

## Main results

* `Cslib.Digital.Netlist.faultyValue_nil`: no fault, no change.
* `Cslib.Digital.Netlist.detected_iff_first`: detection at the first corrupted cycle.
* `Cslib.Digital.Netlist.not_detected_iff`, `Cslib.Digital.Netlist.not_faultDetected_iff`:
  undetected means silent.
* `Cslib.Digital.Netlist.checkSingle_iff`: the single-fault checker is sound and complete.

## References

* [P. Nasahl, M. Osorio, P. Vogel, M. Schaffner, T. Trippel, D. Rizzo and S. Mangard, *SYNFI:
  Pre-Silicon Fault Analysis of an Open-Source Secure Element*,
  arXiv:2205.04775][NasahlOsorioVogelSchaffnerTrippelRizzoMangard2022]
-/

@[expose] public section

namespace Cslib.Digital

/-- The effect of a fault on the value of one signal in one clock cycle. -/
inductive FaultEffect where
  /-- A transient bit flip. -/
  | flip
  /-- The signal stuck at the value `b`. -/
  | stuck (b : Bool)
  deriving DecidableEq, Repr

namespace FaultEffect

/-- The faulty value of a signal whose value is `v`. -/
def apply : FaultEffect → Bool → Bool
  | flip, v => !v
  | stuck b, _ => b

/-- Every effect. -/
def all : List FaultEffect := [flip, stuck false, stuck true]

end FaultEffect

/-- A fault: the effect `effect` on signal `loc` at clock cycle `cycle`. -/
structure Fault where
  /-- The number of the signal. -/
  loc : ℕ
  /-- The clock cycle. -/
  cycle : ℕ
  /-- The effect. -/
  effect : FaultEffect
  deriving DecidableEq, Repr

namespace Fault

/-- The faulty value of signal `j` at cycle `t`, of value `v` without faults: the effect of the
first fault of `F` at `(j, t)`, if any. -/
def tamper (F : List Fault) (t j : ℕ) (v : Bool) : Bool :=
  match F.find? fun f => f.loc == j && f.cycle == t with
  | some f => f.effect.apply v
  | none => v

/-- No fault changes no value. -/
@[simp] theorem tamper_nil (t j : ℕ) (v : Bool) : tamper [] t j v = v := rfl

/-- Every effect at each signal of `locs` and each cycle below `T`. -/
def grid (locs : List ℕ) (T : ℕ) : List Fault :=
  locs.flatMap fun j => (List.range T).flatMap fun t => FaultEffect.all.map (⟨j, t, ·⟩)

end Fault

/-- **A fault specification**: the observed signals, the alert signal (raised when it is `1`),
the horizon (the cycles below it are observed) and the faults allowed. -/
structure FaultSpec where
  /-- The observed signals. -/
  obs : List ℕ
  /-- The alert signal. -/
  alert : ℕ
  /-- The number of cycles observed. -/
  horizon : ℕ
  /-- The faults allowed. -/
  allowed : List Fault

namespace Netlist

variable (N : Netlist)

/-- Evaluate the gate `g` on the values `vs` computed so far, as `Cslib.Circuits.evalCodeStep`
does, and append its value passed through `m` at its signal number. -/
def faultyGate (m : ℕ → Bool → Bool) (vs : List Bool) (g : Op × List ℕ) : List Bool :=
  vs ++ [m vs.length (interpretation g.1 fun a => g.2[a.val]?.elim false (vs.getD · false))]

/-- **The signals of one faulty cycle**: as `Cslib.Digital.Netlist.signals`, with the value of
every signal `j` passed through `m j` as soon as it is computed. -/
def faultySignals (m : ℕ → Bool → Bool) (u : BitString N.inputs) (x : BitString N.regs) :
    List Bool :=
  N.gates.foldl (faultyGate m)
    (List.ofFn (fun i => m i (u i)) ++ List.ofFn fun i => m (N.inputs + i) (x i))

@[simp] theorem length_faultyGate (m : ℕ → Bool → Bool) (vs : List Bool) (g : Op × List ℕ) :
    (faultyGate m vs g).length = vs.length + 1 := by
  simp [faultyGate]

@[simp] theorem length_foldl_faultyGate (m : ℕ → Bool → Bool) (gs : List (Op × List ℕ)) :
    ∀ vs : List Bool, (gs.foldl (faultyGate m) vs).length = vs.length + gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    intro vs
    simp [ih]
    omega

/-- The gates keep the values computed before them. -/
theorem getD_foldl_faultyGate_of_lt (m : ℕ → Bool → Bool) (gs : List (Op × List ℕ)) :
    ∀ (vs : List Bool) {j : ℕ}, j < vs.length →
      (gs.foldl (faultyGate m) vs).getD j false = vs.getD j false := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    intro vs j hj
    rw [List.foldl_cons, ih _ (by simp; omega), faultyGate, List.getD_append _ _ _ _ hj]

@[simp] theorem length_faultySignals (m : ℕ → Bool → Bool) (u : BitString N.inputs)
    (x : BitString N.regs) : (N.faultySignals m u x).length = N.signalCount := by
  simp [faultySignals, signalCount]

/-- An input or flip-flop output of a faulty cycle. -/
theorem getD_faultySignals_of_lt (m : ℕ → Bool → Bool) (u : BitString N.inputs)
    (x : BitString N.regs) {j : ℕ} (hj : j < N.inputs + N.regs) :
    (N.faultySignals m u x).getD j false =
      if h : j < N.inputs then m j (u ⟨j, h⟩)
      else if h' : j - N.inputs < N.regs then m j (x ⟨j - N.inputs, h'⟩) else false := by
  rw [faultySignals, getD_foldl_faultyGate_of_lt _ _ _ (by simpa using hj),
    List.getD_ofFn_append]
  split_ifs with h1 h2
  · rfl
  · simp only
    congr 1
    omega
  · rfl

/-- Without faults, the signals of one cycle. -/
theorem faultySignals_id (u : BitString N.inputs) (x : BitString N.regs) :
    N.faultySignals (fun _ v => v) u x = N.signals u x := by
  have h : faultyGate (fun _ v => v) =
      fun vs g => Circuits.evalCodeStep interpretation false (vs, g) := by
    funext vs g
    obtain ⟨op, args⟩ := g
    rfl
  rw [faultySignals, h]
  rfl

/-- The state after one faulty cycle: flip-flop `i` takes the faulty value of its input `D`. -/
def faultyStep (m : ℕ → Bool → Bool) (u : BitString N.inputs) (x : BitString N.regs) :
    BitString N.regs :=
  fun i => (N.faultySignals m u x).getD (N.next.getD i 0) false

/-- One faulty step with the identity map is the step. -/
theorem faultyStep_id : N.faultyStep (fun _ v => v) = N.step := by
  funext u x i
  simp [faultyStep, step, faultySignals_id]

/-- **The faulty run** with the faults `F` over the input sequence `us` from the state `x`. -/
def faultyRun (F : List Fault) (us : ℕ → BitString N.inputs) (x : BitString N.regs) :
    ℕ → BitString N.regs
  | 0 => x
  | t + 1 => N.faultyStep (Fault.tamper F t) (us t) (faultyRun F us x t)

/-- The faulty value of signal `j` at cycle `t` of the faulty run. -/
def faultyValue (F : List Fault) (us : ℕ → BitString N.inputs) (x : BitString N.regs)
    (t j : ℕ) : Bool :=
  (N.faultySignals (Fault.tamper F t) (us t) (N.faultyRun F us x t)).getD j false

/-- Without faults, the run. -/
@[simp] theorem faultyRun_nil (us : ℕ → BitString N.inputs) (x : BitString N.regs) :
    N.faultyRun [] us x = N.run us x := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    change N.faultyStep (fun _ v => v) (us t) (N.faultyRun [] us x t) = _
    rw [ih]
    funext i
    exact congrArg (·.getD (N.next.getD i 0) false) (N.faultySignals_id _ _)

/-- **No fault, no change**: without faults, the values of the run. -/
@[simp] theorem faultyValue_nil (us : ℕ → BitString N.inputs) (x : BitString N.regs) :
    N.faultyValue [] us x = N.value us x := by
  funext t j
  change (N.faultySignals (fun _ v => v) _ _).getD j false = _
  rw [faultyRun_nil, faultySignals_id]
  rfl

/-! ### Materialized compiler implementations for faulty runs -/

private def evalFaultyGatesArr (m : ℕ → Bool → Bool) (init : Array Bool)
    (gates : List (Op × List ℕ)) : Array Bool :=
  gates.foldl (init := init) fun vals g =>
    vals.push (m vals.size
      (interpretation g.1 fun a => g.2[a.val]?.elim false (vals.getD · false)))

private theorem toList_evalFaultyGatesArr (m : ℕ → Bool → Bool) (init : Array Bool)
    (gates : List (Op × List ℕ)) :
    (evalFaultyGatesArr m init gates).toList = gates.foldl (faultyGate m) init.toList := by
  induction gates generalizing init with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨op, args⟩
    simp only [evalFaultyGatesArr, List.foldl_cons, faultyGate]
    rw [← evalFaultyGatesArr, ih, Array.toList_push]
    refine congrArg
      (fun f => gs.foldl (faultyGate m) (init.toList ++ [m init.size (interpretation op f)]))
      (funext fun a => ?_)
    cases args[a.val]? with
    | none => rfl
    | some w =>
      simp only [Option.elim_some, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
        Array.getElem?_toList]

private def faultySignalsArr (N : Netlist) (m : ℕ → Bool → Bool)
    (u : BitString N.inputs) (x : BitString N.regs) : Array Bool :=
  evalFaultyGatesArr m
    (Array.ofFn (fun i => m i (u i)) ++ Array.ofFn (fun i => m (N.inputs + i) (x i)))
    N.gates

private theorem toList_faultySignalsArr (m : ℕ → Bool → Bool)
    (u : BitString N.inputs) (x : BitString N.regs) :
    (faultySignalsArr N m u x).toList = N.faultySignals m u x := by
  simp only [faultySignalsArr, faultySignals, toList_evalFaultyGatesArr, Array.toList_append,
    Array.toList_ofFn]

private theorem getD_faultySignalsArr (m : ℕ → Bool → Bool)
    (u : BitString N.inputs) (x : BitString N.regs) (j : ℕ) :
    (faultySignalsArr N m u x).getD j false = (N.faultySignals m u x).getD j false := by
  rw [← toList_faultySignalsArr, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    Array.getElem?_toList]

/-- Compiler implementation of `Netlist.faultySignals` evaluating gates sequentially in an
`Array Bool`. -/
@[no_expose] def faultySignalsArrImpl (m : ℕ → Bool → Bool) (u : BitString N.inputs)
    (x : BitString N.regs) : List Bool :=
  (faultySignalsArr N m u x).toList

/-- Proved compiler replacement of `Netlist.faultySignals` by `Netlist.faultySignalsArrImpl`. -/
@[csimp] theorem faultySignals_eq_faultySignalsArrImpl :
    @Netlist.faultySignals = @Netlist.faultySignalsArrImpl := by
  funext N m u x
  exact (N.toList_faultySignalsArr m u x).symm

/-- Materialized next-state vector for one faulty clock cycle. -/
@[no_expose] def faultyStepVec (m : ℕ → Bool → Bool) (u : BitString N.inputs)
    (x : BitString N.regs) : Vector Bool N.regs :=
  let sigs := faultySignalsArr N m u x
  let nextVec : Vector ℕ N.regs := ⟨N.next.toArray, by simp only [List.size_toArray, regs]⟩
  Vector.ofFn fun i : Fin N.regs => sigs.getD nextVec[i] false

/-- Compiler implementation of `Netlist.faultyStep` that binds the materialized
`Netlist.faultyStepVec` state before projecting flip-flop indices. -/
@[macro_inline] def faultyStepArrImpl (m : ℕ → Bool → Bool) (u : BitString N.inputs)
    (x : BitString N.regs) : BitString N.regs :=
  have st : Vector Bool N.regs := N.faultyStepVec m u x
  fun i => st[i.val]

/-- Proved compiler replacement of `Netlist.faultyStep` by `Netlist.faultyStepArrImpl`. -/
@[csimp] theorem faultyStep_eq_faultyStepArrImpl :
    @Netlist.faultyStep = @Netlist.faultyStepArrImpl := by
  funext N m u x i
  simp only [faultyStep, faultyStepArrImpl, faultyStepVec, Vector.getElem_ofFn]
  change (N.faultySignals m u x).getD (N.next.getD i 0) false =
    (faultySignalsArr N m u x).getD N.next[i.val] false
  rw [List.getD_eq_getElem _ _ i.isLt, getD_faultySignalsArr]

private def faultyRunVecLoop (N : Netlist) (F : List Fault) (us : ℕ → BitString N.inputs)
    (nextVec : Vector ℕ N.regs) : ℕ → ℕ → Vector Bool N.regs → Vector Bool N.regs
  | 0, _, st => st
  | rem + 1, k, st =>
    let sigs := faultySignalsArr N (Fault.tamper F k) (us k) st.get
    let st' : Vector Bool N.regs :=
      Vector.ofFn fun i : Fin N.regs => sigs.getD nextVec[i] false
    faultyRunVecLoop N F us nextVec rem (k + 1) st'

private theorem get_faultyRunVecLoop (N : Netlist) (F : List Fault) (us : ℕ → BitString N.inputs)
    (x : BitString N.regs) (hnext : N.next.toArray.size = N.regs) :
    ∀ (rem k : ℕ) (st : Vector Bool N.regs),
      st.get = N.faultyRun F us x k →
      (faultyRunVecLoop N F us ⟨N.next.toArray, hnext⟩ rem k st).get =
        N.faultyRun F us x (k + rem)
  | 0, _, _, hst => by simpa only [faultyRunVecLoop, Nat.add_zero] using hst
  | rem + 1, k, st, hst => by
    simp only [faultyRunVecLoop]
    rw [show k + (rem + 1) = (k + 1) + rem by omega]
    refine get_faultyRunVecLoop N F us x hnext rem (k + 1) _ ?_
    funext i
    simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
    change (faultySignalsArr N (Fault.tamper F k) (us k) st.get).getD N.next[i.val] false =
      (N.faultySignals (Fault.tamper F k) (us k) (N.faultyRun F us x k)).getD
        (N.next.getD i 0) false
    rw [List.getD_eq_getElem _ _ i.isLt, hst, getD_faultySignalsArr]

/-- Materialized flip-flop state vector after `t` faulty clock cycles. -/
@[no_expose] def faultyRunVec (F : List Fault) (us : ℕ → BitString N.inputs)
    (x : BitString N.regs) (t : ℕ) : Vector Bool N.regs :=
  faultyRunVecLoop N F us ⟨N.next.toArray, by simp only [List.size_toArray, regs]⟩
    t 0 (Vector.ofFn x)

private theorem get_faultyRunVec (F : List Fault) (us : ℕ → BitString N.inputs)
    (x : BitString N.regs) (t : ℕ) :
    (N.faultyRunVec F us x t).get = N.faultyRun F us x t := by
  simpa only [faultyRunVec, Nat.zero_add] using
    get_faultyRunVecLoop N F us x (by simp only [List.size_toArray, regs]) t 0 (Vector.ofFn x)
      (funext (Vector.get_ofFn x))

/-- Compiler implementation of `Netlist.faultyRun` that binds the materialized
`Netlist.faultyRunVec` state before projecting flip-flop indices. -/
@[macro_inline] def faultyRunVecImpl (F : List Fault) (us : ℕ → BitString N.inputs)
    (x : BitString N.regs) (t : ℕ) : BitString N.regs :=
  have st : Vector Bool N.regs := N.faultyRunVec F us x t
  fun i => st[i.val]

/-- Proved compiler replacement of `Netlist.faultyRun` by `Netlist.faultyRunVecImpl`. -/
@[csimp] theorem faultyRun_eq_faultyRunVecImpl :
    @Netlist.faultyRun = @Netlist.faultyRunVecImpl := by
  funext N F us x t i
  exact (congrFun (N.get_faultyRunVec F us x t) i).symm

/-- Compiler implementation of `Netlist.faultyValue` backed by `Netlist.faultyRunVec` and
`Array Bool` gate evaluation. -/
@[no_expose] def faultyValueArrImpl (F : List Fault) (us : ℕ → BitString N.inputs)
    (x : BitString N.regs) (t j : ℕ) : Bool :=
  let st := N.faultyRunVec F us x t
  (faultySignalsArr N (Fault.tamper F t) (us t) st.get).getD j false

/-- Proved compiler replacement of `Netlist.faultyValue` by `Netlist.faultyValueArrImpl`. -/
@[csimp] theorem faultyValue_eq_faultyValueArrImpl :
    @Netlist.faultyValue = @Netlist.faultyValueArrImpl := by
  funext N F us x t j
  simp only [faultyValue, faultyValueArrImpl, get_faultyRunVec, getD_faultySignalsArr]

variable {N} (P : FaultSpec) (us : ℕ → BitString N.inputs) (x : BitString N.regs)

/-- The run with the faults `F` is corrupted at cycle `t`: an observed signal differs from its
fault-free value. -/
def Corrupted (F : List Fault) (t : ℕ) : Prop :=
  ∃ j ∈ P.obs, N.faultyValue F us x t j ≠ N.value us x t j

/-- The run with the faults `F` raises the alert at cycle `t`. -/
def Alerted (F : List Fault) (t : ℕ) : Prop := N.faultyValue F us x t P.alert = true

/-- **Detected faults**: at every cycle below the horizon at which the run with the faults `F` is
corrupted, the alert was raised at that cycle or before. -/
def Detected (F : List Fault) : Prop :=
  ∀ t < P.horizon, Corrupted P us x F t → ∃ s ≤ t, Alerted P us x F s

/-- **Silent faults**: the run with the faults `F` is corrupted at a cycle below the horizon, with
no alert at that cycle or before. -/
def Silent (F : List Fault) : Prop :=
  ∃ t < P.horizon, Corrupted P us x F t ∧ ∀ s ≤ t, ¬Alerted P us x F s

/-- At most `k` faults, all allowed. -/
def Admissible (k : ℕ) (F : List Fault) : Prop := F.length ≤ k ∧ ∀ f ∈ F, f ∈ P.allowed

/-- **Detection of `k` faults**: every list of at most `k` allowed faults is detected. -/
def FaultDetected (k : ℕ) : Prop := ∀ F, Admissible P k F → Detected P us x F

/-- **Undetected means silent**. -/
theorem not_detected_iff (F : List Fault) : ¬Detected P us x F ↔ Silent P us x F := by
  simp only [Detected, Silent, not_forall, not_exists, exists_prop, not_and]

/-- **Silent witnesses**: detection of `k` faults fails exactly when some list of at most `k`
allowed faults is silent. -/
theorem not_faultDetected_iff (k : ℕ) :
    ¬FaultDetected P us x k ↔ ∃ F, Admissible P k F ∧ Silent P us x F := by
  simp only [FaultDetected, not_forall, exists_prop, not_detected_iff]

/-- **Detection at the first corrupted cycle**: the faults are detected exactly when the
observations agree with the fault-free ones at every cycle below the horizon, or the alert is
raised at or before the first cycle at which they differ. -/
theorem detected_iff_first (F : List Fault) : Detected P us x F ↔
    (∀ t < P.horizon, ¬Corrupted P us x F t) ∨
      ∃ t < P.horizon, Corrupted P us x F t ∧ (∀ t' < t, ¬Corrupted P us x F t') ∧
        ∃ s ≤ t, Alerted P us x F s := by
  classical
  constructor
  · intro hD
    by_cases h : ∃ t, t < P.horizon ∧ Corrupted P us x F t
    · let t₀ := Nat.find h
      have ht₀ := Nat.find_spec h
      exact .inr ⟨t₀, ht₀.1, ht₀.2,
        fun t' ht' hc => Nat.find_min h ht' ⟨ht'.trans ht₀.1, hc⟩, hD t₀ ht₀.1 ht₀.2⟩
    · exact .inl fun t ht hc => h ⟨t, ht, hc⟩
  · rintro (h | ⟨t₀, -, ht₀, hmin, s, hs, ha⟩) t ht hc
    · exact (h t ht hc).elim
    · refine ⟨s, hs.trans ?_, ha⟩
      by_contra! hlt
      exact hmin t hlt hc

/-- No fault is detected. -/
theorem detected_nil : Detected P us x [] := by
  intro t _ ⟨j, _, hj⟩
  exact (hj (by rw [faultyValue_nil])).elim

/-- Detection of `k` faults gives detection of fewer. -/
theorem FaultDetected.mono {k k' : ℕ} (h : FaultDetected P us x k) (hk : k' ≤ k) :
    FaultDetected P us x k' :=
  fun F hF => h F ⟨hF.1.trans hk, hF.2⟩

/-- Whether the run with the faults `F` is silent: `Cslib.Digital.Netlist.Silent` as a `Bool`. -/
def silent (F : List Fault) : Bool :=
  (List.range P.horizon).any fun t =>
    (P.obs.any fun j => N.faultyValue F us x t j != N.value us x t j) &&
      (List.range (t + 1)).all fun s => !N.faultyValue F us x s P.alert

/-- The Boolean test of silence is silence. -/
theorem silent_eq_true_iff (F : List Fault) : silent P us x F = true ↔ Silent P us x F := by
  simp [silent, Silent, Corrupted, Alerted]

private def silentVecLoop (N : Netlist) (P : FaultSpec) (us : ℕ → BitString N.inputs)
    (F : List Fault) (nextVec : Vector ℕ N.regs) :
    ℕ → ℕ → Vector Bool N.regs → Vector Bool N.regs → Bool
  | 0, _, _, _ => false
  | rem + 1, k, stF, stR =>
    let sigsF := faultySignalsArr N (Fault.tamper F k) (us k) stF.get
    let sigsR := faultySignalsArr N (fun _ v => v) (us k) stR.get
    if sigsF.getD P.alert false then false
    else if P.obs.any fun j => sigsF.getD j false != sigsR.getD j false then true
    else
      let stF' : Vector Bool N.regs :=
        Vector.ofFn fun i : Fin N.regs => sigsF.getD nextVec[i] false
      let stR' : Vector Bool N.regs :=
        Vector.ofFn fun i : Fin N.regs => sigsR.getD nextVec[i] false
      silentVecLoop N P us F nextVec rem (k + 1) stF' stR'

private theorem silentVecLoop_eq (F : List Fault) (hnext : N.next.toArray.size = N.regs) :
    ∀ (rem k : ℕ) (stF stR : Vector Bool N.regs),
      stF.get = N.faultyRun F us x k →
      stR.get = N.run us x k →
      (∀ s < k, N.faultyValue F us x s P.alert = false) →
      silentVecLoop N P us F ⟨N.next.toArray, hnext⟩ rem k stF stR =
        (List.range rem).any fun d =>
          (P.obs.any fun j =>
            N.faultyValue F us x (k + d) j != N.value us x (k + d) j) &&
          (List.range (k + d + 1)).all fun s => !N.faultyValue F us x s P.alert
  | 0, _, _, _, _, _, _ => rfl
  | rem + 1, k, stF, stR, hstF, hstR, hno => by
    simp only [silentVecLoop]
    have hF_get : ∀ j,
        (faultySignalsArr N (Fault.tamper F k) (us k) stF.get).getD j false =
          N.faultyValue F us x k j := fun j => by
      rw [hstF, getD_faultySignalsArr, faultyValue]
    have hR_get : ∀ j,
        (faultySignalsArr N (fun _ v => v) (us k) stR.get).getD j false =
          N.value us x k j := fun j => by
      rw [hstR, getD_faultySignalsArr, faultySignals_id, value]
    simp only [hF_get, hR_get]
    cases halert : N.faultyValue F us x k P.alert
    · have hno' : ∀ s < k + 1, N.faultyValue F us x s P.alert = false := fun s hs => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
        · exact hno s hlt
        · exact halert
      have hall_k : ((List.range (k + 1)).all fun s => !N.faultyValue F us x s P.alert) = true :=
        List.all_eq_true.mpr fun s hs => by
          simp only [hno' s (List.mem_range.mp hs), Bool.not_false]
      rw [List.range_succ_eq_map, List.any_cons, List.any_map]
      simp only [Nat.add_zero, hall_k, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      cases hobs : P.obs.any fun j => N.faultyValue F us x k j != N.value us x k j
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        have hni : ∀ i : Fin N.regs,
            (⟨N.next.toArray, hnext⟩ : Vector ℕ N.regs)[i] = N.next.getD i 0 := fun i =>
          (List.getD_eq_getElem N.next 0 i.isLt).symm
        have hstF' :
            (Vector.ofFn fun i : Fin N.regs =>
              N.faultyValue F us x k (⟨N.next.toArray, hnext⟩ : Vector ℕ N.regs)[i]).get =
              N.faultyRun F us x (k + 1) := by
          funext i
          change (Vector.ofFn _)[i.val] = N.faultyValue F us x k (N.next.getD i 0)
          rw [Vector.getElem_ofFn i.isLt, hni i]
        have hstR' :
            (Vector.ofFn fun i : Fin N.regs =>
              N.value us x k (⟨N.next.toArray, hnext⟩ : Vector ℕ N.regs)[i]).get =
              N.run us x (k + 1) := by
          funext i
          change (Vector.ofFn _)[i.val] = N.value us x k (N.next.getD i 0)
          rw [Vector.getElem_ofFn i.isLt, hni i]
        rw [silentVecLoop_eq F hnext rem (k + 1) _ _ hstF' hstR' hno']
        congr 1
        funext d
        simp only [Function.comp_apply, show k + 1 + d = k + (d + 1) by omega]
      · simp only [Bool.true_or, ↓reduceIte]
    · simp only [↓reduceIte]
      symm
      refine Bool.eq_false_iff.mpr fun hany => ?_
      rcases List.any_eq_true.mp hany with ⟨d, _, hd⟩
      have hall := (Bool.and_eq_true _ _).mp hd |>.2
      have hk := List.all_eq_true.mp hall k (List.mem_range.mpr (by omega))
      simp only [halert, Bool.not_true, Bool.false_eq_true] at hk

/-- Single-pass compiler implementation of `Netlist.silent` stepping materialized faulty and
reference register vectors in lockstep across cycles `0 .. P.horizon - 1`. -/
@[no_expose] def silentArrImpl (F : List Fault) : Bool :=
  let xVec := Vector.ofFn x
  silentVecLoop N P us F ⟨N.next.toArray, by simp only [List.size_toArray, regs]⟩
    P.horizon 0 xVec xVec

/-- Proved compiler replacement of `Netlist.silent` by `Netlist.silentArrImpl`. -/
@[csimp] theorem silent_eq_silentArrImpl : @Netlist.silent = @Netlist.silentArrImpl := by
  funext N P us x F
  have hx : (Vector.ofFn x).get = x := funext (Vector.get_ofFn x)
  have hloop := silentVecLoop_eq P us x F (by simp only [List.size_toArray, regs])
    P.horizon 0 (Vector.ofFn x) (Vector.ofFn x) hx hx (fun _ hs => absurd hs (Nat.not_lt_zero _))
  simp only [silentArrImpl, hloop, silent, Nat.zero_add]

/-- **The single-fault checker**: no allowed fault, alone, is silent. -/
def checkSingle : Bool := P.allowed.all fun f => !silent P us x [f]

/-- **The single-fault checker is sound and complete**: it accepts exactly when single faults
are detected. -/
theorem checkSingle_iff : checkSingle P us x = true ↔ FaultDetected P us x 1 := by
  simp only [checkSingle, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.eq_false_iff, ne_eq, silent_eq_true_iff, ← not_detected_iff, not_not]
  refine ⟨fun h F ⟨hlen, hF⟩ => ?_, fun h f hf => h [f] ⟨le_rfl, by simpa using hf⟩⟩
  match F, hlen with
  | [], _ => exact detected_nil P us x
  | [f], _ => exact h f (hF f (by simp))

/-! ### Clients: a triplicated register -/

/-- The majority of the operands `I0`, `I1`, `I2` of a lookup table. -/
private abbrev maj : Op := .lut4 0xE8E8

/-- A triplicated register: flip-flops `0`, `1`, `2` hold copies of one bit, each reloads the
majority of the three through its own voter (signals `3`, `4`, `5`), and the alert (signal `8`) is
raised when the copies disagree (signals `6`, `7`). -/
private def tmr : Netlist where
  inputs := 0
  next := [3, 4, 5]
  gates := [(maj, [0, 1, 2, 0]), (maj, [0, 1, 2, 0]), (maj, [0, 1, 2, 0]), (.xor, [0, 1]),
    (.xor, [1, 2]), (.or, [6, 7])]

/-- The three copies are observed over three cycles, with every fault at every signal. -/
private def tmrSpec : FaultSpec := ⟨[0, 1, 2], 8, 3, Fault.grid (List.range 9) 3⟩

/-- Every single fault, at any flip-flop, voter or gate of the alert, is detected or harmless,
from both consistent states. -/
private example (b : Bool) :
    FaultDetected (N := tmr) tmrSpec (fun _ _ => false) (fun _ => b) 1 := by
  rw [← checkSingle_iff]
  revert b
  decide +kernel

/-- The property is not vacuous: an upset of a flip-flop corrupts an observation. -/
private example (b : Bool) :
    Corrupted (N := tmr) tmrSpec (fun _ _ => false) (fun _ => b) [⟨0, 0, .flip⟩] 0 := by
  unfold Corrupted
  revert b
  decide +kernel

/-- The same register with its copies combined by one more voter (signal `9`) into a single
observed output, past the comparison. -/
private def tmrOut : Netlist := { tmr with gates := tmr.gates ++ [(maj, [0, 1, 2, 0])] }

/-- The voted output is observed, with every fault at every signal. -/
private def tmrOutSpec : FaultSpec := ⟨[9], 8, 3, Fault.grid (List.range 10) 3⟩

/-- **A silent witness**: a flip of the output voter at cycle `0` corrupts the output with no
alert, so single faults are not detected. -/
private example (b : Bool) :
    Silent (N := tmrOut) tmrOutSpec (fun _ _ => false) (fun _ => b) [⟨9, 0, .flip⟩] ∧
      ¬FaultDetected (N := tmrOut) tmrOutSpec (fun _ _ => false) (fun _ => b) 1 := by
  have h :
      Silent (N := tmrOut) tmrOutSpec (fun _ _ => false) (fun _ => b) [⟨9, 0, .flip⟩] := by
    rw [← silent_eq_true_iff]
    revert b
    decide +kernel
  refine ⟨h, (not_faultDetected_iff _ _ _ _).2 ⟨_, ⟨le_rfl, ?_⟩, h⟩⟩
  simp [tmrOutSpec, Fault.grid, FaultEffect.all]

end Netlist

end Cslib.Digital
