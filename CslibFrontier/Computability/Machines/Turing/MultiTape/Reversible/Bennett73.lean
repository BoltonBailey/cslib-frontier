/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.BoundaryNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Bennett73.Simulation

/-!
# Bennett (1973) clean reversible history-tape simulation

Public interface for Bennett's (1973) clean linear-time reversible history-tape simulator
`Turing.MultiTapeTM.bennett73TM` [Bennett1973]. The internal simulator state space, transition
table, local reversibility proof, and simulation trace live in the private submodules
`Reversible.Bennett73.Defs` and `Reversible.Bennett73.Simulation`.

## Main definitions

* `Turing.MultiTapeTM.histWidth`: fixed positive bit-width of one forward-step history record.
* `Turing.MultiTapeTM.Bennett73State`, `Turing.MultiTapeTM.Bennett73State.boot`,
  `Turing.MultiTapeTM.Bennett73State.finishHalt`: opaque control-state space of `bennett73TM`.
* `Turing.MultiTapeTM.bennett73TM`: Bennett's clean reversible history-tape simulator.

## Main results

* `Turing.MultiTapeTM.histWidth_pos`, `Turing.MultiTapeTM.histWidth_le`.
* `Turing.MultiTapeTM.bennett73TM_q₀`, `Turing.MultiTapeTM.bennett73TM_tr_boot`,
  `Turing.MultiTapeTM.bennett73TM_tr_finishHalt`, `Turing.MultiTapeTM.bennett73TM_tr_state_ne_boot`,
  `Turing.MultiTapeTM.bennett73TM_tr_halt_and_out_iff`.
* `Turing.MultiTapeTM.bennett73TM_isReversible`, `Turing.MultiTapeTM.bennett73TM_spec`.

## References

* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
-/

public section

namespace Turing.MultiTapeTM

open Bennett73Internal

/-- Fixed positive bit-width sufficient to encode one step history record of `bennett73TM`. -/
noncomputable def histWidth (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  Bennett73Internal.histWidth k State

/-- `histWidth k State` is always positive. -/
theorem histWidth_pos (k : ℕ) (State : Type) [Fintype State] : 1 ≤ histWidth k State :=
  Bennett73Internal.histWidth_pos k State

/-- Explicit upper bound on `histWidth k State` in terms of `k` and `Fintype.card State`. -/
theorem histWidth_le (k : ℕ) (State : Type) [Fintype State] :
    histWidth k State ≤ 2 * k + Nat.log2 (15 * Fintype.card State + 1) + 4 :=
  Bennett73Internal.histWidth_le k State

/-- Control state type of Bennett's (1973) clean reversible history-tape simulator
`bennett73TM`. -/
def Bennett73State (k : ℕ) (State : Type) [Fintype State] : Type :=
  B73State k State

variable {k : ℕ} {State : Type} [Fintype State]

instance : Finite (Bennett73State k State) :=
  inferInstanceAs (Finite (B73State k State))

noncomputable instance : DecidableEq (Bennett73State k State) :=
  Classical.decEq _

noncomputable instance : Fintype (Bennett73State k State) :=
  Fintype.ofFinite _

/-- Initial control state of `bennett73TM`. -/
noncomputable def Bennett73State.boot : Bennett73State k State :=
  B73State.boot

/-- Final halting single-emission state of `bennett73TM`. -/
noncomputable def Bennett73State.finishHalt (v : Bool) : Bennett73State k State :=
  B73State.finishHalt v

/-- `Bennett73State.boot` is distinct from every `Bennett73State.finishHalt v`. -/
theorem Bennett73State.boot_ne_finishHalt (v : Bool) :
    (Bennett73State.boot : Bennett73State k State) ≠ Bennett73State.finishHalt v := by
  intro h
  cases h

/-- `Bennett73State.finishHalt` is injective. -/
theorem Bennett73State.finishHalt_injective :
    Function.Injective (Bennett73State.finishHalt (k := k) (State := State)) := by
  intro a b h
  cases h
  rfl

/-- **Bennett (1973) reversible history-tape simulation** of a `MultiTapeTM` decider: simulates
`normalizeBoundaryTM M emptyAns` forward while pushing fixed-width history records onto tape `k`,
XORs the verdict into finite control at halting, and runs backwards erasing tape `k` and
uncomputing all `k` work tapes back to blank before emitting `[b]` and halting [Bennett1973]. -/
noncomputable def bennett73TM (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    MultiTapeTM (k + 1) Bool (Bennett73State k State) :=
  b73TM M emptyAns

/-- The initial state of `bennett73TM M emptyAns` is `Bennett73State.boot`. -/
theorem bennett73TM_q₀ (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    (bennett73TM M emptyAns).q₀ = Bennett73State.boot :=
  b73TM_q₀ M emptyAns

/-- Transition of `bennett73TM M emptyAns` from `Bennett73State.boot` leaves the input and work
tapes `0 .. k - 1` untouched, keeps history head `k` stationary while marking its origin cell,
emits no output, and steps into a live non-`boot` state. -/
theorem bennett73TM_tr_boot (M : MultiTapeTM k Bool State) (emptyAns : Bool) (inp : Option Bool)
    (work : Fin (k + 1) → Option Bool) :
    ((bennett73TM M emptyAns).tr Bennett73State.boot inp work).inputTape = 0 ∧
      (∀ i : Fin k,
        ((bennett73TM M emptyAns).tr Bennett73State.boot inp work).workTapes i.castSucc =
          (none, 0)) ∧
      (((bennett73TM M emptyAns).tr Bennett73State.boot inp work).workTapes (Fin.last k)).1.isSome =
        true ∧
      (((bennett73TM M emptyAns).tr Bennett73State.boot inp work).workTapes (Fin.last k)).2 = 0 ∧
      ((bennett73TM M emptyAns).tr Bennett73State.boot inp work).output = none ∧
      ((bennett73TM M emptyAns).tr Bennett73State.boot inp work).state.isSome = true ∧
      ((bennett73TM M emptyAns).tr Bennett73State.boot inp work).state ≠
        some Bennett73State.boot := by
  change ((b73TM M emptyAns).tr .boot inp work).inputTape = 0 ∧
    (∀ i : Fin k, ((b73TM M emptyAns).tr .boot inp work).workTapes i.castSucc = (none, 0)) ∧
    (((b73TM M emptyAns).tr .boot inp work).workTapes (Fin.last k)).1.isSome = true ∧
    (((b73TM M emptyAns).tr .boot inp work).workTapes (Fin.last k)).2 = 0 ∧
    ((b73TM M emptyAns).tr .boot inp work).output = none ∧
    ((b73TM M emptyAns).tr .boot inp work).state.isSome = true ∧
    ((b73TM M emptyAns).tr .boot inp work).state ≠ some B73State.boot
  rw [b73TM_tr]
  dsimp only [b73Tr, histOnlyAction]
  exact ⟨rfl, fun i => liftWorkAction_castSucc _ _ i,
    by rw [liftWorkAction_last]; rfl, by rw [liftWorkAction_last], rfl, rfl, fun h => by cases h⟩

/-- Transition of `bennett73TM M emptyAns` from `Bennett73State.finishHalt v` emits `v` and
halts. -/
theorem bennett73TM_tr_finishHalt (M : MultiTapeTM k Bool State) (emptyAns v : Bool)
    (inp : Option Bool) (work : Fin (k + 1) → Option Bool) :
    (bennett73TM M emptyAns).tr (Bennett73State.finishHalt v) inp work =
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some v,
        state := none } := by
  change (b73TM M emptyAns).tr (.finishHalt v) inp work = _
  rw [b73TM_tr]
  rfl

/-- No transition of `bennett73TM M emptyAns` targets `Bennett73State.boot`. -/
theorem bennett73TM_tr_state_ne_boot (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (q : Bennett73State k State) (inp : Option Bool) (work : Fin (k + 1) → Option Bool) :
    ((bennett73TM M emptyAns).tr q inp work).state ≠ some Bennett73State.boot :=
  (b73TM_tr_state_props M emptyAns q inp work).1

/-- `bennett73TM M emptyAns` halts and emits output iff its source state is
`Bennett73State.finishHalt v`. -/
theorem bennett73TM_tr_halt_and_out_iff (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (q : Bennett73State k State) (inp : Option Bool) (work : Fin (k + 1) → Option Bool) :
    (((bennett73TM M emptyAns).tr q inp work).state = none ↔
        ∃ v, q = Bennett73State.finishHalt v) ∧
      (((bennett73TM M emptyAns).tr q inp work).output.isSome = true ↔
        ∃ v, q = Bennett73State.finishHalt v) :=
  (b73TM_tr_state_props M emptyAns q inp work).2

/-- `bennett73TM M emptyAns` is unconditionally globally reversible for every binary `MultiTapeTM`
`M` and empty-input answer `emptyAns` [Bennett1973]. -/
theorem bennett73TM_isReversible (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    (bennett73TM M emptyAns).IsReversible :=
  b73TM_isReversible M emptyAns

/-- **Bennett (1973) clean reversible simulation specification**: simulating a halting decider `M`
(running in time `t` and space `s` on `input`) via `bennett73TM M emptyAns` yields a globally
`IsReversible` decider running in time `O(t)` and space `O(t + s)` that leaves every work tape
blank, every work head at `0`, and the input head back at its initial position upon halting
[Bennett1973]. -/
theorem bennett73TM_spec (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    {input : List Bool} {b : Bool} {t s : ℕ}
    (hM : M.ComputesInTimeAndSpace input [b] t s)
    (hempty : input = [] → emptyAns = b) :
    let W := histWidth k State
    (bennett73TM M emptyAns).ComputesInTimeAndSpace input [b]
      ((4 * W + 5) * (2 * t + 2) + 6) (s + W * (2 * t + 2) + 2) ∧
    ∃ T ≤ (4 * W + 5) * (2 * t + 2) + 6,
      ((bennett73TM M emptyAns).runFrom ((bennett73TM M emptyAns).initCfg input) T).Halted ∧
      ((bennett73TM M emptyAns).runFrom ((bennett73TM M emptyAns).initCfg input) T).output = [b] ∧
      ((bennett73TM M emptyAns).runFrom ((bennett73TM M emptyAns).initCfg input) T).workTapes =
        (fun _ _ => none) ∧
      ((bennett73TM M emptyAns).runFrom ((bennett73TM M emptyAns).initCfg input) T).workTapePos =
        (fun _ => 0) ∧
      ((bennett73TM M emptyAns).runFrom ((bennett73TM M emptyAns).initCfg input) T).inputPos =
        ((bennett73TM M emptyAns).initCfg input).inputPos :=
  b73TM_spec M emptyAns hM hempty

end Turing.MultiTapeTM
