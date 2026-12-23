/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Dispatching a physical input move from the cached direction

The command is the first cell of a restored work word. Its blank, false and true symbols select
stay, left and right. During a moving command only the physical read-only head moves. On each
reachable source transition, the mover takes at most four times the description length plus four
steps, independently of the source input.
-/

@[expose] public section

namespace Turing.MultiTapeMachine

/-- Execute the signed command under the stationary work head. The empty direction word halts
silently in one step. The other two words select the existing unary cursor transition table. -/
def directedUnaryCursor : MultiTapeMachine 1 Bool (Option Bool ⊕ Unit) Empty Id :=
  ofTr (.inl none) fun q inp work =>
    match work 0 with
    | none => ⟨0, fun _ => (none, 0), none, none⟩
    | some b =>
      let m := unaryCursor (if b then 1 else -1)
      let a := Action.emptyOracleEquiv (m.tr q inp Fin.elim0 Empty.elim)
      ⟨a.inputTape, fun _ => (none, 0), a.output, a.state⟩

end Turing.MultiTapeMachine

namespace Turing.MultiTapeTM.Universal.InputCursor

open MultiTapeMachine (directedUnaryCursor unaryCursor toTM_ofTr)

private abbrev liftCursor {input : List Bool} (word : List Bool)
    (c : Cfg 0 Bool (Option Bool ⊕ Unit) input) : Cfg 1 Bool (Option Bool ⊕ Unit) input :=
  ⟨c.state, c.inputPos, fun _ => tapeOfList word, fun _ => 0, c.output⟩

private theorem step_liftCursor {input : List Bool} (b : Bool)
    (c : Cfg 0 Bool (Option Bool ⊕ Unit) input) :
    directedUnaryCursor.toTM.step (liftCursor [b] c) =
      liftCursor [b] ((unaryCursor (if b then 1 else -1)).toTM.step c) := by
  cases h : c.state with
  | none => rw [step_of_halt h, step_of_halt (show (liftCursor [b] c).state = none from h)]
  | some q =>
    rw [step_of_state h, step_of_state (show (liftCursor [b] c).state = some q from h)]
    have he : c.workTapeSymbols = Fin.elim0 := Subsingleton.elim ..
    simp only [directedUnaryCursor, tr_ofTr, MultiTapeMachine.toTM, he]
    rfl

private theorem run_liftCursor {input : List Bool} (b : Bool)
    (c : Cfg 0 Bool (Option Bool ⊕ Unit) input) (t : ℕ) :
    directedUnaryCursor.toTM.runFrom (liftCursor [b] c) t =
      liftCursor [b] ((unaryCursor (if b then 1 else -1)).toTM.runFrom c t) := by
  exact (Function.Semiconj.iterate_right (fun c => (step_liftCursor b c).symm) t c).symm

private theorem support_move (d : Desc) (x : List ℕ) (j : ℕ) (hj : j ≤ x.length + 1)
    (b : Bool) :
    let m : SignType := if b then 1 else -1
    TransformsWordsAt directedUnaryCursor.toTM (eCursorInput (d, x))
      (physicalInputPos d x j) (physicalInputPos d x (moveInput j (inputSymbol x j) m))
      (fun _ => [b]) (fun _ => [b]) [] (unaryCursorTime d x j m) 1 := by
  intro m
  have hm : m ≠ 0 := by cases b <;> decide
  let t := unaryCursorTime d x j m
  have ht := transformsTapesAt_unaryCursor_moveInput d x j hj m
  rintro input p ws out ⟨rfl, hp, rfl⟩
  let c := wordsCfgAt (k := 0) (eCursorInput (d, x)) p (some (unaryCursor m).toTM.q₀) Fin.elim0 out
  obtain ⟨p', ws', e, hr, ⟨hpos, _, he⟩, _⟩ := ht _ p Fin.elim0 out ⟨rfl, hp⟩
  have hem : e = [] := by simpa only [ite_eq_right hm] using he
  rw [hem] at hr
  refine ⟨p', fun _ => [b], [], ?_, ⟨rfl, hpos, rfl, rfl⟩, ?_⟩
  · change directedUnaryCursor.toTM.runFrom (liftCursor [b] c) t = _
    rw [run_liftCursor]
    change liftCursor [b] ((unaryCursor m).toTM.runFrom c t) = _
    rw [show (unaryCursor m).toTM.runFrom c t = _ from hr]
    rfl
  · apply space_le_of_workTapePos_const
    intro v _
    change (directedUnaryCursor.toTM.runFrom (liftCursor [b] c) v).workTapePos = _
    rw [run_liftCursor]
    rfl

/-- The same native table executes all three commands on a description-first input. It leaves
the direction word at its original head, emits nothing, and visits one work cell independent of
the number of physical input cells traversed. -/
theorem transformsWordsAt_directedUnaryCursor (d : Desc) (x : List ℕ) (j : ℕ)
    (hj : j ≤ x.length + 1) (m : SignType) :
    TransformsWordsAt directedUnaryCursor.toTM (eCursorInput (d, x))
      (physicalInputPos d x j) (physicalInputPos d x (moveInput j (inputSymbol x j) m))
      (fun _ => encSign m) (fun _ => encSign m) []
      (if m = 0 then 1 else unaryCursorTime d x j m) 1 := by
  cases m with
  | neg_one => exact support_move d x j hj false
  | one => exact support_move d x j hj true
  | zero =>
    rintro input p ws out ⟨rfl, hp, rfl⟩
    let word : Fin 1 → List Bool := fun _ => []
    let c := wordsCfgAt (eCursorInput (d, x)) p (some directedUnaryCursor.toTM.q₀) word out
    have hsym : c.workTapeSymbols 0 = none := rfl
    have hs : directedUnaryCursor.toTM.step c =
        wordsCfgAt (eCursorInput (d, x)) p none word out := by
      rw [step_of_state rfl]
      tm_step [directedUnaryCursor, toTM_ofTr, hsym, c, wordsCfgAt, word, tapeOfList_zero]
    refine ⟨p, word, [], ?_, ⟨rfl, ?_, rfl, rfl⟩, ?_⟩
    · change directedUnaryCursor.toTM.runFrom c 1 = _
      rw [runFrom_one, hs, List.append_nil]
    · simpa [moveInput] using hp
    · apply space_le_of_workTapePos_const
      intro v hv
      change v ≤ 1 at hv
      obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
      · rfl
      · change (directedUnaryCursor.toTM.runFrom c 1).workTapePos = _
        rw [runFrom_one, hs]
        rfl

/-- The runtime command reaches its target separator while preserving its direction word. -/
theorem exists_time_directedUnaryCursor (d : Desc) (x : List ℕ) (j : ℕ)
    (hj : j ≤ x.length + 1) (m : SignType) :
    ∃ t, TransformsWordsAt directedUnaryCursor.toTM (eCursorInput (d, x))
      (physicalInputPos d x j) (physicalInputPos d x (moveInput j (inputSymbol x j) m))
      (fun _ => encSign m) (fun _ => encSign m) [] t 1 :=
  ⟨_, transformsWordsAt_directedUnaryCursor d x j hj m⟩

/-- On every reachable source transition, the physical input mover runs in at most
`4 * (descLen d + 1)` steps and visits one work cell, for arbitrary input words. -/
theorem transformsWordsAt_directedUnaryCursor_run (d : Desc) (x : List ℕ) (j : ℕ) :
    let p := (run d x j).inputPos
    let m := motion d x (run d x j)
    TransformsWordsAt directedUnaryCursor.toTM (eCursorInput (d, x)) (physicalInputPos d x p)
      (physicalInputPos d x (run d x (j + 1)).inputPos) (fun _ => encSign m)
      (fun _ => encSign m) [] (4 * (descLen d + 1)) 1 := by
  intro p m
  have hnext : moveInput p (inputSymbol x p) m = (run d x (j + 1)).inputPos := by
    rw [run_succ]; exact moveInput_markerMove d x _
  have ht := transformsWordsAt_directedUnaryCursor d x p (inv_iterate d x j).1.inputPos m
  rw [hnext] at ht
  apply ht.mono _ le_rfl
  by_cases h₀ : m = 0
  · simp [h₀]; omega
  by_cases hr : m = 1
  · have hs : (inputSymbol x p).getD 0 ≤ descLen d := by
      cases ha : inputSymbol x p with
      | none => simp
      | some v =>
        have hlt : p < (run d x (j + 1)).inputPos := by
          rw [← hnext, hr]; simp [moveInput, ha]
        simpa [ha] using inputSymbol_le_of_lt_run_inputPos d x (j + 1) hlt
    simp [unaryCursorTime, hr]; omega
  · by_cases hp : p = 0
    · simp [h₀, unaryCursorTime, hr, hp]
    · have := inputSymbol_le_of_lt_run_inputPos d x j (p := p - 1) (show p - 1 < p by omega)
      simp [h₀, unaryCursorTime, hr, hp]; omega

end Turing.MultiTapeTM.Universal.InputCursor
