/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.AppendOutput
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.UnaryCursorRead
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendCursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputHead
import Mathlib.Tactic.FinCases

/-!
# Capturing a bounded sample at the live universal input head

The position probe and bounded unary sampler append to the same work word. Together they
distinguish both simulated blanks from a real zero symbol. The work space charges the prepared
prefix and sample capacity, independently of the head's absolute position and token length.
-/

@[expose] public section

namespace Turing.MultiTapeTM.Universal

private theorem read_token (d : Desc) (x : List ℕ) (j cap : ℕ) (hj : j ≤ x.length + 1) :
    TransformsWordsAt MultiTapeMachine.unaryCursorRead.toTM (eCursorInput (d, x))
      (physicalInputPos d x j) (physicalInputPos d x j)
      (fun _ => List.replicate cap true) (fun _ => List.replicate cap true)
      (eSym (((0 :: x)[j]?).map (min cap))) (4 * cap + 4) (4 * cap + 5) := by
  by_cases h : j < (0 :: x).length
  · obtain ⟨pre, post, he, hleft, _⟩ := physicalInputPos_token d x j h
    have hs := transformsTapesAt_unaryCursorRead pre post (0 :: x)[j] cap
    have := Nat.min_le_right (0 :: x)[j] cap
    refine (hs.wordsAt (fun q hq => ⟨he, hq.trans hleft, rfl⟩) ?_).imp
      (fun _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) (by omega) (by omega)
    rintro q q' v e hq ⟨rfl, rfl, rfl⟩
    simp [hq, List.getElem?_eq_getElem h, Nat.min_comm]
  · obtain rfl : j = x.length + 1 := by simp at h; omega
    obtain ⟨pre, he, hp⟩ := physicalInputPos_end d x
    have hs := transformsTapesAt_unaryCursorRead_end pre
    refine (hs.wordsAt (fun q hq => ⟨he, hq.trans hp⟩) ?_).imp
      (fun _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) (by omega) (by omega)
    rintro q q' v e hq ⟨rfl, rfl, rfl⟩
    simp [hq]

/-- Append the left-end bit and the capacity-limited optional unary token to work tape one.
Tape zero supplies the unary capacity. On the virtual left blank the raw token is the dummy
zero, distinguished by its true left-end bit. -/
noncomputable def sampleInput :=
  (((MultiTapeMachine.unaryCursor 0).toTM.appendOutput).extendTapes (tapeEmb (1 : Fin 2))).seq
    MultiTapeMachine.unaryCursorRead.toTM.appendOutput

private theorem sampleInput_at (d : Desc) (x : List ℕ) (j cap : ℕ) (hj : j ≤ x.length + 1)
    (v : List Bool) :
    let raw := ((0 :: x)[j]?).map (min cap)
    TransformsWordsAt sampleInput (eCursorInput (d, x))
      (physicalInputPos d x j) (physicalInputPos d x j)
      (Fin.snoc (fun _ : Fin 1 => List.replicate cap true) v)
      (Fin.snoc (fun _ : Fin 1 => List.replicate cap true) (v ++ [decide (j = 0)] ++ eSym raw))
      [] (unaryCursorTime d x j 0 + 4 * v.length + 5 * cap + 14) (10 * (v.length + cap + 4)) := by
  dsimp only
  have hp := transformsTapesAt_unaryCursor_moveInput d x j hj 0
  let pos := physicalInputPos d x j
  let flag := decide (j = 0)
  let word := v ++ [flag]
  let budget : Fin 1 → List Bool := fun _ => List.replicate cap true
  have h₀ : TransformsWordsAt (MultiTapeMachine.unaryCursor 0).toTM (eCursorInput (d, x))
      pos pos Fin.elim0 Fin.elim0 [flag] (unaryCursorTime d x j 0) 0 :=
    hp.wordsAt (fun _ h => ⟨rfl, h⟩) fun _ _ _ _ _ ⟨hpos, hw, he⟩ => ⟨hpos, hw, by simpa using he⟩
  have h₂ : TransformsWordsAt _ (eCursorInput (d, x)) pos pos
      (Fin.snoc budget v) (Fin.snoc budget word) [] _ _ :=
    (h₀.appendOutput v).extendTapes (tapeEmb (1 : Fin 2)) (fun _ => rfl) (fun _ => rfl)
      (by
        intro i hi
        fin_cases i
        · rfl
        · exact (hi ⟨0, rfl⟩).elim)
  have h₃ := h₂.seq ((read_token d x j cap hj).appendOutput word)
  have hlen : (eSym (((0 :: x)[j]?).map (min cap))).length ≤ cap + 1 := by
    cases h : (0 :: x)[j]? with
    | none => simp
    | some a => simp
  apply h₃.mono <;> simp only [word, List.length_append, List.length_singleton] <;> omega

/-- The native sampler returns to the same separator and preserves its unary capacity. Its
visited workspace is linear in the pre-existing work word and capacity; the output tape is
untouched. -/
theorem exists_time_sampleInput (d : Desc) (x : List ℕ) (j cap : ℕ) (hj : j ≤ x.length + 1)
    (v : List Bool) :
    let raw := ((0 :: x)[j]?).map (min cap)
    ∃ t, TransformsWordsAt sampleInput (eCursorInput (d, x))
      (physicalInputPos d x j) (physicalInputPos d x j)
      (Fin.snoc (fun _ : Fin 1 => List.replicate cap true) v)
      (Fin.snoc (fun _ : Fin 1 => List.replicate cap true) (v ++ [decide (j = 0)] ++ eSym raw))
      [] t (10 * (v.length + cap + 4)) := by
  exact ⟨_, sampleInput_at d x j cap hj v⟩

/-- At a reachable source head the native sampler reads the capped token and returns to its
separator in time linear in the description, the accumulated work word and the cap. Even an
arbitrarily large input token contributes only the part that the sampler reads. -/
theorem transformsWordsAt_sampleInput_run (d : Desc) (x : List ℕ) (j cap : ℕ) (v : List Bool) :
    let p := (run d x j).inputPos
    let raw := ((0 :: x)[p]?).map (min cap)
    TransformsWordsAt sampleInput (eCursorInput (d, x))
      (physicalInputPos d x p) (physicalInputPos d x p)
      (Fin.snoc (fun _ : Fin 1 => List.replicate cap true) v)
      (Fin.snoc (fun _ : Fin 1 => List.replicate cap true) (v ++ [decide (p = 0)] ++ eSym raw))
      [] (4 * descLen d + 4 * v.length + 5 * cap + 17) (10 * (v.length + cap + 4)) := by
  intro p raw
  apply (sampleInput_at d x p cap (inv_iterate d x j).1.inputPos v).mono _ le_rfl
  by_cases hp : p = 0
  · simp [unaryCursorTime, hp]
  · have h := inputSymbol_le_of_lt_run_inputPos d x j (p := p - 1) (show p - 1 < p by omega)
    simp [unaryCursorTime, hp]; omega

end Turing.MultiTapeTM.Universal
