/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.GateEncoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FrameMachines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
import Mathlib.Tactic.FinCases

/-!
# Reading a buffered gate answer

Project the tag bits and ordered child words of a gate answer already stored on a work tape.
The source and the physical input cursor are preserved. Each projection uses one destination
tape and one blank scratch tape, and has linear time and visited-cell bounds.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.Internal.FrameMachines

/-- A gate answer projection is one of three tag cells, the left child (`true`), or the
right child (`false`). -/
abbrev GateAnswerPart := Fin 3 ⊕ Bool

/-- The word delivered to the selected output tape. A missing tag bit is a blank tape,
and a missing child is an empty word. -/
@[expose] def gateAnswerWord (part : GateAnswerPart) (kind : GateKind (List Bool)) : List Bool :=
  match part with
  | .inl i => ((encGateKind encBits kind)[i.val]?).toList
  | .inr left => match kind with
    | .and (.unary word) => if left then word else []
    | .and (.binary l r) => if left then l else r
    | _ => []

private abbrev AnswerState := Fin 3 ⊕ (Bool ⊕ FrameState)

private def tagStep (part : GateAnswerPart) (i : Fin 3) (b : Bool) :
    AnswerState × List Bool :=
  match part with
  | .inl j =>
    (if i = 0 then .inl 1 else if i = 1 then .inl 2 else .inr (.inl false),
      if i = j then [b] else [])
  | .inr left =>
    if i = 0 then (if b then .inl 1 else .inr (.inl false), [])
    else if i = 1 then (if b then .inr (.inl false) else .inl 2, [])
    else (if b then .inr (.inr .marker) else .inr (.inl left), [])

private def answerProjection (part : GateAnswerPart) : Transducer Bool AnswerState where
  q₀ := .inl 0
  step
    | .inl i, b => tagStep part i b
    | .inr (.inl copy), b => (.inr (.inl copy), if copy then [b] else [])
    | .inr (.inr s), b =>
      let step := (readFrameT (part.elim (fun _ => false) id)).step s b
      (.inr (.inr step.1), step.2)
  final _ := []
  length_step_le q b := by
    cases q with
    | inl i =>
      cases part <;> simp only [tagStep] <;> split_ifs <;> simp
    | inr q =>
      cases q with
      | inl copy => cases copy <;> simp
      | inr s => exact (readFrameT _).length_step_le s b
  length_final_le _ := by decide

private theorem answerProjection_raw (part : GateAnswerPart) (copy : Bool) (w : List Bool) :
    (answerProjection part).run (.inr (.inl copy)) w = if copy then w else [] := by
  induction w <;> cases copy <;> simp_all [answerProjection, Transducer.run_cons]

private theorem answerProjection_frame (left : Bool) (s : FrameState) (w : List Bool) :
    (answerProjection (.inr left)).run (.inr (.inr s)) w = (readFrameT left).run s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    simp only [Transducer.run_cons, answerProjection, Sum.elim_inr, id_eq]
    exact congrArg ((readFrameT left).step s b).2.append (ih _)

private theorem answerProjection_run (part : GateAnswerPart) (kind : GateKind (List Bool)) :
    (answerProjection part).run (.inl 0) (encGateKind encBits kind) = gateAnswerWord part kind := by
  cases kind with
  | leaf b =>
    change (answerProjection part).run (.inl 0) [false, b] = _
    cases part with
    | inl i => fin_cases i <;> rfl
    | inr left => rfl
  | or =>
    change (answerProjection part).run (.inl 0) [true, true] = _
    cases part with
    | inl i => fin_cases i <;> rfl
    | inr left => rfl
  | and children =>
    cases children with
    | unary w =>
      change (answerProjection part).run (.inl 0) (true :: false :: false :: w) = _
      cases part with
      | inl i =>
        fin_cases i <;> change _ :: (answerProjection _).run (.inr (.inl false)) w = _ <;>
          rw [answerProjection_raw] <;> rfl
      | inr left =>
        change (answerProjection (.inr left)).run (.inr (.inl left)) w = _
        rw [answerProjection_raw]
        rfl
    | binary l r =>
      change (answerProjection part).run (.inl 0) (true :: false :: true :: (frame l ++ r)) = _
      cases part with
      | inl i =>
        fin_cases i <;>
          change _ :: (answerProjection _).run (.inr (.inl false)) (frame l ++ r) = _ <;>
          rw [answerProjection_raw] <;> rfl
      | inr left =>
        change (answerProjection (.inr left)).run (.inr (.inr .marker)) (frame l ++ r) = _
        rw [answerProjection_frame]
        cases left
        · exact (readFrameT_run_false _).trans (dropDelimited_delimit_append l r)
        · exact (readFrameT_run_true _).trans (undelimit_delimit_append l r)

/-- Control for one projection of a buffered gate answer. -/
abbrev GateAnswerState :=
  MarkWorkState ⊕
    ((((Fin 3 ⊕ (Bool ⊕ FrameState)) × Option Bool × Bool) ⊕ RewindState) ⊕ RewindWorkState) ⊕
    MarkWorkState

/-- Project a buffered gate answer on selected tapes. The embedding selects the output
tape first, then the source tape, then the blank scratch tape. -/
noncomputable def projectGateAnswer {k : ℕ} (part : GateAnswerPart) (e : Fin 3 ↪ Fin k) :
    MultiTapeTM k Bool GateAnswerState :=
  ((((answerProjection part).toTM.seq (rewindInput Bool)).onWords true).extendTapes e).freezeInput

/-- A projection writes its word at the first cell of its blank destination. The source
word, scratch tape, physical input cursor, and other work tapes are preserved. -/
theorem transformsWordsAt_projectGateAnswer {k : ℕ} (part : GateAnswerPart) (e : Fin 3 ↪ Fin k)
    (kind : GateKind (List Bool)) (input : List Bool) (pos : ℕ) (ws : Fin k → List Bool)
    (hsource : ws (e 1) = encGateKind encBits kind) (hdest : ws (e 0) = [])
    (hscratch : ws (e 2) = []) :
    TransformsWordsAt (projectGateAnswer part e) input pos pos ws
      (Function.update ws (e 0) (gateAnswerWord part kind)) []
      (4 * (encGateKind encBits kind).length + (gateAnswerWord part kind).length + 14)
      (2 * (encGateKind encBits kind).length + 2 * (gateAnswerWord part kind).length + 18 +
        (k - 3)) := by
  have h := (answerProjection part).computesTidily (encGateKind encBits kind)
  rw [show (answerProjection part).q₀ = .inl 0 from rfl, answerProjection_run] at h
  have he := (transformsTapes_onWords_embed h true e).freezeInput
  have hb : ∀ j : Fin 3, j ≠ 1 → ws (e j) = [] := by
    intro j hj
    fin_cases j
    · exact hdest
    · exact (hj rfl).elim
    · exact hscratch
  have ht := he.wordsAt (x := input) (p := pos) (p' := pos)
    (fun _ _ => ⟨hsource, hb⟩) fun _ _ _ _ hp ⟨rfl, hw, hem⟩ => ⟨hp, hw, hem⟩
  exact ht.mono (by omega) (by omega)

/-- The five destinations in order are the three tag cells, the left payload, and
the right payload. -/
@[expose] def gateAnswerPartAt : Fin 5 → GateAnswerPart :=
  ![.inl 0, .inl 1, .inl 2, .inr true, .inr false]

private abbrev destination {k : ℕ} (e : Fin 7 ↪ Fin k) (i : Fin 5) := e (i.castAdd 2)

private def partTapes {k : ℕ} (e : Fin 7 ↪ Fin k) (i : Fin 5) : Fin 3 ↪ Fin k :=
  ⟨![destination e i, e 5, e 6], by
    have hs : i.val < 5 := i.isLt
    have h05 : destination e i ≠ e 5 := fun h => by
      have hi := congrArg Fin.val (e.injective h)
      change i.val = 5 at hi
      omega
    have h06 : destination e i ≠ e 6 := fun h => by
      have hi := congrArg Fin.val (e.injective h)
      change i.val = 6 at hi
      omega
    have h56 := e.injective.ne (show (5 : Fin 7) ≠ 6 by decide)
    intro j l h
    fin_cases j <;> fin_cases l <;>
      first | rfl | exact (h05 h).elim | exact (h05 h.symm).elim |
        exact (h06 h).elim | exact (h06 h.symm).elim |
        exact (h56 h).elim | exact (h56 h.symm).elim⟩

private noncomputable def decodePart {k : ℕ} (e : Fin 7 ↪ Fin k) (i : Fin 5) :=
  projectGateAnswer (gateAnswerPartAt i) (partTapes e i)

/-- Control for the five projections made by the gate answer decoder. -/
abbrev GateAnswerDecoderState :=
  GateAnswerState ⊕ GateAnswerState ⊕ GateAnswerState ⊕ GateAnswerState ⊕ GateAnswerState

/-- Read a buffered gate answer on seven selected tapes. The first five are the
destinations, followed by the source and scratch. -/
noncomputable def decodeGateAnswer {k : ℕ} (e : Fin 7 ↪ Fin k) :
    MultiTapeTM k Bool GateAnswerDecoderState :=
  (decodePart e 0).seq ((decodePart e 1).seq ((decodePart e 2).seq
      ((decodePart e 3).seq (decodePart e 4))))

private def writeAnswerPart {k : ℕ} (e : Fin 7 ↪ Fin k) (kind : GateKind (List Bool))
    (ws : Fin k → List Bool) (i : Fin 5) :=
  Function.update ws (destination e i) (gateAnswerWord (gateAnswerPartAt i) kind)

/-- The decoded tape words after writing the five destinations. -/
def decodedGateAnswerWords {k : ℕ} (e : Fin 7 ↪ Fin k) (kind : GateKind (List Bool))
    (ws : Fin k → List Bool) : Fin k → List Bool :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).foldl (writeAnswerPart e kind) ws

private theorem foldl_writeAnswerPart_apply_of_ne {k : ℕ}
    (e : Fin 7 ↪ Fin k) (kind : GateKind (List Bool)) (parts : List (Fin 5))
    (ws : Fin k → List Bool) (l : Fin k) (hl : ∀ i ∈ parts, l ≠ destination e i) :
    (parts.foldl (writeAnswerPart e kind) ws) l = ws l := by
  induction parts generalizing ws with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldl_cons, ih _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)),
      writeAnswerPart, Function.update_of_ne (hl i List.mem_cons_self)]

/-- The destinations hold the requested tag bits and payloads. -/
theorem decodedGateAnswerWords_destination {k : ℕ} (e : Fin 7 ↪ Fin k)
    (kind : GateKind (List Bool)) (ws : Fin k → List Bool) (i : Fin 5) :
    decodedGateAnswerWords e kind ws (e (i.castAdd 2)) =
      gateAnswerWord (gateAnswerPartAt i) kind := by
  fin_cases i <;> simp [decodedGateAnswerWords, writeAnswerPart, Function.update_apply,
    e.injective.eq_iff, Fin.ext_iff]

/-- All work tapes outside the five destinations keep their original words. -/
theorem decodedGateAnswerWords_of_outside {k : ℕ} (e : Fin 7 ↪ Fin k)
    (kind : GateKind (List Bool)) (ws : Fin k → List Bool) {l : Fin k}
    (hl : ∀ i : Fin 5, l ≠ e (i.castAdd 2)) :
    decodedGateAnswerWords e kind ws l = ws l :=
  foldl_writeAnswerPart_apply_of_ne e kind _ ws l (fun i _ => hl i)

private theorem answerProjection_length {part : GateAnswerPart} (s : AnswerState) (w : List Bool) :
    ((answerProjection part).run s w).length ≤ 2 * w.length + 2 := by
  induction w generalizing s with
  | nil => exact (answerProjection part).length_final_le s
  | cons b w ih =>
    rw [Transducer.run_cons, List.length_append, List.length_cons]
    have hl := (answerProjection part).length_step_le s b
    have hr := ih ((answerProjection part).step s b).1
    omega

/-- The decoder uses a linear clock and visits linearly many cells in the answer length.
It preserves the physical input cursor, the source, and all words outside the destinations. -/
theorem transformsWordsAt_decodeGateAnswer {k : ℕ} (e : Fin 7 ↪ Fin k)
    (kind : GateKind (List Bool)) (input : List Bool) (pos : ℕ) (ws : Fin k → List Bool)
    (hsource : ws (e 5) = encGateKind encBits kind) (hscratch : ws (e 6) = [])
    (hblank : ∀ i : Fin 5, ws (e (i.castAdd 2)) = []) :
    TransformsWordsAt (decodeGateAnswer e) input pos pos ws
      (decodedGateAnswerWords e kind ws) []
      (30 * (encGateKind encBits kind).length + 80)
      (30 * (encGateKind encBits kind).length + 110 + 5 * (k - 3)) := by
  let write := writeAnswerPart e kind
  let n := (encGateKind encBits kind).length
  have one (parts : List (Fin 5)) (i : Fin 5) (hi : i ∉ parts) :
      TransformsWordsAt (decodePart e i) input pos pos (parts.foldl write ws)
        (write (parts.foldl write ws) i) [] (6 * n + 16) (6 * n + 22 + (k - 3)) := by
    have hs : (parts.foldl write ws) (e 5) = encGateKind encBits kind :=
      (foldl_writeAnswerPart_apply_of_ne e kind parts ws _ (fun j _ he => by
        have hv := congrArg Fin.val (e.injective he)
        change 5 = j.val at hv
        omega)).trans hsource
    have hf : (parts.foldl write ws) (e 6) = [] :=
      (foldl_writeAnswerPart_apply_of_ne e kind parts ws _ (fun j _ he => by
        have hv := congrArg Fin.val (e.injective he)
        change 6 = j.val at hv
        omega)).trans hscratch
    have hd : (parts.foldl write ws) (destination e i) = [] :=
      (foldl_writeAnswerPart_apply_of_ne e kind parts ws (destination e i) (fun j hj he => by
        have hij : i = j := Fin.castAdd_injective 5 2 (e.injective he)
        exact hi (hij.symm ▸ hj))).trans (hblank i)
    have h := transformsWordsAt_projectGateAnswer (gateAnswerPartAt i) (partTapes e i)
      kind input pos (parts.foldl write ws) hs hd hf
    have hl := answerProjection_length (part := gateAnswerPartAt i) (.inl 0)
      (encGateKind encBits kind)
    rw [answerProjection_run] at hl
    exact h.mono (by dsimp only [n]; omega) (by dsimp only [n]; omega)
  have h₀ := one [] 0 (by decide)
  have h₁ := one [0] 1 (by decide)
  have h₂ := one [0, 1] 2 (by decide)
  have h₃ := one [0, 1, 2] 3 (by decide)
  have h₄ := one [0, 1, 2, 3] 4 (by decide)
  have allSteps := h₀.seq (h₁.seq (h₂.seq (h₃.seq h₄)))
  refine (show TransformsWordsAt (decodeGateAnswer e) input pos pos ws
    (decodedGateAnswerWords e kind ws) [] _ _ from allSteps).mono ?_ ?_
  · dsimp only [n]
    omega
  · dsimp only [n]
    omega

end Cslib.Circuits.Boolean
