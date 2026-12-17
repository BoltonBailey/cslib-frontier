/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Input
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Move
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Read
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.SampleRegister
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.LocalLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.UnclockedSpace
import Mathlib.Tactic.FinCases

/-!
# Universal input cursor, local lookup, and space-bounded interpreter tests

Concrete executable witnesses for streaming input lookup, physical input cursor movement and
sampling at blank/zero/oversized boundaries, local table lookup, and unclocked space interpreters.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.UniversalInputCursor

open Turing MultiTapeTM MultiTapeTM.Universal MultiTapeTM.Universal.InputCursor

/-! ### Streaming input lookup and local table lookup -/

example :
    [0, 1, 2, 3, 4, 4096].map (inputSymbol [0, 17, 0]) =
      [none, some 0, some 17, some 0, none, none] ∧
    encSilentOption encUnary (inputSymbol [0, 17, 0] 2) = true :: List.replicate 17 true ∧
    encSilentOption encUnary (inputSymbol [0, 17, 0] 3) = [true] ∧
    encSilentOption encUnary (inputSymbol [0, 17, 0] 4) = [] ∧
    inputSymbol [] 0 = none ∧ inputSymbol [] 4096 = none := by decide

private def shortAction : Act := ⟨0, [], none, some 0⟩
private def laterAction : Act := ⟨1, [(some none, -1)], some 2, none⟩
private def dupDesc : Desc :=
  ⟨2, 0, [(key 0 none ![some 0, none], shortAction), (key 0 none ![some 0, none], laterAction)]⟩

/-- First row wins among duplicate keys; swapped work symbols miss; clipped input misses. -/
example :
    lookupAction (dupDesc, key 0 none ![some 0, none]) = some shortAction ∧
      lookupAction (dupDesc, key 0 none ![none, some 0]) = none ∧
      lookupAction (dupDesc,
        key 0 ((some 1000000).map (min (descLen dupDesc + 1))) ![some 0, none]) = none :=
  ⟨rfl, rfl, (lookupAction_clip dupDesc 0 (some 1000000) [some 0, none]).trans rfl⟩

/-! ### Physical unary cursor, directed movement, and sample register -/

private def emptyTable : Desc := ⟨0, 0, []⟩

private def observeCursor (x : List ℕ) (p : Fin ((eCursorInput (emptyTable, x)).length + 2))
    (m : SignType) : Option (Option Bool ⊕ Unit) × ℕ × List Bool :=
  let machine := MultiTapeMachine.unaryCursor m
  let start := MultiTapeMachine.Config.emptyOracleEquiv.symm
    (wordsCfgAt (eCursorInput (emptyTable, x)) p (some machine.initial) Fin.elim0 [])
  let finish := (machine.step^[20] start).tapes
  (finish.state, finish.inputPos.val, finish.output)

private def observeDirected (x : List ℕ) (p : Fin ((eCursorInput (emptyTable, x)).length + 2))
    (m : SignType) : Option (Option Bool ⊕ Unit) × ℕ × ℤ × Option Bool × List Bool :=
  let machine := MultiTapeMachine.directedUnaryCursor
  let start := MultiTapeMachine.Config.emptyOracleEquiv.symm
    (wordsCfgAt (eCursorInput (emptyTable, x)) p (some machine.initial) (fun _ => encSign m) [true])
  let finish := (machine.step^[16] start).tapes
  (finish.state, finish.inputPos.val, finish.workTapePos 0, finish.workTapeSymbols 0, finish.output)

example :
    observeCursor [] 4 0 = (none, 4, [true]) ∧ observeCursor [] 4 (-1) = (none, 4, []) ∧
    observeCursor [] 4 1 = (none, 5, []) ∧ observeCursor [] 5 0 = (none, 5, [false]) ∧
    observeCursor [] 5 1 = (none, 5, []) ∧ observeCursor [] 5 (-1) = (none, 4, []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

example :
    observeCursor [0, 0, 2] 6 0 = (none, 6, [false]) ∧
    observeCursor [0, 0, 2] 7 1 = (none, 12, []) ∧
    observeCursor [0, 0, 2] 12 0 = (none, 12, [false]) ∧
    observeCursor [0, 0, 2] 12 (-1) = (none, 7, []) := by decide

example :
    observeDirected [] 4 0 = (none, 4, 0, none, [true]) ∧
    observeDirected [] 4 (-1) = (none, 4, 0, some false, [true]) ∧
    observeDirected [] 5 1 = (none, 5, 0, some true, [true]) := ⟨rfl, rfl, rfl⟩

example :
    observeDirected [0, 0, 2] 7 1 = (none, 12, 0, some true, [true]) ∧
    observeDirected [0, 0, 2] 12 (-1) = (none, 7, 0, some false, [true]) := by decide

private def bounce : Desc := ⟨0, 0,
  [(⟨0, some 3, []⟩, ⟨1, [], none, some 1⟩),
   (⟨1, some 0, []⟩, ⟨-1, [], none, none⟩)]⟩

example :
    let x := [3, 1000000]
    let c := run bounce x 1
    c.inputPos = 2 ∧ inputSymbol x c.inputPos = some 1000000 ∧
      (run bounce x 2).state = none ∧ InputCursor.motion bounce x c = 0 ∧
      TransformsWordsAt MultiTapeMachine.directedUnaryCursor.toTM (eCursorInput (bounce, x))
        (physicalInputPos bounce x c.inputPos) (physicalInputPos bounce x (run bounce x 2).inputPos)
        (fun _ => []) (fun _ => []) [] 1 1 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact InputCursor.transformsWordsAt_directedUnaryCursor bounce [3, 1000000] 2 (by decide) 0

example (n : ℕ) :
    let x := [3, n + 1]
    let pos := physicalInputPos bounce x 2
    TransformsWordsAt sampleInput (eCursorInput (bounce, x)) pos pos
      (Fin.snoc (fun _ : Fin 1 => [true]) [false])
      (Fin.snoc (fun _ : Fin 1 => [true]) [false, false, true, true]) []
      (4 * descLen bounce + 26) 60 := by
  have h := transformsWordsAt_sampleInput_run bounce [3, n + 1] 1 1 [false]
  have hpos : (run bounce [3, n + 1] 1).inputPos = 2 := rfl
  dsimp only at h
  rw [hpos] at h
  have hsym : eSym (some 1) = [true, true] := rfl
  simpa [Nat.min_eq_left (show 1 ≤ n + 1 by omega), hsym, Nat.add_assoc] using h

private def walk (dir : SignType) : Desc :=
  ⟨0, 0, [(⟨0, some 3, []⟩, ⟨dir, [], none, some 0⟩)]⟩

private abbrev registers : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)

private def sampleEntry (d : Desc) (x : List ℕ) (j : ℕ) (dirty : ℤ → Option Bool) (parked : ℤ) :
    Cfg 5 Bool Unit (eCursorInput (d, x)) :=
  ⟨none, ⟨physicalInputPos d x (run d x j).inputPos, physicalInputPos_lt d x _⟩,
    ![tapeOfList (encUnary (descLen d + 1)), tapeOfList [], tapeOfList [], tapeOfList [], dirty],
    ![0, 0, 0, 0, parked], [true]⟩

private theorem sampleLookup (d : Desc) (x : List ℕ) (j : ℕ) (dirty : ℤ → Option Bool)
    (parked : ℤ) :
    let cap := descLen d + 1
    let p := (run d x j).inputPos
    let c := sampleEntry d x j dirty parked
    RunsBetween (sampleForLookup registers) c
      { c with workTapes := ![tapeOfList (encUnary cap),
          tapeOfList (eObservation (observation x p cap)),
          tapeOfList (eSym ((inputSymbol x p).map (min cap))), tapeOfList [], dirty] }
      (14 * descLen d + 50) (14 * descLen d + 83) := by
  intro cap p c
  have h := runsBetween_sampleForLookup registers d x j c rfl
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
  dsimp only at h
  refine ⟨h.1.trans ?_, h.2⟩
  refine Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl
  fin_cases i <;> rfl

/-- Oversized unmatched token, left blank, right blank, and real zero in the sample register. -/
example (n : ℕ) (dirty : ℤ → Option Bool) (parked : ℤ) :
    let d := walk 1
    let cap := descLen d + 1
    let x := [3, cap + n + 1]
    let c := sampleEntry d x 1 dirty parked
    (run d x 2).state = none ∧
    RunsBetween (sampleForLookup registers) c
      { c with workTapes := ![tapeOfList (encUnary cap), tapeOfList (false :: eSym (some cap)),
        tapeOfList (eSym (some cap)), tapeOfList [], dirty] }
      (14 * descLen d + 50) (14 * descLen d + 83) := by
  intro d cap x c
  have hpos : (run d x 1).inputPos = 2 := rfl
  have hsym : inputSymbol x 2 = some (cap + n + 1) := rfl
  have hraw : (0 :: x)[2]? = some (cap + n + 1) := rfl
  have hclip : min (descLen d + 1) (cap + n + 1) = cap := Nat.min_eq_left (by omega)
  constructor
  · have hclipStep := stepWith_clip d (run d x 1) (inputSymbol x (run d x 1).inputPos)
      (descLen d + 1) (Nat.lt_succ_self _)
    rw [show (2 : ℕ) = 1 + 1 from rfl, run_succ, step_eq_stepWith, ← hclipStep, hpos, hsym,
      Option.map_some, hclip]
    rfl
  · have h := sampleLookup d x 1 dirty parked
    dsimp only at h
    simpa only [hpos, hsym, eObservation_observation, hraw, Option.map_some, hclip,
      show decide ((2 : ℕ) = 0) = false from rfl, List.singleton_append] using h

example :
    (let d := walk (-1)
     let c := sampleEntry d [3] 1 (fun _ => some true) (-8)
     RunsBetween (sampleForLookup registers) c
       { c with workTapes := ![tapeOfList (encUnary (descLen d + 1)), tapeOfList [true, true],
         tapeOfList [], tapeOfList [], fun _ => some true] }
       (14 * descLen d + 50) (14 * descLen d + 83)) ∧
    (let d := walk 1
     let c := sampleEntry d [3] 1 (fun _ => none) 6
     RunsBetween (sampleForLookup registers) c
       { c with workTapes := ![tapeOfList (encUnary (descLen d + 1)), tapeOfList [false],
         tapeOfList [], tapeOfList [], fun _ => none] }
       (14 * descLen d + 50) (14 * descLen d + 83)) ∧
    (let d := walk 1
     let c := sampleEntry d [0] 0 (fun _ => none) 6
     RunsBetween (sampleForLookup registers) c
       { c with workTapes := ![tapeOfList (encUnary (descLen d + 1)), tapeOfList [false, true],
         tapeOfList [true], tapeOfList [], fun _ => none] }
       (14 * descLen d + 50) (14 * descLen d + 83)) :=
  ⟨sampleLookup (walk (-1)) [3] 1 (fun _ => some true) (-8),
   sampleLookup (walk 1) [3] 1 (fun _ => none) 6,
   sampleLookup (walk 1) [0] 0 (fun _ => none) 6⟩

/-! ### Space marker separation and unclocked space interpreter -/

private def scanner : Desc :=
  ⟨0, 0, [(⟨0, some 0, []⟩, ⟨.pos, [], some 0, some 0⟩),
          (⟨0, none, []⟩, ⟨.pos, [], some 1, none⟩)]⟩

private theorem scanner_run (n j : ℕ) (hj : j ≤ n) :
    run scanner (List.replicate n 0) j = ⟨some 0, j + 1, []⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run_succ, ih (by omega), step_eq_stepWith]
    have hread : inputSymbol (List.replicate n 0) (j + 1) = some 0 := by
      simp [inputSymbol, show n - j = n - (j + 1) + 1 by omega, List.replicate_succ]
    rw [show (⟨some 0, j + 1, []⟩ : SCfg).inputPos = j + 1 from rfl, hread]
    rfl

example (m : ℕ) :
    let n := 2 ^ m - 1
    let x := List.replicate n 0
    let c := run scanner x n
    simSpace scanner x n = 0 ∧ 2 * (m + 1) ≤ (eCfg c).length ∧
      (eCfg c.withInputMarker).length = (eCfg ⟨some 0, 1, []⟩).length := by
  dsimp only
  rw [scanner_run _ _ le_rfl]
  have h : 0 < 2 ^ m := by positivity
  rw [show 2 ^ m - 1 + 1 = 2 ^ m by omega]
  refine ⟨by simp [simSpace, scanner], ?_, ?_⟩
  · simp only [eCfg_apply, length_encProd, length_encNat_two_pow]
    omega
  · simp [SCfg.withInputMarker, Nat.min_eq_right h]

private def printer : Desc := ⟨0, 0, [(⟨0, none, []⟩, ⟨0, [], some 0, some 0⟩)]⟩
private def printOnce (a : ℕ) : Desc := ⟨0, 0, [(⟨0, none, []⟩, ⟨0, [], some a, none⟩)]⟩

private theorem printing (j : ℕ) :
    (stepOut printer [])^[j] (init printer, []) = (init printer, List.replicate j 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, List.replicate_succ']
    rfl

example : ∃ (K : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S),
    (∀ a, tm.eval (eCursorInput (printOnce a, [])) = Part.some (encList encUnary [a])) ∧
    tm.eval (eCursorInput (printer, [])) = Part.none := by
  obtain ⟨K, S, hS, tm, _, h⟩ := exists_unclocked_space_interpreter
  refine ⟨K, S, hS, tm, fun a => ?_, ?_⟩
  · have hout : (printOnce a).eval [] = Part.some [a] :=
      Part.eq_some_iff.mpr (Desc.mem_eval_iff_computes.mpr ⟨1, rfl⟩)
    rw [h.eval_eq, hout, Part.map_some]
  · rw [h.eval_eq, Part.eq_none_iff']
    change ¬(printer.eval []).Dom
    rw [Desc.dom_eval_iff_halts]
    rintro ⟨j, hj⟩
    rw [simulate, printing] at hj
    exact Bool.noConfusion hj

end CslibFrontierTests.UniversalInputCursor
