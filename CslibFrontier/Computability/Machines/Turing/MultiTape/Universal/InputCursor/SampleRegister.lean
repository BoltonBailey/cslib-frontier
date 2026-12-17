/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Read
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Correct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer.Copy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendCursor
import Mathlib.Tactic.FinCases

/-!
# Local input registers for the universal transition lookup

These routines keep the absolute input coordinate on the physical input tape. They retain the
left-end marker for input motion and use `eSym` for the transition key. The other tapes may have
arbitrary contents and parked heads.

## Main definitions

* `sampleForLookup` samples from the physical input and prepares the input field of a lookup key.

## Main results

* `runsBetween_sampleInput_register` writes a bounded tagged observation to an empty work tape.
* `runsBetween_sampleForLookup` bounds the sampler and key reader together in terms of the
  description length and the fixed work-tape count.
-/

public section

namespace Turing.MultiTapeTM.Universal.InputCursor

variable {K : ℕ}

private theorem sampleInput_words (d : Desc) (x : List ℕ) (j : ℕ) :
    let p := (run d x j).inputPos
    let a := observation x p (descLen d + 1)
    let b := encUnary (descLen d + 1)
    TransformsWordsAt sampleInput (eCursorInput (d, x))
      (physicalInputPos d x p) (physicalInputPos d x p) ![b, []] ![b, eObservation a] []
      (9 * descLen d + 22) (10 * (descLen d + 5)) := by
  have h := transformsWordsAt_sampleInput_run d x j (descLen d + 1) []
  dsimp only at h ⊢
  rw [eObservation_observation]
  refine (h.congr rfl rfl ?_ ?_ rfl).mono ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega
  · simp only [List.length_nil, Nat.zero_add]
    omega

/-- Sample at a reachable position into a separate empty register. The unary capacity is supplied
on tape `e 0`, the tagged observation is written to tape `e 1`, and both heads return to cell
zero. The input cursor, output, and all other tape contents and heads are preserved. -/
theorem runsBetween_sampleInput_register (e : Fin 2 ↪ Fin K) (d : Desc) (x : List ℕ) (j : ℕ)
    (c : Cfg K Bool Unit (eCursorInput (d, x)))
    (hpos : c.inputPos.val = physicalInputPos d x (run d x j).inputPos)
    (ht : ∀ i, c.workTapes (e i) = tapeOfList (![encUnary (descLen d + 1), []] i))
    (hp : ∀ i, c.workTapePos (e i) = 0) :
    let a := observation x (run d x j).inputPos (descLen d + 1)
    RunsBetween (sampleInput.extendTapes e) c
      { c with workTapes := Function.update c.workTapes (e 1) (tapeOfList (eObservation a)) }
      (9 * descLen d + 22) (10 * (descLen d + 5) + (K - 2)) := by
  intro a
  obtain ⟨pos', hpos', hrun⟩ := TransformsWordsAt.runsBetween_extendTapes
    (sampleInput_words d x j) e c hpos ht hp
    (tapes := Function.update c.workTapes (e 1) (tapeOfList (eObservation a)))
    (fun i => by
      fin_cases i
      · simpa [e.injective.eq_iff] using ht 0
      · exact Function.update_self _ _ _)
    (fun _ hi => Function.update_of_ne (fun h => hi ⟨1, h.symm⟩) _ _)
  obtain rfl : pos' = c.inputPos := Fin.ext (hpos'.trans hpos.symm)
  simpa only [List.append_nil] using hrun

/-- Skip the marker and copy the optional symbol, or emit the blank code and discard the dummy
symbol when the marker signals the left end. -/
private def sampleSymbol : Transducer Bool (Option Bool) where
  q₀ := none
  step
    | none, left => (some left, [])
    | some left, bit => (some left, if left then [] else [bit])
  final _ := []
  length_step_le q _ := by
    cases q with
    | none => simp
    | some b => cases b <;> simp
  length_final_le _ := by decide

private theorem sampleSymbol_run (x : List ℕ) (p cap : ℕ) :
    sampleSymbol.run sampleSymbol.q₀ (eObservation (observation x p cap)) =
      eSym ((inputSymbol x p).map (min cap)) := by
  have copy (w : List Bool) : sampleSymbol.run (some false) w = w :=
    sampleSymbol.run_eq_self (some false) (fun _ => rfl) rfl w
  rw [eObservation_observation]
  cases p with
  | zero =>
    simp only [decide_true, List.singleton_append, List.getElem?_cons_zero, Option.map_some,
      inputSymbol]
    change sampleSymbol.run (some true) (eSym (some (min cap 0))) = eSym none
    rw [Nat.min_zero]
    rfl
  | succ p =>
    change sampleSymbol.run (some false) (eSym (x[p]?.map (min cap))) = _
    simp [copy, inputSymbol, List.head?_drop]

private def sampleRegisters : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide)

private abbrev symbolRegisters : Fin 3 ↪ Fin 4 :=
  ⟨![2, 1, 3], by decide⟩

private noncomputable def readSampleSymbol :=
  sampleSymbol.projectWorkWord true (Function.Embedding.refl (Fin 3))

/-- Sample from the physical input and prepare its optional-symbol key field. Selected tapes
`0`, `1`, `2`, and `3` hold the unary capacity, observation, normalized symbol, and projection
scratch, respectively. The last three tapes start empty. The observation and symbol stay in
separate work registers, with the input cursor in place. -/
noncomputable def sampleForLookup (e : Fin 4 ↪ Fin K) :=
  (sampleInput.extendTapes (sampleRegisters.trans e)).seq
    (readSampleSymbol.extendTapes (symbolRegisters.trans e))

private theorem readSampleSymbol_words (d : Desc) (x : List ℕ) (p pos : ℕ) :
    let a := observation x p (descLen d + 1)
    let u := (inputSymbol x p).map (min (descLen d + 1))
    TransformsWordsAt readSampleSymbol (eCursorInput (d, x)) pos pos
      ![[], eObservation a, []] ![eSym u, eObservation a, []] []
      (5 * descLen d + 28) (4 * descLen d + 28) := by
  intro a u
  let ws : Fin 3 → List Bool := ![[], eObservation a, []]
  have hsymbol := sampleSymbol.transformsWordsAt_projectWorkWord true
    (Function.Embedding.refl (Fin 3)) (eCursorInput (d, x)) pos ws (by rfl) (by rfl)
  dsimp only at hsymbol
  change TransformsWordsAt _ _ _ _ ws (Function.update ws 0
    (sampleSymbol.run sampleSymbol.q₀ (eObservation a))) []
    (4 * (eObservation a).length +
      (sampleSymbol.run sampleSymbol.q₀ (eObservation a)).length + 14)
    (2 * (eObservation a).length +
      2 * (sampleSymbol.run sampleSymbol.q₀ (eObservation a)).length + 18 + (3 - 3)) at hsymbol
  rw [show sampleSymbol.run sampleSymbol.q₀ (eObservation a) = eSym u from
    sampleSymbol_run x p _] at hsymbol
  have hwords : Function.update ws 0 (eSym u) = ![eSym u, eObservation a, []] := by
    funext i
    fin_cases i <;> rfl
  rw [hwords] at hsymbol
  have hobs : (eObservation a).length ≤ descLen d + 3 := by
    rw [show a = observation x p (descLen d + 1) from rfl, eObservation_observation]
    cases (0 :: x)[p]? <;> simp
  have hsym : (eSym u).length ≤ descLen d + 2 := by
    dsimp only [u]
    cases inputSymbol x p <;> simp
  exact hsymbol.mono (by omega) (by omega)

/-- The native sampler and key reader use time and visited workspace linear in the description
length, even when the current token is too large to match any key. Tape `e 2` receives the
capped symbol in `eSym`. The physical cursor, output, capacity, projection scratch and all
unselected tapes and heads are preserved. All selected heads return to cell zero. -/
theorem runsBetween_sampleForLookup (e : Fin 4 ↪ Fin K) (d : Desc) (x : List ℕ) (j : ℕ)
    (c : Cfg K Bool Unit (eCursorInput (d, x)))
    (hpos : c.inputPos.val = physicalInputPos d x (run d x j).inputPos)
    (ht : ∀ i, c.workTapes (e i) = tapeOfList (![encUnary (descLen d + 1), [], [], []] i))
    (hp : ∀ i, c.workTapePos (e i) = 0) :
    let p := (run d x j).inputPos
    let a := observation x p (descLen d + 1)
    let u := (inputSymbol x p).map (min (descLen d + 1))
    let sampled := Function.update c.workTapes (e 1) (tapeOfList (eObservation a))
    RunsBetween (sampleForLookup e) c
      { c with workTapes := Function.update sampled (e 2) (tapeOfList (eSym u)) }
      (14 * descLen d + 50) (14 * descLen d + 78 + (K - 2) + (K - 3)) := by
  intro p a u sampled
  let mid := { c with workTapes := sampled }
  have hsample := runsBetween_sampleInput_register (sampleRegisters.trans e) d x j c hpos
    (fun i => by
      fin_cases i
      · exact ht 0
      · exact ht 1) (fun i => hp (sampleRegisters i))
  have ht' : ∀ i : Fin 3,
      mid.workTapes ((symbolRegisters.trans e) i) = tapeOfList (![[], eObservation a, []] i) := by
    intro i
    fin_cases i
    · change sampled (e 2) = tapeOfList []
      simpa [sampled, e.injective.eq_iff] using ht 2
    · exact Function.update_self _ _ _
    · change sampled (e 3) = tapeOfList []
      simpa [sampled, e.injective.eq_iff] using ht 3
  obtain ⟨pos', hpos', hread⟩ := TransformsWordsAt.runsBetween_extendTapes
    (readSampleSymbol_words d x p c.inputPos.val) (symbolRegisters.trans e) mid rfl ht'
    (fun i => hp (symbolRegisters i))
    (tapes := Function.update sampled (e 2) (tapeOfList (eSym u)))
    (fun i => by
      fin_cases i
      · exact Function.update_self _ _ _
      · change Function.update sampled (e 2) (tapeOfList (eSym u)) (e 1) = _
        rw [Function.update_of_ne (e.injective.ne (by decide : (1 : Fin 4) ≠ 2))]
        exact ht' 1
      · change Function.update sampled (e 2) (tapeOfList (eSym u)) (e 3) = _
        rw [Function.update_of_ne (e.injective.ne (by decide : (3 : Fin 4) ≠ 2))]
        exact ht' 2)
    (fun _ hi => Function.update_of_ne (fun h => hi ⟨0, h.symm⟩) _ _)
  obtain rfl : pos' = c.inputPos := Fin.ext hpos'
  have h := hsample.seq hread
  simpa only [List.append_nil, sampleForLookup, mid] using h.mono (by omega) (by omega)

end Turing.MultiTapeTM.Universal.InputCursor
