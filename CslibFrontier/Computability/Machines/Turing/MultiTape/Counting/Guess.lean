/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Program
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Parsimonious binary guessing

One fixed machine scans its input, choosing and emitting one bit per symbol, then takes a
singleton halting instruction. Its occurrence-labelled terminal traces are in bijection with
Boolean words of the input length. The final instruction makes no discarded binary choice.

## Main definitions

* `Turing.MultiTapeCTM.guessMachine`: the zero-work-tape binary scanner.
* `Turing.MultiTapeCTM.GuessMachine.trace`: the unique occurrence trace for a witness.

## Main results

* `Turing.MultiTapeCTM.GuessMachine.haltsWithin`: every branch halts in `n + 1` steps.
* `Turing.MultiTapeCTM.GuessMachine.runBranch_halted_iff`: exact terminal trace and output.
* `Turing.MultiTapeCTM.GuessMachine.trace_bijOn`: one terminal branch per length-`n` word.
* `Turing.MultiTapeCTM.GuessMachine.branchCount_eq`: preserve every output-predicate count.
* `Turing.MultiTapeCTM.GuessMachine.count_interpret_output`: the shared FreeM/List program
  generates each length-`n` word once.

The scanner is used by the parsimonious guess/verify construction in `MultiTape.Counting.Verifier`
and the #P characterization in `Classes.SharpP.Characterization`. Balanced signed routing in
`Classes.SharpP.GapMachine` gives the reverse GapP construction and characterization.

## References

The witness-guessing construction is standard in counting complexity [Valiant1979]. The scanner
and its configuration invariant adapt `MultiTape.Probabilistic.Sampling`, credited there to the
cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`. Here the List choice interface
and the singleton halt preserve exact branch multiplicity, rather than only the output law.
-/

@[expose] public section

namespace Turing.MultiTapeCTM

namespace GuessMachine

/-- The ordinary instruction for one guessed bit. -/
def emit (bit : Bool) : Turing.Action 0 Bool Unit :=
  { inputTape := 1, workTapes := Fin.elim0, output := some bit, state := some () }

/-- The final instruction emits nothing and halts without moving the input head. -/
def halt : Turing.Action 0 Bool Unit :=
  { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }

end GuessMachine

/-- Emit one independently chosen bit per input symbol, then take a single halting occurrence. -/
def guessMachine : MultiTapeCTM 0 Bool Unit where
  initial := ()
  tr _ symbol _ _ := (if symbol.isSome then
    [GuessMachine.emit false, GuessMachine.emit true] else [GuessMachine.halt]).map
    MultiTapeMachine.Action.emptyOracleEquiv.symm

namespace GuessMachine

/-- Every scanner local view has two bit occurrences or one final halt occurrence. -/
theorem nonblocking : guessMachine.Nonblocking := fun _ symbol _ => by
  cases symbol <;> simp [guessMachine]

/-- The scanner at a position in the input, with its current output prefix. -/
def config (input : List Bool) (state : Option Unit) (index : ℕ) (output : List Bool)
    (h : index ≤ input.length) : Cfg 0 Bool Unit input where
  state := state
  inputPos := ⟨index + 1, by lia⟩
  workTapes := Fin.elim0
  workTapePos := Fin.elim0
  output := output

/-- Each bit selects its occurrence index; the last zero selects the singleton halt. -/
def trace (word : List Bool) : List ℕ := word.map Bool.toNat ++ [0]

@[simp] theorem trace_nil : trace [] = [0] := rfl

@[simp] theorem trace_cons (bit : Bool) (word : List Bool) :
    trace (bit :: word) = bit.toNat :: trace word := rfl

@[simp] theorem length_trace (word : List Bool) : (trace word).length = word.length + 1 := by
  simp [trace]

theorem trace_injective : Function.Injective trace :=
  Function.Injective.comp (fun _ _ => List.append_cancel_right) <|
    List.map_injective_iff.mpr fun a b => by cases a <;> cases b <;> simp

private theorem actions_inner {input output : List Bool} {index : ℕ}
    (h : index < input.length) :
    guessMachine.actions (config input (some ()) index output (by lia)) =
      [emit false, emit true] := by
  rw [actions, inputSymbolInner (cfg := config ..) index (Nat.add_comm ..) h]
  rfl

private theorem actions_boundary (input output : List Bool) :
    guessMachine.actions (config input (some ()) input.length output le_rfl) = [halt] := by
  rw [actions, inputSymbol_eq_none_of_boundary (cfg := config ..) (Or.inr rfl)]
  rfl

private theorem apply_emit {input output : List Bool} {index : ℕ}
    (h : index < input.length) (bit : Bool) :
    (emit bit).apply (config input (some ()) index output (by lia)) =
      config input (some ()) (index + 1) (output ++ [bit]) h := by
  tm_step [emit, config]

private theorem apply_halt (input output : List Bool) :
    halt.apply (config input (some ()) input.length output le_rfl) =
      config input none input.length output le_rfl := by
  tm_step [halt, config]

theorem step?_inner {input output : List Bool} {index : ℕ}
    (h : index < input.length) (choice : ℕ) :
    guessMachine.step? (config input (some ()) index output (by lia)) choice =
      if choice < 2 then
        some (config input (some ()) (index + 1) (output ++ [choice == 1]) h)
      else none := by
  rcases choice with _ | _ | choice <;> simp [step?, actions_inner h, apply_emit h]

theorem step?_boundary (input output : List Bool) (choice : ℕ) :
    guessMachine.step? (config input (some ()) input.length output le_rfl) choice =
      if choice = 0 then some (config input none input.length output le_rfl) else none := by
  cases choice <;> simp [step?, actions_boundary, apply_halt]

/-- Replaying the bit choices writes that word, without taking the final halting instruction. -/
theorem runBranch_bits (input output word : List Bool) (index : ℕ)
    (h : index + word.length ≤ input.length) :
    guessMachine.runBranch (config input (some ()) index output (by lia))
      (word.map Bool.toNat) =
      some (config input (some ()) (index + word.length) (output ++ word) h) := by
  induction word generalizing index output with
  | nil => simp [config]
  | cons bit word ih =>
    rw [List.map_cons, runBranch_cons, step?_inner (by grind)]
    cases bit <;>
      simp [ih (output ++ [_]) (index + 1) (by grind), Nat.add_assoc, Nat.add_comm 1]

/-- A word of the remaining length ends at its output and the right boundary. -/
theorem runBranch_trace (input output word : List Bool) (index : ℕ)
    (h : index + word.length = input.length) :
    guessMachine.runBranch (config input (some ()) index output (by lia)) (trace word) =
      some (config input none input.length (output ++ word) le_rfl) := by
  rw [trace, runBranch_append, runBranch_bits input output word index (by lia)]
  simp only [Option.bind_some, h, runBranch_cons, step?_boundary, ↓reduceIte, runBranch_nil]

private theorem haltsWithin_config (input : List Bool) (remaining index : ℕ)
    (output : List Bool) (h : index + remaining = input.length) :
    guessMachine.HaltsWithin (remaining + 1)
      (config input (some ()) index output (by lia)) := by
  induction remaining generalizing index output with
  | zero =>
    obtain rfl : index = input.length := by lia
    exact HaltsWithin.step (by simp [actions_boundary]) fun
      | ⟨0, _⟩ => HaltsWithin.halt (by simp [actions_boundary, apply_halt]; rfl)
      | ⟨_ + 1, hc⟩ => absurd hc (by simp [actions_boundary])
  | succ remaining ih =>
    have hi : index < input.length := by lia
    exact HaltsWithin.step (by simp [actions_inner hi]) fun
      | ⟨0, _⟩ => by
        simpa [actions_inner hi, apply_emit hi] using ih (index + 1) (output ++ [false]) (by lia)
      | ⟨1, _⟩ => by
        simpa [actions_inner hi, apply_emit hi] using ih (index + 1) (output ++ [true]) (by lia)
      | ⟨_ + 2, hc⟩ => absurd hc (by simp [actions_inner hi])

/-- Starting from blank tapes is the zero-position scanner invariant. -/
theorem init_eq_config (input : List Bool) :
    Cfg.init guessMachine.initial input = config input (some ()) 0 [] (Nat.zero_le _) := by
  tm_step

/-- Every branch halts in `n + 1` transitions, with a nonempty choice list at every live node. -/
theorem haltsWithin (input : List Bool) :
    guessMachine.HaltsWithin (input.length + 1) (Cfg.init guessMachine.initial input) :=
  init_eq_config input ▸ haltsWithin_config input input.length 0 [] (by lia)

private theorem word_of_runBranch (input : List Bool) (choices : List ℕ)
    (index : ℕ) (output : List Bool) (h : index ≤ input.length)
    (final : Cfg 0 Bool Unit input)
    (hrun : guessMachine.runBranch (config input (some ()) index output h) choices = some final)
    (hhalt : final.Halted) :
    ∃ word : List Bool, index + word.length = input.length ∧
      choices = trace word ∧ final = config input none input.length (output ++ word) le_rfl := by
  induction choices generalizing index output with
  | nil => exact absurd (Option.some.inj hrun ▸ hhalt) (Option.some_ne_none _)
  | cons choice rest ih =>
    by_cases hi : index < input.length
    · rw [runBranch_cons, step?_inner hi] at hrun
      split at hrun
      · obtain ⟨word, _, _, rfl⟩ := ih (index + 1) (output ++ [choice == 1]) hi hrun
        refine ⟨(choice == 1) :: word, by grind, ?_, by simp⟩
        rcases (by lia : choice = 0 ∨ choice = 1) with rfl | rfl <;> simp_all
      · simp at hrun
    · obtain rfl : index = input.length := by lia
      rcases choice with _ | choice
      · rcases rest with _ | ⟨c, rest⟩
        · exact ⟨[], by simp, rfl, by
            simpa [runBranch_cons, runBranch_nil, step?_boundary] using hrun.symm⟩
        · simp [runBranch_cons, step?_boundary,
            guessMachine.step?_of_halted (cfg := config input none _ _ _) rfl] at hrun
      · simp [runBranch_cons, step?_boundary] at hrun

/-- Soundness and completeness of terminal replay, including its exact output. -/
theorem runBranch_halted_iff (input : List Bool) (choices : List ℕ)
    (final : Cfg 0 Bool Unit input) :
    guessMachine.runBranch (Cfg.init guessMachine.initial input) choices = some final ∧
      final.Halted ↔
      ∃ word : List Bool, word.length = input.length ∧ choices = trace word ∧
        final = config input none input.length word le_rfl := by
  rw [init_eq_config]
  refine ⟨fun ⟨hrun, hhalt⟩ => ?_, fun ⟨word, hlen, htr, hfin⟩ => ?_⟩
  · simpa using word_of_runBranch input choices 0 [] (Nat.zero_le _) final hrun hhalt
  · exact ⟨htr ▸ hfin ▸ by simpa using runBranch_trace input [] word 0 (by lia), hfin ▸ rfl⟩

/-- Every terminal branch has exactly one instruction per input symbol and one final halt. -/
theorem length_of_terminal {input : List Bool} {choices : List ℕ}
    {final : Cfg 0 Bool Unit input}
    (hrun : guessMachine.runBranch (Cfg.init guessMachine.initial input) choices = some final)
    (hhalt : final.Halted) : choices.length = input.length + 1 := by
  obtain ⟨word, hlen, rfl, _⟩ := (runBranch_halted_iff input choices final).mp ⟨hrun, hhalt⟩
  simp [hlen]

/-- The bounded terminal traces are exactly the encoded witnesses, with the exact clock exposed. -/
theorem mem_branches_iff (input : List Bool) (fuel : ℕ) (choices : List ℕ) :
    choices ∈ guessMachine.branches fuel (Cfg.init guessMachine.initial input) ↔
      input.length + 1 ≤ fuel ∧
        ∃ word : List Bool, word.length = input.length ∧ choices = trace word := by
  simp only [MultiTapeCTM.mem_branches_iff, runBranch_halted_iff]
  exact ⟨fun ⟨hlen, _, word, hword, htr, _⟩ => ⟨by simpa [htr, hword] using hlen, word, hword, htr⟩,
    fun ⟨hlen, word, hword, htr⟩ => ⟨by simpa [htr, hword] using hlen, _, word, hword, htr, rfl⟩⟩

/-- Witness words and first-halting occurrence traces are in bijection. -/
theorem trace_bijOn (input : List Bool) :
    Set.BijOn trace {word | word.length = input.length}
      (guessMachine.branches (input.length + 1) (Cfg.init guessMachine.initial input)) := by
  refine ⟨fun word hword => (mem_branches_iff ..).mpr ⟨le_rfl, word, hword, rfl⟩,
    trace_injective.injOn, fun _ h => ?_⟩
  obtain ⟨_, word, hword, rfl⟩ := (mem_branches_iff ..).mp h
  exact ⟨word, hword, rfl⟩

/-- The same bijection, enumerated by the existing fixed-width bit-string type. -/
theorem branches_eq_image (input : List Bool) :
    guessMachine.branches (input.length + 1) (Cfg.init guessMachine.initial input) =
      Finset.univ.image (fun word : Cslib.BitString input.length => trace (List.ofFn word)) := by
  ext choices
  simp only [mem_branches_iff, le_refl, true_and, Finset.mem_image, Finset.mem_univ]
  exact ⟨fun ⟨word, hword, htr⟩ => ⟨fun i => word[i.val]'(by lia), by
      simpa [htr] using congrArg trace (List.ext_getElem (by simp [hword]) fun i _ _ => by simp)⟩,
    fun ⟨word, htr⟩ => ⟨List.ofFn word, by simp, htr.symm⟩⟩

/-- There are exactly `2 ^ n` terminal branches, including one when the input is empty. -/
theorem card_branches (input : List Bool) :
    (guessMachine.branches (input.length + 1) (Cfg.init guessMachine.initial input)).card =
      2 ^ input.length := by
  rw [branches_eq_image]
  exact (Finset.card_image_of_injective _ (trace_injective.comp List.ofFn_injective)).trans
    (by simp [Cslib.BitString])

/-- Counting any output predicate is exactly counting witnesses satisfying that predicate. -/
theorem branchCount_eq (input : List Bool) (verdict : List Bool → Bool) :
    guessMachine.branchCount verdict (input.length + 1) (Cfg.init guessMachine.initial input) =
      (Finset.univ.filter fun word : Cslib.BitString input.length =>
        verdict (List.ofFn word)).card := by
  have hrun (word : Cslib.BitString input.length) :
      guessMachine.runBranch (Cfg.init guessMachine.initial input) (trace (List.ofFn word)) =
        some (config input none input.length (List.ofFn word) le_rfl) := by
    rw [init_eq_config]
    simpa only [List.nil_append] using runBranch_trace input [] (List.ofFn word) 0 (by simp)
  simp only [branchCount, branches_eq_image, Finset.filter_image, hrun, Option.any_some]
  exact Finset.card_image_of_injective _ (trace_injective.comp List.ofFn_injective)

open Cslib

private theorem interpret_runProgram_config (input : List Bool) (remaining index : ℕ)
    (output : List Bool) (h : index + remaining = input.length) :
    (OracleComp.interpret (fun n => List.ofFn (id : Fin n → Fin n))
      (guessMachine.runProgram (remaining + 1)
        (config input (some ()) index output (by lia)))).Perm
      ((BitString.enumList remaining).map
        (fun word => config input none input.length (output ++ word) le_rfl)) := by
  induction remaining generalizing index output with
  | zero =>
    obtain rfl : index = input.length := by lia
    rw [interpret_runProgram_succ guessMachine _ 0 () rfl, actions_boundary]
    simp [runProgram_zero, apply_halt]
  | succ remaining ih =>
    have hi : index < input.length := by lia
    rw [interpret_runProgram_succ guessMachine _ (remaining + 1) () rfl, actions_inner hi]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, apply_emit hi]
    refine ((ih (index + 1) (output ++ [false]) (by lia)).append
      (ih (index + 1) (output ++ [true]) (by lia))).trans ?_
    simpa [BitString.enumList_succ, List.map_flatMap, ← List.map_eq_flatMap] using
      List.flatMap_append_perm (BitString.enumList remaining)
        (fun w => [config input none input.length (output ++ false :: w) le_rfl])
        (fun w => [config input none input.length (output ++ true :: w) le_rfl])

/-- List interpretation of the shared program returns each word once, in scanner enumeration order.
The existing bit-string enumeration can use a different order, so the result is a permutation. -/
theorem interpret_runProgram (input : List Bool) :
    (OracleComp.interpret (fun n => List.ofFn (id : Fin n → Fin n))
      (guessMachine.runProgram (input.length + 1) (Cfg.init guessMachine.initial input))).Perm
      ((BitString.enumList input.length).map
        (fun word => config input none input.length word le_rfl)) := by
  rw [init_eq_config]
  simpa only [List.nil_append] using interpret_runProgram_config input input.length 0 [] (by lia)

/-- The shared FreeM program generates each word of the input length with multiplicity one. -/
theorem count_interpret_output (input word : List Bool) :
    (OracleComp.interpret (fun n => List.ofFn (id : Fin n → Fin n))
      (Cfg.output <$> guessMachine.runProgram (input.length + 1)
        (Cfg.init guessMachine.initial input))).count word =
      if word.length = input.length then 1 else 0 := by
  have hp : (List.map Cfg.output (OracleComp.interpret (fun n => List.ofFn (id : Fin n → Fin n))
      (guessMachine.runProgram (input.length + 1) (Cfg.init guessMachine.initial input)))).Perm
      (BitString.enumList input.length) := by
    simpa [config, Function.comp_def] using (interpret_runProgram input).map Cfg.output
  rw [OracleComp.interpret_map]
  simpa [BitString.mem_enumList, (BitString.nodup_enumList _).count] using hp.count_eq word

end GuessMachine

end Turing.MultiTapeCTM
