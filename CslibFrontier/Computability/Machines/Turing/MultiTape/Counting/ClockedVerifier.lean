/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import Cslib.Computability.Encoding.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Guess
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.OutputPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
import Mathlib.Basic.Finite.Sum

/-!
# Native guess-and-verify with explicit clocks

The length routine writes a unary counter, consumed by the native binary guess scanner.
The framed variant retains the input, and the verifier variant runs a native deterministic
machine on each framed input and witness. The clock charges framing and each component's
actual running time under its stated bound. The output list retains one occurrence per indexed
witness even when two different witnesses produce the same output.

## Main results

* `Turing.MultiTapeCTM.exists_guess_machine_bigO`: witness generation with a charged clock.
* `Turing.MultiTapeCTM.exists_framedGuess_machine_bigO`: retain the input in a framed pair.
* `Turing.MultiTapeCTM.exists_verifier_machine_onLength_bigO`: verify only generated lengths.

## References

The construction follows [Valiant1979]. These proofs generalize Samuel Schlesinger's native
machines in `Counting.Verifier` to explicit clocks. That file now derives the polynomial
bounds from this module. The tidy-machine calculus is by Christian Reitwiessner and Samuel
Schlesinger. The input capture follows `Computability.Probabilistic.PPT.Capture`.
-/

public section

namespace Turing.MultiTapeCTM

open Cslib Cslib.Encoding MultiTapeTM MultiTapeMachine MultiTapeMachine.Composition

private theorem binaryGuess : Binary guessMachine := by
  intro q i w
  cases i <;> simp [guessMachine]

private theorem binarySeq {k : ℕ} {Y P Q : Type} {a : MultiTapeCTM k Y P}
    {b : MultiTapeCTM k Y Q} (ha : Binary a) (hb : Binary b) : Binary (a.seq b) := by
  intro q i w
  rcases q with q | q
  · simpa [MultiTapeMachine.seq] using ha q i w
  · simpa [MultiTapeMachine.seq] using hb q i w

private theorem binaryAdapt {k k' : ℕ} {Y Q : Type} {m : MultiTapeCTM k Y Q}
    (h : Binary m) (e : MultiTapeNTM.Adapter k k' Y Q Q) : Binary (m.adapt e) := by
  intro q i w
  simpa only [MultiTapeMachine.adapt, List.map_eq_map, List.length_map] using
    h q (e.read ⟨i, w⟩).inputSymbol (e.read ⟨i, w⟩).workTapeSymbols

private theorem binaryComp {k l : ℕ} {Y P Q : Type} {a : MultiTapeCTM k Y P}
    {b : MultiTapeCTM l Y Q} (ha : Binary a) (hb : Binary b) (mark : Y) :
    Binary (b.comp a mark) :=
  binarySeq (binaryAdapt (binaryAdapt (binaryAdapt ha _) _) _)
    (binarySeq (Binary.ofDeterministic _) (binaryAdapt (binaryAdapt hb _) _))

variable {α : Type*}

/-- Native binary witness generation with the charged running time of its unary length routine. -/
theorem exists_guess_machine_bigO (enc : α ↪ List Bool) (target T S : α → ℕ)
    (hprepare : ComputableInO target enc encUnary T S) :
    ∃ (c k : ℕ) (Q : Type) (_ : Finite Q) (machine : MultiTapeCTM k Bool Q),
      Binary machine ∧ machine.Nonblocking ∧
        ∀ a, let clock := c * (T a + 1) + (c * (T a + 1) + 4 + (target a + 1))
        machine.HaltsWithin clock (machine.initialConfig (enc a)).tapes ∧
          ((machine.runList clock (machine.initialConfig (enc a)).tapes).map Cfg.output).Perm
            (BitString.enumList (target a)) := by
  obtain ⟨c, k, Q, _, initializer, hi⟩ := Internal.NormalForm.bigO hprepare
  let prepClock (a) := c * (T a + 1)
  let source := ofDeterministic initializer
  let compiled := guessMachine.comp source true
  refine ⟨c, _, _, inferInstance, compiled, binaryComp (Binary.ofDeterministic _) binaryGuess true,
    (nonblocking_ofDeterministic initializer).comp GuessMachine.nonblocking true, fun a => ?_⟩
  have hprep : initializer.runFrom (initializer.initCfg (enc a)) (prepClock a) =
      wordsCfg (enc a) none (fun _ => []) (encUnary (target a)) := by
    simpa only [prepClock, encUnary_apply] using (hi a).runFrom_initCfg_eq
  have hfirst : source.HaltsWithin (prepClock a) (source.initialConfig (enc a)).tapes := by
    rw [haltsWithin_ofDeterministic_iff]
    change (initializer.runFrom (initializer.initCfg (enc a)) _).Halted
    rw [hprep]
    rfl
  have hrun : source.runList (prepClock a) (source.initialConfig (enc a)).tapes =
      [wordsCfg (enc a) none (fun _ => []) (encUnary (target a))] := by
    rw [runList_ofDeterministic]
    exact congrArg List.singleton hprep
  have hsecond : ∀ result ∈ source.runList (prepClock a) (source.initialConfig (enc a)).tapes,
      guessMachine.HaltsWithin (target a + 1) (guessMachine.initialConfig result.output).tapes := by
    rw [hrun, List.forall_mem_singleton]
    simpa only [wordsCfg, encUnary_apply, List.length_replicate, initialConfig] using
      GuessMachine.haltsWithin (encUnary (target a))
  constructor
  · exact HaltsWithin.comp source guessMachine (nonblocking_ofDeterministic initializer)
      GuessMachine.nonblocking true (enc a) _ _ hfirst hsecond
  · unfold compiled
    rw [runList_comp source guessMachine (nonblocking_ofDeterministic initializer)
      GuessMachine.nonblocking true (enc a) _ _ hfirst hsecond, hrun, List.flatMap_singleton]
    dsimp only [Config.emptyOracleEquiv]
    rw [List.map_map]
    change ((guessMachine.runList (target a + 1)
      (guessMachine.initialConfig (encUnary (target a))).tapes).map Cfg.output).Perm _
    simpa [runList, GuessMachine.config, Function.comp_def, encUnary_apply, initialConfig] using
      (GuessMachine.interpret_runProgram (encUnary (target a))).map Cfg.output

/-- Preserve the framed input while generating its complete indexed word once per branch.
The clock includes both the native length routine and the linear framing and guessing work. -/
theorem exists_framedGuess_machine_bigO (enc : α ↪ List Bool) (target T S : α → ℕ)
    (hprepare : ComputableInO target enc encUnary T S) :
    ∃ (K k : ℕ) (Q : Type) (_ : Finite Q) (machine : MultiTapeCTM k Bool Q)
      (clock : α → ℕ),
      Binary machine ∧ machine.Nonblocking ∧
        (∀ a, clock a ≤ K * (T a + (enc a).length + target a + 1)) ∧
        ∀ a, machine.HaltsWithin (clock a) (machine.initialConfig (enc a)).tapes ∧
          ((machine.runList (clock a) (machine.initialConfig (enc a)).tapes).map Cfg.output).Perm
            ((BitString.enumList (target a)).map
              fun word => encProd enc encBits (a, word)) := by
  obtain ⟨c, ks, Q, _, source, hbin, hnon, hs⟩ :=
    exists_guess_machine_bigO enc target T S hprepare
  have hframe : ComputableInDegree (fun a => delimit (enc a)) enc encBits 1 1 :=
    .of_delimit (encMid := encBits) fun _ => rfl
  obtain ⟨f, ki, R, _, writer, hw⟩ := Internal.NormalForm.linear hframe
  let prepare := writer.extendTapes (Fin.castAddEmb ks)
  let runner := source.extendTapes (Fin.natAddEmb ki)
  let compiled := (ofDeterministic prepare).seq runner
  let prepareClock (a) := f * ((enc a).length + 1)
  let sourceClock (a) := c * (T a + 1) + (c * (T a + 1) + 4 + (target a + 1))
  let clock (a) := prepareClock a + sourceClock a
  have hrunnerNon : Nonblocking runner := hnon.extendTapes _
  refine ⟨f + 2 * c + 5, _, _, inferInstance, compiled, clock,
    binarySeq (Binary.ofDeterministic prepare) (binaryAdapt hbin _),
    (nonblocking_ofDeterministic prepare).seq hrunnerNon, fun a => ?_, fun a => ?_⟩
  · dsimp only [clock, prepareClock, sourceClock]
    nlinarith
  · have hprep : prepare.runFrom (prepare.initCfg (enc a)) (prepareClock a) =
        wordsCfg (enc a) none (fun _ => []) (delimit (enc a)) := by
      simpa only [prepareClock, encBits_apply, id_eq] using
        ((hw a).extendTapes (Fin.castAddEmb ks)).runFrom_initCfg_eq
    have hrunner : MultiTapeCTM.HaltsWithin runner (sourceClock a)
        (runner.initialConfig (enc a)).tapes := by
      rw [initialConfig_extendTapes]
      exact HaltsWithin.embed hnon _ (source.initialConfig (enc a)) _ _ _ (hs a).1
    constructor
    · exact haltsWithin_seq_prependOutput prepare runner hrunnerNon
        (enc a) (delimit (enc a)) _ _ hprep hrunner
    · unfold clock
      rw [runList_seq_prependOutput prepare runner (enc a) (delimit (enc a))
        _ _ hprep hrunner, List.map_map]
      change ((runList runner (sourceClock a)
        (runner.initialConfig (enc a)).tapes).map
          (fun final => delimit (enc a) ++ final.output)).Perm _
      rw [initialConfig_extendTapes, runList_embed]
      dsimp only [Config.emptyOracleEquiv]
      rw [List.map_map]
      change ((source.runList (sourceClock a)
        (source.initialConfig (enc a)).tapes).map
          (fun final => delimit (enc a) ++ final.output)).Perm _
      simpa only [List.map_map, Function.comp_def, encProd_apply, encBits_apply, id_eq] using
        ((hs a).2).map (delimit (enc a) ++ ·)

/-- Verify only the framed words the guesser actually emits. The clock includes the framing,
length routine, binary guesses and deterministic verifier. -/
theorem exists_verifier_machine_onLength_bigO (enc : α ↪ List Bool) (target T S : α → ℕ)
    (hprepare : ComputableInO target enc encUnary T S) (output : α × List Bool → List Bool)
    (TV SV : {a : α × List Bool // a.2.length = target a.1} → ℕ)
    (hverify : ComputableInO (output ∘ Subtype.val)
      ((Function.Embedding.subtype _).trans (encProd enc encBits)) encBits TV SV)
    (budget : α → ℕ) (hbudget : ∀ a, TV a ≤ budget a.val.1) :
    ∃ (K k : ℕ) (Q : Type) (_ : Finite Q) (machine : MultiTapeCTM k Bool Q)
      (clock : α → ℕ),
      Binary machine ∧ machine.Nonblocking ∧
        (∀ a, clock a ≤ K * (T a + (enc a).length + target a + budget a + 1)) ∧
        ∀ a, machine.HaltsWithin (clock a) (machine.initialConfig (enc a)).tapes ∧
          ((machine.runList (clock a) (machine.initialConfig (enc a)).tapes).map Cfg.output).Perm
            ((BitString.enumList (target a)).map fun word => output (a, word)) := by
  obtain ⟨B, ks, Q, _, source, sourceClock, hbin, hnon, hsrc, hs⟩ :=
    exists_framedGuess_machine_bigO enc target T S hprepare
  obtain ⟨c, kv, R, _, verifier, hv⟩ := Internal.NormalForm.bigO hverify
  let consumer := ofDeterministic verifier
  let compiled := consumer.comp source true
  let verifyClock (a) := c * (budget a + 1)
  let clock (a) := sourceClock a + (sourceClock a + 4 + verifyClock a)
  have hnoncons := nonblocking_ofDeterministic verifier
  refine ⟨2 * B + c + 4, _, _, inferInstance, compiled, clock,
    binaryComp hbin (Binary.ofDeterministic _) true, hnon.comp hnoncons true,
    fun a => ?_, fun a => ?_⟩
  · dsimp only [clock, verifyClock]
    nlinarith [hsrc a]
  · have hnative (word : List Bool) (hword : word.length = target a) :
        verifier.runFrom (verifier.initCfg (encProd enc encBits (a, word))) (verifyClock a) =
          wordsCfg (encProd enc encBits (a, word)) none (fun _ => []) (output (a, word)) := by
      let candidate : {a : α × List Bool // a.2.length = target a.1} := ⟨(a, word), hword⟩
      have htime : c * (TV candidate + 1) ≤ verifyClock a :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (hbudget candidate) _)
      exact ((hv candidate).mono htime le_rfl).runFrom_initCfg_eq
    have hsecond : ∀ result ∈ source.runList (sourceClock a)
        (source.initialConfig (enc a)).tapes,
        consumer.HaltsWithin (verifyClock a) (consumer.initialConfig result.output).tapes := by
      intro result hresult
      have hout := (hs a).2.mem_iff.mp (List.mem_map.mpr ⟨result, hresult, rfl⟩)
      obtain ⟨word, hword, heq⟩ := List.mem_map.mp hout
      rw [← heq, haltsWithin_ofDeterministic_iff]
      change (verifier.runFrom (verifier.initCfg (encProd enc encBits (a, word))) _).Halted
      rw [hnative word (BitString.length_of_mem_enumList hword)]
      rfl
    constructor
    · exact HaltsWithin.comp source consumer hnon hnoncons true (enc a) _ _ (hs a).1 hsecond
    · let finish := fun word : List Bool =>
        (consumer.runList (verifyClock a) (consumer.initialConfig word).tapes).map Cfg.output
      have hfinish (word : List Bool) (hword : word ∈ BitString.enumList (target a)) :
          finish (encProd enc encBits (a, word)) = [output (a, word)] := by
        dsimp only [finish]
        rw [runList_ofDeterministic]
        change [(verifier.runFrom (verifier.initCfg (encProd enc encBits (a, word))) _).output] = _
        rw [hnative word (BitString.length_of_mem_enumList hword)]
        rfl
      have hout : (compiled.runList (clock a) (compiled.initialConfig (enc a)).tapes).map
          Cfg.output =
          ((source.runList (sourceClock a)
            (source.initialConfig (enc a)).tapes).map Cfg.output).flatMap finish := by
        unfold compiled clock
        rw [runList_comp source consumer hnon hnoncons true (enc a) _ _ (hs a).1 hsecond]
        dsimp only [Config.emptyOracleEquiv]
        simp only [List.map_flatMap, List.flatMap_map, List.map_map]
        rfl
      rw [hout]
      refine ((hs a).2.flatMap_right finish).trans ?_
      rw [List.flatMap_map]
      conv_rhs => rw [List.map_eq_flatMap]
      exact List.Perm.flatMap_left _ fun word hword => List.Perm.of_eq (hfinish word hword)

end Turing.MultiTapeCTM
