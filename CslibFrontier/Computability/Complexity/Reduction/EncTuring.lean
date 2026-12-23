/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# Polynomial-time Turing reductions between general encoded functions

`Cslib.Complexity.CountingTuringReducible` formalizes polynomial-time Turing reductions between
natural-number functions `α → ℕ` against the bit-graph oracle predicate `AnswersBits`. This module
extends polynomial-time functional Turing (Cook) reductions to arbitrary encoded functions
`f : α → Y` and `g : β → Z` (`Cslib.Complexity.EncTuringReducible`) by encoding each oracle value
`g b : Z` as the injective length-delimited natural number
`delimCode encZ (g b) = ofBits (encZ (g b) ++ [true])`, which preserves trailing `false` bits and
has exact binary size `|encZ (g b)| + 1` [Ladner, Lynch and Selman][LadnerLynchSelman1975],
[Valiant][Valiant1979], [Arora and Barak, Section 17.3][AroraBarak09],
[Goldreich, Sections 1.2.3 and 6.2][Goldreich2008].

Uniform polynomial-time composition of adaptive oracle programs for arbitrary decoded output types
is factored through `Cslib.Complexity.PolyTimeOracleProgram.substOracle` and its bit-graph
specialization `Cslib.Complexity.PolyTimeOracleProgram.substAnswersBits`, yielding in one step:
adaptive transitivity of both `CountingTuringReducible` and `EncTuringReducible`, the bidirectional
equivalence `encTuringReducible_iff_countingTuringReducible` on `ℕ`-valued functions with a
polynomial-time unary bit-length bound, forward transfer of `#P`-hardness (`EncCountingHard`), and
collapse into polynomial-time computability when the target is in `FP`.

## Main definitions

* `Cslib.Complexity.delimCode`: injective length-delimited natural-number code of an encoded value.
* `Cslib.Complexity.EncTuringReducible`: polynomial-time Turing reduction `f ≤_T^P g` between
  general encoded functions `f : α → Y` and `g : β → Z`.
* `Cslib.Complexity.EncCountingHard`: `#P`-hardness of a general encoded function under
  `EncTuringReducible`.

## Main results

* `Cslib.Complexity.delimCode_injective`, `Cslib.Complexity.size_delimCode`,
  `Cslib.Complexity.computableInPolyTime_delimCode`: injectivity, exact bit length, and
  polynomial-time computability of `delimCode`.
* `Cslib.Complexity.PolyTimeOracleProgram.substOracle`,
  `Cslib.Complexity.PolyTimeOracleProgram.substAnswersBits`: uniform polynomial-time oracle
  composition for arbitrary decoded output types.
* `Cslib.Complexity.CountingTuringReducible.trans`,
  `Cslib.Complexity.EncTuringReducible.trans`: adaptive transitivity of functional Turing
  reductions.
* `Cslib.Complexity.EncTuringReducible.of_batchEncBits`,
  `Cslib.Complexity.EncTuringReducible.of_batchRatBits`,
  `Cslib.Complexity.EncTuringReducible.refl`: non-adaptive batch constructors (general and
  rational, reusing `Turing.MultiTapeTM.Decoder.rat`) and bounded reflexivity.
* `Cslib.Complexity.encTuringReducible_of_countingTuringReducible`,
  `Cslib.Complexity.countingTuringReducible_of_encTuringReducible`,
  `Cslib.Complexity.encTuringReducible_iff_countingTuringReducible`: equivalence with
  `CountingTuringReducible` on `ℕ`-valued functions under a polynomial-time unary bit-length bound.
* `Cslib.Complexity.EncCountingHard.of_encTuringReducible`,
  `Cslib.Complexity.CountingTuringHard.encCountingHard`,
  `Cslib.Complexity.SharpPHard.encCountingHard`: `#P`-hardness introduction and transfer.
* `Cslib.Complexity.EncTuringReducible.computableInPolyTime_of_bitGraph_mem_P`,
  `Cslib.Complexity.EncTuringReducible.computableInPolyTime_of_decoder`: oracle elimination into
  polynomial-time computability (`FP`).

## References

* [R. E. Ladner, N. A. Lynch, A. L. Selman, *A comparison of polynomial time
  reducibilities*][LadnerLynchSelman1975]
* [L. G. Valiant, *The complexity of computing the permanent*][Valiant1979]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*][Goldreich2008]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

section DelimCode

variable {Z : Type}

/-- Injective length-delimited natural-number code for an encoded value `z : Z`, appending a
trailing `true` sentinel bit so trailing `false` bits of `encZ z` are preserved under `ofBits`. -/
@[expose] def delimCode (encZ : Z ↪ List Bool) (z : Z) : ℕ :=
  ofBits (encZ z ++ [true])

theorem delimCode_eq_foldr (encZ : Z ↪ List Bool) (z : Z) :
    delimCode encZ z = (encZ z).foldr Nat.bit 1 := by
  simp [delimCode, ofBits]

theorem delimCode_injective (encZ : Z ↪ List Bool) : Function.Injective (delimCode encZ) := by
  intro a b hab
  have h1 := Nat.bits_foldr_bit_one (encZ a)
  have h2 := Nat.bits_foldr_bit_one (encZ b)
  rw [← delimCode_eq_foldr] at h1 h2
  exact encZ.injective (List.append_cancel_right (h1.symm.trans ((congrArg Nat.bits hab).trans h2)))

theorem size_delimCode (encZ : Z ↪ List Bool) (z : Z) :
    (delimCode encZ z).size = (encZ z).length + 1 := by
  rw [delimCode_eq_foldr, ← Nat.size_eq_bits_len, Nat.bits_foldr_bit_one]
  simp

/-- `delimCode encZ` is computable in polynomial time. -/
theorem computableInPolyTime_delimCode (encZ : Z ↪ List Bool) :
    ComputableInPolyTime (delimCode encZ) encZ encNat :=
  ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.of_eq fun _ => rfl) (ComputableInPolyTime.const [true]))

private def decodeDelim {encZ : Z ↪ List Bool} (decZ : Decoder encZ) (n : ℕ) : Z :=
  decZ.decode n.bits.dropLast

private theorem decodeDelim_delimCode {encZ : Z ↪ List Bool} (decZ : Decoder encZ) (z : Z) :
    decodeDelim decZ (delimCode encZ z) = z := by
  rw [decodeDelim, delimCode_eq_foldr, Nat.bits_foldr_bit_one, List.dropLast_concat,
    decZ.decode_enc]

private theorem computableInPolyTime_dropLast :
    ComputableInPolyTime (List.dropLast : List Bool → List Bool) encBits encBits := by
  have heq : (List.dropLast : List Bool → List Bool) = fun l => l.reverse.tail.reverse := by
    funext l
    cases l using List.reverseRecOn with
    | nil => rfl
    | append_singleton _ _ => simp
  rw [heq]
  fun_prop

private theorem computableInPolyTime_decodeDelim {encZ : Z ↪ List Bool} (decZ : Decoder encZ) :
    ComputableInPolyTime (decodeDelim decZ) encNat encZ :=
  decZ.computableInPolyTime.comp (computableInPolyTime_dropLast.comp
    (ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) fun _ => rfl))

end DelimCode

section OracleSubstitution

private def substCfgStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    WordQueryComp Unit (Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :=
  if (machine.pendingQuery cfg).isSome then
    (fun b => machine.receiveBit (cfg, b)) <$> prog (machine.pendingRequest cfg)
  else
    pure (machine.localStep cfg)

private theorem interpret_substCfgStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    OracleComp.interpret ProbOracleComp.query (substCfgStep machine prog cfg) =
      if (machine.pendingQuery cfg).isSome then
        (fun b => machine.receiveBit (cfg, b)) <$>
          OracleComp.interpret ProbOracleComp.query (prog (machine.pendingRequest cfg))
      else
        pure (machine.localStep cfg) := by
  unfold substCfgStep
  split <;> simp [OracleComp.interpret_map]

private theorem isOraclePPTOn_substCfgStep {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    {prog : List Bool → WordQueryComp Unit Bool}
    (hprog : Probability.IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (prog w))) :
    Probability.IsOraclePPTOn encFiniteConfig encFiniteConfig
      (fun cfg => OracleComp.interpret ProbOracleComp.query (substCfgStep machine prog cfg)) := by
  simp only [interpret_substCfgStep]
  exact Probability.IsOraclePPTOn.cond
    ((ComputableInPolyTime.of_finite Option.isSome).comp machine.pendingQuery_pt)
    ((hprog.preprocess machine.pendingRequest_pt).map_with
      (f := fun cfg b => machine.receiveBit (cfg, b)) machine.receiveBit_pt)
    machine.localStep_pt.isOraclePPTOn

private theorem spaceBound_substCfgStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    {inputSize steps : ℕ}
    {cfg next : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit}
    (hcfg : Turing.MultiTapeMachine.FiniteConfig.SpaceBound inputSize steps 1 cfg)
    (hnext : next ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (substCfgStep machine prog cfg))) :
    Turing.MultiTapeMachine.FiniteConfig.SpaceBound inputSize (steps + 1) 1 next := by
  rw [interpret_substCfgStep] at hnext
  split_ifs at hnext with hq
  · obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    have hstep := machine.spaceBound_answerStep (fun _ => b) hcfg
    rw [machine.answerStep_bit (fun _ => b)] at hstep
    simpa [hq] using hstep
  · rw [OracleComp.eq_of_mem_supportWith_pure hnext]
    have hstep := machine.spaceBound_answerStep (fun _ => false) hcfg
    rw [machine.answerStep_bit (fun _ => false)] at hstep
    simpa [hq] using hstep

private theorem interpret_id_substCfgStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    {prog : List Bool → WordQueryComp Unit Bool} {O : Set (List Bool)}
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    OracleComp.interpret (m := Id) (languageOracle O) (substCfgStep machine prog cfg) =
      machine.answerStep
        (languageOracle {w | OracleComp.interpret (m := Id) (languageOracle O) (prog w) = true})
        cfg := by
  classical
  let B : Set (List Bool) :=
    {w | OracleComp.interpret (m := Id) (languageOracle O) (prog w) = true}
  let g : List Bool → Bool := fun w => decide (w ∈ B)
  rw [show languageOracle B = fun q : Unit × List Bool => [g q.2] from rfl,
    machine.answerStep_bit g]
  unfold substCfgStep
  split_ifs with hq
  · rw [OracleComp.interpret_map]
    change machine.receiveBit (cfg, OracleComp.interpret (m := Id) (languageOracle O) _) =
      machine.receiveBit (cfg, decide (OracleComp.interpret (m := Id) (languageOracle O) _ = true))
    cases OracleComp.interpret (m := Id) (languageOracle O) (prog (machine.pendingRequest cfg)) <;>
      simp
  · rfl

/-- **Uniform oracle substitution for general decoded outputs**: if an outer polynomial-time oracle
program achieves `Spec` against every `Admissible₁`-oracle, `decY` is a polynomial-time decoder for
`encY`, and an inner polynomial-time Boolean oracle program answers an `Admissible₁`-oracle whenever
run against an `Admissible₂`-oracle, then the step-by-step simulation achieves `Spec` against every
`Admissible₂`-oracle. -/
theorem PolyTimeOracleProgram.substOracle {α Y : Type}
    {encA : α ↪ List Bool} {encY : Y ↪ List Bool}
    {Admissible₁ Admissible₂ : Set (List Bool) → Prop} {Spec : (α → Y) → Prop}
    (decY : Decoder encY)
    (houter : PolyTimeOracleProgram encA encY Admissible₁ Spec)
    {inner : List Bool → WordQueryComp Unit Bool}
    (hinner_ppt : Probability.IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (inner w)))
    (hinner_adm : ∀ ⦃O : Set (List Bool)⦄, Admissible₂ O →
      Admissible₁ {w | OracleComp.interpret (m := Id) (languageOracle O) (inner w) = true}) :
    PolyTimeOracleProgram encA encY Admissible₂ Spec := by
  classical
  obtain ⟨_, hcertA, hspecA⟩ := houter
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcertA.exists_fin_run_pure_false
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have hcount : ComputableInPolyTime (fun a => c * ((encA a).length + 1) ^ d) encA encUnary :=
    ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).comp
      (ComputableInPolyTime.encoding_length encA)).of_enc_eq fun a => by simp
  have hinit : ComputableInPolyTime
      (fun a => Turing.MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit)
        machine.initial (encA a)) encA encFiniteConfig := by
    refine (((ComputableInPolyTime.of_eq fun _ => rfl :
        ComputableInPolyTime encA encA encBits).prod
      (ComputableInPolyTime.const (encOut := encProd (encFinite (Option (Fin m)))
          (encProd encUnary (encProd (encPi (Index := Fin k) (encBiTape encBool)) encBits)))
        (some machine.initial, 1, fun _ => Cslib.Turing.BiTape.nil, []))).prod
      (ComputableInPolyTime.const
        (encOut := encPi (Index := Unit) (encProd encBits (encBiTape encBool)))
        fun _ : Unit => ([], Cslib.Turing.BiTape.nil))).of_enc_eq fun a => ?_
    simp [Turing.MultiTapeMachine.FiniteConfig.init, Turing.FiniteCfg.init]
  have hbound : PolyBounded (fun a => (encA a).length)
      (fun a => cf * ((encA a).length + c * ((encA a).length + 1) ^ d + 1 + 1)) := by
    growth_poly
  have hit := (Probability.IsOraclePPTOn.iterate_spec hcount hinit
    (isOraclePPTOn_substCfgStep machine hinner_ppt)
    (fun a i cfg => Turing.MultiTapeMachine.FiniteConfig.SpaceBound (encA a).length i 1 cfg)
    (fun _ => Turing.MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _)
    (fun _ _ _ _ hinv _ hnext => spaceBound_substCfgStep machine inner hinv hnext)
    hbound
    (fun _ _ _ _ hinv => (hcf _ _ _ _ hinv).trans (Nat.mul_le_mul_left cf (by omega)))).1
  refine .of_program (program := fun a => (fun cfg => decY.decode (cfg.tapes).output) <$>
    OracleComp.iterate (c * ((encA a).length + 1) ^ d) (substCfgStep machine inner)
      (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (encA a))) ?_
    fun O hO => ?_
  · refine Probability.IsOraclePPTOn.isOraclePolyTimeOn ?_
    simp only [OracleComp.interpret_map, OracleComp.interpret_iterate]
    exact hit.map (decY.computableInPolyTime.comp (by fun_prop))
  · let B : Set (List Bool) :=
      {w | OracleComp.interpret (m := Id) (languageOracle O) (inner w) = true}
    obtain ⟨g, hg, hSg⟩ := hspecA B (hinner_adm hO)
    convert hSg using 1
    funext a
    rw [OracleComp.interpret_map, OracleComp.interpret_id_iterate]
    have hstep : ∀ cfg,
        OracleComp.interpret (m := Id) (languageOracle O) (substCfgStep machine inner cfg) =
          machine.answerStep (languageOracle B) cfg :=
      interpret_id_substCfgStep machine
    simp only [hstep]
    have hrun_val := hrun a (languageOracle B)
    rw [machine.interpret_run_pure_false, hg a] at hrun_val
    change decY.decode
      (((machine.answerStep (languageOracle B))^[c * ((encA a).length + 1) ^ d]
        (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (encA a))).tapes.output) = _
    rw [hrun_val, encBits_apply, decY.decode_enc]

/-- **Uniform substitution of a bit-graph oracle**: an outer `PolyTimeOracleProgram` querying
`AnswersBits encB g` composes with any polynomial-time oracle program computing `g : β → ℕ`,
provided `encB` and `encY` have polynomial-time total decoders. -/
theorem PolyTimeOracleProgram.substAnswersBits {α β Y : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encY : Y ↪ List Bool}
    {Admissible : Set (List Bool) → Prop} {Spec : (α → Y) → Prop} {g : β → ℕ}
    (decB : Decoder encB) (decY : Decoder encY)
    (houter : PolyTimeOracleProgram encA encY (AnswersBits encB g) Spec)
    (hinner : PolyTimeOracleProgram encB encNat Admissible (· = g)) :
    PolyTimeOracleProgram encA encY Admissible Spec := by
  classical
  obtain ⟨progB, hcertB, hspecB⟩ := hinner.exists_program_of_leftInverse
    Decoder.nat.computableInPolyTime Decoder.nat.decode_enc
  let decPair := decB.pair Decoder.nat
  let inner : List Bool → WordQueryComp Unit Bool := fun w =>
    let p := decPair.decode w
    if encProd encB encNat p == w then
      (fun n => n.testBit (min n.size p.2)) <$> progB p.1
    else
      pure false
  have hdec_pt : ComputableInPolyTime decPair.decode encBits (encProd encB encNat) :=
    decPair.computableInPolyTime
  have hcond_pt : ComputableInPolyTime
      (fun w => encProd encB encNat (decPair.decode w) == w) encBits encBool :=
    (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.encoding_comp hdec_pt)
      ComputableInPolyTime.id').of_enc_eq fun w =>
      congrArg encBool (Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm))
  have htest_pt : ComputableInPolyTime
      (fun q : List Bool × ℕ => q.2.testBit (min q.2.size (decPair.decode q.1).2))
      (encProd encBits encNat) encBool := by
    have hn := ComputableInPolyTime.snd encBits encNat
    have hi := (ComputableInPolyTime.snd encB encNat).comp
      (hdec_pt.comp (ComputableInPolyTime.fst encBits encNat))
    have hbits : ComputableInPolyTime Nat.bits encNat encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hsize : ComputableInPolyTime (fun q : List Bool × ℕ => q.2.size)
        (encProd encBits encNat) encUnary := by
      simpa only [Function.comp_def, Nat.size_eq_bits_len] using
        ComputableInPolyTime.length_bits_comp (hbits.comp hn)
    exact ComputableInPolyTime.binary_testBit hn (ComputableInPolyTime.binary_min_unary' hsize hi)
  refine houter.substOracle decY (inner := inner) ?_ fun O hO b i => ?_
  · have heq : (fun w => OracleComp.interpret ProbOracleComp.query (inner w)) =
        fun w => if encProd encB encNat (decPair.decode w) == w then
          (fun n => n.testBit (min n.size (decPair.decode w).2)) <$>
            OracleComp.interpret ProbOracleComp.query (progB (decPair.decode w).1)
        else pure false := funext fun w => by
      dsimp only [inner]
      split_ifs <;> simp [OracleComp.interpret_map]
    rw [heq]
    exact Probability.IsOraclePPTOn.cond hcond_pt
      ((hcertB.isOraclePPTOn.preprocess
        ((ComputableInPolyTime.fst encB encNat).comp hdec_pt)).map_with htest_pt)
      (ComputableInPolyTime.const false).isOraclePPTOn
  · change OracleComp.interpret (m := Id) (languageOracle O)
      (inner (encProd encB encNat (b, i))) = true ↔ (g b).testBit i = true
    have hgb : OracleComp.interpret (m := Id) (languageOracle O) (progB b) = g b :=
      congrFun (hspecB O hO) b
    dsimp only [inner]
    rw [decPair.decode_enc (b, i)]
    simp only [beq_self_eq_true, ↓reduceIte, OracleComp.interpret_map, hgb]
    change (g b).testBit (min (g b).size i) = true ↔ (g b).testBit i = true
    rcases le_total i (g b).size with hi | hi
    · rw [min_eq_right hi]
    · rw [min_eq_left hi, Nat.testBit_lt_two_pow (Nat.size_le.mp le_rfl),
        Nat.testBit_lt_two_pow (Nat.size_le.mp hi)]

/-- **Transitivity of `CountingTuringReducible`** when the intermediate input encoding has a
polynomial-time total decoder. -/
theorem CountingTuringReducible.trans {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (decB : Decoder encB) {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ}
    (hfg : CountingTuringReducible encA encB f g)
    (hgh : CountingTuringReducible encB encC g h) :
    CountingTuringReducible encA encC f h :=
  hfg.substAnswersBits decB Decoder.nat hgh

end OracleSubstitution

section EncTuring

variable {α α' β γ Y Y' Z W : Type}

/-- **Polynomial-time functional Turing reduction** `f ≤_T^P g` between general encoded functions
`f : α → Y` and `g : β → Z`, realized by a single deterministic polynomial-time oracle program with
access to any bit-graph oracle for the length-delimited encoding `delimCode encZ ∘ g`
[Valiant][Valiant1979], [Goldreich, Sections 1.2.3 and 6.2][Goldreich2008]. -/
@[expose] def EncTuringReducible
    (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (encY : Y ↪ List Bool) (encZ : Z ↪ List Bool)
    (f : α → Y) (g : β → Z) : Prop :=
  PolyTimeOracleProgram encA encY (AnswersBits encB (fun b => delimCode encZ (g b))) (· = f)

/-- A general encoded function `g : β → Z` is `#P`-hard under polynomial-time Turing reductions if
every `f ∈ #P` satisfies `EncTuringReducible encA encB encNat encZ f g` [Valiant][Valiant1979],
[Arora and Barak, Section 17.3][AroraBarak09]. -/
@[expose] def EncCountingHard (encB : β ↪ List Bool) (encZ : Z ↪ List Bool) (g : β → Z) : Prop :=
  ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (f : α → ℕ),
    f ∈ SharpP encA → EncTuringReducible encA encB encNat encZ f g

/-- Any polynomial-time computable function `f : α → Y` trivially Turing-reduces to any `g`. -/
theorem EncTuringReducible.of_computableInPolyTime
    {encA : α ↪ List Bool} (encB : β ↪ List Bool)
    {encY : Y ↪ List Bool} (encZ : Z ↪ List Bool)
    {f : α → Y} (g : β → Z) (hf : ComputableInPolyTime f encA encY) :
    EncTuringReducible encA encB encY encZ f g :=
  PolyTimeOracleProgram.of_polyTime hf fun _ _ => rfl

/-- Precomposition of `EncTuringReducible` with a polynomial-time input map. -/
theorem EncTuringReducible.preprocess
    {encA' : α' ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encY : Y ↪ List Bool} {encZ : Z ↪ List Bool}
    {f : α → Y} {g : β → Z} {h : α' → α}
    (hfg : EncTuringReducible encA encB encY encZ f g)
    (hh : ComputableInPolyTime h encA' encA) :
    EncTuringReducible encA' encB encY encZ (fun a' => f (h a')) g := by
  obtain ⟨prog, hprog, hspec⟩ := hfg
  exact ⟨fun a' => prog (h a'), hprog.preprocess hh, fun A hA =>
    let ⟨f', hf', hfeq⟩ := hspec A hA
    ⟨fun a' => f' (h a'), fun a' => hf' (h a'), hfeq ▸ rfl⟩⟩

/-- Postcomposition of `EncTuringReducible` with a polynomial-time output map. -/
theorem EncTuringReducible.postprocess
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encY : Y ↪ List Bool} {encY' : Y' ↪ List Bool} {encZ : Z ↪ List Bool}
    {f : α → Y} {g : β → Z} {k : Y → Y'}
    (hfg : EncTuringReducible encA encB encY encZ f g)
    (hk : ComputableInPolyTime k encY encY') :
    EncTuringReducible encA encB encY' encZ (fun a => k (f a)) g :=
  hfg.map hk fun _ hf => hf ▸ rfl

/-- **Batch constructor for `EncTuringReducible`**: querying `delimCode encZ (g b)` for each
`b ∈ queries a` up to `bound a + 1` bits, decoding via `decZ`, and combining with a polynomial-time
map `combine` witnesses `f ≤_T^P g`. -/
theorem EncTuringReducible.of_batchEncBits
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encY : Y ↪ List Bool} {encZ : Z ↪ List Bool}
    (decY : Decoder encY) (decZ : Decoder encZ)
    {f : α → Y} {g : β → Z}
    (queries : α → List β) (bound : α → ℕ) (combine : α × List Z → Y)
    (hqueries : ComputableInPolyTime queries encA (encList encB))
    (hbound : ComputableInPolyTime bound encA encUnary)
    (hcombine : ComputableInPolyTime combine (encProd encA (encList encZ)) encY)
    (hsize : ∀ a, ∀ b ∈ queries a, (encZ (g b)).length ≤ bound a)
    (hspec : ∀ a, combine (a, (queries a).map g) = f a) :
    EncTuringReducible encA encB encY encZ f g := by
  let combineNat : α × List ℕ → ℕ := fun p =>
    delimCode encY (combine (p.1, p.2.map (decodeDelim decZ)))
  have hcombineNat : ComputableInPolyTime combineNat (encProd encA (encList encNat)) encNat :=
    (computableInPolyTime_delimCode encY).comp (hcombine.comp
      ((ComputableInPolyTime.fst _ _).prod
        ((ComputableInPolyTime.map (computableInPolyTime_decodeDelim decZ)).comp
          (ComputableInPolyTime.snd _ _))))
  have hnat : EncTuringReducible encA encB encNat encZ (fun a => delimCode encY (f a)) g :=
    PolyTimeOracleProgram.of_batchNatBits queries (fun a => bound a + 1) combineNat
      hqueries (by fun_prop) hcombineNat
      (fun a b hb => (size_delimCode encZ (g b)).trans_le (Nat.add_le_add_right (hsize a b hb) 1))
      fun a => by
        have hmap : ((queries a).map fun b => delimCode encZ (g b)).map (decodeDelim decZ) =
            (queries a).map g := by
          rw [List.map_map]
          exact List.map_congr_left fun b _ => decodeDelim_delimCode decZ (g b)
        simp only [combineNat, hmap, hspec a]
  simpa only [decodeDelim_delimCode decY] using
    hnat.postprocess (computableInPolyTime_decodeDelim decY)

/-- Batch constructor specialized to rational-valued functions `f : α → ℚ` and `g : β → ℚ`,
using `Turing.MultiTapeTM.Decoder.rat`. -/
theorem EncTuringReducible.of_batchRatBits
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → ℚ} {g : β → ℚ}
    (queries : α → List β) (bound : α → ℕ) (combine : α × List ℚ → ℚ)
    (hqueries : ComputableInPolyTime queries encA (encList encB))
    (hbound : ComputableInPolyTime bound encA encUnary)
    (hcombine : ComputableInPolyTime combine (encProd encA (encList encRat)) encRat)
    (hsize : ∀ a, ∀ b ∈ queries a, (encRat (g b)).length ≤ bound a)
    (hspec : ∀ a, combine (a, (queries a).map g) = f a) :
    EncTuringReducible encA encB encRat encRat f g :=
  of_batchEncBits Decoder.rat Decoder.rat queries bound combine hqueries hbound hcombine hsize hspec

/-- **Bounded reflexivity of `EncTuringReducible`**: every `f : α → Y` whose output encoding length
is bounded by a polynomial-time unary function Turing-reduces to itself when `encY` is decodable. -/
theorem EncTuringReducible.refl
    {encA : α ↪ List Bool} {encY : Y ↪ List Bool} (decY : Decoder encY)
    {f : α → Y} (bound : α → ℕ) (hbound : ComputableInPolyTime bound encA encUnary)
    (hsize : ∀ a, (encY (f a)).length ≤ bound a) :
    EncTuringReducible encA encA encY encY f f :=
  of_batchEncBits decY decY (fun a => [a]) bound (fun p => p.2.headD (decY.decode []))
    (by fun_prop) hbound
    ((ComputableInPolyTime.headD (decY.decode [])).comp (ComputableInPolyTime.snd _ _))
    (fun a b hb => by rw [List.mem_singleton.mp hb]; exact hsize a)
    fun _ => rfl

/-- **Transitivity of `EncTuringReducible`**: `f ≤_T^P g` and `g ≤_T^P h` imply `f ≤_T^P h`
whenever `encB` and `encY` admit polynomial-time total decoders. -/
theorem EncTuringReducible.trans
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {encY : Y ↪ List Bool} {encZ : Z ↪ List Bool} {encW : W ↪ List Bool}
    (decB : Decoder encB) (decY : Decoder encY)
    {f : α → Y} {g : β → Z} {h : γ → W}
    (hfg : EncTuringReducible encA encB encY encZ f g)
    (hgh : EncTuringReducible encB encC encZ encW g h) :
    EncTuringReducible encA encC encY encW f h :=
  hfg.substAnswersBits decB decY (hgh.postprocess (computableInPolyTime_delimCode encZ))

/-- Convert `CountingTuringReducible` to `EncTuringReducible` on `ℕ`-valued functions given a
polynomial-time decoder for `encB` and a polynomial-time unary bound on `(g b).size`. -/
theorem encTuringReducible_of_countingTuringReducible
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (decB : Decoder encB)
    {bound : β → ℕ} (hbound : ComputableInPolyTime bound encB encUnary)
    {f : α → ℕ} {g : β → ℕ} (hsize : ∀ b, (g b).size ≤ bound b)
    (hfg : CountingTuringReducible encA encB f g) :
    EncTuringReducible encA encB encNat encNat f g :=
  hfg.substAnswersBits decB Decoder.nat (EncTuringReducible.refl Decoder.nat bound hbound fun b =>
    by simpa only [encNat_apply, ← Nat.size_eq_bits_len] using hsize b)

/-- Convert `EncTuringReducible` to `CountingTuringReducible` on `ℕ`-valued functions given a
polynomial-time decoder for `encB` and a polynomial-time unary bound on `(g b).size`. -/
theorem countingTuringReducible_of_encTuringReducible
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (decB : Decoder encB)
    {bound : β → ℕ} (hbound : ComputableInPolyTime bound encB encUnary)
    {f : α → ℕ} {g : β → ℕ} (hsize : ∀ b, (g b).size ≤ bound b)
    (hfg : EncTuringReducible encA encB encNat encNat f g) :
    CountingTuringReducible encA encB f g := by
  have hg : CountingTuringReducible encB encB (fun b => delimCode encNat (g b)) g :=
    PolyTimeOracleProgram.of_batchNatBits (fun b => [b]) bound
      (fun p => delimCode encNat (p.2.headD 0)) (by fun_prop) hbound
      ((computableInPolyTime_delimCode encNat).comp
        ((ComputableInPolyTime.headD 0).comp (ComputableInPolyTime.snd _ _)))
      (fun b b' hb' => by rw [List.mem_singleton.mp hb']; exact hsize b)
      fun _ => rfl
  exact hfg.substAnswersBits decB Decoder.nat hg

/-- **Equivalence with `CountingTuringReducible`**: for `ℕ`-valued functions whose target `g` has a
decodable domain and a polynomial-time unary bit-length bound, `EncTuringReducible` and
`CountingTuringReducible` coincide. -/
theorem encTuringReducible_iff_countingTuringReducible
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (decB : Decoder encB)
    {bound : β → ℕ} (hbound : ComputableInPolyTime bound encB encUnary)
    {f : α → ℕ} {g : β → ℕ} (hsize : ∀ b, (g b).size ≤ bound b) :
    EncTuringReducible encA encB encNat encNat f g ↔ CountingTuringReducible encA encB f g :=
  ⟨countingTuringReducible_of_encTuringReducible decB hbound hsize,
    encTuringReducible_of_countingTuringReducible decB hbound hsize⟩

/-- Transfer `#P`-hardness forward along an `EncTuringReducible` reduction. -/
theorem EncCountingHard.of_encTuringReducible
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {encZ : Z ↪ List Bool} {encW : W ↪ List Bool}
    (decB : Decoder encB) {g : β → Z} {h : γ → W}
    (hg : EncCountingHard encB encZ g) (hgh : EncTuringReducible encB encC encZ encW g h) :
    EncCountingHard encC encW h := fun _ encA f hf =>
  (hg encA f hf).trans decB Decoder.nat hgh

/-- Every `CountingTuringHard` function with a decodable domain and a polynomial-time unary
bit-length bound is `EncCountingHard`. -/
theorem CountingTuringHard.encCountingHard
    {encB : β ↪ List Bool} (decB : Decoder encB)
    {bound : β → ℕ} (hbound : ComputableInPolyTime bound encB encUnary)
    {g : β → ℕ} (hsize : ∀ b, (g b).size ≤ bound b) (hg : CountingTuringHard encB g) :
    EncCountingHard encB encNat g := fun _ encA f hf =>
  encTuringReducible_of_countingTuringReducible decB hbound hsize (hg encA f hf)

/-- Every parsimoniously `#P`-hard function with a polynomial-time unary bit-length bound is
`EncCountingHard`. -/
theorem SharpPHard.encCountingHard
    {encB : β ↪ List Bool}
    {bound : β → ℕ} (hbound : ComputableInPolyTime bound encB encUnary)
    {g : β → ℕ} (hsize : ∀ b, (g b).size ≤ bound b) (hg : SharpPHard encB g) :
    EncCountingHard encB encNat g := fun _ encA f hf => by
  obtain ⟨r, hr, hfr⟩ := hg encA f hf
  have hgg : EncTuringReducible encB encB encNat encNat g g :=
    EncTuringReducible.refl Decoder.nat bound hbound fun b => by
      simpa only [encNat_apply, ← Nat.size_eq_bits_len] using hsize b
  simpa only [funext hfr] using hgg.preprocess hr

/-- **Oracle elimination from `P`**: if `f ≤_T^P g` and the length-delimited bit graph of `g` is in
`P`, then `f` is computable in polynomial time. -/
theorem EncTuringReducible.computableInPolyTime_of_bitGraph_mem_P
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encY : Y ↪ List Bool} {encZ : Z ↪ List Bool}
    {f : α → Y} {g : β → Z}
    (hfg : EncTuringReducible encA encB encY encZ f g)
    (hP : bitGraph encB (fun b => delimCode encZ (g b)) ∈ P encBits) :
    ComputableInPolyTime f encA encY := by
  obtain ⟨f', hf', rfl⟩ :=
    hfg.exists_computableInPolyTimeWithOracle (answersBits_bitGraph encB _)
  exact hf'.computableInPolyTime hP

/-- **Oracle elimination (`FP` closure)**: if `f ≤_T^P g`, `g` is computable in polynomial time,
and `encB` admits a polynomial-time total decoder, then `f` is computable in polynomial time
[Goldreich, Section 1.2.3][Goldreich2008]. -/
theorem EncTuringReducible.computableInPolyTime_of_decoder
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encY : Y ↪ List Bool} {encZ : Z ↪ List Bool}
    (decB : Decoder encB) {f : α → Y} {g : β → Z}
    (hfg : EncTuringReducible encA encB encY encZ f g)
    (hg : ComputableInPolyTime g encB encZ) :
    ComputableInPolyTime f encA encY :=
  hfg.computableInPolyTime_of_bitGraph_mem_P
    (bitGraph_mem_P decB ((computableInPolyTime_delimCode encZ).comp hg))

end EncTuring

end Cslib.Complexity
