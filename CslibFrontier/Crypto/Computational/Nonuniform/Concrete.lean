/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Nonuniform.RandomToRandom
public import CslibFrontier.Crypto.Computational.Nonuniform.ZeroKnowledge
public import CslibFrontier.Crypto.Game.StageControl
public import CslibFrontier.Crypto.Game.TwoStageControl
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control security bounds and separations for nonuniform advice

This module equips the nonuniform primitives in `CslibFrontier/Crypto/Computational/Nonuniform/`
(`Advice.lean`, `Basic.lean`, `Map.lean`, `RandomToRandom.lean`, and `ZeroKnowledge.lean`) with
finite-control concrete `ControlProfile` and `TwoStageControlWithin` security definitions,
existential finite-control preprocessing overhead lifts (with primitive- and error-independent TM
overhead constants `(t₀, s₀, c₀, d₀)` hoisted outside all ensembles, primitives, and error
surfaces), concrete-to-asymptotic recovery theorems, and concrete separation/sharpness witnesses:

* **Advice & uniform bridges (`WithinAdviceControl`, `IndistinguishableWithAdviceWithin`,
  `NonuniformlyIndistinguishableWithin`):** fixed-overhead finite-control lifts for empty
  advice (`exists_nilAdvice_controlOverhead`), advice-ignoring uniform programs
  (`exists_dropAdvice_controlOverhead`), deterministic postprocessing
  (`exists_withinAdviceControl_map`), and nonuniform parameter postprocessing
  (`exists_withinAdviceControl_map_param`), bidirectional empty-advice uniform bridges, plus
  concrete-to-asymptotic recovery to `ComputationallyIndistinguishable`, `OneWay`,
  `IndistinguishableWithAdvice`, `NonuniformlyIndistinguishable`, `NonuniformOneWay`, and
  `NonuniformPRG`.
* **Random-to-random reductions (`NonuniformRandomToRandomWithin`,
  `NonuniformRandomToRandomTypedWithin`):** concrete finite-control transfers from per-member
  advised random-to-random security to two-stage `TwoStageControlWithin` distinguishers
  (`twoStage_randomToRandom_word_indistinguishableWithin`,
  `twoStage_randomToRandom_typed_indistinguishableWithin`), and full asymptotic recovery of
  `FunctionFamily.NonuniformRandomToRandom.randomToRandom`.
* **Auxiliary-input GMW (`AdvicePRGWithin`):** existential finite-control overhead lemmas
  (`exists_advicePRG_encBits_controlOverhead`, `exists_advicePRG_controlOverhead`) and concrete
  transfers from nonuniform PRG bounds to `AdvicePRGWithin`
  (`advicePRGWithin_encBits_of_nonuniformPRGWithin`,
  `advicePRGWithin_of_nonuniformPRGWithWithin`), plus recovery of `GMW.AdvicePRG` and
  `ZKProof.AuxiliaryInputZeroKnowledge` for `PseudorandomGenerator.zkProofThreeSAT`.
* **Concrete separations & sharpness witnesses:** constant-overhead word distinguishers achieving
  `1 / 2` (`fixedHeadDistinguisher`) and `1 - 2 ^ (-m)` (`adviceEqDistinguisher`) advantage,
  `xorFamily` exact `0`-error random-to-random witness, `flagBadMemberFamily` separating
  empty-index (`idx = []`, error `0`) from single-bit advice (`idx = [true]`, advantage `1 / 2`),
  constant-bit refutations for `AdvicePRGWithin` (`not_advicePRGWithin_cons_false`), and trivial
  inversion breaks for `InversionHardWithAdviceWithin`.

## Main definitions

* `Cslib.Crypto.WithinAdviceControlWith`, `Cslib.Crypto.WithinAdviceControl`: finite-control
  `ControlProfile` admissibility for typed and word-advised programs.
* `Cslib.Crypto.nilAdviceStageBudget`, `Cslib.Crypto.FunctionFamily.polyPrepControlProfile`:
  finite-control stage and profile lifts across fixed polynomial-time input preparation.
* `Cslib.Crypto.IndistinguishableWithAdviceWithin`,
  `Cslib.Crypto.NonuniformlyIndistinguishableWithWithin`,
  `Cslib.Crypto.NonuniformlyIndistinguishableWithin`: concrete fixed-advice and
  bounded-advice-length distinguishing predicates.
* `Cslib.Crypto.InversionHardWithAdviceWithin`, `Cslib.Crypto.NonuniformOneWayWithin`,
  `Cslib.Crypto.NonuniformPRGWithin`: concrete finite-control nonuniform OWF and PRG predicates.
* `Cslib.Crypto.FunctionFamily.NonuniformRandomToRandomWithin`,
  `Cslib.Crypto.FunctionFamily.randomToRandomConcreteError`: concrete per-member random-to-random
  security and two-stage reduction error surface.
* `Cslib.Crypto.AdvicePRGWithin`: finite-control GMW auxiliary-input PRG predicate.
* `Cslib.Crypto.fixedHeadDistinguisher`, `Cslib.Crypto.adviceEqDistinguisher`,
  `Cslib.Crypto.gmwHeadDistinguisher`, `Cslib.Crypto.flagBadMemberFamily`: concrete separation and
  refutation witnesses.

## Main results

* `Cslib.Crypto.nonuniformlyIndistinguishable_of_within`,
  `Cslib.Crypto.nonuniformOneWay_of_controlWithin`,
  `Cslib.Crypto.nonuniformPRG_of_controlWithin`: concrete-to-asymptotic recovery.
* `Cslib.Crypto.FunctionFamily.twoStage_randomToRandom_word_indistinguishableWithin`,
  `Cslib.Crypto.FunctionFamily.randomToRandom_of_nonuniformWithin`: concrete `RandomToRandom`
  transfers and asymptotic recovery.
* `Cslib.Crypto.exists_advicePRG_encBits_controlOverhead`,
  `Cslib.Crypto.exists_advicePRG_controlOverhead`,
  `Cslib.Crypto.advicePRGWithin_encBits_of_nonuniformPRGWithin`,
  `Cslib.Crypto.advicePRG_of_advicePRGWithin`,
  `Cslib.Crypto.auxiliaryInputZK_zkProofThreeSAT_of_advicePRGWithin`: concrete GMW `AdvicePRG`
  lifts and auxiliary-input zero-knowledge recovery.
* `Cslib.Crypto.not_nonuniformlyIndistinguishableWithin_eq_lt`,
  `Cslib.Crypto.not_nonuniformRandomToRandomWithin_flagBadMember`,
  `Cslib.Crypto.not_advicePRGWithin_cons_false`: concrete sharpness and separation barriers.

## References

* [O. Goldreich, *Foundations of Cryptography: Volume 1, Basic Tools*][Goldreich2001],
  Sections 2.2, 3.2, and 4.3–4.4.
* [O. Goldreich, *Foundations of Cryptography (Fragments of a Book)*][Goldreich1998Fragments],
  Definitions 2.2.1, 2.2.6, and 3.3.2.
* [O. Goldreich, S. Micali, A. Wigderson, *Proofs that Yield Nothing but Their Validity or All
  Languages in NP Have Zero-Knowledge Proof Systems*][GoldreichMicaliWigderson1991].
* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Definitions 3.1 and 4.1.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Finite-control advice admissibility, uniform bridges, and postprocessing -/

/-- Finite-control `ControlProfile` admissibility for an advised program with typed advice `γ` under
`encAdvice : γ ↪ List Bool`. -/
@[expose] def WithinAdviceControlWith {γ β : Type} (encAdvice : γ ↪ List Bool)
    (output : β ↪ List Bool) (n : ℕ) (B : ControlProfile)
    (program : (ℕ × γ) × List Bool → ProbComp β) : Prop :=
  WithinControlProfile (encAdvisedInputWith encAdvice) output n B program

/-- Finite-control `ControlProfile` admissibility for an advised program reading word advice
`advice : List Bool` under `encAdvisedInput`. -/
@[expose] def WithinAdviceControl {β : Type} (output : β ↪ List Bool) (n : ℕ)
    (B : ControlProfile) (program : (ℕ × List Bool) × List Bool → ProbComp β) : Prop :=
  WithinAdviceControlWith encBits output n B program

/-- Enlarging tape count, control states, or step schedule preserves `WithinAdviceControlWith`. -/
theorem WithinAdviceControlWith.mono {γ β : Type} {encAdvice : γ ↪ List Bool}
    {output : β ↪ List Bool} {n : ℕ} {B₁ B₂ : ControlProfile}
    {program : (ℕ × γ) × List Bool → ProbComp β}
    (h : WithinAdviceControlWith encAdvice output n B₁ program)
    (ht : B₁.tapes ≤ B₂.tapes) (hs : B₁.states ≤ B₂.states)
    (hp : ∀ m, B₁.profile m ≤ B₂.profile m) :
    WithinAdviceControlWith encAdvice output n B₂ program :=
  ComputesInControlTimeOn.mono h ht hs fun _ => hp _

/-- Zero control states cannot satisfy `WithinAdviceControlWith`. -/
theorem not_withinAdviceControlWith_zero_states {γ β : Type} {encAdvice : γ ↪ List Bool}
    {output : β ↪ List Bool} {n tapes : ℕ} {profile : ℕ → ℕ}
    {program : (ℕ × γ) × List Bool → ProbComp β} :
    ¬ WithinAdviceControlWith encAdvice output n ⟨tapes, 0, profile⟩ program :=
  not_computesInControlTimeOn_zero_states

/-- Every uniform strict-PPT word-advice program admits a fixed `ControlProfile` with
polynomially bounded step profile. -/
theorem exists_withinAdviceControl_of_isPPTOn {β : Type} {output : β ↪ List Bool}
    {program : (ℕ × List Bool) × List Bool → ProbComp β}
    (h : IsPPTOn encAdvisedInput output program) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinAdviceControl output n B program :=
  exists_withinControlProfile_of_isPPTOn h

/-- Stage-1 finite-control budget obtained by lifting profile `B` across input-preparation overhead
`(kGlue, sGlue, c, d)` up to auxiliary input length `auxLen n`. -/
@[expose] noncomputable def nilAdviceStageBudget (kGlue sGlue c d : ℕ) (B : ControlProfile)
    (auxLen : ℕ → ℕ) (n : ℕ) : StageControlBudget where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  steps := (prepareControlProfile kGlue sGlue c d B).profile (2 * (n + auxLen n) + 3)

/-- When `B.profile` and `auxLen` are polynomially bounded, `nilAdviceStageBudget` forms a
`StageControlBudget.IsPolynomial` schedule. -/
theorem isPolynomial_nilAdviceStageBudget {kGlue sGlue c d : ℕ} {B : ControlProfile}
    {auxLen : ℕ → ℕ} (hB : PolynomiallyBounded B.profile) (haux : PolynomiallyBounded auxLen) :
    StageControlBudget.IsPolynomial (nilAdviceStageBudget kGlue sGlue c d B auxLen) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  dsimp only [nilAdviceStageBudget, prepareControlProfile]
  simpa only [Pi.add_apply, Pi.mul_apply] using (polynomiallyBounded_prepareSteps hB).comp
    (((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add haux)).add (.const 3))

/-- Fixed finite-control overhead for running an advised program on empty advice `[]` as a
single-stage uniform program within `WithinControlTimeUpTo`. -/
theorem exists_nilAdvice_controlOverhead :
    ∃ tapes₀ states₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {β : Type} {output : β ↪ List Bool} {auxLen : ℕ → ℕ} {n : ℕ} {B : ControlProfile}
        {adv : (ℕ × List Bool) × List Bool → ProbComp β},
        WithinAdviceControl output n B adv →
        Game.WithinControlTimeUpTo output auxLen n
          (nilAdviceStageBudget tapes₀ states₀ c₀ d₀ B auxLen n)
          (fun k word => adv ((k, []), word)) := by
  have hprep : ComputableInPolyTime (fun x : ℕ × List Bool => ((x.1, ([] : List Bool)), x.2))
      (encProd encUnary encBits) encAdvisedInput := by
    unfold encAdvisedInput encAdvisedInputWith; fun_prop
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hl⟩ := exists_prepare_controlTime hprep
  refine ⟨t₀ + 2, s₀ + compOverheadStates, c₀, d₀, hc₀, hd₀,
    fun {β} {output} {auxLen} {n} {B} {adv} hadv => ?_⟩
  have hl' : WithinControlProfile (encProd encUnary encBits) output n
      (prepareControlProfile (t₀ + 2) (s₀ + compOverheadStates) c₀ d₀ B)
      (fun x => adv ((x.1, []), x.2)) :=
    (hl hadv).mono (by dsimp only [prepareControlProfile]; omega)
      (by dsimp only [prepareControlProfile]; omega) fun _ => le_rfl
  refine ⟨fun x =>
      (prepareControlProfile (t₀ + 2) (s₀ + compOverheadStates) c₀ d₀ B).profile
        (encProd encUnary encBits x).length,
    fun w hw => prepareSteps_mono c₀ d₀ B.profile ?_, hl'⟩
  simp only [length_encProd]
  enc_len

/-- Fixed finite-control overhead for viewing a uniform program `u : ℕ → List Bool → ProbComp β` as
an advised program ignoring its advice. -/
theorem exists_dropAdvice_controlOverhead :
    ∃ tapes₀ states₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {β : Type} {output : β ↪ List Bool} {n : ℕ} {B : ControlProfile}
        {u : ℕ → List Bool → ProbComp β},
        WithinControlProfile (encProd encUnary encBits) output n B (Function.uncurry u) →
        WithinAdviceControl output n (prepareControlProfile tapes₀ states₀ c₀ d₀ B)
          (fun ((k, _), word) => u k word) := by
  have hprep : ComputableInPolyTime
      (fun (x : (ℕ × List Bool) × List Bool) => match x with | ((k, _), word) => (k, word))
      encAdvisedInput (encProd encUnary encBits) := by
    unfold encAdvisedInput encAdvisedInputWith; fun_prop
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hl⟩ := exists_prepare_controlTime hprep
  refine ⟨t₀ + 2, s₀ + compOverheadStates, c₀, d₀, hc₀, hd₀, fun {β} {output} {n} {B} {u} hu => ?_⟩
  unfold WithinAdviceControl WithinAdviceControlWith
  have hl' : WithinControlProfile encAdvisedInput output n
      (prepareControlProfile (t₀ + 2) (s₀ + compOverheadStates) c₀ d₀ B)
      (fun x => (Function.uncurry u) (match x with | ((k, _), word) => (k, word))) :=
    (hl hu).mono (by dsimp only [prepareControlProfile]; omega)
      (by dsimp only [prepareControlProfile]; omega) fun _ => le_rfl
  exact (congrArg (WithinControlProfile encAdvisedInput output n _)
    (by funext ((k, _), word); rfl)).mp hl'

/-! ### 2. Concrete nonuniform indistinguishability, one-wayness, PRGs, and recovery -/

/-- Fixed-advice concrete distinguishing bound against `WithinAdviceControl encBool`. -/
@[expose] def IndistinguishableWithAdviceWithin (advice : ℕ → List Bool)
    (X Y : ℕ → PMF (List Bool)) (ε : ℕ → ControlProfile → ℝ≥0) : Prop :=
  Game.IndistinguishableWithin
    (fun (test : (ℕ × List Bool) × List Bool → ProbComp Bool) n =>
      distinguishingGame (X n) fun word => test ((n, advice n), word))
    (fun (test : (ℕ × List Bool) × List Bool → ProbComp Bool) n =>
      distinguishingGame (Y n) fun word => test ((n, advice n), word))
    (WithinAdviceControl encBool) ε

/-- Bounded-advice-length concrete distinguishing bound against finite-control tests reading typed
advice under `encAdvice`. -/
@[expose] def NonuniformlyIndistinguishableWithWithin {γ : Type} (encAdvice : γ ↪ List Bool)
    (X Y : ℕ → PMF (List Bool)) (ε : ℕ → ℕ → ControlProfile → ℝ≥0) : Prop :=
  ∀ n aLen : ℕ, ∀ B : ControlProfile, ∀ a : γ, (encAdvice a).length ≤ aLen →
    ∀ test : (ℕ × γ) × List Bool → ProbComp Bool,
      WithinAdviceControlWith encAdvice encBool n B test →
      Game.advantage
        (distinguishingGame (X n) fun word => test ((n, a), word))
        (distinguishingGame (Y n) fun word => test ((n, a), word)) ≤ ε n aLen B

/-- Bounded-advice-length concrete distinguishing bound against finite-control tests reading word
advice `a : List Bool` with `a.length ≤ aLen`. -/
@[expose] def NonuniformlyIndistinguishableWithin (X Y : ℕ → PMF (List Bool))
    (ε : ℕ → ℕ → ControlProfile → ℝ≥0) : Prop :=
  NonuniformlyIndistinguishableWithWithin encBits X Y ε

/-- Every ensemble is concretely nonuniformly indistinguishable from itself with `0` error. -/
theorem NonuniformlyIndistinguishableWithin.refl (X : ℕ → PMF (List Bool)) :
    NonuniformlyIndistinguishableWithin X X (fun _ _ _ => 0) := by
  intro _ _ _ _ _ _ _
  simp

/-- Symmetry of `NonuniformlyIndistinguishableWithin`. -/
theorem NonuniformlyIndistinguishableWithin.symm {X Y : ℕ → PMF (List Bool)}
    {ε : ℕ → ℕ → ControlProfile → ℝ≥0}
    (h : NonuniformlyIndistinguishableWithin X Y ε) :
    NonuniformlyIndistinguishableWithin Y X ε := by
  intro n aLen B a ha test htest
  rw [Game.advantage_comm]
  exact h n aLen B a ha test htest

/-- Triangle inequality for `NonuniformlyIndistinguishableWithin`. -/
theorem NonuniformlyIndistinguishableWithin.trans {X Y Z : ℕ → PMF (List Bool)}
    {ε₁ ε₂ : ℕ → ℕ → ControlProfile → ℝ≥0}
    (hXY : NonuniformlyIndistinguishableWithin X Y ε₁)
    (hYZ : NonuniformlyIndistinguishableWithin Y Z ε₂) :
    NonuniformlyIndistinguishableWithin X Z (fun n aLen B => ε₁ n aLen B + ε₂ n aLen B) := by
  intro n aLen B a ha test htest
  exact (Game.advantage_triangle _ _ _).trans
    (add_le_add (hXY n aLen B a ha test htest) (hYZ n aLen B a ha test htest))

/-- Monotonicity of `NonuniformlyIndistinguishableWithin` in the error surface. -/
theorem NonuniformlyIndistinguishableWithin.mono {X Y : ℕ → PMF (List Bool)}
    {ε₁ ε₂ : ℕ → ℕ → ControlProfile → ℝ≥0}
    (h : NonuniformlyIndistinguishableWithin X Y ε₁)
    (hle : ∀ n aLen B, ε₁ n aLen B ≤ ε₂ n aLen B) :
    NonuniformlyIndistinguishableWithin X Y ε₂ := by
  intro n aLen B a ha test htest
  exact (h n aLen B a ha test htest).trans (hle n aLen B)

/-- Specializing `NonuniformlyIndistinguishableWithin` to empty advice recovers concrete uniform
distinguishing security under `WithinControlProfile (encProd encUnary encBits) encBool`, with
existential TM overhead constants `(t₀, s₀, c₀, d₀)` independent of `X`, `Y`, and `ε`. -/
theorem NonuniformlyIndistinguishableWithin.toUniform :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {X Y : ℕ → PMF (List Bool)} {ε : ℕ → ℕ → ControlProfile → ℝ≥0},
        NonuniformlyIndistinguishableWithin X Y ε →
        Game.IndistinguishableWithin
          (fun (D : ℕ → List Bool → ProbComp Bool) n => distinguishingGame (X n) (D n))
          (fun (D : ℕ → List Bool → ProbComp Bool) n => distinguishingGame (Y n) (D n))
          (fun n B (D : ℕ → List Bool → ProbComp Bool) =>
            WithinControlProfile (encProd encUnary encBits) encBool n B (Function.uncurry D))
          (fun n B => ε n 0 (prepareControlProfile t₀ s₀ c₀ d₀ B)) := by
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hdrop⟩ := exists_dropAdvice_controlOverhead
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun {X} {Y} {ε} h n B D hD => ?_⟩
  exact h n 0 (prepareControlProfile t₀ s₀ c₀ d₀ B) [] (by simp) (fun ((k, _), word) => D k word)
    (hdrop hD)

/-- Uniform finite-control security within `WithinControlTimeUpTo` implies empty-advice
`IndistinguishableWithAdviceWithin (fun _ => [])`, with existential TM overhead constants
`(t₀, s₀, c₀, d₀)` independent of `X`, `Y`, `auxLen`, and `ε`. -/
theorem indistinguishableWithAdviceWithin_nil_of_withinControlTimeUpTo :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {X Y : ℕ → PMF (List Bool)} {auxLen : ℕ → ℕ}
        {ε : ℕ → StageControlBudget → ℝ≥0},
        Game.IndistinguishableWithin
          (fun (D : ℕ → List Bool → ProbComp Bool) n => distinguishingGame (X n) (D n))
          (fun (D : ℕ → List Bool → ProbComp Bool) n => distinguishingGame (Y n) (D n))
          (Game.WithinControlTimeUpTo encBool auxLen) ε →
        IndistinguishableWithAdviceWithin (fun _ => []) X Y
          (fun n B => ε n (nilAdviceStageBudget t₀ s₀ c₀ d₀ B auxLen n)) := by
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hnil⟩ := exists_nilAdvice_controlOverhead
  exact ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun {X} {Y} {auxLen} {ε} h n B test htest =>
    h n (nilAdviceStageBudget t₀ s₀ c₀ d₀ B auxLen n)
      (fun k word => test ((k, []), word)) (hnil htest)⟩

/-- Empty-advice `IndistinguishableWithAdviceWithin (fun _ => [])` implies uniform
finite-control distinguishing security under `WithinControlProfile`, with existential TM overhead
constants `(t₀, s₀, c₀, d₀)` independent of `X`, `Y`, and `ε`. -/
theorem indistinguishableWithin_uniform_of_nilAdvice :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {X Y : ℕ → PMF (List Bool)} {ε : ℕ → ControlProfile → ℝ≥0},
        IndistinguishableWithAdviceWithin (fun _ => []) X Y ε →
        Game.IndistinguishableWithin
          (fun (D : ℕ → List Bool → ProbComp Bool) n => distinguishingGame (X n) (D n))
          (fun (D : ℕ → List Bool → ProbComp Bool) n => distinguishingGame (Y n) (D n))
          (fun n B (D : ℕ → List Bool → ProbComp Bool) =>
            WithinControlProfile (encProd encUnary encBits) encBool n B (Function.uncurry D))
          (fun n B => ε n (prepareControlProfile t₀ s₀ c₀ d₀ B)) := by
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hdrop⟩ := exists_dropAdvice_controlOverhead
  exact ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun {X} {Y} {ε} h n B D hD =>
    h n (prepareControlProfile t₀ s₀ c₀ d₀ B) (fun ((k, _), word) => D k word) (hdrop hD)⟩

/-- Empty-advice concrete `IndistinguishableWithAdviceWithin` recovers uniform
`ComputationallyIndistinguishable` when `ε` is negligible for polynomial `ControlProfile`s. -/
theorem indistinguishable_of_withinAdviceControl_nil {X Y : ℕ → PMF (List Bool)}
    {ε : ℕ → ControlProfile → ℝ≥0} (h : IndistinguishableWithAdviceWithin (fun _ => []) X Y ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible (fun n => ε n B)) :
    ComputationallyIndistinguishable X Y := by
  obtain ⟨t₀, s₀, c₀, d₀, _, _, hu⟩ := indistinguishableWithin_uniform_of_nilAdvice
  intro D hD
  obtain ⟨B, hB, hctrl⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg (prepareControlProfile t₀ s₀ c₀ d₀ B)
    (polynomiallyBounded_prepareSteps hB)) fun n => hu h n B D (hctrl n)

/-- Concrete fixed-advice security recovers `IndistinguishableWithAdvice` when `ε` is negligible
for every polynomially bounded `ControlProfile`. -/
theorem indistinguishableWithAdvice_of_within {advice : ℕ → List Bool} {X Y : ℕ → PMF (List Bool)}
    {ε : ℕ → ControlProfile → ℝ≥0} (h : IndistinguishableWithAdviceWithin advice X Y ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible (fun n => ε n B)) :
    IndistinguishableWithAdvice advice X Y := by
  intro test htest
  obtain ⟨B, hB, hctrl⟩ := exists_withinAdviceControl_of_isPPTOn htest
  exact negligible_of_le (hneg B hB) fun n => h n B test (hctrl n)

/-- Concrete bounded-advice security recovers `NonuniformlyIndistinguishable` when `ε n (aLen n) B`
is negligible for all polynomially bounded `aLen` and `B.profile`. -/
theorem nonuniformlyIndistinguishable_of_within {X Y : ℕ → PMF (List Bool)}
    {ε : ℕ → ℕ → ControlProfile → ℝ≥0} (h : NonuniformlyIndistinguishableWithin X Y ε)
    (hneg : ∀ aLen : ℕ → ℕ, PolynomiallyBounded aLen →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile →
        Negligible (fun n => ε n (aLen n) B)) :
    NonuniformlyIndistinguishable X Y := by
  intro advice hadvice test htest
  obtain ⟨B, hB, hctrl⟩ := exists_withinAdviceControl_of_isPPTOn htest
  exact negligible_of_le (hneg (fun n => (advice n).length) hadvice B hB) fun n =>
    h n (advice n).length B (advice n) le_rfl test (hctrl n)

/-- Concrete parameter-independent deterministic postprocessing lift for
`IndistinguishableWithAdviceWithin`. -/
theorem exists_withinAdviceControl_map {f : ℕ → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun (k, word) => f k word)
      (encProd encUnary encBits) encBits) :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {n : ℕ} {B : ControlProfile} {test : (ℕ × List Bool) × List Bool → ProbComp Bool},
        WithinAdviceControl encBool n B test →
        WithinAdviceControl encBool n (prepareControlProfile t₀ s₀ c₀ d₀ B)
          (fun ((k, adv), word) => test ((k, adv), f k word)) := by
  have hprep : ComputableInPolyTime
      (fun (x : (ℕ × List Bool) × List Bool) =>
        match x with | ((k, adv), word) => ((k, adv), f k word))
      encAdvisedInput encAdvisedInput := by
    unfold encAdvisedInput encAdvisedInputWith; fun_prop
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hl⟩ := exists_withinControlProfile_prepare hprep
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun {n} {B} {test} htest => ?_⟩
  exact (congrArg (WithinAdviceControl encBool n (prepareControlProfile t₀ s₀ c₀ d₀ B))
    (by funext ((k, adv), word); rfl)).mp (hl n B test htest)

/-- Concrete parameter-independent deterministic postprocessing transfer for
`NonuniformlyIndistinguishableWithin` preserving the advice-length bound `aLen`, with existential
TM overhead constants `(t₀, s₀, c₀, d₀)` depending only on `(f, hf)`. -/
theorem nonuniformlyIndistinguishableWithin_map {f : ℕ → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun (k, word) => f k word)
      (encProd encUnary encBits) encBits) :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {X Y : ℕ → PMF (List Bool)} {ε : ℕ → ℕ → ControlProfile → ℝ≥0},
        NonuniformlyIndistinguishableWithin X Y ε →
        NonuniformlyIndistinguishableWithin (fun n => (X n).map (f n))
          (fun n => (Y n).map (f n))
          (fun n aLen B => ε n aLen (prepareControlProfile t₀ s₀ c₀ d₀ B)) := by
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hmap⟩ := exists_withinAdviceControl_map hf
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun {X} {Y} {ε} h n aLen B adv hadv test htest => ?_⟩
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
    Function.comp_def] using h n aLen (prepareControlProfile t₀ s₀ c₀ d₀ B) adv hadv
    (fun ((k, adv'), word) => test ((k, adv'), f k word)) (hmap htest)

/-- Concrete deterministic postprocessing transfer for `IndistinguishableWithAdviceWithin`, with
existential TM overhead constants `(t₀, s₀, c₀, d₀)` depending only on `(f, hf)`. -/
theorem indistinguishableWithAdviceWithin_map {f : ℕ → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun (k, word) => f k word)
      (encProd encUnary encBits) encBits) :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {advice : ℕ → List Bool} {X Y : ℕ → PMF (List Bool)}
        {ε : ℕ → ControlProfile → ℝ≥0},
        IndistinguishableWithAdviceWithin advice X Y ε →
        IndistinguishableWithAdviceWithin advice (fun n => (X n).map (f n))
          (fun n => (Y n).map (f n))
          (fun n B => ε n (prepareControlProfile t₀ s₀ c₀ d₀ B)) := by
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hmap⟩ := exists_withinAdviceControl_map hf
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun {advice} {X} {Y} {ε} h n B test htest => ?_⟩
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
    Function.comp_def] using h n (prepareControlProfile t₀ s₀ c₀ d₀ B)
    (fun ((k, adv), word) => test ((k, adv), f k word)) (hmap htest)

/-- Concrete nonuniform-parameter postprocessing lift (concrete analogue of
`IndistinguishableWithAdvice.map_param`). -/
theorem exists_withinAdviceControl_map_param {f : ℕ → List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun (k, p, word) => f k p word)
      (encProd encUnary (encProd encBits encBits)) encBits) :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {n : ℕ} {B : ControlProfile} {test : (ℕ × List Bool) × List Bool → ProbComp Bool},
        WithinAdviceControl encBool n B test →
        WithinAdviceControl encBool n (prepareControlProfile t₀ s₀ c₀ d₀ B)
          (fun ((k, adv), word) => test ((k, dropDelimited adv), f k (undelimit adv) word)) := by
  have hprep : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Bool =>
        ((x.1.1, dropDelimited x.1.2), f x.1.1 (undelimit x.1.2) x.2))
      encAdvisedInput encAdvisedInput := by
    unfold encAdvisedInput encAdvisedInputWith; fun_prop
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hl⟩ := exists_withinControlProfile_prepare hprep
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun {n} {B} {test} htest => ?_⟩
  exact (congrArg (WithinAdviceControl encBool n (prepareControlProfile t₀ s₀ c₀ d₀ B))
    (by funext ((k, adv), word); rfl)).mp (hl n B test htest)

/-- Concrete nonuniform-parameter postprocessing transfer for `NonuniformlyIndistinguishableWithin`,
with existential TM overhead constants `(t₀, s₀, c₀, d₀)` depending only on `(f, hf)`. Encoding
`(param, adv)` bounds the combined advice length by `2 * pLen n + 1 + aLen`. -/
theorem nonuniformlyIndistinguishableWithin_map_param {f : ℕ → List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun (k, p, word) => f k p word)
      (encProd encUnary (encProd encBits encBits)) encBits) :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {X Y : ℕ → PMF (List Bool)} {ε : ℕ → ℕ → ControlProfile → ℝ≥0},
        NonuniformlyIndistinguishableWithin X Y ε →
        ∀ {param : ℕ → List Bool} {pLen : ℕ → ℕ}, (∀ n, (param n).length ≤ pLen n) →
          NonuniformlyIndistinguishableWithin
            (fun n => (X n).map (f n (param n))) (fun n => (Y n).map (f n (param n)))
            (fun n aLen B =>
              ε n (2 * pLen n + 1 + aLen) (prepareControlProfile t₀ s₀ c₀ d₀ B)) := by
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hmap⟩ := exists_withinAdviceControl_map_param hf
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀,
    fun {X} {Y} {ε} h {param} {pLen} hp n aLen B adv hadv test htest => ?_⟩
  have hlen : (encProd encBits encBits (param n, adv)).length ≤ 2 * pLen n + 1 + aLen := by
    have h1 := hp n
    have hadv' : adv.length ≤ aLen := hadv
    have h2 : ∀ l : List Bool, (encBits l).length = l.length := fun _ => rfl
    rw [length_encProd]
    dsimp only
    rw [h2, h2]
    omega
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
    Function.comp_def, undelimit_encProd_encBits, dropDelimited_encProd_encBits] using
    h n (2 * pLen n + 1 + aLen) (prepareControlProfile t₀ s₀ c₀ d₀ B)
      (encProd encBits encBits (param n, adv)) hlen
      (fun ((k, adv'), word) => test ((k, dropDelimited adv'), f k (undelimit adv') word))
      (hmap htest)

/-- Concrete fixed-advice one-way inversion bound against `WithinAdviceControl encBits`, matching
[Goldreich1998Fragments], Definition 2.2.1, p. 29, and Definition 2.2.6, p. 36, with the following
material deviations:
1. It fixes a single advice family `advice` (not a notion of the source on its own; empty advice
   recovers `OneWay` / Definition 2.2.1, while quantifying over all polynomially bounded families
   recovers Definition 2.2.6; an advice family longer than every polynomial extends the inverter's
   clock beyond the source's polynomial bounds).
2. It uses uniform finite-control advised Turing machines (`WithinAdviceControl encBits`) in place
   of polynomial-size circuit families (or uniform PPT algorithms at empty advice).
3. It accepts an arbitrary caller-supplied error surface `ε n B`, matching the asymptotic notion
   only when `ε` is negligible for all polynomially bounded `ControlProfile`s
   (`inversionHardWithAdvice_of_controlWithin`, `oneWay_of_inversionHardWithAdviceWithin_nil`);
   under a cited headline, review checks the advice family and error schedule supplied. -/
@[expose] def InversionHardWithAdviceWithin (f : List Bool → List Bool) (advice : ℕ → List Bool)
    (ε : ℕ → ControlProfile → ℝ≥0) : Prop :=
  Game.SuccWithin
    (fun (adv : (ℕ × List Bool) × List Bool → ProbComp (List Bool)) n =>
      ProbComp.eval (inversionGame f (fun k img => adv ((k, advice k), img)) n))
    (WithinAdviceControl encBits) ε

/-- Concrete bounded-advice one-wayness ([Goldreich1998Fragments], Definition 2.2.6, p. 36):
deterministic polynomial-time evaluation plus finite-control inversion hardness across all advice
lengths `aLen` and profiles `B`. Material deviations from Definition 2.2.6:
1. Uniform finite-control advised Turing machines (`WithinAdviceControl encBits`) reading advice
   words of length at most `aLen` replace families of polynomial-size circuits (recovering
   `NonuniformOneWay` via `nonuniformOneWay_of_controlWithin`).
2. The error surface `ε n aLen B` is caller-supplied and arbitrary, matching Definition 2.2.6 only
   when `ε n (aLen n) B` is negligible for all polynomially bounded `aLen` and `B.profile`; under a
   cited headline, review checks the error schedule `ε` supplied. -/
@[expose] def NonuniformOneWayWithin (f : List Bool → List Bool)
    (ε : ℕ → ℕ → ControlProfile → ℝ≥0) : Prop :=
  ComputableInPolyTime f encBits encBits ∧
    ∀ n aLen : ℕ, ∀ B : ControlProfile, ∀ a : List Bool, a.length ≤ aLen →
      ∀ adversary : (ℕ × List Bool) × List Bool → ProbComp (List Bool),
        WithinAdviceControl encBits n B adversary →
        Game.succProbability (ProbComp.eval
          (inversionGame f (fun k img => adversary ((k, a), img)) n)) ≤ ε n aLen B

/-- Recover `InversionHardWithAdvice` from concrete `InversionHardWithAdviceWithin`. -/
theorem inversionHardWithAdvice_of_controlWithin {f : List Bool → List Bool}
    {advice : ℕ → List Bool} {ε : ℕ → ControlProfile → ℝ≥0}
    (h : InversionHardWithAdviceWithin f advice ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible (fun n => ε n B)) :
    InversionHardWithAdvice f advice := by
  refine InversionHardWithAdvice.of_inversion_negligible fun adversary hadv => ?_
  obtain ⟨B, hB, hctrl⟩ := exists_withinAdviceControl_of_isPPTOn hadv
  exact negligible_of_le (hneg B hB) fun n => h n B adversary (hctrl n)

/-- Recover uniform `OneWay f` from empty-advice `InversionHardWithAdviceWithin`. -/
theorem oneWay_of_inversionHardWithAdviceWithin_nil {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (h : InversionHardWithAdviceWithin f (fun _ => []) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible (fun n => ε n B)) :
    OneWay f := by
  obtain ⟨t₀, s₀, c₀, d₀, _, _, hdrop⟩ := exists_dropAdvice_controlOverhead
  refine .of_inversion_negligible hf fun adversary hadv => ?_
  obtain ⟨B, hB, hctrl⟩ := exists_withinControlProfile_of_isPPTOn hadv
  exact negligible_of_le (hneg (prepareControlProfile t₀ s₀ c₀ d₀ B)
    (polynomiallyBounded_prepareSteps hB)) fun n =>
    h n (prepareControlProfile t₀ s₀ c₀ d₀ B) (fun ((k, _), word) => adversary k word)
      (hdrop (hctrl n))

/-- Recover `NonuniformOneWay` from concrete `NonuniformOneWayWithin`. -/
theorem nonuniformOneWay_of_controlWithin {f : List Bool → List Bool}
    {ε : ℕ → ℕ → ControlProfile → ℝ≥0} (h : NonuniformOneWayWithin f ε)
    (hneg : ∀ aLen : ℕ → ℕ, PolynomiallyBounded aLen →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile →
        Negligible (fun n => ε n (aLen n) B)) :
    NonuniformOneWay f := by
  refine .of_inversion_negligible h.1 fun adversary hadv advice hadvice => ?_
  obtain ⟨B, hB, hctrl⟩ := exists_withinAdviceControl_of_isPPTOn hadv
  exact negligible_of_le (hneg (fun n => (advice n).length) hadvice B hB) fun n =>
    h.2 n (advice n).length B (advice n) le_rfl adversary (hctrl n)

/-- Concrete nonuniform pseudorandom generator security against finite-control advised tests
([Goldreich1998Fragments], Definition 3.3.2, p. 85, and Chapter 3, Exercise 8, p. 121). Material
deviations from the source:
1. Uniform finite-control advised Turing machines (`WithinAdviceControl encBits`) reading advice
   words of length at most `aLen` replace polynomial-size circuit tests (recovering `NonuniformPRG`
   via `nonuniformPRG_of_controlWithin`).
2. The distinguishing bound `ε n aLen B` is caller-supplied and arbitrary, matching Definition 3.3.2
   only when `ε n (aLen n) B` is negligible for all polynomially bounded `aLen` and `B.profile`;
   under a cited headline, review checks the error schedule `ε` supplied. -/
@[expose] def NonuniformPRGWithin (generator : List Bool → List Bool) (length : ℕ → ℕ)
    (ε : ℕ → ℕ → ControlProfile → ℝ≥0) : Prop :=
  ComputableInPolyTime generator encBits encBits ∧
    (∀ word, (generator word).length = length word.length) ∧
    (∀ n, n < length n) ∧
    NonuniformlyIndistinguishableWithin (generatorEnsemble generator)
      (fun n => BitString.uniformList (length n)) ε

/-- Recover asymptotic `NonuniformPRG` from concrete `NonuniformPRGWithin`. -/
theorem nonuniformPRG_of_controlWithin {generator : List Bool → List Bool} {length : ℕ → ℕ}
    {ε : ℕ → ℕ → ControlProfile → ℝ≥0} (h : NonuniformPRGWithin generator length ε)
    (hneg : ∀ aLen : ℕ → ℕ, PolynomiallyBounded aLen →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile →
        Negligible (fun n => ε n (aLen n) B)) :
    NonuniformPRG generator length :=
  ⟨h.1, h.2.1, h.2.2.1, nonuniformlyIndistinguishable_of_within h.2.2.2 hneg⟩

/-! ### 3. Concrete `RandomToRandom` bounds and asymptotic recovery -/

private theorem exists_withinControlProfile_prepare_of_enc {α₀ β₀ : Type}
    {input₀ : α₀ ↪ List Bool} {target₀ : β₀ ↪ List Bool} {prep₀ : α₀ → β₀}
    (hprep : ComputableInPolyTime prep₀ input₀ target₀) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {α β γ : Type} {input : α ↪ List Bool} {target : β ↪ List Bool}
        {output : γ ↪ List Bool} {prep : α → β} (mapIn : α → α₀) (mapOut : β → β₀),
        (∀ a, input a = input₀ (mapIn a)) →
        (∀ b, target b = target₀ (mapOut b)) →
        (∀ a, mapOut (prep a) = prep₀ (mapIn a)) →
        ∀ (n : ℕ) (B : ControlProfile) (program : β → ProbComp γ),
          WithinControlProfile target output n B program →
          WithinControlProfile input output n (prepareControlProfile kGlue sGlue c d B)
            (fun a => program (prep a)) := by
  obtain ⟨t₀, s₀, c, d, hc, hd, k, State, hfin, m, hk, hs, hm⟩ := exists_pure_controlTime hprep
  refine ⟨t₀ + 2, s₀ + compOverheadStates, c, d, hc, hd,
    fun {_ _ _ input target _ prep} mapIn mapOut hin hout hcomm n B program hP => ?_⟩
  have hpure : ComputesInControlTimeOn input target t₀ s₀
      (fun a => gluePoly c d (input a).length) (fun a => pure (prep a)) :=
    ⟨k, State, hfin, m, hk, hs, fun a => by
      have ha := hm (mapIn a)
      simp only [ProbComp.eval_pure, PMF.pure_map] at ha ⊢
      rwa [hin a, hout (prep a), hcomm a]⟩
  refine ((hpure.bind hP fun a b hb => ?_).congr fun a => by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]).mono
    (Nat.add_assoc B.tapes t₀ 2).le
    (by
      dsimp only [prepareControlProfile]
      omega) (fun _ => le_rfl)
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
  rw [hb]
  exact le_stepEnvelope B.profile
    (hpure.length_le a (by rw [ProbComp.eval_pure, PMF.mem_support_pure_iff]))

namespace FunctionFamily

variable {Index : Type}

/-- Concrete per-member random-to-random security ([GhoshalZhouShiPeng2025], Definition 4.1, printed
p. 11 (PDF p. 14), with Definition 3.1, printed pp. 8–9 (PDF pp. 11–12)) against finite-control
tests reading typed advice `adv : σ` under `encσ : σ ↪ List Bool`. Material deviations:
1. Uniform finite-control advised Turing machines (`WithinAdviceControlWith encσ encBool`) reading
   typed advice `(encσ adv).length ≤ advLen` and index bound `(encIndex idx).length ≤ idxLen`
   replace non-uniform PPT distinguishers, with the test's step budget clocking the entire input
   including `n`, advice, and sample (inherited from `NonuniformRandomToRandom`, stronger than
   `poly(n)` on superpolynomial samples).
2. Both `δ : ℕ → ℝ≥0` and `err : ℕ → ℕ → ℕ → ControlProfile → ℝ≥0` are arbitrary caller-supplied
   functions checked against the absolute two-world advantage at every `n` (where Definition 4.1
   uses `δ ∈ [0, 1)` and Definition 3.1 bounds the one-sided difference); under a cited headline,
   review checks `δ` and `err`.
3. Inherited from `FunctionFamily.NonuniformRandomToRandom`: members may be randomized, need not
   preserve `outLen` (`FunctionFamily.PreservesLength` is separate), and `F` need not be efficient
   (`FunctionFamily.IsPPT` is separate). -/
@[expose] def NonuniformRandomToRandomTypedWithin (encIndex : Index ↪ List Bool)
    (F : FunctionFamily Index) (outLen : ℕ → ℕ) (δ : ℕ → ℝ≥0) {σ : Type}
    (encσ : σ ↪ List Bool) (err : ℕ → ℕ → ℕ → ControlProfile → ℝ≥0) : Prop :=
  ∀ n idxLen advLen : ℕ, ∀ B : ControlProfile, ∀ idx : Index,
    (encIndex idx).length ≤ idxLen → ∀ adv : σ, (encσ adv).length ≤ advLen →
      ∀ test : (ℕ × σ) × List Bool → ProbComp Bool,
        WithinAdviceControlWith encσ encBool n B test →
        Game.advantage
          (distinguishingGame
            (ProbComp.eval (BitString.sampleList (outLen n) >>= F.apply n idx))
            fun y => test ((n, adv), y))
          (distinguishingGame (BitString.uniformList (outLen n))
            fun y => test ((n, adv), y)) ≤ δ n + err n idxLen advLen B

/-- Concrete per-member random-to-random security ([GhoshalZhouShiPeng2025], Definition 4.1, printed
p. 11 (PDF p. 14), with Definition 3.1, printed pp. 8–9 (PDF pp. 11–12)) against finite-control
tests reading word advice `adv` with `adv.length ≤ advLen` and index encodings with
`(encIndex idx).length ≤ idxLen`. This is `NonuniformRandomToRandomTypedWithin` at `encσ = encBits`
and carries the same deviations: finite-control word-advice Turing machines with whole-input clock
instead of non-uniform PPT distinguishers, arbitrary caller-supplied `err` and `δ` against absolute
advantage at every `n`, and possibly randomized non-length-preserving members without
`FunctionFamily.IsPPT`. -/
@[expose] def NonuniformRandomToRandomWithin (encIndex : Index ↪ List Bool)
    (F : FunctionFamily Index) (outLen : ℕ → ℕ) (δ : ℕ → ℝ≥0)
    (err : ℕ → ℕ → ℕ → ControlProfile → ℝ≥0) : Prop :=
  NonuniformRandomToRandomTypedWithin encIndex F outLen δ encBits err

/-- Concrete polynomial-in-input-length `ControlProfile` obtained from `budget : PolyControlBudget`
after deterministic input preparation `(t₀, s₀, c₀, d₀)`. -/
@[expose] noncomputable def polyPrepControlProfile (t₀ s₀ c₀ d₀ : ℕ) (budget : PolyControlBudget) :
    ControlProfile :=
  prepareControlProfile t₀ s₀ c₀ d₀ ⟨budget.tapes, budget.states, budget.eval⟩

/-- Concrete two-stage random-to-random error surface combining `δ n`, per-member advised error at
stage-1 step bound `budget.choose.steps` and prepared stage-2 profile
`polyPrepControlProfile t₀ s₀ c₀ d₀ budget.guess`, and the mixing slack `2⁻ⁿ`. -/
@[expose] noncomputable def randomToRandomConcreteError (δ : ℕ → ℝ≥0)
    (err : ℕ → ℕ → ℕ → ControlProfile → ℝ≥0) (t₀ s₀ c₀ d₀ : ℕ) (n : ℕ)
    (budget : TwoStageControlBudget) : ℝ≥0 :=
  δ n + err n budget.choose.steps budget.choose.steps
    (polyPrepControlProfile t₀ s₀ c₀ d₀ budget.guess) + ((2 : ℝ≥0) ^ n)⁻¹

private theorem twoStage_choose_support_lengths {σ : Type} {encIndex : Index ↪ List Bool}
    {encσ : σ ↪ List Bool} {A : ℕ → TwoStage Unit Index (List Bool) Bool σ}
    {n : ℕ} {b : StageControlBudget}
    (hc₁ : StageControlWithin encUnit (encProd encIndex encσ) (fun _ _ => True) n b
      (fun k i => (A k).choose i))
    {p : Index × σ} (hp : p ∈ (ProbComp.eval ((A n).choose ())).support) :
    (encIndex p.1).length ≤ b.steps ∧ (encσ p.2).length ≤ b.steps := by
  obtain ⟨T₀, hT₀, hctrl⟩ := hc₁
  have hle := (hctrl.length_le (n, ()) hp).trans (hT₀ () trivial)
  have hpair := length_encProd encIndex encσ p
  omega

/-- Existential finite-control overhead for re-associating a stage-2 typed-advice guess procedure
from `encProd encUnary (encProd encσ encBits)` to `encAdvisedInputWith encσ`. The TM overhead
constants `(t₀, s₀, c₀, d₀)` are independent of the state type `σ`, encoding `encσ`, `Index`,
`n`, `guess`, and `A`. -/
theorem exists_twoStage_guess_prepOverhead :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {σ : Type} (encσ : σ ↪ List Bool) {Index : Type} (n : ℕ) (guess : PolyControlBudget)
        (A : ℕ → TwoStage Unit Index (List Bool) Bool σ),
        (∃ T₂ : ℕ × σ × List Bool → ℕ,
          (∀ x, T₂ x ≤ guess.eval (encProd encUnary (encProd encσ encBits) x).length) ∧
          ComputesInControlTimeOn (encProd encUnary (encProd encσ encBits)) encBool
            guess.tapes guess.states T₂ (fun ⟨k, s, y⟩ => (A k).guess s y)) →
        WithinAdviceControlWith encσ encBool n (polyPrepControlProfile t₀ s₀ c₀ d₀ guess)
          (fun ((k, s), y) => (A k).guess s y) := by
  have hprep : ComputableInPolyTime
      (fun (x : (ℕ × List Bool) × List Bool) => match x with | ((k, s), y) => (k, s, y))
      encAdvisedInput (encProd encUnary (encProd encBits encBits)) := by
    unfold encAdvisedInput encAdvisedInputWith
    fun_prop
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hl⟩ := exists_withinControlProfile_prepare_of_enc hprep
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun {σ} encσ {_} n guess A ⟨T₂, hT₂, hcomp⟩ => ?_⟩
  have hl' := hl (input := encAdvisedInputWith encσ)
    (target := encProd encUnary (encProd encσ encBits)) (prep := fun ((k, s), y) => (k, s, y))
    (fun ((k, s), y) => ((k, encσ s), y)) (fun (k, s, y) => (k, encσ s, y))
    (fun ((k, s), y) => by simp only [encAdvisedInput, encAdvisedInputWith, encProd_apply,
      encBits_apply])
    (fun (k, s, y) => by simp only [encProd_apply, encBits_apply])
    (fun ((k, s), y) => rfl)
    n ⟨guess.tapes, guess.states, guess.eval⟩ (fun ⟨k, s, y⟩ => (A k).guess s y)
    (hcomp.mono le_rfl le_rfl fun x => hT₂ x)
  exact (congrArg (WithinAdviceControlWith encσ encBool n _)
    (funext fun ⟨⟨_, _⟩, _⟩ => rfl)).mp hl'

/-- Concrete finite-control reduction from `TwoStageControlWithin` (arbitrary typed state `σ`) to
typed-advice `NonuniformRandomToRandomTypedWithin`, with existential TM overhead constants
`(t₀, s₀, c₀, d₀)` independent of `σ`, `encσ`, `Index`, `encIndex`, `F`, `outLen`, `δ`, and
`err`. -/
theorem twoStage_randomToRandom_typed_indistinguishableWithin :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {σ : Type} (encσ : σ ↪ List Bool) {Index : Type} {encIndex : Index ↪ List Bool}
        {F : FunctionFamily Index} {outLen : ℕ → ℕ} {δ : ℕ → ℝ≥0}
        {err : ℕ → ℕ → ℕ → ControlProfile → ℝ≥0},
        F.NonuniformRandomToRandomTypedWithin encIndex outLen δ encσ err →
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval (F.randomToRandomRealGame outLen A n))
          (fun A n => ProbComp.eval (randomToRandomIdealGame outLen A n))
          (TwoStageControlWithin encUnit encIndex encBits encBool encσ)
          (randomToRandomConcreteError δ err t₀ s₀ c₀ d₀) := by
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hguess⟩ := exists_twoStage_guess_prepOverhead
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀,
    fun {_} encσ {_} {_} {F} {outLen} {δ} {err} h n budget A ⟨hc₁, h₂⟩ => ?_⟩
  obtain ⟨p, hp, hmix⟩ :=
    F.exists_mem_support_randomToRandom_advantage_le outLen A n (ε := ((2 : ℝ≥0) ^ n)⁻¹)
      (by positivity)
  obtain ⟨hidx, hadv⟩ := twoStage_choose_support_lengths hc₁ hp
  exact hmix.trans (add_le_add
    (h n budget.choose.steps budget.choose.steps
      (polyPrepControlProfile t₀ s₀ c₀ d₀ budget.guess) p.1 hidx p.2 hadv
      (fun ((k, s), y) => (A k).guess s y) (hguess encσ n budget.guess A h₂))
    le_rfl)

/-- Concrete finite-control reduction from `TwoStageControlWithin` (word state `σ = List Bool`) to
word-advice `NonuniformRandomToRandomWithin`, with existential TM overhead constants
`(t₀, s₀, c₀, d₀)` independent of `Index`, `encIndex`, `F`, `outLen`, `δ`, and `err`. -/
theorem twoStage_randomToRandom_word_indistinguishableWithin :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {Index : Type} {encIndex : Index ↪ List Bool}
        {F : FunctionFamily Index} {outLen : ℕ → ℕ} {δ : ℕ → ℝ≥0}
        {err : ℕ → ℕ → ℕ → ControlProfile → ℝ≥0},
        F.NonuniformRandomToRandomWithin encIndex outLen δ err →
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval (F.randomToRandomRealGame outLen A n))
          (fun A n => ProbComp.eval (randomToRandomIdealGame outLen A n))
          (TwoStageControlWithin encUnit encIndex encBits encBool encBits)
          (randomToRandomConcreteError δ err t₀ s₀ c₀ d₀) :=
  let ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, h⟩ := twoStage_randomToRandom_typed_indistinguishableWithin
  ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun hF => h encBits hF⟩

/-- Recover asymptotic `NonuniformRandomToRandom` from concrete `NonuniformRandomToRandomWithin`
when `err n (idxLen n) (advLen n) B` is negligible along polynomially bounded length schedules and
profiles. -/
theorem nonuniformRandomToRandom_of_within {encIndex : Index ↪ List Bool}
    {F : FunctionFamily Index} {outLen : ℕ → ℕ} {δ : ℕ → ℝ≥0}
    {err : ℕ → ℕ → ℕ → ControlProfile → ℝ≥0}
    (h : F.NonuniformRandomToRandomWithin encIndex outLen δ err)
    (hneg : ∀ idxLen advLen : ℕ → ℕ, PolynomiallyBounded idxLen → PolynomiallyBounded advLen →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile →
        Negligible (fun n => err n (idxLen n) (advLen n) B)) :
    F.NonuniformRandomToRandom encIndex outLen δ := by
  intro member hmember advice hadvice test htest
  obtain ⟨B, hB, hctrl⟩ := exists_withinAdviceControl_of_isPPTOn htest
  refine ⟨fun n => err n (encIndex (member n)).length (advice n).length B,
    hneg _ _ hmember hadvice B hB, fun n => ?_⟩
  exact h n _ _ B (member n) le_rfl (advice n) le_rfl test (hctrl n)

/-- Full concrete-to-asymptotic recovery of `FunctionFamily.RandomToRandom` from concrete
`NonuniformRandomToRandomWithin`. -/
theorem randomToRandom_of_nonuniformWithin {encIndex : Index ↪ List Bool}
    {F : FunctionFamily Index} {outLen : ℕ → ℕ} {δ : ℕ → ℝ≥0}
    {err : ℕ → ℕ → ℕ → ControlProfile → ℝ≥0}
    (h : F.NonuniformRandomToRandomWithin encIndex outLen δ err)
    (hneg : ∀ idxLen advLen : ℕ → ℕ, PolynomiallyBounded idxLen → PolynomiallyBounded advLen →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile →
        Negligible (fun n => err n (idxLen n) (advLen n) B)) :
    F.RandomToRandom encIndex outLen δ :=
  (nonuniformRandomToRandom_of_within h hneg).randomToRandom

end FunctionFamily

/-! ### 4. Concrete `GMW.AdvicePRG` and auxiliary-input zero knowledge -/

/-- Finite-control concrete analogue of `GMW.AdvicePRG` (novel to this library; implied by
`NonuniformPRGWithin` via `advicePRGWithin_encBits_of_nonuniformPRGWithin` and
`advicePRGWithin_of_nonuniformPRGWithWithin`, and recovering `GMW.AdvicePRG` via
`advicePRG_of_advicePRGWithin`): every finite-control test reading `(n, a, w, z)` and challenge
`ch` has distinguishing advantage at most `err n aLen wLen zLen B` when `(enc a).length ≤ aLen`,
`w.length ≤ wLen`, and `z.length ≤ zLen`. -/
@[expose] def AdvicePRGWithin {α : Type} (enc : α ↪ List Bool) (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℕ → ControlProfile → ℝ≥0) : Prop :=
  ComputableInPolyTime generator encBits encBits ∧
    (∀ s, (generator s).length = length s.length) ∧
    ∀ n aLen wLen zLen : ℕ, ∀ B : ControlProfile, ∀ a : α, (enc a).length ≤ aLen →
      ∀ w z : List Bool, w.length ≤ wLen → z.length ≤ zLen →
        ∀ test : (ℕ × (α × (List Bool × List Bool))) × List Bool → ProbComp Bool,
          WithinControlProfile (encProd (encInstanceWitnessAuxInput enc) encBits) encBool n B
            test →
          Game.advantage
            (ProbComp.eval ((generator <$> BitString.sampleList (n + 7)) >>=
              fun challenge => test ((n, a, w, z), challenge)))
            (ProbComp.eval (BitString.sampleList (length (n + 7)) >>=
              fun challenge => test ((n, a, w, z), challenge))) ≤
            err n aLen wLen zLen B

/-- Existential finite-control overhead for unpacking a delimited `(a, w, z)` triple from word
advice and shifting the security parameter by `7` in `AdvicePRGWithin encBits`. The TM overhead
constants `(t₀, s₀, c₀, d₀)` depend only on the fixed preparation Turing machine. -/
theorem exists_advicePRG_encBits_controlOverhead :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ (n : ℕ) (B : ControlProfile)
        (test : (ℕ × (List Bool × (List Bool × List Bool))) × List Bool → ProbComp Bool),
        WithinControlProfile (encProd (encInstanceWitnessAuxInput encBits) encBits) encBool n B
          test →
        WithinAdviceControl encBool (n + 7) (prepareControlProfile t₀ s₀ c₀ d₀ B)
          (fun ((k, adv), ch) =>
            test ((k - 7,
              (undelimit adv,
                (undelimit (dropDelimited adv),
                  dropDelimited (dropDelimited adv)))),
              ch)) := by
  have hprep : ComputableInPolyTime
      (fun (x : (ℕ × List Bool) × List Bool) =>
        match x with
        | ((k, adv), ch) =>
          ((k - 7,
            (undelimit adv,
              (undelimit (dropDelimited adv), dropDelimited (dropDelimited adv)))),
            ch))
      encAdvisedInput (encProd (encInstanceWitnessAuxInput encBits) encBits) := by
    unfold encAdvisedInput encAdvisedInputWith encInstanceWitnessAuxInput
    fun_prop
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hl⟩ := exists_withinControlProfile_prepare hprep
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun n B test htest => ?_⟩
  exact (congrArg (WithinAdviceControl encBool (n + 7) (prepareControlProfile t₀ s₀ c₀ d₀ B))
    (by funext ((k, adv), ch); rfl)).mp (hl (n + 7) B test htest)

/-- Concrete finite-control lift from word-advice `NonuniformPRGWithin` to
`AdvicePRGWithin encBits`, incurring existential TM preparation overhead `(t₀, s₀, c₀, d₀)`
independent of `generator`, `length`, and `ε`. -/
theorem advicePRGWithin_encBits_of_nonuniformPRGWithin :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {generator : List Bool → List Bool} {length : ℕ → ℕ}
        {ε : ℕ → ℕ → ControlProfile → ℝ≥0},
        NonuniformPRGWithin generator length ε →
        AdvicePRGWithin encBits generator length
          (fun n aLen wLen zLen B =>
            ε (n + 7) (2 * aLen + 2 * wLen + zLen + 2)
              (prepareControlProfile t₀ s₀ c₀ d₀ B)) := by
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hshift⟩ := exists_advicePRG_encBits_controlOverhead
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀,
    fun {generator} {length} {ε} h => ⟨h.1, h.2.1,
      fun n aLen wLen zLen B a ha w z hw hz test htest => ?_⟩⟩
  let encAdv := encProd encBits (encProd encBits encBits)
  let triple := encAdv (a, w, z)
  have htriple : triple.length ≤ 2 * aLen + 2 * wLen + zLen + 2 := by
    have h2 : ∀ l : List Bool, (encBits l).length = l.length := fun _ => rfl
    have ha' : a.length ≤ aLen := ha
    dsimp only [triple, encAdv]
    rw [length_encProd, length_encProd]
    dsimp only
    rw [h2, h2, h2]
    omega
  have hbound := h.2.2.2 (n + 7) (2 * aLen + 2 * wLen + zLen + 2)
    (prepareControlProfile t₀ s₀ c₀ d₀ B) triple htriple _ (hshift n B test htest)
  have h1 : undelimit triple = a := undelimit_encProd_encBits _ a (w, z)
  have h2 : dropDelimited triple = encProd encBits encBits (w, z) :=
    dropDelimited_encProd encBits (encProd encBits encBits) a (w, z)
  have h3 : undelimit (dropDelimited triple) = w := by rw [h2, undelimit_encProd_encBits]
  have h4 : dropDelimited (dropDelimited triple) = z := by rw [h2, dropDelimited_encProd_encBits]
  simpa only [Nat.add_sub_cancel, h1, h3, h4, eval_bind_eq_distinguishingGame, ProbComp.eval_map,
    BitString.eval_sampleList, generatorEnsemble] using hbound

/-- Existential finite-control overhead for shifting the security parameter by `7` from typed
triple advice `encProd enc (encProd encBits encBits)` to `AdvicePRGWithin enc`. The TM overhead
constants `(t₀, s₀, c₀, d₀)` are independent of the instance type `α` and encoding `enc`. -/
theorem exists_advicePRG_controlOverhead :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {α : Type} (enc : α ↪ List Bool) (n : ℕ) (B : ControlProfile)
        (test : (ℕ × (α × (List Bool × List Bool))) × List Bool → ProbComp Bool),
        WithinControlProfile (encProd (encInstanceWitnessAuxInput enc) encBits) encBool n B
          test →
        WithinAdviceControlWith (encProd enc (encProd encBits encBits)) encBool (n + 7)
          (prepareControlProfile t₀ s₀ c₀ d₀ B)
          (fun ((k, triple), ch) => test ((k - 7, triple), ch)) := by
  let encAdv₀ := encProd encBits (encProd encBits encBits)
  have hprep : ComputableInPolyTime
      (fun (x : (ℕ × (List Bool × (List Bool × List Bool))) × List Bool) =>
        match x with | ((k, triple), ch) => ((k - 7, triple), ch))
      (encAdvisedInputWith encAdv₀) (encProd (encInstanceWitnessAuxInput encBits) encBits) := by
    unfold encAdvisedInputWith encInstanceWitnessAuxInput encAdv₀
    fun_prop
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hl⟩ := exists_withinControlProfile_prepare_of_enc hprep
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun {α} enc n B test htest => ?_⟩
  let mapIn : (ℕ × (α × (List Bool × List Bool))) × List Bool →
      (ℕ × (List Bool × (List Bool × List Bool))) × List Bool :=
    fun ((k, a, wz), ch) => ((k, enc a, wz), ch)
  have hl' := hl (input := encAdvisedInputWith (encProd enc (encProd encBits encBits)))
    (target := encProd (encInstanceWitnessAuxInput enc) encBits)
    (prep := fun ((k, triple), ch) => ((k - 7, triple), ch)) mapIn mapIn
    (fun ((k, a, wz), ch) => by
      simp only [encAdvisedInputWith, encAdv₀, mapIn, encProd_apply, encBits_apply])
    (fun ((k, a, wz), ch) => by
      simp only [encInstanceWitnessAuxInput, mapIn, encProd_apply, encBits_apply])
    (fun ((k, a, wz), ch) => rfl)
    (n + 7) B test htest
  exact (congrArg
    (WithinAdviceControlWith (encProd enc (encProd encBits encBits)) encBool (n + 7)
      (prepareControlProfile t₀ s₀ c₀ d₀ B))
    (funext fun ⟨⟨_, _⟩, _⟩ => rfl)).mp hl'

/-- Concrete finite-control lift from typed-advice `NonuniformlyIndistinguishableWithWithin` to
`AdvicePRGWithin enc` for an arbitrary instance encoding `enc`, incurring existential TM
preparation overhead `(t₀, s₀, c₀, d₀)` independent of `α`, `enc`, `generator`, `length`, and
`ε`. -/
theorem advicePRGWithin_of_nonuniformPRGWithWithin :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {α : Type} (enc : α ↪ List Bool) {generator : List Bool → List Bool} {length : ℕ → ℕ}
        {ε : ℕ → ℕ → ControlProfile → ℝ≥0},
        ComputableInPolyTime generator encBits encBits →
        (∀ s, (generator s).length = length s.length) →
        NonuniformlyIndistinguishableWithWithin (encProd enc (encProd encBits encBits))
          (generatorEnsemble generator) (fun n => BitString.uniformList (length n)) ε →
        AdvicePRGWithin enc generator length
          (fun n aLen wLen zLen B =>
            ε (n + 7) (2 * aLen + 2 * wLen + zLen + 2)
              (prepareControlProfile t₀ s₀ c₀ d₀ B)) := by
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hshift⟩ := exists_advicePRG_controlOverhead
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀,
    fun {_} enc {generator} {length} {ε} hg hlen hind => ⟨hg, hlen,
      fun n aLen wLen zLen B a ha w z hw hz test htest => ?_⟩⟩
  let encAdv := encProd enc (encProd encBits encBits)
  have htriple : (encAdv (a, w, z)).length ≤ 2 * aLen + 2 * wLen + zLen + 2 := by
    have h2 : ∀ l : List Bool, (encBits l).length = l.length := fun _ => rfl
    dsimp only [encAdv]
    rw [length_encProd, length_encProd]
    dsimp only
    rw [h2, h2]
    omega
  have hbound := hind (n + 7) (2 * aLen + 2 * wLen + zLen + 2)
    (prepareControlProfile t₀ s₀ c₀ d₀ B) (a, w, z) htriple _ (hshift enc n B test htest)
  dsimp only at hbound
  rw [Nat.add_sub_cancel] at hbound
  simpa only [eval_bind_eq_distinguishingGame, ProbComp.eval_map,
    BitString.eval_sampleList, generatorEnsemble] using hbound

/-- Recover asymptotic `GMW.AdvicePRG` from concrete `AdvicePRGWithin` when `err` is negligible
along polynomially bounded length schedules and profiles. -/
theorem advicePRG_of_advicePRGWithin {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    {err : ℕ → ℕ → ℕ → ℕ → ControlProfile → ℝ≥0}
    (h : AdvicePRGWithin enc generator length err)
    (hneg : ∀ aLen wLen zLen : ℕ → ℕ,
      PolynomiallyBounded aLen → PolynomiallyBounded wLen → PolynomiallyBounded zLen →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile →
        Negligible (fun n => err n (aLen n) (wLen n) (zLen n) B)) :
    GMW.AdvicePRG enc generator length := by
  refine ⟨h.1, h.2.1, fun test htest a w z ha hw hz => ?_⟩
  obtain ⟨B, hB, hctrl⟩ := exists_withinControlProfile_of_isPPTOn htest
  exact negligible_of_le
    (hneg (fun n => (enc (a n)).length) (fun n => (w n).length) (fun n => (z n).length)
      ha hw hz B hB)
    fun n => h.2.2 n (enc (a n)).length (w n).length (z n).length B
      (a n) le_rfl (w n) (z n) le_rfl le_rfl test (hctrl n)

/-- A concrete-to-asymptotic step toward the Goldreich–Micali–Wigderson theorem, not that theorem:
it rests on concrete `AdvicePRGWithin`, novel to this library, and recovers
`ZKProof.AuxiliaryInputZeroKnowledge` and `(1 / 3) ^ (n + 1)` soundness for
`PseudorandomGenerator.zkProofThreeSAT`. -/
theorem auxiliaryInputZK_zkProofThreeSAT_of_advicePRGWithin
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    {err : ℕ → ℕ → ℕ → ℕ → ControlProfile → ℝ≥0}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (hAdv : AdvicePRGWithin Complexity.encCNF generator length err)
    (hneg : ∀ aLen wLen zLen : ℕ → ℕ,
      PolynomiallyBounded aLen → PolynomiallyBounded wLen → PolynomiallyBounded zLen →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile →
        Negligible (fun n => err n (aLen n) (wLen n) (zLen n) B)) :
    (hG.zkProofThreeSAT hstretch).NegligibleSoundness ∧
      (hG.zkProofThreeSAT hstretch).AuxiliaryInputZeroKnowledge :=
  ⟨hG.negligibleSoundness_zkProofThreeSAT hstretch,
   hG.auxiliaryInputZeroKnowledge_zkProofThreeSAT_of_advicePRG hstretch
     (advicePRG_of_advicePRGWithin hAdv hneg)⟩

/-! ### 5. Concrete separation, sharpness, and refutation witnesses -/

/-- Constant-overhead word distinguisher returning the challenge's head bit. -/
@[expose] def fixedHeadDistinguisher : (ℕ × List Bool) × List Bool → ProbComp Bool :=
  fun input => pure (input.2.headD false)

/-- `fixedHeadDistinguisher` is uniform strict PPT on `encAdvisedInput`. -/
theorem isPPTOn_fixedHeadDistinguisher :
    IsPPTOn encAdvisedInput encBool fixedHeadDistinguisher := by
  unfold fixedHeadDistinguisher encAdvisedInput encAdvisedInputWith
  realize_ppt

/-- `fixedHeadDistinguisher` satisfies `WithinAdviceControl encBool` with a fixed polynomially
bounded `ControlProfile`. -/
theorem exists_withinAdviceControl_fixedHeadDistinguisher :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinAdviceControl encBool n B fixedHeadDistinguisher :=
  exists_withinAdviceControl_of_isPPTOn isPPTOn_fixedHeadDistinguisher

/-- `fixedHeadDistinguisher` achieves exact advantage `1 / 2` between `PMF.pure target` and
`BitString.uniformList m` whenever `1 ≤ m`. -/
theorem advantage_fixedHeadDistinguisher_pure_uniformList (target adv : List Bool) {n m : ℕ}
    (hm : 1 ≤ m) :
    Game.advantage
      (distinguishingGame (PMF.pure target) fun w => fixedHeadDistinguisher ((n, adv), w))
      (distinguishingGame (BitString.uniformList m)
        fun w => fixedHeadDistinguisher ((n, adv), w)) = 1 / 2 := by
  have hreal : distinguishingGame (PMF.pure target)
      (fun w => fixedHeadDistinguisher ((n, adv), w)) = PMF.pure (target.headD false) := by
    simp [fixedHeadDistinguisher, distinguishingGame_eq_bind]
  have hideal : distinguishingGame (BitString.uniformList m)
      (fun w => fixedHeadDistinguisher ((n, adv), w)) = PMF.uniformOfFintype Bool := by
    rw [show m = (m - 1) + 1 by omega, BitString.uniformList_succ]
    simp [fixedHeadDistinguisher, distinguishingGame_eq_bind, PMF.bind_map, Function.comp_def]
  rw [← NNReal.coe_inj, Game.coe_advantage, hreal, hideal]
  cases target.headD false <;> norm_num [Game.succProbability, ENNReal.toNNReal_ofNat]

/-- Concrete refutation of `NonuniformlyIndistinguishableWithin` for fixed words vs uniform words
whenever `ε` drops strictly below `1 / 2` on `fixedHeadDistinguisher`'s `ControlProfile`. -/
theorem not_nonuniformlyIndistinguishableWithin_pure_uniformList (target : ℕ → List Bool)
    {length : ℕ → ℕ} {ε : ℕ → ℕ → ControlProfile → ℝ≥0}
    (hwitness : ∃ n aLen B, 1 ≤ length n ∧
      WithinAdviceControl encBool n B fixedHeadDistinguisher ∧ ε n aLen B < 1 / 2) :
    ¬ NonuniformlyIndistinguishableWithin (fun n => PMF.pure (target n))
      (fun n => BitString.uniformList (length n)) ε := by
  intro h
  rcases hwitness with ⟨n, aLen, B, hm, hctrl, hlt⟩
  have hbound := h n aLen B [] (by simp) fixedHeadDistinguisher hctrl
  rw [advantage_fixedHeadDistinguisher_pure_uniformList (target n) [] hm] at hbound
  exact not_lt_of_ge hbound hlt

/-- Advice-equality word distinguisher testing `adv == word`. -/
@[expose] def adviceEqDistinguisher : (ℕ × List Bool) × List Bool → ProbComp Bool :=
  fun ((_, adv), word) => pure (adv == word)

/-- `adviceEqDistinguisher` is uniform strict PPT on `encAdvisedInput`. -/
theorem isPPTOn_adviceEqDistinguisher :
    IsPPTOn encAdvisedInput encBool adviceEqDistinguisher := by
  unfold adviceEqDistinguisher encAdvisedInput encAdvisedInputWith
  realize_ppt

/-- `adviceEqDistinguisher` satisfies `WithinAdviceControl encBool` with a fixed polynomially
bounded `ControlProfile`. -/
theorem exists_withinAdviceControl_adviceEqDistinguisher :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinAdviceControl encBool n B adviceEqDistinguisher :=
  exists_withinAdviceControl_of_isPPTOn isPPTOn_adviceEqDistinguisher

/-- Given `adv = target` of length `m`, `adviceEqDistinguisher` achieves exact advantage
`1 - (2 ^ m)⁻¹` between `PMF.pure target` and `BitString.uniformList m`. -/
theorem advantage_adviceEqDistinguisher_pure_uniformList (target : List Bool) (n : ℕ) :
    Game.advantage
      (distinguishingGame (PMF.pure target) fun w => adviceEqDistinguisher ((n, target), w))
      (distinguishingGame (BitString.uniformList target.length)
        fun w => adviceEqDistinguisher ((n, target), w)) =
      1 - ((2 : ℝ≥0) ^ target.length)⁻¹ := by
  have hreal : distinguishingGame (PMF.pure target)
      (fun w => adviceEqDistinguisher ((n, target), w)) = PMF.pure true := by
    simp [adviceEqDistinguisher, distinguishingGame_eq_bind]
  have hideal : distinguishingGame (BitString.uniformList target.length)
      (fun w => adviceEqDistinguisher ((n, target), w)) =
      (BitString.uniformList target.length).map (fun w => target == w) := by
    simp only [adviceEqDistinguisher, distinguishingGame_eq_bind]
    exact PMF.bind_pure_comp (fun w => target == w) (BitString.uniformList target.length)
  have hsucc :
      Game.succProbability ((BitString.uniformList target.length).map (fun w => target == w)) =
        ((2 : ℝ≥0) ^ target.length)⁻¹ := by
    rw [Game.succProbability, PMF.map_apply,
      tsum_eq_single target fun w hw => by simp [Ne.symm hw]]
    simp [BitString.uniformList_apply, ENNReal.toNNReal_ofNat]
  rw [hreal, hideal, Game.advantage_pure_true_left, Game.failProbability_eq, hsucc]

/-- Concrete refutation of `NonuniformlyIndistinguishableWithin` using `adviceEqDistinguisher`
below `1 - 2 ^ (-m)`, separating arbitrary-target distinguishing with `m`-bit advice (`1 - 2⁻ᵐ`)
from `1 / 2`. -/
theorem not_nonuniformlyIndistinguishableWithin_eq_lt (target : ℕ → List Bool)
    {ε : ℕ → ℕ → ControlProfile → ℝ≥0}
    (hwitness : ∃ n aLen B, (target n).length ≤ aLen ∧
      WithinAdviceControl encBool n B adviceEqDistinguisher ∧
      ε n aLen B < 1 - ((2 : ℝ≥0) ^ (target n).length)⁻¹) :
    ¬ NonuniformlyIndistinguishableWithin (fun n => PMF.pure (target n))
      (fun n => BitString.uniformList (target n).length) ε := by
  intro h
  rcases hwitness with ⟨n, aLen, B, hlen, hctrl, hlt⟩
  have hbound := h n aLen B (target n) hlen adviceEqDistinguisher hctrl
  rw [advantage_adviceEqDistinguisher_pure_uniformList (target n) n] at hbound
  exact not_lt_of_ge hbound hlt

/-- Any constant function `fun _ => word` is inverted with probability `1` by a constant-overhead
inverter, refuting `InversionHardWithAdviceWithin` below `1`. -/
theorem not_inversionHardWithAdviceWithin_const (word : List Bool) (advice : ℕ → List Bool)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hwitness : ∃ n B, WithinAdviceControl encBits n B (fun _ => pure word) ∧ ε n B < 1) :
    ¬ InversionHardWithAdviceWithin (fun _ => word) advice ε := by
  intro h
  rcases hwitness with ⟨n, B, hctrl, hlt⟩
  have hbound := h n B (fun _ => pure word) hctrl
  have hsucc : Game.succProbability (ProbComp.eval
      (inversionGame (fun _ => word) (fun _ _ => pure word) n)) = 1 := by
    simp [inversionGame, inversionExperiment, Game.succProbability, BitString.eval_sampleList]
  rw [hsucc] at hbound
  exact not_lt_of_ge hbound hlt

/-- `xorFamily` satisfies concrete `NonuniformRandomToRandomWithin` with `δ = 0` and `err = 0`. -/
theorem xorFamily_nonuniformRandomToRandomWithin (outLen : ℕ → ℕ) :
    (Cslib.Crypto.xorFamily outLen).NonuniformRandomToRandomWithin encBits outLen 0
      (fun _ _ _ _ => 0) := by
  intro n _ _ _ Δ _ adv _ test _
  have h : ProbComp.eval (BitString.sampleList (outLen n) >>=
      (Cslib.Crypto.xorFamily outLen).apply n Δ) = BitString.uniformList (outLen n) := by
    simp only [Cslib.Crypto.xorFamily, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    exact (PMF.bind_pure_comp _ _).trans (BitString.uniformList_map_listXor (outLen n) Δ)
  rw [h, Game.advantage_self]
  simp

/-- A family outputting `List.replicate (outLen n) false` on every non-empty index `idx ≠ []`, while
acting as the identity on the empty index `idx = []` (achieving `0` error at `idxLen = 0` and
`1 / 2` distinguishing advantage at `idx = [true]`, `idxLen ≥ 1`). -/
@[expose] def flagBadMemberFamily (outLen : ℕ → ℕ) : FunctionFamily (List Bool) where
  apply n idx u := if idx = [] then pure u else pure (List.replicate (outLen n) false)

/-- At the empty index `idx = []` (`idxLen = 0`), `flagBadMemberFamily` has exact `0`
distinguishing advantage against every test. -/
theorem flagBadMemberFamily_nil_advantage_eq_zero (outLen : ℕ → ℕ) (n : ℕ) (adv : List Bool)
    (test : (ℕ × List Bool) × List Bool → ProbComp Bool) :
    Game.advantage
      (distinguishingGame
        (ProbComp.eval (BitString.sampleList (outLen n) >>=
          (flagBadMemberFamily outLen).apply n []))
        fun y => test ((n, adv), y))
      (distinguishingGame (BitString.uniformList (outLen n))
        fun y => test ((n, adv), y)) = 0 := by
  have h : ProbComp.eval (BitString.sampleList (outLen n) >>=
      (flagBadMemberFamily outLen).apply n []) = BitString.uniformList (outLen n) := by
    simp [flagBadMemberFamily, BitString.eval_sampleList]
  rw [h, Game.advantage_self]

/-- Choosing the single-bit index `idx = [true]` in `flagBadMemberFamily` forces exact advantage
`1 / 2` against `fixedHeadDistinguisher` whenever `1 ≤ outLen n`, refuting
`NonuniformRandomToRandomWithin` below `1 / 2` despite `idx = []` having error `0`. -/
theorem not_nonuniformRandomToRandomWithin_flagBadMember (outLen : ℕ → ℕ) {δ : ℕ → ℝ≥0}
    {err : ℕ → ℕ → ℕ → ControlProfile → ℝ≥0}
    (hwitness : ∃ n idxLen advLen B, 1 ≤ outLen n ∧ 1 ≤ idxLen ∧
      WithinAdviceControl encBool n B fixedHeadDistinguisher ∧
      δ n + err n idxLen advLen B < 1 / 2) :
    ¬ (flagBadMemberFamily outLen).NonuniformRandomToRandomWithin encBits outLen δ err := by
  intro h
  rcases hwitness with ⟨n, idxLen, advLen, B, hm, hidx, hctrl, hlt⟩
  have hbound := h n idxLen advLen B [true] (by simpa using hidx) [] (by simp)
    fixedHeadDistinguisher hctrl
  have hev : ProbComp.eval (BitString.sampleList (outLen n) >>=
      (flagBadMemberFamily outLen).apply n [true]) =
      PMF.pure (List.replicate (outLen n) false) := by
    simp only [flagBadMemberFamily, List.cons_ne_nil, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_const]
  rw [hev, advantage_fixedHeadDistinguisher_pure_uniformList _ [] hm] at hbound
  exact not_lt_of_ge hbound hlt

/-- Constant-overhead GMW challenge distinguisher returning `challenge.headD false`. -/
@[expose] def gmwHeadDistinguisher {α : Type} :
    (ℕ × (α × (List Bool × List Bool))) × List Bool → ProbComp Bool :=
  fun input => pure (input.2.headD false)

/-- `gmwHeadDistinguisher` is uniform strict PPT on
`encProd (encInstanceWitnessAuxInput enc) encBits`. -/
theorem isPPTOn_gmwHeadDistinguisher {α : Type} (enc : α ↪ List Bool) :
    IsPPTOn (encProd (encInstanceWitnessAuxInput enc) encBits) encBool
      (gmwHeadDistinguisher (α := α)) :=
  ((ComputableInPolyTime.headD false).comp (ComputableInPolyTime.snd _ _)).isPPTOn

/-- `gmwHeadDistinguisher` satisfies `WithinControlProfile` with a fixed polynomially bounded
`ControlProfile`. -/
theorem exists_withinControlProfile_gmwHeadDistinguisher {α : Type} (enc : α ↪ List Bool) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinControlProfile (encProd (encInstanceWitnessAuxInput enc) encBits) encBool n B
        (gmwHeadDistinguisher (α := α)) :=
  exists_withinControlProfile_of_isPPTOn (isPPTOn_gmwHeadDistinguisher enc)

private theorem advantage_pure_false_uniformBool :
    Game.advantage (PMF.pure false) (PMF.uniformOfFintype Bool) = 1 / 2 := by
  rw [← NNReal.coe_inj, Game.coe_advantage]
  norm_num [Game.succProbability, ENNReal.toNNReal_ofNat]

/-- Concrete refutation of `AdvicePRGWithin` for `false :: ·` whenever `err` falls strictly below
`1 / 2` on `gmwHeadDistinguisher`'s `ControlProfile`. -/
theorem not_advicePRGWithin_cons_false {α : Type} (enc : α ↪ List Bool) (a : α)
    {err : ℕ → ℕ → ℕ → ℕ → ControlProfile → ℝ≥0}
    (hwitness : ∃ n aLen wLen zLen B, (enc a).length ≤ aLen ∧
      WithinControlProfile (encProd (encInstanceWitnessAuxInput enc) encBits) encBool n B
        (gmwHeadDistinguisher (α := α)) ∧
      err n aLen wLen zLen B < 1 / 2) :
    ¬ AdvicePRGWithin enc (false :: ·) (· + 1) err := by
  rintro ⟨-, -, h⟩
  rcases hwitness with ⟨n, aLen, wLen, zLen, B, ha, hctrl, hlt⟩
  have hbound := h n aLen wLen zLen B a ha [] [] (by simp) (by simp) gmwHeadDistinguisher hctrl
  have hreal : ProbComp.eval (((false :: ·) <$> BitString.sampleList (n + 7)) >>=
      fun ch => gmwHeadDistinguisher (α := α) ((n, a, [], []), ch)) = PMF.pure false := by
    simp only [gmwHeadDistinguisher, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def, List.headD_cons, ProbComp.eval_pure, PMF.bind_const]
  have hideal : ProbComp.eval (BitString.sampleList (n + 7 + 1) >>=
      fun ch => gmwHeadDistinguisher (α := α) ((n, a, [], []), ch)) =
      PMF.uniformOfFintype Bool := by
    rw [ProbComp.eval_bind, BitString.eval_sampleList, BitString.uniformList_succ]
    simp [gmwHeadDistinguisher, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map,
      Function.comp_def, PMF.bind_const, PMF.bind_pure]
  rw [hreal, hideal, advantage_pure_false_uniformBool] at hbound
  exact not_lt_of_ge hbound hlt

/-- Concrete refutation of `NonuniformRandomToRandomWithin` for the constant-zero function family
below `1 / 2`. -/
theorem not_nonuniformRandomToRandomWithin_constReplicate (outLen : ℕ → ℕ) {δ : ℕ → ℝ≥0}
    {err : ℕ → ℕ → ℕ → ControlProfile → ℝ≥0}
    (hwitness : ∃ n idxLen advLen B, 1 ≤ outLen n ∧
      WithinAdviceControl encBool n B fixedHeadDistinguisher ∧
      δ n + err n idxLen advLen B < 1 / 2) :
    ¬ FunctionFamily.NonuniformRandomToRandomWithin encBits
      ⟨fun n _ _ => pure (List.replicate (outLen n) false)⟩ outLen δ err := by
  intro h
  rcases hwitness with ⟨n, idxLen, advLen, B, hm, hctrl, hlt⟩
  have hbound := h n idxLen advLen B [] (by simp) [] (by simp) fixedHeadDistinguisher hctrl
  have hev : ProbComp.eval (BitString.sampleList (outLen n) >>=
      fun _ => pure (List.replicate (outLen n) false)) =
      PMF.pure (List.replicate (outLen n) false) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  rw [hev, advantage_fixedHeadDistinguisher_pure_uniformList _ [] hm] at hbound
  exact not_lt_of_ge hbound hlt

/-- Concrete refutation of `NonuniformPRGWithin` for `false :: ·` whenever `err` drops strictly
below `1 / 2` on `fixedHeadDistinguisher`'s `ControlProfile`. -/
theorem not_nonuniformPRGWithin_cons_false {ε : ℕ → ℕ → ControlProfile → ℝ≥0}
    (hwitness : ∃ n aLen B, WithinAdviceControl encBool n B fixedHeadDistinguisher ∧
      ε n aLen B < 1 / 2) :
    ¬ NonuniformPRGWithin (false :: ·) (· + 1) ε := by
  rintro ⟨-, -, -, h⟩
  rcases hwitness with ⟨n, aLen, B, hctrl, hlt⟩
  have hbound := h n aLen B [] (by simp) fixedHeadDistinguisher hctrl
  have hreal : generatorEnsemble (false :: ·) n =
      (BitString.uniformList n).map (false :: ·) := rfl
  have hev : distinguishingGame (generatorEnsemble (false :: ·) n)
      (fun w => fixedHeadDistinguisher ((n, []), w)) = PMF.pure false := by
    rw [hreal]
    simp [fixedHeadDistinguisher, distinguishingGame_eq_bind, PMF.bind_map, Function.comp_def]
  have hideal : distinguishingGame (BitString.uniformList (n + 1))
      (fun w => fixedHeadDistinguisher ((n, []), w)) = PMF.uniformOfFintype Bool := by
    rw [BitString.uniformList_succ]
    simp [fixedHeadDistinguisher, distinguishingGame_eq_bind, PMF.bind_map, Function.comp_def]
  rw [hev, hideal, advantage_pure_false_uniformBool] at hbound
  exact not_lt_of_ge hbound hlt

end Cslib.Crypto
