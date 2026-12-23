/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Nonuniform.Concrete
import CslibFrontier.Crypto.Computational.Nonuniform.ZeroKnowledge
import CslibFrontier.Crypto.Computational.ZeroKnowledge.AuxClock
import CslibFrontier.Crypto.Computational.GeneratorXor
import CslibFrontier.Crypto.Computational.Stretch
import CslibFrontier.Crypto.Computational.Pseudoentropy.OneWay
import CslibFrontier.Crypto.Computational.Pseudoentropy.LabelExtraction
import CslibFrontier.Crypto.Computational.Pseudoentropy.EntropyGrid
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Tactic.PPT

/-! Checked clients of the nonuniform security notions. Existence of a nonuniform one-way
function or generator is open, so these checks show that the notions are not trivially true
(constant functions, fixed words and length-wise constant generators fail them, and a generator
with a constant first bit fails the GMW advice premise) and that the indistinguishability notion
is not trivially false. They do not separate the nonuniform notions from the uniform ones. -/

namespace CslibFrontierTests.Crypto.Nonuniform

open Cslib Cslib.Crypto Probability

/-- A constant function is not nonuniformly one-way, because it is not even uniformly one-way. -/
example (word : List Bool) : ¬ NonuniformOneWay (fun _ => word) :=
  fun h => not_oneWay_const word h.toOneWay

/-- Inverting a constant function is not hard even with empty advice: by
`oneWay_iff_inversionHardWithAdvice_nil` that would make it uniformly one-way. -/
example (word : List Bool) : ¬ InversionHardWithAdvice (fun _ => word) (fun _ => []) :=
  fun h => not_oneWay_const word (oneWay_iff_inversionHardWithAdvice_nil.mpr
    ⟨Turing.MultiTapeTM.ComputableInPolyTime.const word, h⟩)

/-- The nonuniform indistinguishability relation holds between equal ensembles. -/
example : NonuniformlyIndistinguishable (fun n => BitString.uniformList n)
    (fun n => BitString.uniformList n) :=
  NonuniformlyIndistinguishable.refl _

/-- The all-`true` words are distinguishable from uniform words of each positive length. -/
example : ¬ NonuniformlyIndistinguishable (fun n => PMF.pure (List.replicate n true))
    (fun n => BitString.uniformList n) :=
  not_nonuniformlyIndistinguishable_pure_uniformList _ (Filter.eventually_ge_atTop 1)

/-- A generator that, at each seed length, outputs one fixed word of the right length is not a
nonuniform PRG (nor a uniform one): its output's first bit is constant. -/
example : ¬ NonuniformPRG (fun seed => List.replicate (seed.length + 1) false) (· + 1) := by
  intro h
  refine not_nonuniformlyIndistinguishable_pure_uniformList (fun n => List.replicate (n + 1) false)
    (.of_forall fun n => Nat.le_add_left 1 n) ?_
  have hensemble :
      generatorEnsemble (fun seed => List.replicate (seed.length + 1) false) =
        fun n => PMF.pure (List.replicate (n + 1) false) := by
    funext n
    rw [generatorEnsemble_postprocess (fun _ => []) (fun n _ => List.replicate (n + 1) false)]
    simp only [generatorEnsemble, PMF.map_comp]
    exact PMF.map_const _ _
  have hsecure := h.secure
  rw [hensemble] at hsecure
  exact hsecure

/-- The nonuniform generator premise gives the GMW advice premise for CNF instances. -/
example {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (h : NonuniformPRG generator length) :
    GMW.AdvicePRG Complexity.encCNF generator length :=
  h.advicePRG _

open Turing.MultiTapeTM in
/-- **`GMW.AdvicePRG` is not vacuous**: prefixing the seed with a zero bit gives a generator whose
first output bit is constant, so the test returning that bit has advantage `1 / 2`, whatever the
instance encoding and with constant instance, witness and auxiliary-input families. Only the
security clause is used. -/
theorem not_advicePRG_cons_false {α : Type} (enc : α ↪ List Bool) (a : α) :
    ¬ GMW.AdvicePRG enc (false :: ·) (· + 1) := by
  rintro ⟨-, -, h⟩
  have htest : IsPPTOn (encProd (encInstanceWitnessAuxInput enc) encBits) encBool
      fun x : (ℕ × (α × (List Bool × List Bool))) × List Bool => pure (x.2.headD false) :=
    ((ComputableInPolyTime.headD false).comp (ComputableInPolyTime.snd _ _)).isPPTOn
  have hneg := h _ htest (fun _ => a) (fun _ => []) (fun _ => [])
    (PolynomiallyBounded.const _) (PolynomiallyBounded.const _) (PolynomiallyBounded.const _)
  refine not_negligible_const (c := 2⁻¹) (by norm_num) (hneg.congr fun n => ?_)
  have hreal : ProbComp.eval ((List.cons false <$> BitString.sampleList (n + 7)) >>=
      fun challenge : List Bool => (pure (challenge.headD false) : ProbComp Bool)) =
        PMF.pure false := by
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
      Function.comp_def, List.headD_cons]
    exact PMF.bind_const _ _
  have hideal : ProbComp.eval (BitString.sampleList (n + 7 + 1) >>=
      fun challenge : List Bool => (pure (challenge.headD false) : ProbComp Bool)) =
        PMF.uniformOfFintype Bool := by
    rw [ProbComp.eval_bind, BitString.eval_sampleList, BitString.uniformList_succ]
    simp only [ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      List.headD_cons, PMF.bind_const, PMF.bind_pure]
  rw [hreal, hideal]
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

/-- With empty advice, indistinguishability with advice is uniform indistinguishability, so the
uniform first-bit separation transfers. -/
example : ¬ IndistinguishableWithAdvice (fun _ => []) (fun n => PMF.pure (List.replicate n true))
    (fun n => BitString.uniformList n) := fun h =>
  not_computationallyIndistinguishable_pure_uniformList _ (Filter.eventually_ge_atTop 1)
    (computationallyIndistinguishable_iff_indistinguishableWithAdvice_nil.mpr h)

open Turing.MultiTapeTM in
/-- `gameIndistinguishable_isPPT_iff_nilAdvice` transfers a non-Boolean (`List Bool`-output,
`encBits`) uniform distinguishing attack to empty-advice `IsPPTOn encAdvisedInput encBits`. -/
example :
    ¬ Game.Indistinguishable
        (fun (a : (ℕ × List Bool) × List Bool → ProbComp (List Bool)) n =>
          ProbComp.eval do
            let bit ← ProbComp.uniform Bool
            let guess ← a ((n, []), [bit])
            return decide (guess = [true]))
        (fun _ _ => PMF.pure false)
        (IsPPTOn encAdvisedInput encBits) := by
  intro h
  have hUnif : Game.Indistinguishable
      (fun (u : ℕ → List Bool → ProbComp (List Bool)) n =>
        ProbComp.eval do
          let bit ← ProbComp.uniform Bool
          let guess ← u n [bit]
          return decide (guess = [true]))
      (fun _ _ => PMF.pure false)
      (IsPPT encBits) :=
    (gameIndistinguishable_isPPT_iff_nilAdvice
      (fun (u : ℕ → List Bool → ProbComp (List Bool)) n =>
        ProbComp.eval do
          let bit ← ProbComp.uniform Bool
          let guess ← u n [bit]
          return decide (guess = [true]))
      (fun _ _ => PMF.pure false)).mpr h
  have hneg := hUnif (fun _ word => pure word) (by realize_ppt)
  refine not_negligible_const (c := 1 / 2) (by norm_num) (hneg.congr fun _ => ?_)
  norm_num [Game.advantage_pure_false, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

/-- A nonuniform one-bit PRG feeds the auxiliary-input GMW theorem directly; the theorem stretches
it to the GMW length `3 * n + 1` itself. -/
example {generator : List Bool → List Bool} (h : NonuniformPRG generator (fun n => n + 1))
    {α : Type} {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ Complexity.NP enc) :
    ∃ zk : ZKProof enc A (fun n => (1 / 3 : ENNReal) ^ (n + 1)),
      zk.NegligibleSoundness ∧ zk.AuxiliaryInputZeroKnowledge :=
  h.exists_zkProof_of_mem_NP hA

private noncomputable def fairPair : Pseudoentropy.SamplablePair where
  Observation _ := Unit
  finite _ := inferInstance
  encode _ := ⟨fun _ => [true, false], fun _ _ _ => Subsingleton.elim _ _⟩
  joint _ := (PMF.uniformOfFintype Bool).map ((), ·)
  sample _ := (fun bit => ([true, false], bit)) <$> ProbComp.uniform Bool
  efficient := by ppt
  eval_sample _ := by
    simp only [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp, Function.comp_def]
    rfl

private theorem fairPair_entropy (n : ℕ) :
    PMF.conditionalEntropy (fairPair.joint n) = 1 := by
  change PMF.conditionalEntropy ((PMF.uniformOfFintype Bool).map ((), ·)) = 1
  rw [PMF.conditionalEntropy, PMF.entropy_map_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  rw [PMF.map_comp]
  change PMF.entropy (PMF.uniformOfFintype Bool) -
    PMF.entropy ((PMF.uniformOfFintype Bool).map (Function.const Bool ())) = 1
  rw [PMF.map_const]
  simp [PMF.entropy_uniform]

/-- An independent fair hidden bit has zero prediction gap against predictors receiving any
fixed advice family. -/
private theorem fairPair_gapWithAdvice (advice : ℕ → List Bool) :
    fairPair.HasGapWithAdvice (fun _ => 0) advice := by
  intro predictor _
  apply Filter.Eventually.of_forall
  intro n
  have hgame : ProbComp.eval (predictionExperiment (fairPair.latentSample n) Prod.fst Prod.snd
      (predictor n (advice n))) = PMF.uniformOfFintype Bool := by
    simp only [ProbComp.eval_predictionExperiment, fairPair.eval_latentSample]
    exact predictionExperiment_uniform_bit () _
  rw [hgame, fairPair_entropy]
  norm_num [PMF.uniformOfFintype_apply]

private def nonemptyAdvice (n : ℕ) : List Bool :=
  true :: List.replicate n false

private def advisedMaskTest (a : ℕ × List Bool)
    (values : List (List Bool × Bool)) : ProbComp Bool :=
  pure (a.2.headD false && (values.headD ([], false)).2)

/-- The concrete advised test genuinely depends on the nonempty advice word: running it with
`nonemptyAdvice n` succeeds with probability `1`, whereas running it with empty advice succeeds with
probability `0`. -/
example (n : ℕ) :
    Pr[advisedMaskTest (n, nonemptyAdvice n) [([true, false], true)]] = 1 ∧
      Pr[advisedMaskTest (n, []) [([true, false], true)]] = 0 := by
  simp [advisedMaskTest, nonemptyAdvice]

/-- An advice-dependent predictor on `fairPair` with nonempty advice has prediction error at least
`1 / 2` via `HasGapWithAdvice.eventually_error_ge`. -/
example :
    ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) ≤
      (ProbComp.eval (predictionExperiment (fairPair.latentSample n) Prod.fst Prod.snd
        fun _ => pure ((nonemptyAdvice n).headD false)) false).toReal := by
  have h := (fairPair_gapWithAdvice nonemptyAdvice).eventually_error_ge
    (fun _ advice _ => pure (advice.headD false)) (by
      open Pseudoentropy Pseudoentropy.SamplablePair in
      unfold AdvisedPredictor.IsPPT
      fun_prop)
  filter_upwards [h] with n hn
  simpa [fairPair_entropy] using hn

/-- Concrete exercised client of `HasGapWithAdvice.eventually_exists_mask` on `fairPair` with
nonempty advice `nonemptyAdvice`, an advice-dependent test `advisedMaskTest`, discharged density
premises (`1 / 2 ≤ 1`), and a nontrivial advantage bound `1 / 2 < 1` (`count = 1`,
`inverseGap = 4`). -/
example :
    ∀ᶠ n in Filter.atTop,
      ∃ mask : Unit × Bool → ProbComp Bool,
        (1 / 2 : ℝ) ≤ Pr[fairPair.latentSample n >>= mask] ∧
        (Game.advantage
          (ProbComp.eval
            (OracleComp.replicate 1 (fairPair.sample n) >>=
              advisedMaskTest (n, nonemptyAdvice n)))
          (ProbComp.eval
            (OracleComp.replicate 1
              (Pseudoentropy.maskedSample (fairPair.latentSample n)
                (fun value => fairPair.encode n value.1) Prod.snd mask) >>=
              advisedMaskTest (n, nonemptyAdvice n))) : ℝ) < 1 / 2 := by
  have h := (fairPair_gapWithAdvice nonemptyAdvice).eventually_exists_mask
    advisedMaskTest (by unfold advisedMaskTest; fun_prop)
    (count := fun _ => 1) (numerator := fun _ => 1) (densityBound := fun _ => 1)
    (inverseGap := fun _ => 4)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (fun _ => by decide)
  have hbound : (dyadicSize 1 : ℝ) / (4 : ℕ) = 1 / 2 := by norm_num [dyadicSize]
  filter_upwards [h] with n hn
  obtain ⟨mask, hdense, _, hclose⟩ := hn (by decide) (by decide)
    (by rw [fairPair_entropy]; norm_num [dyadicSize])
  refine ⟨mask, by simpa [dyadicSize] using hdense, ?_⟩
  rwa [hbound] at hclose

private noncomputable def saved : fairPair.SeedRealization :=
  Classical.choice fairPair.exists_seedRealization

private def advisedWordDistinguisher
    (input : (ℕ × List Bool) × List Bool) : ProbComp Bool :=
  pure (input.1.2.headD false && input.2.headD false)

/-- The concrete word distinguisher depends on the nonempty advice word: it accepts `[true]` under
`nonemptyAdvice n` with probability `1` and under empty advice with probability `0`. -/
example (n : ℕ) :
    Pr[advisedWordDistinguisher ((n, nonemptyAdvice n), [true])] = 1 ∧
      Pr[advisedWordDistinguisher ((n, []), [true])] = 0 := by
  simp [advisedWordDistinguisher, nonemptyAdvice]

/-- Concrete exercised client of `HasGapWithAdvice.extract_three` on `fairPair` with nonempty
advice `nonemptyAdvice`, positive extracted label output
`saved.sampleSlack (fun _ => 0) n`, and the advice-dependent distinguisher
`advisedWordDistinguisher`. -/
example :
    let count := saved.sampleCount (fun _ => 0)
    let bits := saved.sampleSlack (fun _ => 0)
    Negligible (fun n => Game.advantage
      (distinguishingGame
        (ProbComp.eval
          (Pseudoentropy.ThreeSource.extract (count n) (saved.length n) 2 0 (bits n) 0
            (saved.sampleWithSeed n)))
        (fun word => advisedWordDistinguisher ((n, nonemptyAdvice n), word)))
      (distinguishingGame
        (BitString.uniformList
          (Pseudoentropy.ThreeSource.outputLength (count n) (saved.length n) 2 0 (bits n) 0))
        (fun word => advisedWordDistinguisher ((n, nonemptyAdvice n), word)))) := by
  have hlength := saved.length_isPolyTime
  have hind : IndistinguishableWithAdvice nonemptyAdvice
      (fun n => ProbComp.eval
        (Pseudoentropy.ThreeSource.extract
          (saved.sampleCount (fun _ => 0) n)
          (saved.length n) 2 0
          (saved.sampleSlack (fun _ => 0) n) 0
          (saved.sampleWithSeed n)))
      (fun n => BitString.uniformList
        (Pseudoentropy.ThreeSource.outputLength
          (saved.sampleCount (fun _ => 0) n)
          (saved.length n) 2 0
          (saved.sampleSlack (fun _ => 0) n) 0)) := by
    apply (fairPair_gapWithAdvice nonemptyAdvice).extract_three saved
      (bound := fun _ => 2) (inverseSlack := fun _ => 0)
      (observationBits := fun _ => 0) (remainingBits := fun _ => 0)
      (labelBits := fun n => saved.sampleSlack (fun _ => 0) n)
      (numerator := fun _ => 2) (densityBound := fun _ => 0)
      (by constructor <;> fun_prop)
      (by intro n observation _; exact Nat.le_refl 2)
      (Filter.Eventually.of_forall (by intro n; rw [fairPair_entropy]; norm_num [dyadicSize]))
      (Filter.Eventually.of_forall (by intro n; exact Or.inl rfl)) ?_
      (Filter.Eventually.of_forall (by intro n; exact Or.inl rfl))
    apply Filter.Eventually.of_forall
    intro n
    have h := Pseudoentropy.ExtractionSchedule.two_slack_eq n (saved.length n) 0
    norm_num [dyadicSize] at h ⊢
    linarith [Nat.cast_nonneg (α := ℝ)
      (saved.sampleSlack (fun _ => 0) n)]
  exact hind advisedWordDistinguisher (by unfold advisedWordDistinguisher; fun_prop)

open scoped Pseudoentropy in
/-- Concrete exercised client of `HasGapWithAdvice.extract_indexed_word_labels` on `fairPair` with
nonempty advice `nonemptyAdvice` and an advice-dependent indexed test. -/
example (choose : ℕ → ℕ) (hchoose : ∀ n, choose n < n + 1) :
    let count := saved.sampleCount (fun _ => 0)
    let bits := saved.sampleSlack (fun _ => 0)
    let test : ℕ × List Bool → ℕ →
        Pseudoentropy.ExtractionOutput (List (List Bool)) (List Bool) (List Bool) → ProbComp Bool :=
      fun a i result => pure (a.2.headD false && (result.digest.headD false ^^ decide (i < a.1)))
    Negligible (fun n => Game.advantage
      (ProbComp.eval do
        let values ← OracleComp.replicate (count n) (fairPair.sample n)
        let labels ← Pseudoentropy.extractWordLabels (count n) (bits n) values
        test (n, nonemptyAdvice n) (choose n) labels)
      (ProbComp.eval
        (Pseudoentropy.extractWordLabelsIdeal
          (Prod.fst <$> fairPair.sample n) (count n) (bits n) >>=
          test (n, nonemptyAdvice n) (choose n)))) := by
  have hlength := saved.length_isPolyTime
  apply (fairPair_gapWithAdvice nonemptyAdvice).extract_indexed_word_labels saved choose
    (candidates := fun n => n + 1) (inverseSlack := fun _ => 0)
    (outputBits := fun n _ => saved.sampleSlack (fun _ => 0) n)
    (numerator := fun _ _ => 2) (densityBound := fun _ => 0)
    (by fun_prop)
    (Pseudoentropy.ExtractionSchedule.isPolyTime_slack (by fun_prop) (by fun_prop) (by fun_prop))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (Filter.Eventually.of_forall hchoose)
    (Filter.Eventually.of_forall (by intro n; rw [fairPair_entropy]; norm_num [dyadicSize]))
    ?_
    (fun a i result => pure (a.2.headD false && (result.digest.headD false ^^ decide (i < a.1))))
    (by fun_prop)
  apply Filter.Eventually.of_forall
  intro n
  have h := Pseudoentropy.ExtractionSchedule.two_slack_eq n (saved.length n) 0
  norm_num [dyadicSize] at h ⊢
  linarith [Nat.cast_nonneg (α := ℝ) (saved.sampleSlack (fun _ => 0) n)]

/-- Conditional client of `EntropyGrid.exists_secure_padded_choice_withAdvice` assuming a
nonuniform one-way function `hf : NonuniformOneWay f` (which supplies a pseudoentropy pair with
positive gap `1 / (2 * (n + 7))` discharging `4 / dyadicSize (16 * (n + 7)) ≤ gap n`, whereas the
unconditional `fairPair` fixture has gap `0`), tested with nonempty advice `nonemptyAdvice` and
`advisedWordDistinguisher`. -/
example {f : List Bool → List Bool} (hf : NonuniformOneWay f) :
    ∃ (pair : Pseudoentropy.SamplablePair) (savedPair : pair.SeedRealization)
      (bound common choose : ℕ → ℕ),
      (∀ᶠ n in Filter.atTop,
        choose n < Pseudoentropy.EntropyGrid.size (savedPair.length n) (16 * (n + 7))) ∧
      Negligible (fun n => Game.advantage
        (((BitString.uniformList (common n)).map
          (Pseudoentropy.EntropyGrid.paddedGenerate n (savedPair.length n) (bound n)
            (16 * (n + 7)) (common n) (choose n) (savedPair.evaluate n))).bind
          (fun word => ProbComp.eval
            (advisedWordDistinguisher ((n, nonemptyAdvice n), word))))
        ((BitString.uniformList (common n + 1)).bind
          (fun word => ProbComp.eval
            (advisedWordDistinguisher ((n, nonemptyAdvice n), word))))) := by
  obtain ⟨pair, hpair⟩ := hf.exists_pseudoentropyPair
  obtain ⟨savedPair⟩ := pair.exists_seedRealization
  obtain ⟨bound, hbound, hfits⟩ := pair.exists_observationBound
  have hdensity : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => 16 * (n + 7)) Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    fun_prop
  obtain ⟨common, hcommon, _, _, hsize⟩ :=
    Pseudoentropy.EntropyGrid.exists_common_seedLength
      savedPair.length_isPolyTime hbound hdensity
  have hadvice : PolynomiallyBounded (fun n => (nonemptyAdvice n).length) := by
    simpa [nonemptyAdvice, Nat.add_comm] using PolynomiallyBounded.id.add (.const 1)
  obtain ⟨choose, hchoose, hsecure⟩ :=
    Pseudoentropy.EntropyGrid.exists_secure_padded_choice_withAdvice
      (hpair nonemptyAdvice hadvice) savedPair
      ⟨hbound, hdensity, hcommon, hfits, hsize⟩
      (Filter.Eventually.of_forall Pseudoentropy.EntropyGrid.four_steps_le_owf_gap)
  refine ⟨pair, savedPair, bound, common, choose, hchoose, ?_⟩
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind] using
    hsecure.negligible_encoded (encAdvice := Cslib.Encoding.encProd
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      (test := fun input => advisedWordDistinguisher ((input.1.1, input.1.2.1), input.2))
      (by unfold advisedWordDistinguisher; fun_prop)

open Turing.MultiTapeTM in
/-- The ThreeSource conclusion `IndistinguishableWithAdvice (fun n => encProd encBits encUnary
(advice n, choose n)) X Y`, whose tests read `(n, (advice, i))`, implies the former form with an
indexed test reading `((n, advice), i)`: the named form loses no strength. -/
example {X Y : ℕ → PMF (List Bool)} {advice : ℕ → List Bool} {choose : ℕ → ℕ}
    (h : IndistinguishableWithAdvice (fun n => encProd encBits encUnary (advice n, choose n)) X Y) :
    ∀ test : ℕ × List Bool → ℕ → List Bool → ProbComp Bool,
      IsPPTOn (encProd (encProd (encProd encUnary encBits) encUnary) encBits)
        encBool (fun ((a, i), word) => test a i word) →
      Negligible (fun n => Game.advantage
        ((X n).bind (fun word => ProbComp.eval (test (n, advice n) (choose n) word)))
        ((Y n).bind (fun word => ProbComp.eval (test (n, advice n) (choose n) word)))) := by
  intro test htest
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind] using
    h.negligible_encoded (encAdvice := encProd encBits encUnary)
      (test := fun input => test (input.1.1, input.1.2.1) input.1.2.2 input.2)
      (htest.preprocess (prepare := fun input : (ℕ × (List Bool × ℕ)) × List Bool =>
        (((input.1.1, input.1.2.1), input.1.2.2), input.2)) (by fun_prop))

open Turing.MultiTapeTM in
/-- Conversely, the former indexed-test form implies the named form used by the GeneratorXor
`hsecure` hypotheses, so restating them requires nothing stronger. -/
example {X Y : ℕ → PMF (List Bool)} {advice : ℕ → List Bool} {choose : ℕ → ℕ}
    (h : ∀ test : ℕ × List Bool → ℕ → List Bool → ProbComp Bool,
      IsPPTOn (encProd (encProd (encProd encUnary encBits) encUnary) encBits)
        encBool (fun ((a, i), word) => test a i word) →
      Negligible (fun n => Game.advantage
        ((X n).bind (fun word => ProbComp.eval (test (n, advice n) (choose n) word)))
        ((Y n).bind (fun word => ProbComp.eval (test (n, advice n) (choose n) word))))) :
    IndistinguishableWithAdvice (fun n => encProd encBits encUnary (advice n, choose n)) X Y := by
  apply IndistinguishableWithAdvice.of_negligible_encoded
  intro test htest
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind] using
    h (fun a i word => test ((a.1, (a.2, i)), word))
      (htest.preprocess (prepare := fun input : ((ℕ × List Bool) × ℕ) × List Bool =>
        ((input.1.1.1, (input.1.1.2, input.1.2)), input.2)) (by fun_prop))

/-- Unconditional concrete client of `GeneratorXor.indistinguishableWithAdvice`: combining a
constant-zero candidate (`index = 0`) with an identity candidate (`index = 1`) yields an ensemble
indistinguishable from `uniformList (n + 1)` under `nonemptyAdvice`, evaluated on the
advice-dependent distinguisher `advisedWordDistinguisher`. -/
example :
    let candidate (n index : ℕ) (seed : List Bool) : List Bool :=
      if index = 0 then List.replicate (n + 1) false else seed.take (n + 1)
    Negligible (fun n => Game.advantage
      (distinguishingGame
        ((BitString.uniformList (2 * (n + 1))).map
          (GeneratorXor.generate 2 (n + 1) (n + 1) (candidate n)))
        (fun word => advisedWordDistinguisher ((n, nonemptyAdvice n), word)))
      (distinguishingGame
        (BitString.uniformList (n + 1))
        (fun word => advisedWordDistinguisher ((n, nonemptyAdvice n), word)))) := by
  let candidate (n index : ℕ) (seed : List Bool) : List Bool :=
    if index = 0 then List.replicate (n + 1) false else seed.take (n + 1)
  have hcand : Turing.MultiTapeTM.ComputableInPolyTime
      (fun input : (ℕ × ℕ) × List Bool => candidate input.1.1 input.1.2 input.2)
      (Cslib.Encoding.encProd
        (Cslib.Encoding.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
    dsimp only [candidate]
    fun_prop
  have hind : IndistinguishableWithAdvice nonemptyAdvice
      (fun n => (BitString.uniformList (2 * (n + 1))).map
        (GeneratorXor.generate 2 (n + 1) (n + 1) (candidate n)))
      (fun n => BitString.uniformList (n + 1)) := by
    apply GeneratorXor.indistinguishableWithAdvice (choose := fun _ => 1)
      (by fun_prop) (by fun_prop) (by fun_prop) hcand
      (Filter.Eventually.of_forall fun _ => by decide)
    intro test _
    have hid (n : ℕ) :
        (BitString.uniformList (n + 1)).map (candidate n 1) = BitString.uniformList (n + 1) := by
      simpa only [candidate, one_ne_zero, ↓reduceIte] using
        BitString.uniformList_take (le_refl (n + 1))
    simpa only [hid, Game.advantage_self] using negligible_zero
  exact hind advisedWordDistinguisher (by unfold advisedWordDistinguisher; fun_prop)

/-- Concrete exercised client of `NonuniformOneWay.exists_nonuniformPRG`,
`NonuniformOneWay.exists_nonuniformPRG_three_mul`, and the soundness-amplified
(`(1 / 3) ^ (n + 1)`, `ZKProof.NegligibleSoundness`) landmark theorems
`NonuniformOneWay.exists_zkProof_of_mem_NP` and
`NonuniformOneWay.exists_zkProof_of_npRelation` on `ThreeSAT` (chained to
`UnboundedAuxiliaryInputZeroKnowledge` and `InstanceAuxiliaryInputZeroKnowledge`). -/
example {f : List Bool → List Bool} (hf : NonuniformOneWay f) :
    (∃ g₁ : List Bool → List Bool, NonuniformPRG g₁ (fun n => n + 1)) ∧
    (∃ g₃ : List Bool → List Bool, NonuniformPRG g₃ (fun n => 3 * n + 1)) ∧
    (∃ zk : ZKProof Complexity.encCNF Complexity.ThreeSAT
        (fun n => (1 / 3 : ENNReal) ^ (n + 1)),
      zk.NegligibleSoundness ∧
      zk.AuxiliaryInputZeroKnowledge ∧
      zk.UnboundedAuxiliaryInputZeroKnowledge ∧
      zk.InstanceAuxiliaryInputZeroKnowledge) ∧
    (∃ zk : ZKProof Complexity.encCNF Complexity.ThreeSAT.npRelation.language
        (fun n => (1 / 3 : ENNReal) ^ (n + 1)),
      (∀ a w, zk.isWitness a w = true ↔ Complexity.ThreeSAT.npRelation.IsWitness a w) ∧
      zk.NegligibleSoundness ∧
      zk.AuxiliaryInputZeroKnowledge ∧
      zk.UnboundedAuxiliaryInputZeroKnowledge ∧
      zk.InstanceAuxiliaryInputZeroKnowledge) := by
  obtain ⟨zkSeq, hnegSeq, hzkSeq⟩ :=
    hf.exists_zkProof_of_mem_NP Complexity.ThreeSAT.mem_NP
  obtain ⟨zkRel, hwRel, hnegRel, hzkRel⟩ :=
    hf.exists_zkProof_of_npRelation Complexity.ThreeSAT.npRelation
  exact ⟨hf.exists_nonuniformPRG, hf.exists_nonuniformPRG_three_mul,
    ⟨zkSeq, hnegSeq, hzkSeq,
      hzkSeq.unboundedAuxiliaryInputZeroKnowledge,
      hzkSeq.instanceAuxiliaryInputZeroKnowledge⟩,
    ⟨zkRel, hwRel, hnegRel, hzkRel,
      hzkRel.unboundedAuxiliaryInputZeroKnowledge,
      hzkRel.instanceAuxiliaryInputZeroKnowledge⟩⟩

-- `ZKProof.mono` keeps the witness check and auxiliary-input zero knowledge, so the single-session
-- `1 / 3` statement for an NP relation's own witnesses follows from the amplified one.
example {α : Type} {enc : α ↪ List Bool} {f : List Bool → List Bool} (hf : NonuniformOneWay f)
    (R : Complexity.NPRelation enc) :
    ∃ zk : ZKProof enc R.language (fun _ => 1 / 3),
      (∀ a w, zk.isWitness a w = true ↔ R.IsWitness a w) ∧ zk.AuxiliaryInputZeroKnowledge :=
  let ⟨zk, hw, _, hzk⟩ := hf.exists_zkProof_of_npRelation R
  ⟨zk.mono one_third_pow_succ_le, hw, hzk⟩

/-- Positive witness for `ZKProof.polyBalanced_isWitness`: from any `ZKProof` returned by
`NonuniformOneWay.exists_zkProof_of_mem_NP`, every polynomially bounded family of yes-instances
admits a polynomially bounded family of valid witnesses via
`ZKProof.exists_polynomiallyBounded_witness`. -/
example {α : Type} {enc : α ↪ List Bool} {A : Set α} {f : List Bool → List Bool}
    (hf : NonuniformOneWay f) (hA : A ∈ Complexity.NP enc) :
    ∃ zk : ZKProof enc A (fun n => (1 / 3 : ENNReal) ^ (n + 1)),
      zk.NegligibleSoundness ∧ zk.AuxiliaryInputZeroKnowledge ∧
      ∀ (a : ℕ → α), (∀ n, a n ∈ A) →
        PolynomiallyBounded (fun n => (enc (a n)).length) →
        ∃ w : ℕ → List Bool,
          PolynomiallyBounded (fun n => (w n).length) ∧
          ∀ n, zk.isWitness (a n) (w n) = true := by
  obtain ⟨zk, hneg, hzk⟩ := hf.exists_zkProof_of_mem_NP hA
  exact ⟨zk, hneg, hzk, fun _ ha_mem ha_poly =>
    zk.exists_polynomiallyBounded_witness ha_mem ha_poly⟩

/-! Concrete finite-control hoisted-overhead `< 1` witnesses and separation/refutation witnesses
(`Nonuniform/Concrete.lean`). -/

section ConcreteNonuniform

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- Positive witness for hoisted overhead in `twoStage_randomToRandom_word_indistinguishableWithin`:
one existential tuple `(t₀, s₀, c₀, d₀)` is obtained before choosing a finite-horizon state cutoff
`S > s₀ + budget.guess.states` and error surface `err`, yielding a `< 1` concrete two-stage bound
for `xorFamily`. -/
example :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ (outLen : ℕ → ℕ) (budget : TwoStageControlBudget),
        let S := s₀ + budget.guess.states + 1
        let err : ℕ → ℕ → ℕ → ControlProfile → ℝ≥0 :=
          fun _ _ _ B => if B.states ≤ S then 1 / 4 else 1
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval ((xorFamily outLen).randomToRandomRealGame outLen A n))
          (fun A n => ProbComp.eval (FunctionFamily.randomToRandomIdealGame outLen A n))
          (TwoStageControlWithin encUnit encBits encBits encBool encBits)
          (FunctionFamily.randomToRandomConcreteError (fun _ => 1 / 4) err t₀ s₀ c₀ d₀) ∧
        FunctionFamily.randomToRandomConcreteError (fun _ => 1 / 4) err t₀ s₀ c₀ d₀ 2 budget <
          1 := by
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, htransfer⟩ :=
    FunctionFamily.twoStage_randomToRandom_word_indistinguishableWithin
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun outLen budget => ?_⟩
  dsimp only
  have hxor : (xorFamily outLen).NonuniformRandomToRandomWithin encBits outLen (fun _ => 1 / 4)
      (fun _ _ _ B => if B.states ≤ s₀ + budget.guess.states + 1 then 1 / 4 else 1) := by
    intro n idxLen advLen B idx hidx adv hadv test htest
    have h0 := xorFamily_nonuniformRandomToRandomWithin outLen n idxLen advLen B idx hidx adv hadv
      test htest
    exact h0.trans (by simp)
  have hstates :
      (FunctionFamily.polyPrepControlProfile t₀ s₀ c₀ d₀ budget.guess).states ≤
        s₀ + budget.guess.states + 1 := by
    simp only [FunctionFamily.polyPrepControlProfile, prepareControlProfile]
    omega
  refine ⟨htransfer hxor, ?_⟩
  unfold FunctionFamily.randomToRandomConcreteError
  simp only [hstates, ↓reduceIte]
  norm_num

/-- Positive witness for hoisted overhead in
`twoStage_randomToRandom_typed_indistinguishableWithin`: one existential tuple `(t₀, s₀, c₀, d₀)`
is obtained before choosing an arbitrary adversary state type and encoding `(σ, encσ)` and a
finite-horizon state cutoff `S > s₀ + budget.guess.states`, yielding a `< 1` concrete two-stage
bound for `xorFamily`. -/
example :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {σ : Type} (encσ : σ ↪ List Bool) (outLen : ℕ → ℕ) (budget : TwoStageControlBudget),
        let S := s₀ + budget.guess.states + 1
        let err : ℕ → ℕ → ℕ → ControlProfile → ℝ≥0 :=
          fun _ _ _ B => if B.states ≤ S then 1 / 4 else 1
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval ((xorFamily outLen).randomToRandomRealGame outLen A n))
          (fun A n => ProbComp.eval (FunctionFamily.randomToRandomIdealGame outLen A n))
          (TwoStageControlWithin encUnit encBits encBits encBool encσ)
          (FunctionFamily.randomToRandomConcreteError (fun _ => 1 / 4) err t₀ s₀ c₀ d₀) ∧
        FunctionFamily.randomToRandomConcreteError (fun _ => 1 / 4) err t₀ s₀ c₀ d₀ 2 budget <
          1 := by
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, htransfer⟩ :=
    FunctionFamily.twoStage_randomToRandom_typed_indistinguishableWithin
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun {_} encσ outLen budget => ?_⟩
  dsimp only
  have hxor : (xorFamily outLen).NonuniformRandomToRandomTypedWithin encBits outLen (fun _ => 1 / 4)
      encσ (fun _ _ _ B => if B.states ≤ s₀ + budget.guess.states + 1 then 1 / 4 else 1) := by
    intro n _ _ _ Δ _ adv _ test _
    have h : ProbComp.eval (BitString.sampleList (outLen n) >>=
        (xorFamily outLen).apply n Δ) = BitString.uniformList (outLen n) := by
      simp only [xorFamily, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
      exact (PMF.bind_pure_comp _ _).trans (BitString.uniformList_map_listXor (outLen n) Δ)
    rw [h, Game.advantage_self]
    simp
  have hstates :
      (FunctionFamily.polyPrepControlProfile t₀ s₀ c₀ d₀ budget.guess).states ≤
        s₀ + budget.guess.states + 1 := by
    simp only [FunctionFamily.polyPrepControlProfile, prepareControlProfile]
    omega
  refine ⟨htransfer encσ hxor, ?_⟩
  unfold FunctionFamily.randomToRandomConcreteError
  simp only [hstates, ↓reduceIte]
  norm_num

open Classical in
/-- Conditional positive witness for hoisted overhead in
`advicePRGWithin_encBits_of_nonuniformPRGWithin`: one existential tuple `(t₀, s₀, c₀, d₀)` is
obtained before choosing `(n₀, aLen, wLen, zLen, B)` and a finite-horizon error surface `ε`
bounding the security parameter (`k = n₀ + 7`), advice length, tape count, state count `S`, and
pointwise step schedule. The implication is conditional on `NonuniformPRGWithin` at this
finite-horizon surface `ε`. -/
example :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ (n₀ aLen wLen zLen : ℕ) (B : ControlProfile),
        let S := s₀ + B.states + 1
        let ε : ℕ → ℕ → ControlProfile → ℝ≥0 :=
          fun k aLen' B' =>
            if k = n₀ + 7 ∧ aLen' ≤ 2 * aLen + 2 * wLen + zLen + 2 ∧
                B'.tapes ≤ B.tapes + t₀ ∧ B'.states ≤ S ∧
                ∀ m, B'.profile m ≤ prepareSteps c₀ d₀ B.profile m then
              1 / 4
            else 1
        (∀ {generator : List Bool → List Bool} {length : ℕ → ℕ},
          NonuniformPRGWithin generator length ε →
          AdvicePRGWithin encBits generator length
            (fun n aLen' wLen' zLen' B' =>
              ε (n + 7) (2 * aLen' + 2 * wLen' + zLen' + 2)
                (prepareControlProfile t₀ s₀ c₀ d₀ B'))) ∧
        ε (n₀ + 7) (2 * aLen + 2 * wLen + zLen + 2) (prepareControlProfile t₀ s₀ c₀ d₀ B) <
          1 := by
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hlift⟩ := advicePRGWithin_encBits_of_nonuniformPRGWithin
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun n₀ aLen wLen zLen B => ?_⟩
  dsimp only
  have hstates : B.states + s₀ ≤ s₀ + B.states + 1 := by omega
  refine ⟨fun h => hlift h, ?_⟩
  simp only [prepareControlProfile, le_rfl, true_and, hstates]
  norm_num

open Classical in
/-- Unconditional positive witness for hoisted overhead in
`advicePRGWithin_of_nonuniformPRGWithWithin` at `generator := id`, `length := id`: one existential
tuple `(t₀, s₀, c₀, d₀)` is obtained before choosing an arbitrary instance type and encoding
`(α, enc)`, parameters `(n₀, aLen, wLen, zLen, B)`, and a finite-horizon error surface `ε`,
yielding `AdvicePRGWithin enc id id` with a `< 1` concrete error bound. -/
example :
    ∃ t₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {α : Type} (enc : α ↪ List Bool) (n₀ aLen wLen zLen : ℕ) (B : ControlProfile),
        let S := s₀ + B.states + 1
        let ε : ℕ → ℕ → ControlProfile → ℝ≥0 :=
          fun k aLen' B' =>
            if k = n₀ + 7 ∧ aLen' ≤ 2 * aLen + 2 * wLen + zLen + 2 ∧
                B'.tapes ≤ B.tapes + t₀ ∧ B'.states ≤ S ∧
                ∀ m, B'.profile m ≤ prepareSteps c₀ d₀ B.profile m then
              1 / 4
            else 1
        AdvicePRGWithin enc id id
          (fun n aLen' wLen' zLen' B' =>
            ε (n + 7) (2 * aLen' + 2 * wLen' + zLen' + 2)
              (prepareControlProfile t₀ s₀ c₀ d₀ B')) ∧
        ε (n₀ + 7) (2 * aLen + 2 * wLen + zLen + 2) (prepareControlProfile t₀ s₀ c₀ d₀ B) <
          1 := by
  obtain ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, hlift⟩ := advicePRGWithin_of_nonuniformPRGWithWithin
  refine ⟨t₀, s₀, c₀, d₀, hc₀, hd₀, fun {_} enc n₀ aLen wLen zLen B => ?_⟩
  intro S ε
  have hstates : B.states + s₀ ≤ S := by omega
  refine ⟨hlift enc (generator := id) (length := id) (ε := ε) (by fun_prop) (fun _ => rfl)
    (fun _ _ _ _ _ _ _ => by simp [generatorEnsemble, PMF.map_id]), ?_⟩
  simp only [ε, prepareControlProfile, le_rfl, true_and, hstates]
  norm_num

example (n : ℕ) :
    Game.advantage
      (distinguishingGame (PMF.pure [true, false])
        fun w => adviceEqDistinguisher ((n, [true, false]), w))
      (distinguishingGame (BitString.uniformList 2)
        fun w => adviceEqDistinguisher ((n, [true, false]), w)) = 3 / 4 := by
  have h1 := advantage_adviceEqDistinguisher_pure_uniformList [true, false] n
  rw [show ([true, false] : List Bool).length = 2 by rfl] at h1
  exact h1.trans (by
    rw [← NNReal.coe_inj, NNReal.coe_sub
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow))]
    norm_num)

example (n : ℕ) :
    Game.advantage
      (distinguishingGame (PMF.pure [true, false, true])
        fun w => adviceEqDistinguisher ((n, [true, false, true]), w))
      (distinguishingGame (BitString.uniformList 3)
        fun w => adviceEqDistinguisher ((n, [true, false, true]), w)) = 7 / 8 := by
  have h1 := advantage_adviceEqDistinguisher_pure_uniformList [true, false, true] n
  rw [show ([true, false, true] : List Bool).length = 3 by rfl] at h1
  exact h1.trans (by
    rw [← NNReal.coe_inj, NNReal.coe_sub
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow))]
    norm_num)

example (outLen : ℕ → ℕ) (hm : 1 ≤ outLen 0) :
    ¬ (flagBadMemberFamily outLen).NonuniformRandomToRandomWithin encBits outLen 0
      (fun _ _ _ _ => 0) := by
  obtain ⟨B, _, hB⟩ := exists_withinAdviceControl_fixedHeadDistinguisher
  exact not_nonuniformRandomToRandomWithin_flagBadMember outLen
    ⟨0, 1, 0, B, hm, le_rfl, hB 0, by norm_num⟩

example {α : Type} (enc : α ↪ List Bool) (a : α) :
    ¬ AdvicePRGWithin enc (false :: ·) (· + 1) (fun _ _ _ _ _ => 0) := by
  obtain ⟨B, _, hB⟩ := exists_withinControlProfile_gmwHeadDistinguisher enc
  exact not_advicePRGWithin_cons_false enc a ⟨0, (enc a).length, 0, 0, B, le_rfl, hB 0, by norm_num⟩

example : ¬ NonuniformPRGWithin (false :: ·) (· + 1) (fun _ _ _ => 0) := by
  obtain ⟨B, _, hB⟩ := exists_withinAdviceControl_fixedHeadDistinguisher
  exact not_nonuniformPRGWithin_cons_false ⟨0, 0, B, hB 0, by norm_num⟩

example (word : List Bool) (advice : ℕ → List Bool) :
    ¬ InversionHardWithAdviceWithin (fun _ => word) advice (fun _ _ => 0) := by
  have hPPT : IsPPTOn encAdvisedInput encBits
      (fun (_ : (ℕ × List Bool) × List Bool) => pure word) := by
    unfold encAdvisedInput encAdvisedInputWith; realize_ppt
  obtain ⟨B, _, hB⟩ := exists_withinAdviceControl_of_isPPTOn hPPT
  exact not_inversionHardWithAdviceWithin_const word advice ⟨0, B, hB 0, by norm_num⟩

example (word : List Bool) :
    ¬ NonuniformOneWayWithin (fun _ => word) (fun _ _ _ => 0) := by
  rintro ⟨-, h⟩
  have hPPT : IsPPTOn encAdvisedInput encBits
      (fun (_ : (ℕ × List Bool) × List Bool) => pure word) := by
    unfold encAdvisedInput encAdvisedInputWith; realize_ppt
  obtain ⟨B, _, hB⟩ := exists_withinAdviceControl_of_isPPTOn hPPT
  have hbound := h 0 0 B [] le_rfl _ (hB 0)
  have hsucc : Game.succProbability (ProbComp.eval
      (inversionGame (fun _ => word) (fun _ _ => pure word) 0)) = 1 := by
    simp [inversionGame, inversionExperiment, Game.succProbability, BitString.eval_sampleList]
  norm_num [hsucc] at hbound

end ConcreteNonuniform

end CslibFrontierTests.Crypto.Nonuniform
