/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.Hybrid.Sequence
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator.LFSR
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator.ModReduction
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator.NextBit
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator.Parallel
public import CslibFrontier.Crypto.Game.StageControl
public import CslibFrontier.Crypto.Game.TwoStageControl
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# Concrete Finite-Control Security Bounds and Refutations for PRGs

Quantitative finite-control `(t, ε)` security bounds, concrete reductions, asymptotic recovery, and
unconditional advantage lower-bound refutations for `PseudorandomGenerator` and its constructions
in `PseudorandomGenerator/`:

* **Finite-control predicates & asymptotic recovery (Section 1):** `WithinTwoStageNextBitControl`
  over `Encryption.StageControlProfile` alongside `WithinDistinguisherControl` and
  `oneCallControlProfile` (`CslibFrontier.Crypto.Computational.Control`), `WithinControlTimeUpTo`
  and `WithinTwoStageNextBitControl` asymptotic recovery (`prg_indistinguishable_of_controlWithin`,
  `prg_indistinguishable_of_withinControlTimeUpTo`,
  `nextBitExperiment_indistinguishable_of_controlWithin`), and `Encryption.StageControlProfile`
  lifting (`Encryption.twoStageWrapperControlProfile`, `wordNextBitTwoStageControlProfile`).
* **Modular reduction (Section 2, [BonehShoup2023], Examples 3.2–3.3, pp. 86–87):** finite-control
  lift of `modDistinguisher` (`exists_withinControlProfile_modDistinguisher`), explicit error
  surface `modWordControlError`, concrete bound `modWord_indistinguishableWithin_of_control`, and
  asymptotic recovery.
* **Next-bit unpredictability (Section 3, [BonehShoup2023], §3.5, Attack Game 3.2, Definition 3.3,
  and Theorems 3.4 & 3.6, pp. 64–67):** concrete finite-control equivalence between PRG
  indistinguishability and both random-index prediction (`NextBitUnpredictableRandomIndex`, factor
  `2` / `length n`) and two-stage next-bit prediction (`NextBitUnpredictable`, factor `1` /
  `dyadicSize (length n - 1)`), without requiring `0 < length n`.
* **Parallel composition (Section 4, [BonehShoup2023], §3.4.1, Theorem 3.2, pp. 54–59):** explicit
  `parallelDistinguisher` wrapping `sequenceTest`, finite-control `ControlProfile` certificate
  `exists_withinControlProfile_parallelDistinguisher`, and concrete error surface
  `parallelControlError`.
* **Concrete breaks & stretch separations (Section 5):** unconditional finite-control refutations
  for LFSRs (`not_prg_controlWithin_lfsr` at `1 / 2` requiring only `ComputableInPolyTime
  (PRG.LFSR.wordGenerator taps ℓ)`), trailing zero-bit appending (`padZeroBit` at `1 / 2` under
  `WithinDistinguisherControl`, `WithinTwoStageNextBitControl`, and `TwoStageControlWithin`),
  modular reduction overflow (`2 ^ L n ≤ m n` via `modOverflowDistinguisher` with exact advantage
  `1 - 2 ^ L n / m n`), and the non-stretching identity `id` vs stretching `constZeroGenerator`
  separation.

## Main definitions

* `Cslib.Crypto.WithinTwoStageNextBitControl`: finite-control admissibility for two-stage
  next-bit adversaries using `Encryption.StageControlProfile`.
* `Cslib.Crypto.wordNextBitTwoStageControlProfile`: two-stage `Encryption.StageControlProfile`
  lifted from a single-stage distinguisher profile.
* `Cslib.Crypto.parallelDistinguisher`: uniform single-sample parallel PRG reduction.
* `Cslib.Crypto.modWordControlError`, `Cslib.Crypto.parallelControlError`: concrete error surfaces
  for modular reduction and parallel PRG composition.
* `Cslib.Crypto.padZeroBit`, `Cslib.Crypto.lastZeroDistinguisher`, `Cslib.Crypto.lastZeroTwoStage`,
  `Cslib.Crypto.modOverflowDistinguisher`, `Cslib.Crypto.constZeroGenerator`,
  `Cslib.Crypto.constZeroDistinguisher`: concrete break and stretch-separation witnesses.

## Main results

* `Cslib.Crypto.prg_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.prg_indistinguishable_of_withinControlTimeUpTo`,
  `Cslib.Crypto.nextBitExperiment_indistinguishable_of_controlWithin`: concrete-to-asymptotic
  recovery theorems.
* `Cslib.Crypto.modWord_indistinguishableWithin_of_control`,
  `Cslib.Crypto.modWord_indistinguishable_of_controlWithin`: concrete and asymptotic modular
  reduction security.
* `Cslib.Crypto.nextBitPrediction_indistinguishableWithin_of_control`,
  `Cslib.Crypto.prg_indistinguishableWithin_of_nextBitRandomIndex_control`,
  `Cslib.Crypto.nextBitExperiment_indistinguishableWithin_of_prg_control`,
  `Cslib.Crypto.prg_indistinguishableWithin_of_nextBitTwoStage_control`: concrete finite-control
  next-bit equivalences and asymptotic recoveries.
* `Cslib.Crypto.parallelGenerator_indistinguishableWithin_of_control`,
  `Cslib.Crypto.parallelGenerator_indistinguishable_of_controlWithin`: concrete and asymptotic
  parallel PRG composition.
* `Cslib.Crypto.not_prg_controlWithin_lfsr`, `Cslib.Crypto.not_prg_controlWithin_padZeroBit`,
  `Cslib.Crypto.not_nextBitExperiment_twoStageControl_padZeroBit`,
  `Cslib.Crypto.not_nextBitExperiment_twoStageControlWithin_padZeroBit`,
  `Cslib.Crypto.advantage_modWord_modOverflowDistinguisher`,
  `Cslib.Crypto.not_modWord_controlWithin_of_overflow`,
  `Cslib.Crypto.not_prg_controlWithin_constZeroGenerator`: concrete refutations and sharpness
  witnesses.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 3.4, 3.5, 3.8, and 3.11.
* [O. Goldreich, *Foundations of Cryptography: Volume 1, Basic Tools*][Goldreich1998Fragments],
  Definitions 3.2.2 and 3.3.2.
-/

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

section PublicDefs

public section

/-! ### Section 1: Two-Stage Next-Bit Finite-Control Predicates -/

/-- Finite-control admissibility for a uniform two-stage next-bit adversary under
`Encryption.StageControlProfile`. -/
@[expose] def WithinTwoStageNextBitControl {σ : Type} (encσ : σ ↪ List Bool) (n : ℕ)
    (B : Encryption.StageControlProfile) (A : ℕ → TwoStage Unit ℕ (List Bool) Bool σ) : Prop :=
  WithinControlProfile (encProd encUnary encUnit) (encProd encNat encσ) n B.choose
      (fun x => (A x.1).choose x.2) ∧
    WithinControlProfile (encProd encUnary (encProd encσ encBits)) encBool n B.guess
      (fun ⟨m, s, w⟩ => (A m).guess s w)

/-- Two-stage next-bit finite-control profile produced from a single-stage distinguisher profile `B`
and a fixed stage-1 profile `chooseProfile`. -/
@[expose] def wordNextBitTwoStageControlProfile (chooseProfile : ControlProfile)
    (kGlue sGlue c d : ℕ) (B : ControlProfile) : Encryption.StageControlProfile where
  choose := chooseProfile
  guess := prepareControlProfile kGlue sGlue c d (oneCallControlProfile kGlue sGlue c d B)

/-- Uniform single-sample parallel PRG distinguisher built from `Hybrid.sequenceTest`. -/
@[expose] noncomputable def parallelDistinguisher (generator : List Bool → List Bool)
    (length count : ℕ → ℕ) (adversary : Distinguisher) : Distinguisher :=
  fun n challenge =>
    sequenceTest (BitString.sampleList (length n))
      (BitString.sampleList n >>= fun s => pure (generator s)) (count n)
      (fun xs => adversary n xs.flatten) challenge

/-- Concrete error surface for modular reduction of a uniform/PRG output word modulo `m n`. -/
@[expose] noncomputable def modWordControlError (ε : ℕ → ControlProfile → ℝ≥0)
    (m length : ℕ → ℕ) (kGlue sGlue c d : ℕ) (n : ℕ) (B : ControlProfile) : ℝ≥0 :=
  ε n (prepareControlProfile kGlue sGlue c d B) + (m n : ℝ≥0) / 2 ^ length n

/-- Concrete error surface for `count`-wise parallel PRG composition. -/
@[expose] noncomputable def parallelControlError (ε : ℕ → ControlProfile → ℝ≥0)
    (count : ℕ → ℕ) (kGlue sGlue c d : ℕ) (n : ℕ) (B : ControlProfile) : ℝ≥0 :=
  (dyadicSize (count n) : ℝ≥0) * ε n (oneCallControlProfile kGlue sGlue c d B)

/-- Simple generator appending a single constant zero bit (`false`) to the seed. -/
@[expose] def padZeroBit (seed : List Bool) : List Bool := seed ++ [false]

/-- Distinguisher reading bit `n` (falling back to `true` when out of bounds) and flipping it to
accept words ending in `false`. -/
@[expose] noncomputable def lastZeroDistinguisher : Distinguisher :=
  fun n word => pure (!word.getD n true)

/-- Two-stage next-bit predictor targeting position `n` and always predicting `false`. -/
@[expose] noncomputable def lastZeroTwoStage (n : ℕ) : TwoStage Unit ℕ (List Bool) Bool Unit where
  choose _ := pure (n, ())
  guess _ _ := pure false

/-- Modular-reduction overflow distinguisher accepting words whose length is at most `L n`
(equivalently, residues strictly below `2 ^ L n`). -/
@[expose] noncomputable def modOverflowDistinguisher (L : ℕ → ℕ) : Distinguisher :=
  fun n word => pure (decide (word.length ≤ L n))

/-- Constant all-zero generator of length `seed.length + 1`. -/
@[expose] def constZeroGenerator (seed : List Bool) : List Bool :=
  List.replicate (seed.length + 1) false

/-- Distinguisher checking whether bit `0` is `false`. -/
@[expose] noncomputable def constZeroDistinguisher : Distinguisher :=
  fun _ word => pure (!word.getD 0 true)

end

end PublicDefs

public section

/-! ### Asymptotic Recovery from Concrete Bounds -/

/-- Concrete-to-asymptotic recovery for PRGs under `WithinDistinguisherControl`. -/
theorem prg_indistinguishable_of_controlWithin {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = length word.length) (hstretch : ∀ n, n < length n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    PseudorandomGenerator generator length := by
  refine PseudorandomGenerator.of_indistinguishable hg hlen hstretch ?_
  refine indistinguishable_of_controlWithin ?_ hneg
  intro n B adversary hB
  simpa only [eval_prgRealGame, eval_prgIdealGame] using hconc n B adversary hB

/-- Concrete-to-asymptotic recovery for PRGs under length-capped scalar finite-control budgets
`WithinControlTimeUpTo encBool length`. -/
theorem prg_indistinguishable_of_withinControlTimeUpTo {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = length word.length) (hstretch : ∀ n, n < length n)
    {ε : ℕ → StageControlBudget → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      (Game.WithinControlTimeUpTo encBool length) ε)
    (hneg : ∀ budget : ℕ → StageControlBudget, StageControlBudget.IsPolynomial budget →
      Negligible fun n => ε n (budget n)) :
    PseudorandomGenerator generator length := by
  refine PseudorandomGenerator.of_indistinguishable hg hlen hstretch ?_
  intro adversary hadv
  have hl : ComputableInPolyTime length encUnary encUnary := PRG.polyTime_length hg hlen
  have hpoly : PolynomiallyBounded length := hl.polynomiallyBounded
  have hind := Game.indistinguishable_of_withinControlTimeUpTo hpoly hconc hneg adversary hadv
  simpa only [eval_prgRealGame, eval_prgIdealGame] using hind

/-- Extract polynomial `Encryption.StageControlProfile` bounds from `TwoStage.IsPPT`. -/
theorem twoStageNextBit_exists_withinControl_of_isPPT {σ : Type} {encσ : σ ↪ List Bool}
    {A : ℕ → TwoStage Unit ℕ (List Bool) Bool σ}
    (hA : TwoStage.IsPPT encUnit encNat encBits encBool encσ A) :
    ∃ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
        ∀ n, WithinTwoStageNextBitControl encσ n B A := by
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hA.choose
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hA.guess
  exact ⟨⟨B₁, B₂⟩, hB₁, hB₂, fun n => ⟨hw₁ n, hw₂ n⟩⟩

/-- Concrete-to-asymptotic recovery for `NextBitUnpredictable` from
`WithinTwoStageNextBitControl`. -/
theorem nextBitExperiment_indistinguishable_of_controlWithin
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hconc : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.IndistinguishableWithin
        (fun (A : ℕ → TwoStage Unit ℕ (List Bool) Bool σ) n =>
          ProbComp.eval (nextBitExperiment generator length (A n) n))
        (fun _ _ => PMF.uniformOfFintype Bool)
        (WithinTwoStageNextBitControl encσ) ε)
    (hneg : ∀ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B) :
    NextBitUnpredictable generator length := by
  intro σ encσ A hA
  obtain ⟨B, hch, hgu, hw⟩ := twoStageNextBit_exists_withinControl_of_isPPT hA
  exact negligible_of_le (hneg B hch hgu) fun n => hconc encσ n B A (hw n)

/-! ### Section 2: Concrete Modular Reduction ([BonehShoup2023], Ex. 3.2–3.3, pp. 86–87) -/

/-- Lift `WithinDistinguisherControl` across `modDistinguisher m` with fixed reduction constants
`(kGlue, sGlue, c, d)` independent of the adversary and security parameter. -/
theorem exists_withinControlProfile_modDistinguisher {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encNat) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (prepareControlProfile kGlue sGlue c d B)
          (modDistinguisher m adversary) := by
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, modWord (m p.1) p.2))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    have _ := computableInPolyTime_modWord hm
    realize_ppt
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinControlProfile_prepare hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => (hwrap n B _ hB).congr fun _ => rfl⟩

/-- Concrete `WithinDistinguisherControl` security bound for modular reduction of a word
distribution (e.g. a PRG output ensemble) modulo `m n` against uniform `Fin (m n)` residues. -/
theorem modWord_indistinguishableWithin_of_control
    {X : ℕ → PMF (List Bool)} {length m : ℕ → ℕ} [∀ n, NeZero (m n)]
    (hm : ComputableInPolyTime m encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hX : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (X n) (adversary n))
      (fun adversary n => distinguishingGame (BitString.uniformList (length n)) (adversary n))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame ((X n).map (modWord (m n))) (adversary n))
        (fun adversary n => distinguishingGame
          ((PMF.uniformOfFintype (Fin (m n))).map fun i => encNat i.val) (adversary n))
        WithinDistinguisherControl (modWordControlError ε m length kGlue sGlue c d) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ := exists_withinControlProfile_modDistinguisher hm
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => ?_⟩
  exact (advantage_distinguishingGame_map_modWord_le m adversary n (length n) (X n)).trans
    (add_le_add_left (hX n _ _ (hlift n B adversary hB)) _)

/-- Asymptotic recovery of `ComputationallyIndistinguishable` for modular reduction from
concrete `WithinDistinguisherControl` security. -/
theorem modWord_indistinguishable_of_controlWithin
    {X : ℕ → PMF (List Bool)} {length m : ℕ → ℕ} [∀ n, NeZero (m n)]
    (hm : ComputableInPolyTime m encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hX : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (X n) (adversary n))
      (fun adversary n => distinguishingGame (BitString.uniformList (length n)) (adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B)
    (hmodNeg : Negligible fun n => (m n : ℝ≥0) / 2 ^ length n) :
    ComputationallyIndistinguishable
      (fun n => (X n).map (modWord (m n)))
      (fun n => (PMF.uniformOfFintype (Fin (m n))).map fun i => encNat i.val) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ := modWord_indistinguishableWithin_of_control hm hX
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  exact (hneg _ (polynomiallyBounded_prepareSteps hB)).add hmodNeg

/-! ### Section 3: Next-Bit Prediction Equivalence ([BonehShoup2023], §3.5, Thms. 3.4 & 3.6) -/

private theorem prg_advantage_eq_zero_of_length_eq_zero
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ word, (generator word).length = length word.length)
    (adversary : Distinguisher) {n : ℕ} (h0 : length n = 0) :
    Game.advantage (ProbComp.eval (prgRealGame generator adversary n))
      (ProbComp.eval (prgIdealGame length adversary n)) = 0 := by
  have heq : generatorEnsemble generator n = BitString.uniformList (length n) := by
    rw [h0, generatorEnsemble, BitString.uniformList]
    have hmap : (BitString.uniformList n).map generator = PMF.pure ([] : List Bool) :=
      (PMF.map_congr_on_support (BitString.uniformList n) generator (fun _ => ([] : List Bool))
        fun seed hseed => List.eq_nil_of_length_eq_zero ((hlen seed).trans (by
          rw [BitString.length_of_mem_support_uniformList hseed, h0]))).trans
        (PMF.map_const _ _)
    have hzero : (PMF.uniformOfFintype (Fin 0 → Bool)).map List.ofFn =
        PMF.pure ([] : List Bool) :=
      (PMF.map_congr_on_support _ List.ofFn (fun _ => ([] : List Bool)) fun x _ =>
        List.eq_nil_of_length_eq_zero (by simp)).trans (PMF.map_const _ _)
    exact hmap.trans hzero.symm
  rw [eval_prgRealGame, eval_prgIdealGame, heq, Game.advantage_self]

/-- Lift `WithinDistinguisherControl` across `wordNextBitPredictor length` with fixed constants
`(kGlue, sGlue, c, d)` independent of the adversary and security parameter. -/
theorem exists_withinControlProfile_wordNextBitPredictor {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (oneCallControlProfile kGlue sGlue c d B)
          (wordNextBitPredictor length adversary) := by
  let samp : ℕ × List Bool → ProbComp (Bool × List Bool) := fun p => do
    let candidate ← ProbComp.uniform Bool
    let suffix ← BitString.sampleList (length p.1 - (p.2.length + 1))
    return (candidate, suffix)
  let prep : (ℕ × List Bool) × (Bool × List Bool) → ℕ × List Bool := fun ⟨p, cs⟩ =>
    if p.2.length < length p.1 then (p.1, p.2 ++ cs.1 :: cs.2) else (p.1, [])
  let post : ((ℕ × List Bool) × (Bool × List Bool)) × Bool → Bool := fun ⟨⟨p, cs⟩, accept⟩ =>
    if p.2.length < length p.1 then (if accept then cs.1 else !cs.1) else cs.1
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encBool encBits) samp := by
    realize_ppt [samp]
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) (encProd encBool encBits))
      (encProd encUnary encBits) := by
    realize_ppt [prep]
  have hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encUnary encBits) (encProd encBool encBits)) encBool) encBool := by
    realize_ppt [post]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_oneCallWrapper_controlTime hsamp hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => (hwrap n B adversary hB).congr ?_⟩
  rintro ⟨m, prefixBits⟩
  rw [eval_wordNextBitPredictor]
  by_cases hlt : prefixBits.length < length m
  · simp only [samp, prep, post, hlt, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rfl
  · simp only [samp, prep, post, hlt, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_const, PMF.bind_pure]

/-- Lift `WithinDistinguisherControl` across `nextBitDistinguisher length` with fixed constants
`(kGlue, sGlue, c, d)` independent of the predictor and security parameter. -/
theorem exists_withinControlProfile_nextBitDistinguisher {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (predictor : Distinguisher),
        WithinDistinguisherControl n B predictor →
        WithinDistinguisherControl n (oneCallControlProfile kGlue sGlue c d B)
          (nextBitDistinguisher length predictor) := by
  let samp : ℕ × List Bool → ProbComp (ℕ × Bool) := fun p => do
    let i ← ProbComp.sampleDyadicIndex (length p.1 - 1)
    let coin ← ProbComp.uniform Bool
    return (i, coin)
  let cond : (ℕ × List Bool) × (ℕ × Bool) → Bool := fun x =>
    if 0 < length x.1.1 then decide (x.2.1 < length x.1.1) else false
  let prep : (ℕ × List Bool) × (ℕ × Bool) → ℕ × List Bool := fun x =>
    if cond x then (x.1.1, x.1.2.take (min (length x.1.1) x.2.1)) else (x.1.1, [])
  let post : ((ℕ × List Bool) × (ℕ × Bool)) × Bool → Bool := fun z =>
    let idx := min (length z.1.1.1) z.1.2.1
    if cond z.1 then decide (z.2 = z.1.1.2.getD idx false) else z.1.2.2
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encNat encBool) samp := by
    realize_ppt [samp]
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) (encProd encNat encBool)) (encProd encUnary encBits) := by
    realize_ppt [prep, cond]
  have hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encUnary encBits) (encProd encNat encBool)) encBool) encBool := by
    realize_ppt [post, cond]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_oneCallWrapper_controlTime hsamp hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B predictor hB => (hwrap n B predictor hB).congr ?_⟩
  rintro ⟨m, word⟩
  rw [eval_nextBitDistinguisher]
  by_cases hpos : 0 < length m
  · simp only [pmf_norm, samp, cond, prep, post, hpos, ↓reduceIte,
      ProbComp.eval_sampleDyadicIndex, ProbComp.eval_uniform]
    refine congrArg _ (funext fun i => ?_)
    by_cases hi : i.val < length m
    · have hmin : min (length m) i.val = i.val := Nat.min_eq_right hi.le
      simp only [hi, hmin, decide_true, ↓reduceIte, PMF.bind_const]
      exact (PMF.bind_pure_comp _ _).symm
    · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, PMF.bind_const,
        PMF.bind_pure]
  · simp only [pmf_norm, samp, cond, prep, post, hpos, ↓reduceIte, Bool.false_eq_true,
      ProbComp.eval_uniform, PMF.bind_const, PMF.bind_pure]

/-- Concrete `WithinDistinguisherControl` bound on random-index next-bit prediction derived from
concrete PRG indistinguishability (loss factor `2`, [BonehShoup2023], §3.5, Thm. 3.4, p. 64). -/
theorem nextBitPrediction_indistinguishableWithin_of_control
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun predictor n => nextBitPredictionGame generator length predictor n)
        (fun _ _ => PMF.uniformOfFintype Bool)
        WithinDistinguisherControl
        (fun n B => 2 * ε n (oneCallControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ :=
    exists_withinControlProfile_nextBitDistinguisher hl
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B predictor hB => ?_⟩
  by_cases hpos : 0 < length n
  · exact (guessingAdvantage_nextBitPredictionGame_le generator length predictor hpos).trans
      (mul_le_mul_of_nonneg_left (hPRG n _ _ (hlift n B predictor hB)) (by positivity))
  · simp [nextBitPredictionGame, hpos]

/-- Concrete `WithinDistinguisherControl` PRG indistinguishability derived from concrete
random-index next-bit unpredictability (loss factor `length n`, [BonehShoup2023], §3.5, Thm. 3.6,
p. 67). -/
theorem prg_indistinguishableWithin_of_nextBitRandomIndex_control
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary)
    (hlen : ∀ word, (generator word).length = length word.length)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPred : Game.IndistinguishableWithin
      (fun predictor n => nextBitPredictionGame generator length predictor n)
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
        WithinDistinguisherControl
        (fun n B => (length n : ℝ≥0) * ε n (oneCallControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ :=
    exists_withinControlProfile_wordNextBitPredictor hl
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => ?_⟩
  by_cases hpos : 0 < length n
  · have hle := hPred n _ _ (hlift n B adversary hB)
    rw [show Game.advantage (nextBitPredictionGame generator length
        (wordNextBitPredictor length adversary) n) (PMF.uniformOfFintype Bool) =
        Game.guessingAdvantage (nextBitPredictionGame generator length
        (wordNextBitPredictor length adversary) n) from rfl,
      guessingAdvantage_nextBitPredictionGame_wordNextBitPredictor hlen adversary hpos] at hle
    have hlenPos : (0 : ℝ≥0) < length n := Nat.cast_pos.mpr hpos
    exact ((div_le_iff₀ hlenPos).mp hle).trans_eq (mul_comm _ _)
  · rw [prg_advantage_eq_zero_of_length_eq_zero hlen adversary (Nat.eq_zero_of_not_pos hpos)]
    positivity

/-- Asymptotic recovery of `NextBitUnpredictableRandomIndex` from concrete PRG security. -/
theorem nextBitRandomIndex_of_controlWithin {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    NextBitUnpredictableRandomIndex generator length := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ :=
    nextBitPrediction_indistinguishableWithin_of_control hl hPRG
  intro predictor hpred
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hpred
  have hbound : Negligible fun n => ε n (oneCallControlProfile kGlue sGlue c d B) :=
    hneg _ (polynomiallyBounded_oneCallControlProfile hB)
  have hmul : Negligible fun n => 2 * ε n (oneCallControlProfile kGlue sGlue c d B) := by
    negligible
  exact negligible_of_le hmul fun n => by simpa using hconc n B predictor (hw n)

/-- Asymptotic recovery of `PseudorandomGenerator` from concrete random-index next-bit
unpredictability under `WithinDistinguisherControl`. -/
theorem prg_of_nextBitRandomIndex_controlWithin {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = length word.length) (hstretch : ∀ n, n < length n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPred : Game.IndistinguishableWithin
      (fun predictor n => nextBitPredictionGame generator length predictor n)
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    PseudorandomGenerator generator length := by
  have hl : ComputableInPolyTime length encUnary encUnary := PRG.polyTime_length hg hlen
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ :=
    prg_indistinguishableWithin_of_nextBitRandomIndex_control hl hlen hPred
  refine prg_indistinguishable_of_controlWithin hg hlen hstretch hconc fun B hB => ?_
  have hbound : Negligible fun n => ε n (oneCallControlProfile kGlue sGlue c d B) :=
    hneg _ (polynomiallyBounded_oneCallControlProfile hB)
  negligible

/-- Lift `WithinDistinguisherControl` across `wordNextBitTwoStage length` with fixed stage-1
profile `chooseProfile` and fixed stage-2 overheads `(kGlue, sGlue, c, d)`. -/
theorem exists_withinTwoStageNextBitControl_wordNextBitTwoStage {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary) :
    ∃ (chooseProfile : ControlProfile) (kGlue sGlue c d : ℕ),
      PolynomiallyBounded chooseProfile.profile ∧ 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinTwoStageNextBitControl encUnit n
          (wordNextBitTwoStageControlProfile chooseProfile kGlue sGlue c d B)
          (wordNextBitTwoStage length adversary) := by
  have hchoose : IsPPTOn (encProd encUnary encUnit) (encProd encNat encUnit)
      (fun x : ℕ × Unit => do
        let i ← ProbComp.sampleDyadicIndex (length x.1 - 1)
        return (i, ())) := by
    realize_ppt
  obtain ⟨chooseProfile, hpoly, hwChoose⟩ := exists_withinControlProfile_of_isPPTOn hchoose
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hguess⟩ :=
    exists_withinControlProfile_wordNextBitPredictor hl
  have hprep : ComputableInPolyTime (fun x : ℕ × Unit × List Bool => (x.1, x.2.2))
      (encProd encUnary (encProd encUnit encBits)) (encProd encUnary encBits) := by
    realize_ppt
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, hprepLift⟩ := exists_prepare_controlTime hprep
  let kGlue := max k₁ (t₂ + 2)
  let sGlue := max s₁ (s₂ + compOverheadStates)
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨chooseProfile, kGlue, sGlue, c, d, hpoly, by omega, by omega, fun n B adversary hB => ?_⟩
  refine ⟨(hwChoose n).congr (fun _ => ?_), ?_⟩
  · rw [eval_wordNextBitTwoStage_choose]
    simp only [ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, ProbComp.eval_pure,
      PMF.bind_map, Function.comp_def]
    exact (PMF.bind_pure_comp _ _).symm
  have hg : WithinControlProfile (encProd encUnary encBits) encBool n
      (oneCallControlProfile kGlue sGlue c d B)
      (fun p => (wordNextBitTwoStage length adversary p.1).guess () p.2) :=
    ((hguess n B adversary hB).mono
      (by dsimp [oneCallControlProfile]; omega)
      (by dsimp [oneCallControlProfile]; omega)
      (fun _ => oneCallControlSteps_le (by omega) (by omega) (fun _ => le_rfl) _)).congr
      (fun _ => by rw [wordNextBitTwoStage_guess])
  exact (hprepLift hg).mono
    (by dsimp [wordNextBitTwoStageControlProfile, prepareControlProfile]; omega)
    (by dsimp [wordNextBitTwoStageControlProfile, prepareControlProfile]; omega)
    fun m => by
      have hg₁ : gluePoly c₂ d₂ (encProd encUnary (encProd encUnit encBits) m).length ≤
          gluePoly c d (encProd encUnary (encProd encUnit encBits) m).length :=
        gluePoly_mono (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁) le_rfl
      have hs₁ := stepEnvelope_mono (oneCallControlProfile kGlue sGlue c d B).profile hg₁
      dsimp only [wordNextBitTwoStageControlProfile, prepareControlProfile, prepareSteps]
      omega

private theorem computesInControlTimeOn_of_enc_eq {A B C D : Type}
    {encA : A ↪ List Bool} {encB : B ↪ List Bool} {encC : C ↪ List Bool} {encD : D ↪ List Bool}
    {t s : ℕ} {T : ℕ → ℕ} {progA : A → ProbComp C} {progB : B → ProbComp D}
    (h : ComputesInControlTimeOn encB encD t s (fun b => T (encB b).length) progB)
    (mapIn : A → B) (hin : ∀ a, encA a = encB (mapIn a))
    (hout : ∀ a, PMF.map encC (ProbComp.eval (progA a)) =
      PMF.map encD (ProbComp.eval (progB (mapIn a)))) :
    ComputesInControlTimeOn encA encC t s (fun a => T (encA a).length) progA := by
  rcases h with ⟨k, S, hfin, m, hk, hs, hm⟩
  refine ⟨k, S, hfin, m, hk, hs, fun a => ?_⟩
  have ha := hm (mapIn a)
  dsimp only at ha ⊢
  rwa [hin a, hout a]

private abbrev nbStage2 {σ : Type} (encσ : σ ↪ List Bool) :=
  encProd (encProd encUnary encBits) (encProd encNat encσ)

private abbrev nbStage3 {σ : Type} (encσ : σ ↪ List Bool) :=
  encProd (nbStage2 encσ) encBool

private abbrev nbStage4 :=
  encProd (encProd (encProd encUnary encBits) (encProd encNat encBool)) encBool

/-- Lift `WithinTwoStageNextBitControl` across `twoStageNextBitDistinguisher length` with fixed
overheads `(kGlue, sGlue, c, d)` independent of the adversary, its state type `σ`, and the
security parameter. -/
theorem exists_withinDistinguisherControl_twoStageNextBitDistinguisher
    {length : ℕ → ℕ} (hl : ComputableInPolyTime length encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {σ : Type} {encσ : σ ↪ List Bool} (n : ℕ) (B : Encryption.StageControlProfile)
        (adversary : ℕ → TwoStage Unit ℕ (List Bool) Bool σ),
        WithinTwoStageNextBitControl encσ n B adversary →
        WithinDistinguisherControl n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
          (twoStageNextBitDistinguisher length adversary) := by
  let prepChoose : ℕ × List Bool → ℕ × Unit := fun p => (p.1, ())
  let sampCoin : (ℕ × List Bool) × (ℕ × List Bool) → ProbComp Bool :=
    fun _ => ProbComp.uniform Bool
  let prepGuessBits : ((ℕ × List Bool) × (ℕ × List Bool)) × Bool → ℕ × List Bool × List Bool :=
    fun ⟨⟨p, i, st⟩, _⟩ => if min (length p.1) i < length p.1 then
      (p.1, st, p.2.take (min (length p.1) i)) else (p.1, st, [])
  let keepS3 : ((ℕ × List Bool) × (ℕ × List Bool)) × Bool → (ℕ × List Bool) × ℕ × Bool :=
    fun ⟨⟨p, i, _⟩, coin⟩ => (p, i, coin)
  let post : ((ℕ × List Bool) × ℕ × Bool) × Bool → Bool := fun ⟨⟨p, i, coin⟩, g⟩ =>
    if min (length p.1) i < length p.1 then decide (g = p.2.getD (min (length p.1) i) false)
    else coin
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := Encryption.exists_keep_prep_controlTime
    (by realize_ppt [prepChoose] :
      ComputableInPolyTime prepChoose (encProd encUnary encBits) (encProd encUnary encUnit))
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keep_ppt_controlTime
    (by realize_ppt [sampCoin] : IsPPTOn (nbStage2 encBits) encBool sampCoin)
  obtain ⟨t₃p, s₃p, c₃p, d₃p, hc₃p, hd₃p, h3p⟩ := exists_pure_controlTime
    (by realize_ppt [prepGuessBits] : ComputableInPolyTime prepGuessBits
      (nbStage3 encBits) (encProd encUnary (encProd encBits encBits)))
  obtain ⟨t₃k, s₃k, c₃k, d₃k, hc₃k, hd₃k, h3k⟩ := exists_keep_controlTime_of_enc
    (by realize_ppt [keepS3] : ComputableInPolyTime keepS3 (nbStage3 encBits) (nbStage2 encBool))
  obtain ⟨t₄, s₄, c₄, d₄, hc₄, hd₄, h4⟩ := exists_pure_controlTime
    (by realize_ppt [post] : ComputableInPolyTime post nbStage4 encBool)
  let c := c₁ + c₂ + c₃p + c₃k + c₄
  let d := d₁ + d₂ + d₃p + d₃k + d₄
  refine ⟨t₄ + (t₃k + t₃p + 2 + (t₂ + t₁ + 2) + 2) + 2,
    s₁ + s₂ + compOverheadStates + (s₃k + s₃p + compOverheadStates) + compOverheadStates +
      s₄ + compOverheadStates, c, d, by omega, by omega,
    fun {σ} {encσ} n B adversary ⟨hch, hgu⟩ => ?_⟩
  let prepGuess : ((ℕ × List Bool) × (ℕ × σ)) × Bool → ℕ × σ × List Bool :=
    fun ⟨⟨p, i, st⟩, _⟩ => if min (length p.1) i < length p.1 then
      (p.1, st, p.2.take (min (length p.1) i)) else (p.1, st, [])
  let toB₂ : (ℕ × List Bool) × (ℕ × σ) → (ℕ × List Bool) × (ℕ × List Bool) :=
    fun ⟨p, i, s⟩ => (p, i, encσ s)
  let toB₃ : ((ℕ × List Bool) × (ℕ × σ)) × Bool → ((ℕ × List Bool) × (ℕ × List Bool)) × Bool :=
    fun ⟨z, b⟩ => (toB₂ z, b)
  have hs1 := (h1 hch).mono le_rfl le_rfl fun _ =>
    Encryption.twoStageStep1_le (c := c₁) (d := d₁) (c' := c) (d' := d)
      (by dsimp [c]; omega) (by dsimp [d]; omega) (fun _ => le_rfl) _
  have hp2 : ComputesInControlTimeOn (nbStage2 encσ) (nbStage3 encσ) t₂ s₂
      (fun z => 2 * gluePoly c₂ d₂ (nbStage2 encσ z).length)
      (fun z => (fun b => (z, b)) <$> ProbComp.uniform Bool) :=
    computesInControlTimeOn_of_enc_eq (T := fun m => 2 * gluePoly c₂ d₂ m) h2 toB₂
      (fun _ => rfl) fun _ => by simp only [sampCoin, ProbComp.eval_map, PMF.map_comp,
        Function.comp_def, encProd_apply, toB₂, encBits_apply]
  have hs2 := hp2.mono le_rfl le_rfl fun _ => Nat.mul_le_mul_left 2 (gluePoly_mono
    (c := c₂) (d := d₂) (c' := c) (d' := d) (by dsimp [c]; omega) (by dsimp [d]; omega) le_rfl)
  have hp3 : ComputesInControlTimeOn (nbStage3 encσ) (encProd encUnary (encProd encσ encBits))
      t₃p s₃p (fun z => gluePoly c₃p d₃p (nbStage3 encσ z).length) (fun z => pure (prepGuess z)) :=
    computesInControlTimeOn_of_enc_eq (T := fun m => gluePoly c₃p d₃p m) h3p toB₃
      (fun _ => rfl) fun ⟨⟨p, i, s⟩, _⟩ => by
        simp only [prepGuess, prepGuessBits, toB₃, toB₂, ProbComp.eval_pure, PMF.pure_map,
          encProd_apply]
        split_ifs <;> simp [encBits_apply]
  have hs3 : ComputesInControlTimeOn (nbStage3 encσ) nbStage4
      (t₃k + (B.guess.tapes + t₃p + 2)) (s₃k + (s₃p + B.guess.states + compOverheadStates))
      (fun z => Encryption.twoStageStep1 c d B.guess.profile (nbStage3 encσ z).length)
      (fun z => (fun g => (keepS3 (toB₃ z), g)) <$>
        (pure (prepGuess z) >>= fun ⟨m, s, w⟩ => (adversary m).guess s w)) := by
    refine (h3k (f := toB₃) (fun _ => rfl) (hp3.bind hgu
      (t₂' := fun z => stepEnvelope B.guess.profile (gluePoly c₃p d₃p (nbStage3 encσ z).length))
      fun z x hx => by
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
        rw [hx]
        exact le_stepEnvelope B.guess.profile
          (hp3.length_le z (by simp [ProbComp.eval_pure])))).mono le_rfl le_rfl fun z => ?_
    have hg3p := gluePoly_mono (c := c₃p) (d := d₃p) (c' := c) (d' := d)
      (by dsimp [c]; omega) (by dsimp [d]; omega) (le_refl (nbStage3 encσ z).length)
    have hg3k := gluePoly_mono (c := c₃k) (d := d₃k) (c' := c) (d' := d)
      (by dsimp [c]; omega) (by dsimp [d]; omega) (le_refl (nbStage3 encσ z).length)
    have hst3 := stepEnvelope_mono B.guess.profile hg3p
    dsimp only [Encryption.twoStageStep1]; omega
  have hs4 := h4.mono le_rfl le_rfl fun _ => gluePoly_mono (c := c₄) (d := d₄)
    (c' := c) (d' := d) (by dsimp [c]; omega) (by dsimp [d]; omega) le_rfl
  have h12 := hs1.bind_seqTime (fun _ _ h => Nat.mul_le_mul_left 2 (gluePoly_mono_right c d h)) hs2
  have hcomb := (h12.bind_seqTime (Encryption.twoStageStep1_mono c d B.guess.profile)
    hs3).bind_seqTime (gluePoly_mono_right c d) hs4
  refine (hcomb.mono (by dsimp [Encryption.twoStageWrapperControlProfile]; omega)
    (by dsimp [Encryption.twoStageWrapperControlProfile]; omega) fun _ => le_rfl).congr ?_
  rintro ⟨m, word⟩
  rw [eval_twoStageNextBitDistinguisher_eq]
  simp only [pmf_norm, prepChoose, keepS3, prepGuess, post, toB₃, toB₂, ProbComp.eval_uniform]
  refine congrArg _ (funext fun ⟨i, st⟩ => ?_)
  by_cases hi : i < length m
  · simp only [Nat.min_eq_right hi.le, hi, ↓reduceIte, PMF.bind_const]
    exact (PMF.bind_pure_comp _ _).symm
  · simp only [Nat.min_eq_left (Nat.le_of_not_lt hi), hi, lt_irrefl, ↓reduceIte,
      PMF.bind_const, PMF.bind_pure]

/-- Concrete two-stage next-bit prediction bound derived from concrete `WithinDistinguisherControl`
PRG indistinguishability (loss factor `1`, [BonehShoup2023], §3.5, Thm. 3.4, p. 64). -/
theorem nextBitExperiment_indistinguishableWithin_of_prg_control
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {σ : Type} (encσ : σ ↪ List Bool),
        Game.IndistinguishableWithin
          (fun (A : ℕ → TwoStage Unit ℕ (List Bool) Bool σ) n =>
            ProbComp.eval (nextBitExperiment generator length (A n) n))
          (fun _ _ => PMF.uniformOfFintype Bool)
          (WithinTwoStageNextBitControl encσ)
          (fun n B => ε n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ :=
    exists_withinDistinguisherControl_twoStageNextBitDistinguisher hl
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun _ n B A hB => ?_⟩
  rw [show Game.advantage (ProbComp.eval (nextBitExperiment generator length (A n) n))
      (PMF.uniformOfFintype Bool) =
      Game.guessingAdvantage (ProbComp.eval (nextBitExperiment generator length (A n) n))
      from rfl,
    guessingAdvantage_nextBitExperiment_eq]
  exact hPRG n _ _ (hlift n B A hB)

/-- Concrete `WithinDistinguisherControl` PRG bound derived from concrete two-stage next-bit
unpredictability (`WithinTwoStageNextBitControl`, loss `dyadicSize (length n - 1)`,
[BonehShoup2023], §3.5, Thm. 3.6, p. 67). -/
theorem prg_indistinguishableWithin_of_nextBitTwoStage_control
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary)
    (hlen : ∀ word, (generator word).length = length word.length)
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hPred : Game.IndistinguishableWithin
      (fun (A : ℕ → TwoStage Unit ℕ (List Bool) Bool Unit) n =>
        ProbComp.eval (nextBitExperiment generator length (A n) n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (WithinTwoStageNextBitControl encUnit) ε) :
    ∃ (chooseProfile : ControlProfile) (kGlue sGlue c d : ℕ),
      PolynomiallyBounded chooseProfile.profile ∧ 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
        WithinDistinguisherControl
        (fun n B => (dyadicSize (length n - 1) : ℝ≥0) *
          ε n (wordNextBitTwoStageControlProfile chooseProfile kGlue sGlue c d B)) := by
  obtain ⟨chooseProfile, kGlue, sGlue, c, d, hpoly, hc, hd, hlift⟩ :=
    exists_withinTwoStageNextBitControl_wordNextBitTwoStage hl
  refine ⟨chooseProfile, kGlue, sGlue, c, d, hpoly, hc, hd, fun n B adversary hB => ?_⟩
  by_cases hpos : 0 < length n
  · have hle := hPred n _ _ (hlift n B adversary hB)
    rw [show Game.advantage (ProbComp.eval (nextBitExperiment generator length
          (wordNextBitTwoStage length adversary n) n)) (PMF.uniformOfFintype Bool) =
        Game.guessingAdvantage (ProbComp.eval (nextBitExperiment generator length
          (wordNextBitTwoStage length adversary n) n)) from rfl,
      guessingAdvantage_nextBitExperiment_wordNextBitTwoStage hlen adversary hpos] at hle
    have hdyPos : (0 : ℝ≥0) < dyadicSize (length n - 1) :=
      Nat.cast_pos.mpr (Probability.dyadicSize_pos (length n - 1))
    exact ((div_le_iff₀ hdyPos).mp hle).trans_eq (mul_comm _ _)
  · rw [prg_advantage_eq_zero_of_length_eq_zero hlen adversary (Nat.eq_zero_of_not_pos hpos)]
    positivity

/-- Asymptotic recovery of `NextBitUnpredictable` from concrete PRG security under
`WithinDistinguisherControl`. -/
theorem nextBitTwoStage_of_prg_controlWithin {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hl : ComputableInPolyTime length encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    NextBitUnpredictable generator length := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ :=
    nextBitExperiment_indistinguishableWithin_of_prg_control hl hPRG
  exact nextBitExperiment_indistinguishable_of_controlWithin hconc fun B hch hgu =>
    hneg _ (Encryption.polynomiallyBounded_twoStageWrapperSteps hch hgu)

/-- Asymptotic recovery of `PseudorandomGenerator` from concrete two-stage next-bit
unpredictability (`WithinTwoStageNextBitControl`). -/
theorem prg_of_nextBitTwoStage_controlWithin {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = length word.length) (hstretch : ∀ n, n < length n)
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hPred : Game.IndistinguishableWithin
      (fun (A : ℕ → TwoStage Unit ℕ (List Bool) Bool Unit) n =>
        ProbComp.eval (nextBitExperiment generator length (A n) n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (WithinTwoStageNextBitControl encUnit) ε)
    (hneg : ∀ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B) :
    PseudorandomGenerator generator length := by
  have hl : ComputableInPolyTime length encUnary encUnary := PRG.polyTime_length hg hlen
  obtain ⟨chooseProfile, kGlue, sGlue, c, d, hpoly, -, -, hconc⟩ :=
    prg_indistinguishableWithin_of_nextBitTwoStage_control hl hlen hPred
  refine prg_indistinguishable_of_controlWithin hg hlen hstretch hconc fun B hB => ?_
  obtain ⟨c₀, d₀, hle⟩ := polynomiallyBounded_iff_le.mp hl.polynomiallyBounded
  have hsub : PolynomiallyBounded (fun n => length n - 1) :=
    PolynomiallyBounded.of_forall_le c₀ d₀ fun n => (Nat.sub_le (length n) 1).trans (hle n)
  have hdy : PolynomiallyBounded (fun n => dyadicSize (length n - 1)) :=
    Probability.dyadicSize_polynomiallyBounded.comp hsub
  have hbound : Negligible fun n =>
      ε n (wordNextBitTwoStageControlProfile chooseProfile kGlue sGlue c d B) :=
    hneg _ hpoly (polynomiallyBounded_prepareSteps (polynomiallyBounded_oneCallControlProfile hB))
  exact hbound.polynomiallyBounded_mul hdy

/-! ### Section 4: Concrete Parallel Composition ([BonehShoup2023], Thm. 3.2, pp. 54–59) -/

/-- Lift `WithinDistinguisherControl` across `parallelDistinguisher` with fixed reduction
constants `(kGlue, sGlue, c, d)` independent of `adversary` and `n`. -/
theorem exists_withinControlProfile_parallelDistinguisher
    {generator : List Bool → List Bool} {length count : ℕ → ℕ}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hl : ComputableInPolyTime length encUnary encUnary)
    (hc : ComputableInPolyTime count encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (oneCallControlProfile kGlue sGlue c d B)
          (parallelDistinguisher generator length count adversary) := by
  let samp : ℕ × List Bool → ProbComp (ℕ × List (List Bool)) := fun p => do
    let split ← ProbComp.sampleDyadicIndex (count p.1)
    if split < count p.1 then
      let front ← OracleComp.replicate split (BitString.sampleList (length p.1))
      let back ← OracleComp.replicate (count p.1 - split - 1)
        (BitString.sampleList p.1 >>= fun s => pure (generator s))
      return (split, front ++ p.2 :: back)
    else
      return (split, [])
  let prep : (ℕ × List Bool) × (ℕ × List (List Bool)) → ℕ × List Bool :=
    fun ⟨p, _, rows⟩ => (p.1, rows.flatten)
  let post : ((ℕ × List Bool) × (ℕ × List (List Bool))) × Bool → Bool :=
    fun ⟨⟨p, split, _⟩, accept⟩ => if split < count p.1 then accept else false
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encUnary (encList encBits)) samp := by
    realize_ppt [samp]
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) (encProd encUnary (encList encBits)))
      (encProd encUnary encBits) := by
    realize_ppt [prep]
  have hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encUnary encBits) (encProd encUnary (encList encBits))) encBool)
      encBool := by
    realize_ppt [post]
  obtain ⟨kGlue, sGlue, c, d, h1, h2, hwrap⟩ := exists_oneCallWrapper_controlTime hsamp hprep hpost
  refine ⟨kGlue, sGlue, c, d, h1, h2, fun n B adversary hB => (hwrap n B adversary hB).congr ?_⟩
  rintro ⟨m, challenge⟩
  simp only [samp, prep, post, parallelDistinguisher, sequenceTest, spliceTest,
    ProbComp.eval_bind, PMF.bind_bind]
  refine congrArg _ (funext fun split => ?_)
  by_cases hlt : split < count m
  · simp only [hlt, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure,
      PMF.pure_bind, List.flatten_append, List.flatten_cons]
    refine congrArg _ (funext fun front => congrArg _ (funext fun back => ?_))
    simp only [PMF.bind_pure]
  · simp [hlt, ProbComp.eval_pure, PMF.bind_const]

/-- Concrete `WithinDistinguisherControl` security bound for `count`-wise parallel PRG
composition ([BonehShoup2023], Thm. 3.2, pp. 54–59). -/
theorem parallelGenerator_indistinguishableWithin_of_control
    {generator : List Bool → List Bool} {length count : ℕ → ℕ}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hl : ComputableInPolyTime length encUnary encUnary)
    (hc : ComputableInPolyTime count encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame
          ((BitString.uniformList (count n * n)).map (parallelGenerator generator (count n) n))
          (adversary n))
        (fun adversary n => distinguishingGame
          (BitString.uniformList (count n * length n)) (adversary n))
        WithinDistinguisherControl (parallelControlError ε count kGlue sGlue c d) := by
  obtain ⟨kGlue, sGlue, c, d, h1, h2, hlift⟩ :=
    exists_withinControlProfile_parallelDistinguisher hg hl hc
  refine ⟨kGlue, sGlue, c, d, h1, h2, fun n B adversary hB => ?_⟩
  let orig := BitString.sampleList n >>= fun s => pure (generator s)
  let repl := BitString.sampleList (length n)
  have hreal : distinguishingGame
      ((BitString.uniformList (count n * n)).map (parallelGenerator generator (count n) n))
      (adversary n) =
      ProbComp.eval (OracleComp.replicate (count n) orig >>= fun xs => adversary n xs.flatten) := by
    have heval := eval_replicate_sampleList_bind_flatten generator (count n) n
    rw [distinguishingGame_eq_bind, ← heval, ProbComp.eval_bind, PMF.monad_bind_eq_bind,
      PMF.bind_bind]
    simp only [orig, ProbComp.eval_pure, PMF.pure_bind]
    exact (ProbComp.eval_bind _ _).symm
  have hideal : distinguishingGame (BitString.uniformList (count n * length n)) (adversary n) =
      ProbComp.eval (OracleComp.replicate (count n) repl >>= fun xs => adversary n xs.flatten) := by
    have hunif : ProbComp.eval
        (OracleComp.replicate (count n) repl >>= fun xs => pure xs.flatten) =
        BitString.uniformList (count n * length n) := by
      rw [ProbComp.eval_bind]
      simpa [repl, ProbComp.eval_pure, PMF.map, Function.comp_def] using
        ProbComp.eval_replicate_sampleList_flatten (count n) (length n)
    rw [distinguishingGame_eq_bind, ← hunif, ProbComp.eval_bind, PMF.monad_bind_eq_bind,
      PMF.bind_bind]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    exact (ProbComp.eval_bind _ _).symm
  dsimp only
  rw [hreal, hideal]
  have hseq := sequenceTest_advantage repl orig (count n) (fun xs => adversary n xs.flatten)
  have hred := hPRG n _ _ (hlift n B adversary hB)
  have hred' : Experiment.advantage (orig >>= sequenceTest repl orig (count n)
      (fun xs => adversary n xs.flatten))
      (repl >>= sequenceTest repl orig (count n) (fun xs => adversary n xs.flatten)) ≤
      ε n (oneCallControlProfile kGlue sGlue c d B) := by
    refine le_trans (le_of_eq ?_) hred
    simp only [Experiment.advantage, eval_prgRealGame, eval_prgIdealGame,
      distinguishingGame_eq_bind, ProbComp.eval_bind, parallelDistinguisher,
      BitString.eval_sampleList, generatorEnsemble, orig, repl]
    congr 2
  exact hseq.le.trans (mul_le_mul_of_nonneg_left hred' (by positivity))

/-- Asymptotic recovery of `ComputationallyIndistinguishable` for `parallelGenerator` from
concrete `WithinDistinguisherControl` PRG security. -/
theorem parallelGenerator_indistinguishable_of_controlWithin
    {generator : List Bool → List Bool} {length count : ℕ → ℕ}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hl : ComputableInPolyTime length encUnary encUnary)
    (hc : ComputableInPolyTime count encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    ComputationallyIndistinguishable
      (fun n => (BitString.uniformList (count n * n)).map
        (parallelGenerator generator (count n) n))
      (fun n => BitString.uniformList (count n * length n)) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ :=
    parallelGenerator_indistinguishableWithin_of_control hg hl hc hPRG
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hbound : Negligible fun n => ε n (oneCallControlProfile kGlue sGlue c d B) :=
    hneg _ (polynomiallyBounded_oneCallControlProfile hB)
  negligible [parallelControlError]

/-! ### Section 5: Concrete Breaks, Strict `< 1` Regime Witnesses, and Stretch Separations -/

/-- `PRG.LFSR.rerunDistinguisher taps ℓ` runs within a single polynomially bounded `ControlProfile`
across all security parameters whenever `PRG.LFSR.wordGenerator taps ℓ` is polynomial-time
computable. -/
theorem exists_withinControlProfile_lfsr_rerunDistinguisher (taps : ℕ → List Bool) (ℓ : ℕ → ℕ)
    (hg : ComputableInPolyTime (PRG.LFSR.wordGenerator taps ℓ) encBits encBits) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B (PRG.LFSR.rerunDistinguisher taps ℓ) :=
  exists_withinControlProfile_of_isPPTOn (PRG.LFSR.isPPT_rerunDistinguisher hg).on

/-- Concrete finite-control refutation of LFSR PRG security under `WithinDistinguisherControl`:
any error surface taking a value strictly below `1 / 2` on the concrete `ControlProfile` of
`PRG.LFSR.rerunDistinguisher taps ℓ` is unconditionally violated. -/
theorem not_prg_controlWithin_lfsr (taps : ℕ → List Bool) (ℓ : ℕ → ℕ)
    (hg : ComputableInPolyTime (PRG.LFSR.wordGenerator taps ℓ) encBits encBits)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hsmall : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∃ n, n < ℓ n ∧ ε n B < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame (PRG.LFSR.wordGenerator taps ℓ) adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame ℓ adversary n))
        WithinDistinguisherControl ε := by
  intro hconc
  obtain ⟨B, hpoly, hw⟩ := exists_withinControlProfile_lfsr_rerunDistinguisher taps ℓ hg
  obtain ⟨n, hn, hlt⟩ := hsmall B hpoly
  have hle := hconc n B (PRG.LFSR.rerunDistinguisher taps ℓ) (hw n)
  rw [PRG.LFSR.advantage_prg_rerunDistinguisher taps hn] at hle
  exact not_lt_of_ge hle hlt

/-- `lastZeroDistinguisher` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_lastZeroDistinguisher : IsPPT encBool lastZeroDistinguisher := by
  realize_ppt [lastZeroDistinguisher]

private theorem advantage_prg_zeroBitDistinguisher
    {generator : List Bool → List Bool} {D : ℕ → List Bool → ProbComp Bool} {n idx : ℕ}
    (hidx : idx < n + 1)
    (hreal : ProbComp.eval (prgRealGame generator D n) = PMF.pure true)
    (hD : ∀ word, ProbComp.eval (D n word) = PMF.pure (!word.getD idx true)) :
    Game.advantage
      (ProbComp.eval (prgRealGame generator D n))
      (ProbComp.eval (prgIdealGame (· + 1) D n)) = 1 / 2 := by
  have hideal : ProbComp.eval (prgIdealGame (· + 1) D n) = PMF.uniformOfFintype Bool := by
    simp only [prgIdealGame, ProbComp.eval_bind, BitString.eval_sampleList, hD]
    have hcongr :
        (BitString.uniformList (n + 1)).bind (fun word => PMF.pure (!word.getD idx true)) =
        (BitString.uniformList (n + 1)).bind fun word =>
          (PMF.pure false).map fun guess => decide (guess = word.getD idx false) := by
      refine PMF.bind_congr_on_support _ _ _ fun word hword => ?_
      have hlen := BitString.length_of_mem_support_uniformList hword
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : idx < word.length), Option.getD_some]
      change _ = (PMF.pure false).bind (PMF.pure ∘ fun guess => decide (guess = word[idx]))
      rw [PMF.pure_bind]
      simp only [Function.comp_apply]
      cases word[idx] <;> simp
    exact hcongr.trans (uniformList_bind_take_getD_eq_uniform_bool hidx fun _ => PMF.pure false)
  have h1 : Game.succProbability (ProbComp.eval (prgRealGame generator D n)) = 1 := by
    rw [hreal, Game.succProbability_pure_true]
  have h2 : Game.succProbability (ProbComp.eval (prgIdealGame (· + 1) D n)) = 2⁻¹ := by
    rw [hideal, Game.succProbability, PMF.uniformOfFintype_apply]
    simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  ext
  rw [Game.coe_advantage, h1, h2]
  norm_num [abs_of_pos]

/-- Exact distinguishing advantage `1 / 2` of `lastZeroDistinguisher` against `padZeroBit`. -/
theorem advantage_prg_padZeroBit_lastZeroDistinguisher (n : ℕ) :
    Game.advantage
      (ProbComp.eval (prgRealGame padZeroBit lastZeroDistinguisher n))
      (ProbComp.eval (prgIdealGame (· + 1) lastZeroDistinguisher n)) = 1 / 2 := by
  refine advantage_prg_zeroBitDistinguisher (Nat.lt_succ_self n) ?_ fun _ => by
    simp [lastZeroDistinguisher, ProbComp.eval_pure]
  simp only [prgRealGame, lastZeroDistinguisher, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans (PMF.bind_const _ _)
  have hlen := BitString.length_of_mem_support_uniformList hseed
  simp [padZeroBit, hlen, List.getD_eq_getElem?_getD]

/-- Concrete finite-control refutation of `padZeroBit` under `WithinDistinguisherControl`. -/
theorem not_prg_controlWithin_padZeroBit {ε : ℕ → ControlProfile → ℝ≥0}
    (hsmall : ∀ B : ControlProfile, PolynomiallyBounded B.profile → ∃ n, ε n B < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame padZeroBit adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (· + 1) adversary n))
        WithinDistinguisherControl ε := by
  intro hconc
  obtain ⟨B, hpoly, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_lastZeroDistinguisher.on
  obtain ⟨n, hlt⟩ := hsmall B hpoly
  have hle := hconc n B lastZeroDistinguisher (hw n)
  rw [advantage_prg_padZeroBit_lastZeroDistinguisher n] at hle
  exact not_lt_of_ge hle hlt

/-- `lastZeroTwoStage` is uniformly strict PPT. -/
theorem isPPT_lastZeroTwoStage :
    TwoStage.IsPPT encUnit encNat encBits encBool encUnit lastZeroTwoStage where
  choose := by realize_ppt [lastZeroTwoStage]
  guess := by realize_ppt [lastZeroTwoStage]

/-- Exact two-stage guessing advantage `1 / 2` of `lastZeroTwoStage` against `padZeroBit`. -/
theorem guessingAdvantage_nextBitExperiment_padZeroBit_lastZeroTwoStage (n : ℕ) :
    Game.guessingAdvantage
      (ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (lastZeroTwoStage n) n)) = 1 / 2 := by
  have heval : ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (lastZeroTwoStage n) n) =
      PMF.pure true := by
    simp only [nextBitExperiment, lastZeroTwoStage, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.pure_bind, Nat.lt_succ_self, ↓reduceIte]
    refine (PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans (PMF.bind_const _ _)
    have hlen := BitString.length_of_mem_support_uniformList hseed
    simp [padZeroBit, hlen, List.getD_eq_getElem?_getD]
  rw [heval]
  ext
  rw [Game.coe_guessingAdvantage, Game.succProbability_pure_true]
  simp only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat]
  norm_num [abs_of_pos]

/-- Concrete finite-control two-stage refutation of `padZeroBit` under
`WithinTwoStageNextBitControl encUnit`. -/
theorem not_nextBitExperiment_twoStageControl_padZeroBit
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hsmall : ∀ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      ∃ n, ε n B < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → TwoStage Unit ℕ (List Bool) Bool Unit) n =>
          ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (A n) n))
        (fun _ _ => PMF.uniformOfFintype Bool)
        (WithinTwoStageNextBitControl encUnit) ε := by
  intro hconc
  obtain ⟨B, hch, hgu, hw⟩ := twoStageNextBit_exists_withinControl_of_isPPT isPPT_lastZeroTwoStage
  obtain ⟨n, hlt⟩ := hsmall B hch hgu
  have hle := hconc n B lastZeroTwoStage (hw n)
  rw [show Game.advantage
      (ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (lastZeroTwoStage n) n))
      (PMF.uniformOfFintype Bool) =
      Game.guessingAdvantage
      (ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (lastZeroTwoStage n) n)) from rfl,
    guessingAdvantage_nextBitExperiment_padZeroBit_lastZeroTwoStage n] at hle
  exact not_lt_of_ge hle hlt

/-- Concrete finite-control two-stage refutation of `padZeroBit` under `TwoStageControlWithin`. -/
theorem not_nextBitExperiment_twoStageControlWithin_padZeroBit
    {ε : ℕ → TwoStageControlBudget → ℝ≥0}
    (hsmall : ∀ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget →
      ∃ n, ε n (budget n) < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → TwoStage Unit ℕ (List Bool) Bool Unit) n =>
          ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (A n) n))
        (fun _ _ => PMF.uniformOfFintype Bool)
        (TwoStageControlWithin encUnit encNat encBits encBool encUnit) ε := by
  intro hconc
  obtain ⟨budget, hpoly, hw⟩ := twoStage_exists_polyControlSchedule isPPT_lastZeroTwoStage
  obtain ⟨n, hlt⟩ := hsmall budget hpoly
  have hle := hconc n (budget n) lastZeroTwoStage (hw n)
  rw [show Game.advantage
      (ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (lastZeroTwoStage n) n))
      (PMF.uniformOfFintype Bool) =
      Game.guessingAdvantage
      (ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (lastZeroTwoStage n) n)) from rfl,
    guessingAdvantage_nextBitExperiment_padZeroBit_lastZeroTwoStage n] at hle
  exact not_lt_of_ge hle hlt

/-- `modOverflowDistinguisher L` is uniformly strict PPT whenever `L` is unary polynomial time. -/
@[program_certificate]
theorem isPPT_modOverflowDistinguisher {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary) :
    IsPPT encBool (modOverflowDistinguisher L) := by
  realize_ppt [modOverflowDistinguisher]

/-- Exact modular-reduction overflow advantage `1 - 2 ^ L n / m n` whenever `2 ^ L n ≤ m n`:
no `L n`-bit word can wrap past `2 ^ L n`, so `modOverflowDistinguisher L` always accepts the
reduced ensemble while accepting only `2 ^ L n / m n` of uniform residues modulo `m n`. -/
theorem advantage_modWord_modOverflowDistinguisher (L m : ℕ → ℕ) {n : ℕ} [NeZero (m n)]
    (hle : 2 ^ L n ≤ m n) :
    Game.advantage
      (distinguishingGame ((BitString.uniformList (L n)).map (modWord (m n)))
        (modOverflowDistinguisher L n))
      (distinguishingGame ((PMF.uniformOfFintype (Fin (m n))).map fun i => encNat i.val)
        (modOverflowDistinguisher L n)) =
      1 - (2 ^ L n : ℝ≥0) / m n := by
  have hlenIff (k : ℕ) : (encNat k).length ≤ L n ↔ k < 2 ^ L n := by
    rw [encNat_apply, Nat.size_eq_bits_len (n := k), Nat.size_le]
  have hreal : distinguishingGame ((BitString.uniformList (L n)).map (modWord (m n)))
      (modOverflowDistinguisher L n) = PMF.pure true := by
    rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map]
    simp only [modOverflowDistinguisher, ProbComp.eval_pure, Function.comp_def]
    refine (PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans (PMF.bind_const _ _)
    have hlen := BitString.length_of_mem_support_uniformList hseed
    have hlt : BitString.binaryValue seed < m n :=
      lt_of_lt_of_le (BitString.binaryValue_lt_two_pow seed) (by rw [hlen]; exact hle)
    have hmod : (modWord (m n) seed).length ≤ L n := by
      rw [modWord, hlenIff, Nat.mod_eq_of_lt hlt]
      simpa [hlen] using BitString.binaryValue_lt_two_pow seed
    simp [hmod]
  have hidealSucc : Game.succProbability
      (distinguishingGame ((PMF.uniformOfFintype (Fin (m n))).map fun i => encNat i.val)
        (modOverflowDistinguisher L n)) = (2 ^ L n : ℝ≥0) / m n := by
    rw [Game.succProbability, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map]
    simp only [modOverflowDistinguisher, ProbComp.eval_pure, Function.comp_def, PMF.bind_apply,
      tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum]
    have hterm (k : ℕ) : (PMF.pure (decide ((encNat k).length ≤ L n))) true =
        if k < 2 ^ L n then (1 : ℝ≥0∞) else 0 := by
      rw [PMF.pure_apply]
      by_cases hk : k < 2 ^ L n
      · simp only [hk, ↓reduceIte, (hlenIff k).mpr hk, decide_true]
      · simp only [hk, ↓reduceIte, mt (hlenIff k).mp hk, decide_false, Bool.true_eq_false]
    have hfilter : Finset.filter (fun k => k < 2 ^ L n) (Finset.range (m n)) =
        Finset.range (2 ^ L n) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hsum : (∑ i : Fin (m n), (PMF.pure (decide ((encNat i.val).length ≤ L n))) true) =
        (2 ^ L n : ℝ≥0∞) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k => (PMF.pure (decide ((encNat k).length ≤ L n))) true) (m n)]
      simp_rw [hterm, ← Finset.sum_filter, hfilter, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [hsum]
    ennreal_to_nnreal
    rw [mul_comm, div_eq_mul_inv]
  have hleOne : (2 ^ L n : ℝ≥0) / m n ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (NeZero.pos (m n)))]
    exact_mod_cast hle
  apply NNReal.eq
  rw [Game.coe_advantage, hreal, hidealSucc]
  simp only [Game.succProbability_pure_true, NNReal.coe_one, NNReal.coe_sub hleOne]
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hleOne))]

/-- Concrete finite-control refutation of modular reduction in the overflow regime
`2 ^ L n ≤ m n` whenever `ε n B < 1 - 2 ^ L n / m n`. -/
theorem not_modWord_controlWithin_of_overflow (L m : ℕ → ℕ) [∀ n, NeZero (m n)]
    (hL : ComputableInPolyTime L encUnary encUnary) {ε : ℕ → ControlProfile → ℝ≥0}
    (hsmall : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∃ n, 2 ^ L n ≤ m n ∧ ε n B < 1 - (2 ^ L n : ℝ≥0) / m n) :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame ((BitString.uniformList (L n)).map (modWord (m n)))
          (adversary n))
        (fun adversary n => distinguishingGame
          ((PMF.uniformOfFintype (Fin (m n))).map fun i => encNat i.val) (adversary n))
        WithinDistinguisherControl ε := by
  intro hconc
  obtain ⟨B, hpoly, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_modOverflowDistinguisher hL).on
  obtain ⟨n, hle, hlt⟩ := hsmall B hpoly
  have hbound := hconc n B (modOverflowDistinguisher L) (hw n)
  rw [advantage_modWord_modOverflowDistinguisher L m hle] at hbound
  exact not_lt_of_ge hbound hlt

/-- `constZeroDistinguisher` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_constZeroDistinguisher : IsPPT encBool constZeroDistinguisher := by
  realize_ppt [constZeroDistinguisher]

/-- Exact distinguishing advantage `1 / 2` of `constZeroDistinguisher` against
`constZeroGenerator`. -/
theorem advantage_prg_constZeroGenerator_distinguisher (n : ℕ) :
    Game.advantage
      (ProbComp.eval (prgRealGame constZeroGenerator constZeroDistinguisher n))
      (ProbComp.eval (prgIdealGame (· + 1) constZeroDistinguisher n)) = 1 / 2 := by
  refine advantage_prg_zeroBitDistinguisher (Nat.zero_lt_succ n) ?_ fun _ => by
    simp [constZeroDistinguisher, ProbComp.eval_pure]
  simp only [prgRealGame, constZeroDistinguisher, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans (PMF.bind_const _ _)
  have hlen := BitString.length_of_mem_support_uniformList hseed
  simp [constZeroGenerator, hlen, List.getD_eq_getElem?_getD]

/-- Concrete finite-control refutation of `constZeroGenerator` under
`WithinDistinguisherControl`. -/
theorem not_prg_controlWithin_constZeroGenerator {ε : ℕ → ControlProfile → ℝ≥0}
    (hsmall : ∀ B : ControlProfile, PolynomiallyBounded B.profile → ∃ n, ε n B < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame constZeroGenerator adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (· + 1) adversary n))
        WithinDistinguisherControl ε := by
  intro hconc
  obtain ⟨B, hpoly, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn isPPT_constZeroDistinguisher.on
  obtain ⟨n, hlt⟩ := hsmall B hpoly
  have hle := hconc n B constZeroDistinguisher (hw n)
  rw [advantage_prg_constZeroGenerator_distinguisher n] at hle
  exact not_lt_of_ge hle hlt

end

end Cslib.Crypto
