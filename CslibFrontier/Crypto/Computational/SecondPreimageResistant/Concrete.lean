/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
public import CslibFrontier.Crypto.Computational.OneWay.Control
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.Relations
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.XorTarget
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security bounds, finite-control transfers, and separations for second-preimage resistance

Provides explicit finite-control (`ControlProfile`) security transfers with asymptotic recovery,
Exercise 8.23(c) SPR preservation, `< 1` and `< 2⁻ᵏ⁽ⁿ⁾` break/sharpness witnesses, and Exercise
8.23(a) exhaustive compression search over
`CslibFrontier.Crypto.Computational.SecondPreimageResistant`,
`SecondPreimageResistant.Relations`, and `SecondPreimageResistant.XorTarget`.

## Cost models and scope

* **Explicit finite-control transfers (`..._controlWithin`, `#5285`, `#11120`):** Section 2 reuses
  `ControlTime.prepareControlProfile` and `ControlTime.keepPrepPostControlProfile`, and constructs
  explicit polynomial `ControlProfile` transformations (`twoStageControlProfile`,
  `xorTargetControlProfile`) bounding work-tape count, control-state cardinality, and halting steps
  for `inverterToSecondPreimage`, `ignoreHeadBitInverter`, `secondPreimageToCollisionFinder`
  (uniformly across `r < 3`), and `xorTargetToSecondPreimage`.
* **Baselines and negated refutations (`< 1` and `< 2⁻ᵏ⁽ⁿ⁾` regimes):** Section 3 establishes
  unconditional `0`-error injective SPR, Exercise 8.23(c) (`plantEasyBranchAt` / `plantEasyBranch`)
  SPR preservation, sharp `< 1` boundaries for non-compressing `id` (`outLen n = n`), `keyDigest`
  at `N < 3`, `ignoreHeadBit`, Exercise 8.23(c) (`plantEasyBranchAt` / `plantEasyBranch`,
  `< 2⁻ᵏ⁽ⁿ⁾`), Exercise 8.23(a) exhaustive compression search (`< 1 - 2 ^ d / 2 ^ n`), and
  Theorem 8.12 (`xorTargetHash`) domain/validity boundaries.

## Main definitions

* `Cslib.Crypto.WithinSecondPreimageControl`, `Cslib.Crypto.WithinTargetCollisionControl`:
  finite-control `ControlProfile` predicates for second-preimage finders and two-stage
  target-collision finders (`Cslib.Crypto.WithinInversionControl` lives in `OneWay.Control`).
* `Cslib.Crypto.twoStageControlProfile`, `Cslib.Crypto.xorTargetControlProfile`: explicit
  finite-control resource transformations for two-stage reduction wrappers.
* `Cslib.Crypto.flipHeadBitFinder`: uniform strict-PPT second-preimage finder outputting
  `flipHeadBit x`.
* `Cslib.Crypto.bruteForceSecondPreimageFinder`: exhaustive candidate-list second-preimage search.
* `Cslib.Crypto.xorTargetPaddingFinder`, `Cslib.Crypto.xorTargetSameLengthFinder`: uniform
  strict-PPT target-collision breakers illustrating the `validFixedLengthInput` and `hvalid`
  premises of Theorem 8.12.

## Main results

* `Cslib.Crypto.secondPreimageResistantOn_of_controlWithin`,
  `Cslib.Crypto.targetCollisionResistantOn_of_controlWithin`: recover asymptotic uniform strict-PPT
  assumptions from negligible finite-control bounds (`Cslib.Crypto.oneWayOn_of_controlWithin` lives
  in `OneWay.Control`).
* `Cslib.Crypto.secondPreimage_keyDigest_controlWithin`,
  `Cslib.Crypto.oneWayOn_controlWithin_of_secondPreimage`,
  `Cslib.Crypto.targetCollision_xorTargetHash_controlWithin`,
  `Cslib.Crypto.oneWayOn_ignoreHeadBit_controlWithin`: explicit finite-control concrete transfers.
* `Cslib.Crypto.succWithin_secondPreimageGameOn_of_injective`,
  `Cslib.Crypto.succWithin_secondPreimageGameOn_plantEasyBranchAt`,
  `Cslib.Crypto.succWithin_secondPreimageGameOn_plantEasyBranch`: unconditional `0`-error
  injective SPR and Exercise 8.23(c) schedule-indexed and constant-`k` SPR preservation.
* `Cslib.Crypto.not_succWithin_inversionGameOn_id`,
  `Cslib.Crypto.not_succWithin_secondPreimageGameOn_ignoreHeadBit`,
  `Cslib.Crypto.not_succWithin_secondPreimageGame_keyDigest_lt_three`,
  `Cslib.Crypto.not_succWithin_inversionGameOn_plantEasyBranchAt`,
  `Cslib.Crypto.not_succWithin_inversionGameOn_plantEasyBranch`,
  `Cslib.Crypto.not_succWithin_secondPreimageGameOn_bruteForce_of_lt`,
  `Cslib.Crypto.not_succWithin_targetCollisionGame_xorTargetHash_unrestricted`,
  `Cslib.Crypto.not_succWithin_targetCollisionGame_xorTargetHash_constNil`: concrete `< 1` and
  `< 2⁻ᵏ⁽ⁿ⁾` refutations and sharpness witnesses.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Sections 8.11.1–8.11.3 (Definition 8.6, (8.17), Theorem 8.12) and Exercise 8.23(a)–(d).
-/

public section

namespace Cslib.Crypto

open ProbComp Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ## 1. Finite-control predicates and asymptotic recovery -/

/-- A `SecondPreimageFinder` runs within finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on `encProd encUnary encBits (n, word)`. -/
abbrev WithinSecondPreimageControl (n : ℕ) (B : ControlProfile)
    (finder : SecondPreimageFinder) : Prop :=
  WithinControlProfile (encProd encUnary encBits) encBits n B fun p => finder p.1 p.2

/-- A two-stage `TargetCollisionFinder` runs within `(B.1, B.2)` when stage `choose` satisfies
`WithinControlProfile` at `B.1` on `encUnary` and stage `find` satisfies `WithinControlProfile` at
`B.2` on `encProd encUnary (encProd encBits encBits)`. -/
@[expose] def WithinTargetCollisionControl (n : ℕ) (B : ControlProfile × ControlProfile)
    (adversary : TargetCollisionFinder) : Prop :=
  WithinControlProfile encUnary (encProd encBits encBits) n B.1 adversary.choose ∧
    WithinControlProfile (encProd encUnary (encProd encBits encBits)) encBits n B.2
      fun ⟨m, state, key⟩ => adversary.find m state key

/-- Recover asymptotic `SecondPreimageResistantOn` from finite-control `WithinSecondPreimageControl`
bounds whose error surface is negligible for every polynomially bounded step profile (`#11120`). -/
theorem secondPreimageResistantOn_of_controlWithin {f : List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} {ε : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (hSPR : Game.SuccWithin (fun A n => ProbComp.eval (secondPreimageGameOn f valid A n))
      WithinSecondPreimageControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    SecondPreimageResistantOn f valid := by
  refine SecondPreimageResistantOn.of_negligible hf fun finder hF => ?_
  obtain ⟨B, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hF
  exact negligible_of_le (hneg B hb) fun n => hSPR n B finder (hw n)

/-- Recover asymptotic `TargetCollisionResistantOn` from finite-control
`WithinTargetCollisionControl` bounds whose error surface is negligible for every pair of
polynomially bounded step profiles (`#11120`). -/
theorem targetCollisionResistantOn_of_controlWithin
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} {ε : ℕ → ControlProfile × ControlProfile → ℝ≥0}
    (hTCR : Game.SuccWithin (fun A n => ProbComp.eval (targetCollisionGame keyLen H valid A n))
      WithinTargetCollisionControl ε)
    (hneg : ∀ B : ControlProfile × ControlProfile,
      PolynomiallyBounded B.1.profile → PolynomiallyBounded B.2.profile →
      Negligible fun n => ε n B) :
    TargetCollisionResistantOn keyLen H valid := by
  refine TargetCollisionResistantOn.of_negligible fun adversary hA => ?_
  obtain ⟨B₁, hb₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hA.choose
  obtain ⟨B₂, hb₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hA.find
  exact negligible_of_le (hneg (B₁, B₂) hb₁ hb₂) fun n => hTCR n (B₁, B₂) adversary ⟨hw₁ n, hw₂ n⟩

/-! ## 2. Explicit finite-control concrete reductions (`ControlTime.ControlProfile`) -/

section FiniteControl

/-- Step schedule of composing stage 1 (`t₁`), input preparation, stage 2 (`t₂`), and
postprocessing with reduction constants `(c, d)`. -/
@[expose] def twoStageControlSteps (c d : ℕ) (t₁ t₂ : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => gluePoly c d m + t₁ m) (keepPrepPostSteps c d t₂)

/-- Combined finite-control profile lifted across two-stage composition (`(B₁, B₂)`) with
reduction overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def twoStageControlProfile (kGlue sGlue c d : ℕ) (B₁ B₂ : ControlProfile) :
    ControlProfile where
  tapes := B₁.tapes + B₂.tapes + kGlue
  states := B₁.states + B₂.states + sGlue
  profile := twoStageControlSteps c d B₁.profile B₂.profile

/-- Polynomial closure of `twoStageControlSteps`. -/
theorem polynomiallyBounded_twoStageControlSteps {c d : ℕ} {t₁ t₂ : ℕ → ℕ}
    (ht₁ : PolynomiallyBounded t₁) (ht₂ : PolynomiallyBounded t₂) :
    PolynomiallyBounded (twoStageControlSteps c d t₁ t₂) :=
  polynomiallyBounded_seqTime ((polynomiallyBounded_gluePoly c d).add ht₁)
    (polynomiallyBounded_keepPrepPostSteps ht₂)

/-- Step schedule for `xorTargetToSecondPreimage`: preprocess `(n, m) ↦ n` ahead of
`adversary.choose` (`t₁`), then run `adversary.find` (`t₂`) and XOR postprocessing. -/
@[expose] def xorTargetControlSteps (c d : ℕ) (t₁ t₂ : ℕ → ℕ) : ℕ → ℕ :=
  twoStageControlSteps c d (prepareSteps c d t₁) t₂

/-- Combined finite-control profile lifted by `xorTargetToSecondPreimage`. -/
@[expose] def xorTargetControlProfile (kGlue sGlue c d : ℕ) (B₁ B₂ : ControlProfile) :
    ControlProfile where
  tapes := B₁.tapes + B₂.tapes + kGlue
  states := B₁.states + B₂.states + sGlue
  profile := xorTargetControlSteps c d B₁.profile B₂.profile

/-- Polynomial closure of `xorTargetControlSteps`. -/
theorem polynomiallyBounded_xorTargetControlSteps {c d : ℕ} {t₁ t₂ : ℕ → ℕ}
    (ht₁ : PolynomiallyBounded t₁) (ht₂ : PolynomiallyBounded t₂) :
    PolynomiallyBounded (xorTargetControlSteps c d t₁ t₂) :=
  polynomiallyBounded_twoStageControlSteps (polynomiallyBounded_prepareSteps ht₁) ht₂

private theorem exists_twoStage_controlTime {α β γ δ ω : Type}
    {input : α ↪ List Bool} {encStage1 : β ↪ List Bool} {target : γ ↪ List Bool}
    {encStage2 : δ ↪ List Bool} {encOut : ω ↪ List Bool}
    {prep : α × β → γ} {post : (α × β) × δ → ω}
    (hprep : ComputableInPolyTime prep (encProd input encStage1) target)
    (hpost : ComputableInPolyTime post (encProd (encProd input encStage1) encStage2) encOut) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {tapes₁ states₁ tapesp statesp : ℕ} {T₁ T₂ : ℕ → ℕ}
        {stage1 : α → ProbComp β} {stage2 : γ → ProbComp δ},
        ComputesInControlTimeOn input encStage1 tapes₁ states₁
          (fun a => T₁ (input a).length) stage1 →
        ComputesInControlTimeOn target encStage2 tapesp statesp
          (fun g => T₂ (target g).length) stage2 →
        ComputesInControlTimeOn input encOut (tapes₁ + tapesp + kGlue)
          (states₁ + statesp + sGlue)
          (fun a => twoStageControlSteps c d T₁ T₂ (input a).length)
          (fun a => do
            let b ← stage1 a
            let y ← stage2 (prep (a, b))
            pure (post ((a, b), y))) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hk⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id) (encIn := input) fun _ => rfl)
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hpp⟩ :=
    exists_keepPrepPost_controlTime
      (ComputableInPolyTime.id' (encIn := encProd input encStage1)) hprep hpost
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨k₁ + k₂ + 2, s₁ + s₂ + compOverheadStates, c, d, by omega, by omega,
    fun {tapes₁} {states₁} {tapesp} {statesp} {T₁} {T₂} {stage1} {stage2} hs1 hs2 => ?_⟩
  have hkeep1 : ComputesInControlTimeOn input (encProd input encStage1) (k₁ + tapes₁)
      (s₁ + states₁) (fun a => gluePoly c d (input a).length + T₁ (input a).length)
      (fun a => (fun b => (a, b)) <$> stage1 a) :=
    (hk hs1).mono le_rfl le_rfl fun a => Nat.add_le_add_right
      (gluePoly_mono (show c₁ ≤ c by omega) (show d₁ ≤ d by omega) le_rfl) _
  have hpp2 : ComputesInControlTimeOn (encProd input encStage1) encOut (tapesp + k₂)
      (statesp + s₂) (fun z => keepPrepPostSteps c d T₂ (encProd input encStage1 z).length)
      (fun z => do let y ← stage2 (prep z); pure (post (z, y))) :=
    (hpp hs2).mono le_rfl le_rfl fun _ =>
      keepPrepPostSteps_le (show c₂ ≤ c by omega) (show d₂ ≤ d by omega) (fun _ => le_rfl) _
  refine ((hkeep1.bind_seqTime (keepPrepPostSteps_mono c d T₂) hpp2).mono ?_ ?_ fun _ =>
    le_rfl).congr fun a => ?_
  · omega
  · omega
  simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]

/-- **Explicit finite-control SPR → OWF transfer (`ControlProfile`, Exercise 8.23(b))**:
given a polynomial-time `f` mapping `n`-bit words to `outLen n`-bit digests and finite-control
second-preimage resistance `ε`, every `WithinInversionControl n B` inverter succeeds with
probability at most `ε n (prepareControlProfile kGlue sGlue c d B) + 2 ^ outLen n / 2 ^ n`. -/
theorem oneWayOn_controlWithin_of_secondPreimage {f : List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ n, ∀ w : List Bool, w.length = n → (f w).length = outLen n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSPR : Game.SuccWithin (fun B n => ProbComp.eval (secondPreimageGameOn f valid B n))
      WithinSecondPreimageControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (fun A n => ProbComp.eval (inversionGameOn f valid A n))
        WithinInversionControl
        fun n B =>
          ε n (prepareControlProfile kGlue sGlue c d B) +
            (2 : ℝ≥0) ^ outLen n / (2 : ℝ≥0) ^ n := by
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, f p.2))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    realize_ppt
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_prepare hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hw =>
    (succProbability_inversionGameOn_le_secondPreimageGameOn_add (hlen n) adversary).trans
      (add_le_add
        (hSPR n (prepareControlProfile kGlue sGlue c d B) (inverterToSecondPreimage f adversary)
          (hmap n B (fun p => adversary p.1 p.2) hw))
        le_rfl)⟩

/-- Explicit finite-control bound for `ignoreHeadBitInverter`: fixed overheads
`(kGlue, sGlue, c, d)` lift `WithinInversionControl` to `WithinInversionControl` at
`keepPrepPostControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_ignoreHeadBitInverter :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Inverter),
        WithinInversionControl n B adversary →
        WithinInversionControl n (keepPrepPostControlProfile kGlue sGlue c d B)
          (ignoreHeadBitInverter adversary) := by
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1 + 1, p.2))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    realize_ppt
  have hpost : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.tail)
      (encProd (encProd encUnary encBits) encBits) encBits := by
    realize_ppt
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hpp⟩ :=
    exists_withinControlProfile_keepPrepPost
      (ComputableInPolyTime.id' (encIn := encProd encUnary encBits)) hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hA => ?_⟩
  exact (hpp n B (fun p => adversary p.1 p.2) hA).congr fun p => by
    simp only [ignoreHeadBitInverter, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl

/-- **Explicit finite-control Section 8.11.1 OWF transfer (`ignoreHeadBit`)**: transfers concrete
finite-control one-wayness from `f` at length `n` to `ignoreHeadBit f` at length `n + 1` whenever
dropping the head of a `valid (n + 1)` answer preserves `valid n`. -/
theorem oneWayOn_ignoreHeadBit_controlWithin {f : List Bool → List Bool}
    {valid : ℕ → List Bool → Bool}
    (hvalid : ∀ n w, valid (n + 1) w = true → valid n w.tail = true)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hOWF : Game.SuccWithin (fun A n => ProbComp.eval (inversionGameOn f valid A n))
      WithinInversionControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (fun A n => ProbComp.eval (inversionGameOn (ignoreHeadBit f) valid A (n + 1)))
        WithinInversionControl fun n B => ε n (keepPrepPostControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_ignoreHeadBitInverter
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hw =>
    (succProbability_inversionGameOn_ignoreHeadBit_succ_le f (hvalid n) adversary).trans
      (hOWF n (keepPrepPostControlProfile kGlue sGlue c d B) (ignoreHeadBitInverter adversary)
        (hmap n B adversary hw))⟩

private theorem exists_withinControlProfile_secondPreimageToCollisionFinder_at (r : ℕ) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : SecondPreimageFinder),
        WithinSecondPreimageControl n B adversary →
        WithinCollisionControl encBits n
          (twoStageControlProfile kGlue sGlue c₂ d₂
            ⟨0, 0, gluePoly c₁ d₁⟩ B)
          (secondPreimageToCollisionFinder adversary r) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) encBits
      fun p : ℕ × List Bool => BitString.sampleList (2 * p.1 + r) := by
    realize_ppt
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, hstage1⟩ := exists_computesInControlTimeOn_of_isPPTOn hsamp
  have hprep : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => (3 * z.1.1 + r, z.1.2 ++ z.2))
      (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) := by
    realize_ppt
  have hpost : ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × List Bool) × List Bool => (z.1.2, z.2.drop (z.2.length / 3)))
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) (encProd encBits encBits) := by
    realize_ppt
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hcomb⟩ := exists_twoStage_controlTime hprep hpost
  refine ⟨t₁ + k₂, s₁ + s₂, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B adversary hA => ?_⟩
  refine ((hcomb hstage1 hA).mono ?_ ?_ fun _ => le_rfl).congr fun p => rfl
  · dsimp only [twoStageControlProfile]; omega
  · dsimp only [twoStageControlProfile]; omega

/-- Explicit finite-control bound for `secondPreimageToCollisionFinder` uniform across all residues
`r < 3`: fixed overheads `(kGlue, sGlue, c, d)` lift `WithinSecondPreimageControl` to
`WithinCollisionControl encBits` at profile
`twoStageControlProfile kGlue sGlue c d ⟨0, 0, gluePoly c d⟩ B`. -/
theorem exists_withinControlProfile_secondPreimageToCollisionFinder :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (r : ℕ), r < 3 → ∀ (n : ℕ) (B : ControlProfile) (adversary : SecondPreimageFinder),
        WithinSecondPreimageControl n B adversary →
        WithinCollisionControl encBits n
          (twoStageControlProfile kGlue sGlue c d ⟨0, 0, gluePoly c d⟩ B)
          (secondPreimageToCollisionFinder adversary r) := by
  obtain ⟨k0, s0, c10, d10, c20, d20, hc10, hd10, hc20, hd20, h0⟩ :=
    exists_withinControlProfile_secondPreimageToCollisionFinder_at 0
  obtain ⟨k1, s1, c11, d11, c21, d21, hc11, hd11, hc21, hd21, h1⟩ :=
    exists_withinControlProfile_secondPreimageToCollisionFinder_at 1
  obtain ⟨k2, s2, c12, d12, c22, d22, hc12, hd12, hc22, hd22, h2⟩ :=
    exists_withinControlProfile_secondPreimageToCollisionFinder_at 2
  let kGlue := max k0 (max k1 k2)
  let sGlue := max s0 (max s1 s2)
  let c := max (max c10 (max c11 c12)) (max c20 (max c21 c22))
  let d := max (max d10 (max d11 d12)) (max d20 (max d21 d22))
  have hm {c₁ d₁ c₂ d₂ : ℕ} (hc1 : c₁ ≤ c) (hd1 : d₁ ≤ d) (hc2 : c₂ ≤ c) (hd2 : d₂ ≤ d)
      (B : ControlProfile) (m : ℕ) :
      twoStageControlSteps c₂ d₂ (gluePoly c₁ d₁) B.profile m ≤
        twoStageControlSteps c d (gluePoly c d) B.profile m := by
    have hg1 : ∀ k, gluePoly c₁ d₁ k ≤ gluePoly c d k := fun _ => gluePoly_mono hc1 hd1 le_rfl
    have hg2 : ∀ k, gluePoly c₂ d₂ k ≤ gluePoly c d k := fun _ => gluePoly_mono hc2 hd2 le_rfl
    have hs1 : ∀ k, gluePoly c₂ d₂ k + gluePoly c₁ d₁ k ≤ gluePoly c d k + gluePoly c d k :=
      fun k => Nat.add_le_add (hg2 k) (hg1 k)
    have hpp : ∀ k, keepPrepPostSteps c₂ d₂ B.profile k ≤ keepPrepPostSteps c d B.profile k :=
      fun k => keepPrepPostSteps_le hc2 hd2 (fun _ => le_rfl) k
    refine seqTime_le hs1 hpp (keepPrepPostSteps_mono c d B.profile) m
  refine ⟨kGlue, sGlue, c, d, by omega, by omega, fun r hr n B adversary hA => ?_⟩
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · refine (h0 n B adversary hA).mono (by dsimp only [twoStageControlProfile]; omega)
        (by dsimp only [twoStageControlProfile]; omega) fun _ =>
      hm (by omega) (by omega) (by omega) (by omega) B _
  · refine (h1 n B adversary hA).mono (by dsimp only [twoStageControlProfile]; omega)
        (by dsimp only [twoStageControlProfile]; omega) fun _ =>
      hm (by omega) (by omega) (by omega) (by omega) B _
  · refine (h2 n B adversary hA).mono (by dsimp only [twoStageControlProfile]; omega)
        (by dsimp only [twoStageControlProfile]; omega) fun _ =>
      hm (by omega) (by omega) (by omega) (by omega) B _

/-- **Explicit finite-control CR → SPR transfer (`ControlProfile`, Exercise 8.23(d))**:
for a length-preserving keyed family `H`, concrete collision resistance under
`WithinCollisionControl encBits` yields concrete finite-control second-preimage resistance for
`CollisionResistantToOneWay.keyDigest H` at `N / 3` with fixed overheads `(kGlue, sGlue, c, d)`
independent of `N`, residue `N % 3`, and the adversary. -/
theorem secondPreimage_keyDigest_controlWithin {H : List Bool → List Bool → List Bool}
    (hlen : ∀ key message, (H key message).length = key.length)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCR : Game.SuccWithin (fun C n => ProbComp.eval (collisionGame H (fun _ _ => true) C n))
      (WithinCollisionControl encBits) ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin
        (fun A N => ProbComp.eval (secondPreimageGame (CollisionResistantToOneWay.keyDigest H) A N))
        WithinSecondPreimageControl
        fun N B => ε (N / 3) (twoStageControlProfile kGlue sGlue c d ⟨0, 0, gluePoly c d⟩ B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_secondPreimageToCollisionFinder
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun N B adversary hw => ?_⟩
  have hN : N = 3 * (N / 3) + N % 3 := (Nat.div_add_mod N 3).symm
  have hmod : N % 3 < 3 := Nat.mod_lt N (by decide)
  have hred := succProbability_secondPreimageGame_keyDigest_le hlen adversary (N / 3) (N % 3) hmod
  rw [← hN] at hred
  exact hred.trans
    (hCR (N / 3) (twoStageControlProfile kGlue sGlue c d ⟨0, 0, gluePoly c d⟩ B) _
      (hmap (N % 3) hmod (N / 3) B adversary hw))

/-- Explicit finite-control bound for `xorTargetToSecondPreimage`: fixed overheads
`(kGlue, sGlue, c, d)` lift `WithinTargetCollisionControl n B` to
`WithinSecondPreimageControl n (xorTargetControlProfile kGlue sGlue c d B.1 B.2)`. -/
theorem exists_withinControlProfile_xorTargetToSecondPreimage :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile × ControlProfile) (adversary : TargetCollisionFinder),
        WithinTargetCollisionControl n B adversary →
        WithinSecondPreimageControl n (xorTargetControlProfile kGlue sGlue c d B.1 B.2)
          (xorTargetToSecondPreimage adversary) := by
  have hfst : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.fst encUnary encBits
  have hprep : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × (List Bool × List Bool) =>
        (z.1.1, (z.2.2, BitString.listXor z.1.1 [z.1.2, z.2.1])))
      (encProd (encProd encUnary encBits) (encProd encBits encBits))
      (encProd encUnary (encProd encBits encBits)) := by
    realize_ppt
  have hpost : ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool =>
        BitString.listXor z.1.1.1 [z.2, BitString.listXor z.1.1.1 [z.1.1.2, z.1.2.1]])
      (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBits) encBits := by
    realize_ppt
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hp₀⟩ := exists_prepare_controlTime hfst
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hcomb⟩ := exists_twoStage_controlTime hprep hpost
  let c := max c₀ c₁
  let d := max d₀ d₁
  refine ⟨k₀ + 2 + k₁, s₀ + compOverheadStates + s₁, c, d, by omega, by omega,
    fun n B adversary hA => ?_⟩
  have hs1 : ComputesInControlTimeOn (encProd encUnary encBits) (encProd encBits encBits)
      (B.1.tapes + k₀ + 2) (s₀ + B.1.states + compOverheadStates)
      (fun p => prepareSteps c d B.1.profile (encProd encUnary encBits p).length)
      (fun p => adversary.choose p.1) := by
    refine (hp₀ hA.1).mono le_rfl le_rfl fun p => ?_
    have hgl : gluePoly c₀ d₀ (encProd encUnary encBits p).length ≤
        gluePoly c d (encProd encUnary encBits p).length :=
      gluePoly_mono (le_max_left c₀ c₁) (le_max_left d₀ d₁) le_rfl
    have hst := stepEnvelope_mono B.1.profile hgl
    simp only [prepareSteps]
    omega
  refine ((hcomb hs1 hA.2).mono ?_ ?_ fun p => ?_).congr fun p => ?_
  · dsimp only [xorTargetControlProfile]; omega
  · dsimp only [xorTargetControlProfile]; omega
  · dsimp only [xorTargetControlProfile, xorTargetControlSteps]
    exact seqTime_le (fun k => Nat.add_le_add_right
      (gluePoly_mono (le_max_right c₀ c₁) (le_max_right d₀ d₁) le_rfl) _)
      (fun k => keepPrepPostSteps_le (le_max_right c₀ c₁) (le_max_right d₀ d₁) (fun _ => le_rfl) k)
      (keepPrepPostSteps_mono c d B.2.profile) _
  · simp only [xorTargetToSecondPreimage, ProbComp.eval_bind, ProbComp.eval_pure]

/-- **Explicit finite-control SPR → TCR transfer (`ControlProfile`, Theorem 8.12)**:
transfers concrete finite-control second-preimage resistance of `H` on any domain `valid` admitting
all `n`-bit words directly to `targetCollisionGame id (xorTargetHash H) validFixedLengthInput`
under `WithinTargetCollisionControl`. -/
theorem targetCollision_xorTargetHash_controlWithin {H : List Bool → List Bool}
    {valid : ℕ → List Bool → Bool}
    (hvalid : ∀ n, ∀ w : List Bool, w.length = n → valid n w = true)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSPR : Game.SuccWithin (fun B n => ProbComp.eval (secondPreimageGameOn H valid B n))
      WithinSecondPreimageControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin
        (fun A n =>
          ProbComp.eval (targetCollisionGame id (xorTargetHash H) validFixedLengthInput A n))
        WithinTargetCollisionControl
        fun n B => ε n (xorTargetControlProfile kGlue sGlue c d B.1 B.2) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_xorTargetToSecondPreimage
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hw =>
    (succProbability_targetCollisionGame_xorTargetHash_le H (hvalid n) adversary).trans
      (hSPR n (xorTargetControlProfile kGlue sGlue c d B.1 B.2)
        (xorTargetToSecondPreimage adversary) (hmap n B adversary hw))⟩

end FiniteControl

/-! ## 3. Concrete baselines, `< 1` regimes, and break/sharpness witnesses -/

/-- **Concrete Exercise 8.23(c) schedule-indexed SPR preservation (`loss = 1`, `err = 0`)**:
`plantEasyBranchAt k H` inherits every `Game.SuccWithin` second-preimage bound of `H` against any
resource predicate `Within`, provided every `valid n`-accepted word `w'` has branch-prefix width
`k w'.length = k n`. -/
theorem succWithin_secondPreimageGameOn_plantEasyBranchAt {Resource : Type*} (k : ℕ → ℕ)
    {H : List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    (hvalid : ∀ n, ∀ w' : List Bool, valid n w' = true → k w'.length = k n)
    {Within : ℕ → Resource → SecondPreimageFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hSPR : Game.SuccWithin (fun A n => ProbComp.eval (secondPreimageGameOn H valid A n))
      Within ε) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn (plantEasyBranchAt k H) valid A n))
      Within ε :=
  fun n r A hw =>
    (succProbability_secondPreimageGameOn_plantEasyBranchAt_le k H (hvalid n) A).trans
      (hSPR n r A hw)

/-- **Concrete Exercise 8.23(c) SPR preservation (`loss = 1`, `err = 0`)**: `plantEasyBranch k H`
inherits every `Game.SuccWithin` second-preimage bound of `H` against any resource predicate
`Within`. -/
theorem succWithin_secondPreimageGameOn_plantEasyBranch {Resource : Type*} (k : ℕ)
    {H : List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {Within : ℕ → Resource → SecondPreimageFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hSPR : Game.SuccWithin (fun A n => ProbComp.eval (secondPreimageGameOn H valid A n))
      Within ε) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn (plantEasyBranch k H) valid A n))
      Within ε :=
  succWithin_secondPreimageGameOn_plantEasyBranchAt (fun _ => k) (fun _ _ _ => rfl) hSPR

/-- **Unconditional `0`-error SPR for injective functions**: whenever `f` has no valid second
preimages colliding with `n`-bit inputs, `secondPreimageGameOn f valid` has success `0`
under every resource predicate `Within`. -/
theorem succWithin_secondPreimageGameOn_of_injective {Resource : Type*}
    {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    (Within : ℕ → Resource → SecondPreimageFinder → Prop)
    (hinj : ∀ n x x', x.length = n → valid n x' = true → f x' = f x → x' = x) :
    Game.SuccWithin (fun A n => ProbComp.eval (secondPreimageGameOn f valid A n))
      Within (fun _ _ => 0) := by
  intro n _ A _
  refine (Game.succProbability_eq_zero_iff.mpr ?_).le
  unfold secondPreimageGameOn
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun x hx => ?_).trans
    (PMF.bind_const _ _)
  have hconst (x' : List Bool) : (valid n x' && (x' != x && f x' == f x)) = false := by
    simp only [Bool.and_eq_false_imp, bne_iff_ne, beq_eq_false_iff_ne]
    exact fun hv hx' hf => hx' (hinj n x x' (BitString.mem_support_uniformList_iff.mp hx) hv hf)
  simp_rw [hconst, PMF.bind_const]

/-- For `id` (`outLen n = n`, outside strict compression `outLen n < n`), `fun _ y => pure y`
inverts `id` in `inversionGameOn id valid` with probability `1` whenever `valid n` accepts all
`n`-bit words. -/
theorem succProbability_inversionGameOn_id_eq_one {valid : ℕ → List Bool → Bool} {n : ℕ}
    (hvalid : ∀ w : List Bool, w.length = n → valid n w = true) :
    Game.succProbability
      (ProbComp.eval (inversionGameOn id valid (fun _ y => pure y) n)) = 1 := by
  unfold inversionGameOn
  simp only [id_eq, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.pure_bind]
  refine Game.succProbability_bind_eq_of_support _ fun x hx =>
    Game.succProbability_eq_one_iff.mpr ?_
  simp [hvalid x (BitString.mem_support_uniformList_iff.mp hx)]

/-- **Sharpness of `outLen n < n` compression in SPR → OWF**: `id` satisfies exact `0`-error SPR
(`succWithin_secondPreimageGameOn_of_injective`), yet refutes any `Game.SuccWithin` one-wayness
bound `(Within, ε)` admitting `fun _ y => pure y` with `ε n r < 1`. -/
theorem not_succWithin_inversionGameOn_id {Resource : Type*}
    {valid : ℕ → List Bool → Bool} {Within : ℕ → Resource → Inverter → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hvalid : ∀ w : List Bool, w.length = n → valid n w = true)
    (hadmit : Within n r (fun _ y => pure y)) (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (inversionGameOn id valid A m)) Within ε :=
  Game.SuccWithin.not_of_lt n r _ hadmit
    (by rwa [succProbability_inversionGameOn_id_eq_one hvalid])

/-- Explicit uniform strict-PPT second-preimage finder outputting `flipHeadBit x`. -/
@[expose] def flipHeadBitFinder : SecondPreimageFinder :=
  fun _ x => pure (flipHeadBit x)

/-- `flipHeadBitFinder` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_flipHeadBitFinder : IsPPT encBits flipHeadBitFinder := by
  realize_ppt [flipHeadBitFinder]

/-- `flipHeadBitFinder` wins `secondPreimageGameOn (ignoreHeadBit f) valid` with probability `1`
whenever `valid n` accepts `flipHeadBit x` on `n`-bit inputs. -/
theorem succProbability_secondPreimageGameOn_ignoreHeadBit_eq_one (f : List Bool → List Bool)
    {valid : ℕ → List Bool → Bool} {n : ℕ}
    (hvalid : ∀ x : List Bool, x.length = n → valid n (flipHeadBit x) = true) :
    Game.succProbability
      (ProbComp.eval (secondPreimageGameOn (ignoreHeadBit f) valid flipHeadBitFinder n)) = 1 :=
  succProbability_secondPreimageGameOn_pure_eq_one fun x hx =>
    ⟨hvalid x hx, flipHeadBit_ne_self x, rfl⟩

/-- Concrete `< 1` refutation for `ignoreHeadBit f` (Section 8.11.1 separation, negative half):
no `Game.SuccWithin` bound `ε n r < 1` can hold when `(Within, r)` admits `flipHeadBitFinder`, even
when `ignoreHeadBit f` preserves concrete finite-control one-wayness. -/
theorem not_succWithin_secondPreimageGameOn_ignoreHeadBit {Resource : Type*}
    (f : List Bool → List Bool) {valid : ℕ → List Bool → Bool}
    {Within : ℕ → Resource → SecondPreimageFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hvalid : ∀ x : List Bool, x.length = n → valid n (flipHeadBit x) = true)
    (hadmit : Within n r flipHeadBitFinder) (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (secondPreimageGameOn (ignoreHeadBit f) valid A m)) Within ε :=
  Game.SuccWithin.not_of_lt n r flipHeadBitFinder hadmit
    (by rwa [succProbability_secondPreimageGameOn_ignoreHeadBit_eq_one f hvalid])

/-- **Sharpness of `N ≥ 3` (`N / 3 ≥ 1`) for `keyDigest H`**: whenever `(H [] msg).length = 0`,
`keyDigest H` outputs `[]` on every word of length `N < 3`, so `flipHeadBitFinder` succeeds with
probability `1`. -/
theorem succProbability_secondPreimageGame_keyDigest_lt_three_eq_one
    {H : List Bool → List Bool → List Bool} (h0 : ∀ msg, (H [] msg).length = 0)
    {N : ℕ} (hN : N < 3) :
    Game.succProbability
      (ProbComp.eval
        (secondPreimageGame (CollisionResistantToOneWay.keyDigest H) flipHeadBitFinder N)) = 1 := by
  rw [secondPreimageGame_eq_secondPreimageGameOn]
  refine succProbability_secondPreimageGameOn_pure_eq_one fun x hx =>
    ⟨rfl, flipHeadBit_ne_self x, ?_⟩
  have hx0 : x.length / 3 = 0 := by omega
  have hf0 : (flipHeadBit x).length / 3 = 0 := by
    cases x with
    | nil => simp [flipHeadBit]
    | cons _ _ =>
      simp only [flipHeadBit, List.headD_cons, List.tail_cons, List.length_cons] at hx ⊢
      omega
  have heq (w : List Bool) (hw : w.length / 3 = 0) :
      CollisionResistantToOneWay.keyDigest H w = [] := by
    simp only [CollisionResistantToOneWay.keyDigest, hw, List.take_zero, List.drop_zero,
      List.nil_append]
    exact List.eq_nil_of_length_eq_zero (h0 w)
  rw [heq (flipHeadBit x) hf0, heq x hx0]

/-- Concrete `< 1` refutation of `keyDigest H` below `N = 3` (`N / 3 = 0`). -/
theorem not_succWithin_secondPreimageGame_keyDigest_lt_three {Resource : Type*}
    {H : List Bool → List Bool → List Bool} (h0 : ∀ msg, (H [] msg).length = 0)
    {Within : ℕ → Resource → SecondPreimageFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    {N : ℕ} (hN : N < 3) (r : Resource) (hadmit : Within N r flipHeadBitFinder)
    (hlt1 : ε N r < 1) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (secondPreimageGame (CollisionResistantToOneWay.keyDigest H) A m))
      Within ε :=
  Game.SuccWithin.not_of_lt N r flipHeadBitFinder hadmit
    (by rwa [succProbability_secondPreimageGame_keyDigest_lt_three_eq_one h0 hN])

/-- **Concrete Exercise 8.23(c) schedule-indexed inversion break (`< (1 / 2) ^ k n` regime)**:
for every `n ≥ k n` where `valid n` accepts `n`-bit words, no `Game.SuccWithin` bound admitting
`plantEasyBranchAtInverter k` achieves `ε n r < (1 / 2 : ℝ≥0) ^ k n` on
`plantEasyBranchAt k H`. -/
theorem not_succWithin_inversionGameOn_plantEasyBranchAt {Resource : Type*} (k : ℕ → ℕ)
    (H : List Bool → List Bool) {valid : ℕ → List Bool → Bool}
    {Within : ℕ → Resource → Inverter → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hn : k n ≤ n)
    (hvalid : ∀ x : List Bool, x.length = n → valid n x = true)
    (hadmit : Within n r (plantEasyBranchAtInverter k))
    (hlt : ε n r < (1 / 2 : ℝ≥0) ^ k n) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (inversionGameOn (plantEasyBranchAt k H) valid A m)) Within ε :=
  Game.SuccWithin.not_of_lt n r (plantEasyBranchAtInverter k) hadmit
    (hlt.trans_le (le_succProbability_inversionOn_plantEasyBranchAt k H hn hvalid))

/-- **Concrete Exercise 8.23(c) inversion break (`< (1 / 2) ^ k` regime)**: for every `n ≥ k`
where `valid n` accepts `n`-bit words, no `Game.SuccWithin` bound admitting
`plantEasyBranchInverter k` achieves `ε n r < (1 / 2 : ℝ≥0) ^ k` on `plantEasyBranch k H`. -/
theorem not_succWithin_inversionGameOn_plantEasyBranch {Resource : Type*} (k : ℕ)
    (H : List Bool → List Bool) {valid : ℕ → List Bool → Bool}
    {Within : ℕ → Resource → Inverter → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hn : k ≤ n)
    (hvalid : ∀ x : List Bool, x.length = n → valid n x = true)
    (hadmit : Within n r (plantEasyBranchInverter k))
    (hlt : ε n r < (1 / 2 : ℝ≥0) ^ k) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (inversionGameOn (plantEasyBranch k H) valid A m)) Within ε :=
  not_succWithin_inversionGameOn_plantEasyBranchAt (fun _ => k) H hn hvalid hadmit hlt

/-- Exhaustive candidate-list second-preimage search: scans `cand n` for the first valid distinct
second preimage of `x` under `f`, falling back to `x` if none exists. -/
@[expose] def bruteForceSecondPreimageFinder (f : List Bool → List Bool)
    (valid : ℕ → List Bool → Bool) (cand : ℕ → List (List Bool)) : SecondPreimageFinder :=
  fun n x => pure ((cand n).find? (fun x' => valid n x' && (x' != x && f x' == f x)) |>.getD x)

private theorem bruteForceSecondPreimageFinder_win_of_hasSecondPreimage
    (f : List Bool → List Bool) {valid : ℕ → List Bool → Bool}
    (cand : ℕ → List (List Bool)) {n d : ℕ}
    (hlen : ∀ w : List Bool, w.length = n → (f w).length = d)
    (hvalid : ∀ w : List Bool, w.length = n → valid n w = true)
    (hcov : ∀ w : List Bool, w.length = n → w ∈ cand n)
    {x : List Bool} (hx : x.length = n)
    (hhas : HasSecondPreimage (fun w : BitString n => BitString.ofList d (f (List.ofFn w)))
      (BitString.ofList n x)) :
    (let ans := ((cand n).find? (fun x' => valid n x' && (x' != x && f x' == f x))).getD x
     valid n ans && (ans != x && f ans == f x)) = true := by
  obtain ⟨yBits, hyne, hyf⟩ := hhas
  let y : List Bool := List.ofFn yBits
  have hylen : y.length = n := List.length_ofFn
  have hy_ne : y ≠ x := fun heq => hyne (by
    calc yBits = BitString.ofList n y := (BitString.ofList_ofFn yBits).symm
      _ = BitString.ofList n x := congrArg (BitString.ofList n) heq)
  have hy_f : f y = f x := by
    have hy_bits : BitString.ofList d (f y) = BitString.ofList d (f x) := by
      simpa [y, BitString.ofFn_ofList hx] using hyf
    rw [← BitString.ofFn_ofList (hlen y hylen), ← BitString.ofFn_ofList (hlen x hx), hy_bits]
  let p : List Bool → Bool := fun x' => valid n x' && (x' != x && f x' == f x)
  have hpy : p y = true := by simp [p, hvalid y hylen, hy_ne, hy_f]
  rcases hfind : (cand n).find? p with _ | z
  · exact absurd (List.find?_eq_none.mp hfind y (hcov y hylen)) (by simp [hpy])
  · simpa [p] using List.find?_some hfind

/-- **Exercise 8.23(a) exhaustive search lower bound**: whenever `f` maps `n`-bit words into
`d`-bit digests, `valid n` accepts all `n`-bit words, and `cand n` contains every `n`-bit word,
`bruteForceSecondPreimageFinder f valid cand` wins `secondPreimageGameOn f valid` with probability
at least `1 - (2 : ℝ≥0) ^ d / (2 : ℝ≥0) ^ n` (at least `1 / 2` whenever `d < n`). -/
theorem one_sub_two_pow_div_le_succProbability_bruteForceSecondPreimage
    (f : List Bool → List Bool) {valid : ℕ → List Bool → Bool}
    (cand : ℕ → List (List Bool)) {n d : ℕ}
    (hlen : ∀ w : List Bool, w.length = n → (f w).length = d)
    (hvalid : ∀ w : List Bool, w.length = n → valid n w = true)
    (hcov : ∀ w : List Bool, w.length = n → w ∈ cand n) :
    1 - (2 : ℝ≥0) ^ d / (2 : ℝ≥0) ^ n ≤
      Game.succProbability
        (ProbComp.eval
          (secondPreimageGameOn f valid (bruteForceSecondPreimageFinder f valid cand) n)) := by
  let fBits : BitString n → BitString d := fun w => BitString.ofList d (f (List.ofFn w))
  let good (x : List Bool) : Bool :=
    @decide (HasSecondPreimage fBits (BitString.ofList n x)) (Classical.propDecidable _)
  have hle_good : Game.succProbability ((BitString.uniformList n).bind fun x => PMF.pure (good x)) ≤
      Game.succProbability
        (ProbComp.eval
          (secondPreimageGameOn f valid (bruteForceSecondPreimageFinder f valid cand) n)) := by
    unfold secondPreimageGameOn bruteForceSecondPreimageFinder
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind]
    refine Game.succProbability_bind_mono_on_support _ fun x hx => ?_
    cases hgx : good x with
    | false => simp [Game.succProbability]
    | true =>
      rw [bruteForceSecondPreimageFinder_win_of_hasSecondPreimage f cand hlen hvalid hcov
        (BitString.length_of_mem_support_uniformList hx) (by simpa [good] using hgx)]
  refine le_trans ?_ hle_good
  let S := Finset.univ.filter (HasSecondPreimage fBits)
  have hbind : (BitString.uniformList n).bind (fun x => PMF.pure (good x)) =
      (PMF.uniformOfFintype (BitString n)).map
        (fun w : BitString n =>
          @decide (HasSecondPreimage fBits w) (Classical.propDecidable _)) := by
    rw [← BitString.uniformList_ofList n, PMF.map_comp]; rfl
  have hmap : ((BitString.uniformList n).bind fun x => PMF.pure (good x)) true =
      (S.card : ℝ≥0∞) * (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ := by
    rw [hbind, PMF.map_apply, tsum_fintype]
    trans ∑ w : BitString n,
        if HasSecondPreimage fBits w then (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ else 0
    · exact Finset.sum_congr rfl fun w _ => by
        by_cases hw : HasSecondPreimage fBits w <;> simp [hw, PMF.uniformOfFintype_apply]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_n : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
  have hnot_le : (Finset.univ.filter (fun w : BitString n => ¬ HasSecondPreimage fBits w)).card ≤
      2 ^ d := by simpa [BitString] using card_not_hasSecondPreimage_le fBits
  have hsplit : S.card +
      (Finset.univ.filter (fun w : BitString n => ¬ HasSecondPreimage fBits w)).card = 2 ^ n := by
    simpa [S, hcard_n] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (HasSecondPreimage fBits)
  have hnn : (1 : ℝ≥0) - (2 : ℝ≥0) ^ d / (2 : ℝ≥0) ^ n ≤ (S.card : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    rw [tsub_le_iff_right, ← add_div, one_le_div (pow_pos two_pos n)]
    exact_mod_cast (by omega : 2 ^ n ≤ S.card + 2 ^ d)
  have henn : (((S.card : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ≤
      ((BitString.uniformList n).bind fun x => PMF.pure (good x)) true := by
    rw [hmap, hcard_n, ENNReal.coe_div (pow_ne_zero n two_ne_zero), div_eq_mul_inv]
    push_cast; rfl
  exact hnn.trans (by ennreal_to_nnreal [Game.succProbability] using henn)

/-- Concrete Exercise 8.23(a) `< 1` refutation: no `Game.SuccWithin` bound admitting
`bruteForceSecondPreimageFinder f valid cand` can achieve `ε n r < 1 - 2 ^ d / 2 ^ n` when `f`
maps `n`-bit inputs to `d`-bit digests. -/
theorem not_succWithin_secondPreimageGameOn_bruteForce_of_lt {Resource : Type*}
    (f : List Bool → List Bool) {valid : ℕ → List Bool → Bool}
    (cand : ℕ → List (List Bool)) {Within : ℕ → Resource → SecondPreimageFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n d : ℕ} {r : Resource}
    (hlen : ∀ w : List Bool, w.length = n → (f w).length = d)
    (hvalid : ∀ w : List Bool, w.length = n → valid n w = true)
    (hcov : ∀ w : List Bool, w.length = n → w ∈ cand n)
    (hadmit : Within n r (bruteForceSecondPreimageFinder f valid cand))
    (hlt : ε n r < 1 - (2 : ℝ≥0) ^ d / (2 : ℝ≥0) ^ n) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (secondPreimageGameOn f valid A m)) Within ε :=
  Game.SuccWithin.not_of_lt n r (bruteForceSecondPreimageFinder f valid cand) hadmit
    (hlt.trans_le
      (one_sub_two_pow_div_le_succProbability_bruteForceSecondPreimage f cand hlen hvalid hcov))

/-- Uniform strict-PPT two-stage adversary `([], []) ↦ [false]` breaking `xorTargetHash H`
on unrestricted domains (`fun _ _ => true`) because `BitString.listXor n [k, []] =
BitString.listXor n [k, [false]]`. -/
@[expose] def xorTargetPaddingFinder : TargetCollisionFinder where
  choose _ := pure ([], [])
  find _ _ _ := pure [false]

/-- `xorTargetPaddingFinder` is uniformly strict PPT in both stages. -/
theorem isPPT_xorTargetPaddingFinder : xorTargetPaddingFinder.IsPPT where
  choose := (ComputableInPolyTime.const ([], [])).isPPTOn
  find := (ComputableInPolyTime.const [false]).isPPTOn

/-- `xorTargetPaddingFinder` wins `targetCollisionGame id (xorTargetHash H) (fun _ _ => true)`
with probability `1` for every `H` and `n`. -/
theorem succProbability_targetCollisionGame_xorTargetHash_unrestricted_eq_one
    (H : List Bool → List Bool) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame id (xorTargetHash H) (fun _ _ => true) xorTargetPaddingFinder n)) =
      1 := by
  have hxor (k : List Bool) : BitString.listXor n [k, []] = BitString.listXor n [k, [false]] := by
    have h01 : BitString.ofList n [] = BitString.ofList n [false] := by
      ext ⟨i, _⟩; cases i <;> simp [BitString.ofList]
    rw [BitString.listXor_pair, BitString.listXor_pair, h01]
  simp only [targetCollisionGame, xorTargetPaddingFinder, id_eq, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind]
  refine Game.succProbability_bind_eq_of_support _ fun k _ =>
    Game.succProbability_eq_one_iff.mpr (congrArg PMF.pure (isCollision_eq_true_iff.mpr
      ⟨rfl, rfl, by decide, by simp [xorTargetHash, hxor k]⟩))

/-- **Sharpness of `validFixedLengthInput` in Theorem 8.12 (`< 1` refutation)**: without
fixed-length message restriction, no `Game.SuccWithin` bound admitting `xorTargetPaddingFinder` can
achieve `ε n r < 1` against `xorTargetHash H`, for any `H` (including injective `id`). -/
theorem not_succWithin_targetCollisionGame_xorTargetHash_unrestricted {Resource : Type*}
    (H : List Bool → List Bool) {Within : ℕ → Resource → TargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hadmit : Within n r xorTargetPaddingFinder) (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (targetCollisionGame id (xorTargetHash H) (fun _ _ => true) A m))
      Within ε :=
  Game.SuccWithin.not_of_lt n r xorTargetPaddingFinder hadmit
    (by rwa [succProbability_targetCollisionGame_xorTargetHash_unrestricted_eq_one H n])

/-- Uniform strict-PPT two-stage adversary `(0^n, []) ↦ 1^n` colliding on
`xorTargetHash (fun _ => [])` for every `n ≥ 1`. -/
@[expose] def xorTargetSameLengthFinder : TargetCollisionFinder where
  choose n := pure (List.replicate n false, [])
  find n _ _ := pure (List.replicate n true)

/-- `xorTargetSameLengthFinder` is uniformly strict PPT in both stages. -/
theorem isPPT_xorTargetSameLengthFinder : xorTargetSameLengthFinder.IsPPT where
  choose := by
    dsimp [xorTargetSameLengthFinder]
    exact (show ComputableInPolyTime (fun n : ℕ => (List.replicate n false, ([] : List Bool)))
      encUnary (encProd encBits encBits) by realize_ppt).isPPTOn
  find := by
    dsimp [xorTargetSameLengthFinder]
    exact (show ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => List.replicate p.1 true)
      (encProd encUnary (encProd encBits encBits)) encBits by realize_ppt).isPPTOn

/-- `xorTargetSameLengthFinder` wins `targetCollisionGame id (xorTargetHash (fun _ => []))
validFixedLengthInput` with probability `1` for every `n ≥ 1`. -/
theorem succProbability_targetCollisionGame_xorTargetHash_constNil_eq_one
    {n : ℕ} (hn : 1 ≤ n) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame id (xorTargetHash (fun _ => [])) validFixedLengthInput
          xorTargetSameLengthFinder n)) = 1 := by
  simp only [targetCollisionGame, xorTargetSameLengthFinder, id_eq, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind]
  refine Game.succProbability_bind_eq_of_support _ fun k _ =>
    Game.succProbability_eq_one_iff.mpr (congrArg PMF.pure (isCollision_eq_true_iff.mpr
      ⟨by simp, by simp, ?_, rfl⟩))
  cases n with
  | zero => omega
  | succ m => simp [List.replicate_succ]

/-- **Sharpness of `hvalid` in Theorem 8.12 (`< 1` refutation)**: at every `n ≥ 1`, no
`Game.SuccWithin` bound admitting `xorTargetSameLengthFinder` can achieve `ε n r < 1` against
`xorTargetHash (fun _ => [])` on `validFixedLengthInput`, even though
`secondPreimageGameOn (fun _ => []) (fun _ _ => false)` has exact `0` success probability. -/
theorem not_succWithin_targetCollisionGame_xorTargetHash_constNil {Resource : Type*}
    {Within : ℕ → Resource → TargetCollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hn : 1 ≤ n)
    (hadmit : Within n r xorTargetSameLengthFinder) (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval
        (targetCollisionGame id (xorTargetHash (fun _ => [])) validFixedLengthInput A m))
      Within ε :=
  Game.SuccWithin.not_of_lt n r xorTargetSameLengthFinder hadmit
    (by rwa [succProbability_targetCollisionGame_xorTargetHash_constNil_eq_one hn])

end Cslib.Crypto
