/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.Paillier.ModulusGeneration
public import CslibFrontier.Crypto.Computational.Paillier.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete security and breaks for Paillier encryption

This module gives finite-control concrete `(k, s, t, ε)` IND-CPA transfers for Paillier encryption
(`Paillier.keyGen`, `Paillier.nativeKeyGen`, `Paillier.encrypt`) in the framework of
`Game.IndistinguishableWithin`, from a concrete decisional composite residuosity (DCR) bound
against `WithinDCRControl` distinguishers (after [KatzLindell2020], Definition 15.10 and
Theorem 15.13, locators not verified; closing the conditioned-setup gap for `nativeKeyGen` is
tracked in `#5293`), together with explicit fixed-modulus and `n < 3` native-generator sharpness
witnesses.

Because `WithinDCRControl` and `Encryption.WithinStageControl` track finite-control bounds
`(tapes, states)` independent of `n` and the adversary together with halting step profiles (`#5285`,
`#11120`), these concrete transfers prevent exponential prefix-trie hardwiring and recover uniform
strict-PPT asymptotic security (`dcr_of_controlWithin`, `indcpaOn_paillier_of_controlWithin`).

## Main definitions

* `Cslib.Crypto.Paillier.WithinDCRControl`: concrete finite-control predicate on DCR
  distinguishers.
* `Cslib.Crypto.Paillier.totientCPAAdv`: explicit computable two-stage IND-CPA distinguisher
  exploiting known factors `(p, q)` via `dcrTotientTest`.

## Main results

* `Cslib.Crypto.Paillier.exists_withinControlProfile_dcrDistinguisher`: explicit finite-control
  and step-count bound of the reduction in terms of the adversary's `StageControlProfile`.
* `Cslib.Crypto.Paillier.indcpaControlWithin_of_closeTo`,
  `Cslib.Crypto.Paillier.indcpaControlWithin_upTo_of_closeTo`,
  `Cslib.Crypto.Paillier.indcpaControlWithin_paillier`,
  `Cslib.Crypto.Paillier.indcpaControlWithin_upTo_paillier`,
  `Cslib.Crypto.Paillier.indcpaControlWithin_nativePaillier`: finite-control concrete IND-CPA
  transfers from concrete DCR for arbitrary close-to-`Desc` key generators, `keyGen gen`, and
  `nativeKeyGen` (step against conditioned `balancedModulusSetup`, `#5293`), with reduction
  overheads `(kGlue, sGlue, c, d)` (`1 ≤ c ∧ 1 ≤ d`) hoisted outside setup, key-generator,
  length-bound, and error parameters.
* `Cslib.Crypto.Paillier.dcr_of_controlWithin`,
  `Cslib.Crypto.Paillier.indcpaOn_paillier_of_controlWithin`: asymptotic recovery of `DCR` and
  `Encryption.INDCPAOn` when the concrete DCR error surface is negligible on polynomial step
  profiles.
* `Cslib.Crypto.Paillier.isPPT_totientCPAAdv`,
  `Cslib.Crypto.Paillier.advantage_gameOn_totientCPAAdv_eq_one`,
  `Cslib.Crypto.Paillier.advantage_nativeGame_totientCPAAdv_lt_three`: uniform strict-PPT
  certificate and exact `advantage = 1` fixed-modulus and `n < 3` native IND-CPA sharpness
  witnesses.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15,
  Definition 15.10 and Theorem 15.13.
-/

public section

namespace Cslib.Crypto.Paillier

open Probability Turing.MultiTapeTM BalancedModulus Encryption
open scoped ENNReal NNReal

/-- A DCR distinguisher runs within the finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on encoded inputs `encModulusChallengeInput (n, N, y)`. -/
abbrev WithinDCRControl (n : ℕ) (B : Probability.ControlTime.ControlProfile)
    (distinguisher : ℕ → ℕ × ℕ → ProbComp Bool) : Prop :=
  Probability.ControlTime.WithinControlProfile encModulusChallengeInput encBool n B fun x =>
    distinguisher x.1 x.2

/-! ### Running time of the reduction -/

section Timing

private def dcrPrepChoose : ℕ × ℕ × ℕ → ℕ × List Bool :=
  fun ⟨n, N, _⟩ => (n, encNat N)

private def dcrPrepGuess (bit : Bool) :
    ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit → ℕ × List Bool × List Bool :=
  fun ⟨⟨⟨n, N, y⟩, choice⟩, _⟩ =>
    (n, choice.state,
      encNat (powMod (N ^ 2) (1 + N)
        (if bit then choice.msg₁ else choice.msg₀) * y % N ^ 2))

private def dcrPost :
    (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool → Bool :=
  fun ⟨⟨⟨⟨n, N, _⟩, choice⟩, _⟩, b⟩ =>
    validMessages n (encNat N) choice.msg₀ choice.msg₁ && b

private theorem computableInPolyTime_dcrPost :
    ComputableInPolyTime dcrPost
      (encProd (encProd (encProd encModulusChallengeInput (encChoiceOut encNat))
        (encFinEnum Unit)) encBool) encBool := by
  have heq : dcrPost = fun ⟨⟨⟨⟨_, N, _⟩, choice⟩, _⟩, b⟩ =>
      decide (choice.msg₀ < N ∧ choice.msg₁ < N) && b := by
    funext ⟨⟨⟨⟨_, _, _⟩, _⟩, _⟩, _⟩
    simp only [dcrPost, validMessages, ofBits_encNat]
  rw [heq]
  realize_ppt

end Timing

attribute [local fun_prop] computableInPolyTime_powMod

/-- Explicit finite-control bound for `dcrDistinguisher adversary bit`: fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of `adversary`, `n`, and `bit` lift any `WithinStageControl`
adversary to `WithinDCRControl`. -/
theorem exists_withinControlProfile_dcrDistinguisher :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : AdversaryOf ℕ) (B : StageControlProfile) (bit : Bool),
        WithinStageControl encNat n B adversary →
        WithinDCRControl n (twoStageWrapperControlProfile kGlue sGlue c d B)
          (dcrDistinguisher adversary bit) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_twoStageWrapper_bool_controlTime
    (hpost := computableInPolyTime_dcrPost) (prepChoose := dcrPrepChoose)
    (glue := fun _ _ => (pure () : ProbComp Unit)) (prepGuess := fun bit => dcrPrepGuess bit)
    (by realize_ppt [dcrPrepChoose]) (fun _ => by realize_ppt)
    (fun bit => by cases bit <;> realize_ppt [dcrPrepGuess])
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n adversary B bit hA =>
    (hwrap n adversary B bit hA).congr fun x => ?_⟩
  simp only [dcrDistinguisher, dcrPrepChoose, dcrPrepGuess, dcrPost, ProbComp.eval_bind,
    ProbComp.eval_pure]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : validMessages x.1 (encNat x.2.1) choice.msg₀ choice.msg₁
  · simp only [hv, Bool.true_and, ↓reduceIte, PMF.pure_bind, PMF.bind_pure]
  · simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.bind_const,
      ProbComp.eval_pure]

/-! ### Finite conditional concrete IND-CPA transfers and asymptotic recovery -/

private theorem map_fst_eval_keyGen {gen : ℕ → ProbComp Desc} (n : ℕ) :
    (ProbComp.eval (keyGen gen n)).map Prod.fst =
      (ProbComp.eval (gen n)).map fun d => encNat d.modulus := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  exact PMF.bind_pure_comp _ _

/-- Step toward finite-control concrete `(k, s, t, ε)` IND-CPA security for Paillier via `CloseTo`
(after [KatzLindell2020], Definition 15.10 and Theorem 15.13, locators not verified; tracked in
`#5293`): there exist reduction overheads `(kGlue, sGlue, c, d)` (`1 ≤ c ∧ 1 ≤ d`), hoisted
outside `keyGen`, `setup`, `εKey`, `εDCR`, and the adversary, lifting concrete `WithinDCRControl`
security relative to `setup` to any key generator whose public-key marginal is within `εKey n`
statistical distance of `(setup n).map (fun desc => encNat desc.modulus)`. -/
theorem indcpaControlWithin_of_closeTo :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {keyGen : ℕ → ProbComp (List Bool × List Bool)} {setup : ℕ → PMF Desc}
        {εKey : ℕ → ℝ≥0} {εDCR : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        (∀ n, CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
          ((setup n).map fun desc => encNat desc.modulus) (εKey n)) →
        (∀ n, ∀ desc ∈ (setup n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size) →
        Game.IndistinguishableWithin (dcrRealGame setup) (dcrRandomGame setup)
          WithinDCRControl εDCR →
        Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval (gameOn validMessages keyGen encrypt adversary false n))
          (fun adversary n =>
            ProbComp.eval (gameOn validMessages keyGen encrypt adversary true n))
          (WithinStageControl encNat)
          fun n B => 2 * εDCR n (twoStageWrapperControlProfile kGlue sGlue c d B) +
            (2 * εKey n + 10 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ := exists_withinControlProfile_dcrDistinguisher
  refine ⟨kGlue, sGlue, c, d, hc, hd,
    fun {keyGen setup εKey εDCR} hclose hsize hDCR n B adversary hA =>
      (advantage_gameOn_le_dcr_of_closeTo (hclose n) (hsize n) adversary).trans ?_⟩
  dsimp only
  rw [two_mul (εDCR n _)]
  exact add_le_add (add_le_add (hDCR n _ _ (htime n adversary B false hA))
    (hDCR n _ _ (htime n adversary B true hA))) le_rfl

/-- Step toward finite-control scalar `(k, s, t, ε)` IND-CPA security for Paillier via `CloseTo`
(after [KatzLindell2020], Definition 15.10 and Theorem 15.13, locators not verified; tracked in
`#5293`), with separate `(choose, guess)` finite-control `StageControlBudgets` and reduction
overheads `(kGlue, sGlue, c, d)` (`1 ≤ c ∧ 1 ≤ d`) hoisted outside `keyGen`, `setup`, `maxLen`,
`εKey`, and `εDCR`. -/
theorem indcpaControlWithin_upTo_of_closeTo :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {keyGen : ℕ → ProbComp (List Bool × List Bool)} {setup : ℕ → PMF Desc}
        {maxLen : ℕ → ℕ} {εKey : ℕ → ℝ≥0} {εDCR : ℕ → StageControlBudget → ℝ≥0},
        (∀ n, CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
          ((setup n).map fun desc => encNat desc.modulus) (εKey n)) →
        (∀ n, ∀ desc ∈ (setup n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size) →
        Game.IndistinguishableWithin (dcrRealGame setup) (dcrRandomGame setup)
          (fun n b D => Probability.ControlTime.WithinControlProfileUpTo
            encModulusChallengeInput encBool maxLen n b fun x => D x.1 x.2) εDCR →
        Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval (gameOn validMessages keyGen encrypt adversary false n))
          (fun adversary n =>
            ProbComp.eval (gameOn validMessages keyGen encrypt adversary true n))
          (WithinStageControlUpTo encNat
            (fun n => Probability.ControlTime.gluePoly c d (maxLen n))
            (fun n tChoose => stageGuessControlLen c d tChoose (maxLen n)))
          fun n B => 2 * εDCR n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) +
            (2 * εKey n + 10 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ := exists_withinControlProfile_dcrDistinguisher
  refine ⟨kGlue, sGlue, c, d, hc, hd,
    fun {keyGen setup maxLen εKey εDCR} hclose hsize hDCR n B adversary hA =>
      (advantage_gameOn_le_dcr_of_closeTo (hclose n) (hsize n) adversary).trans ?_⟩
  dsimp only
  rw [two_mul (εDCR n _)]
  exact add_le_add (add_le_add
    (hDCR n _ _ (withinControlProfileUpTo_of_twoStageWrapperControl
      (fun B' hB' => htime n adversary B' false hB') hA))
    (hDCR n _ _ (withinControlProfileUpTo_of_twoStageWrapperControl
      (fun B' hB' => htime n adversary B' true hB') hA))) le_rfl

/-- **Finite-control concrete `(k, s, t, ε)` IND-CPA transfer for Paillier encryption**
(formal adaptation of [KatzLindell2020], Definition 15.10 and Theorem 15.13, locators not
verified). Reduction overheads `(kGlue, sGlue, c, d)` (`1 ≤ c ∧ 1 ≤ d`) are hoisted outside
`gen`, `ε`, and the adversary; because `WithinDCRControl` and `WithinStageControl` track fixed
`(tapes, states)` independent of `n` (`#5285`, `#11120`), this concrete transfer recovers
asymptotic `DCR` and `Encryption.INDCPAOn` (`dcr_of_controlWithin`,
`indcpaOn_paillier_of_controlWithin`). -/
theorem indcpaControlWithin_paillier :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {gen : ℕ → ProbComp Desc} {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        (∀ n, ∀ desc ∈ (ProbComp.eval (gen n)).support, n ≤ desc.p.size ∧ n ≤ desc.q.size) →
        Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
          (dcrRandomGame fun n => ProbComp.eval (gen n)) WithinDCRControl ε →
        Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary false n))
          (fun adversary n =>
            ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary true n))
          (WithinStageControl encNat)
          fun n B => 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 10 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hclose⟩ := indcpaControlWithin_of_closeTo
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {gen ε} hsize hDCR => ?_⟩
  simpa only [mul_zero, zero_add] using hclose (εKey := fun _ => 0)
    (fun n => (map_fst_eval_keyGen (gen := gen) n).symm ▸ CloseTo.refl _) hsize hDCR

/-- **Finite-control scalar `(k, s, t, ε)` IND-CPA transfer for Paillier encryption**
(formal adaptation of [KatzLindell2020], Definition 15.10 and Theorem 15.13, locators not
verified), with separate `(choose, guess)` finite-control `StageControlBudgets` and reduction
overheads `(kGlue, sGlue, c, d)` (`1 ≤ c ∧ 1 ≤ d`) hoisted outside `gen`, `maxLen`, and `ε`. -/
theorem indcpaControlWithin_upTo_paillier :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {gen : ℕ → ProbComp Desc} {maxLen : ℕ → ℕ} {ε : ℕ → StageControlBudget → ℝ≥0},
        (∀ n, ∀ desc ∈ (ProbComp.eval (gen n)).support, n ≤ desc.p.size ∧ n ≤ desc.q.size) →
        Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
          (dcrRandomGame fun n => ProbComp.eval (gen n))
          (fun n b D => Probability.ControlTime.WithinControlProfileUpTo
            encModulusChallengeInput encBool maxLen n b fun x => D x.1 x.2) ε →
        Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary false n))
          (fun adversary n =>
            ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary true n))
          (WithinStageControlUpTo encNat
            (fun n => Probability.ControlTime.gluePoly c d (maxLen n))
            (fun n tChoose => stageGuessControlLen c d tChoose (maxLen n)))
          fun n B => 2 * ε n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) +
            10 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hclose⟩ := indcpaControlWithin_upTo_of_closeTo
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {gen maxLen ε} hsize hDCR => ?_⟩
  simpa only [mul_zero, zero_add] using hclose (εKey := fun _ => 0)
    (fun n => (map_fst_eval_keyGen (gen := gen) n).symm ▸ CloseTo.refl _) hsize hDCR

/-- Step toward finite-control concrete `(k, s, t, ε)` IND-CPA security for native Paillier
(`nativeKeyGen`, `encrypt`; after [KatzLindell2020], Definition 15.10 and Theorem 15.13, locators
not verified; closing the setup gap is tracked in `#5293`): there exist reduction overheads
`(kGlue, sGlue, c, d)` (`1 ≤ c ∧ 1 ≤ d`), hoisted outside `ε` and the adversary, such that any
concrete `WithinDCRControl` security bound relative to `balancedModulusSetup` (the output law of
`genBalancedModulus n` conditioned on `GoodBalancedPair n`, whereas [KatzLindell2020] states DCR
relative to `GenModulus` itself) yields additive key-generation and dyadic-sampling error
`((12 * n ^ 2 + 12 * n + 14 : ℕ) : ℝ≥0) / 2 ^ n`. -/
theorem indcpaControlWithin_nativePaillier :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (dcrRealGame balancedModulusSetup)
          (dcrRandomGame balancedModulusSetup) WithinDCRControl ε →
        Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval (gameOn validMessages nativeKeyGen encrypt adversary false n))
          (fun adversary n =>
            ProbComp.eval (gameOn validMessages nativeKeyGen encrypt adversary true n))
          (WithinStageControl encNat)
          fun n B => 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) +
            ((12 * n ^ 2 + 12 * n + 14 : ℕ) : ℝ≥0) / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hclose⟩ := indcpaControlWithin_of_closeTo
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {ε} hDCR => ?_⟩
  have h := hclose closeTo_nativeKeyGen_idealKeyGen mem_support_balancedModulusSetup_size hDCR
  convert h using 4
  dsimp only [nativeModulusErr]
  push_cast
  ring

/-- Recover uniform strict-PPT `DCR` from finite-control concrete `WithinDCRControl` bounds
that are negligible for every polynomially bounded step profile (`#11120`). -/
theorem dcr_of_controlWithin {setup : ℕ → PMF Desc}
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hDCR : Game.IndistinguishableWithin (dcrRealGame setup) (dcrRandomGame setup)
      WithinDCRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    DCR setup := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := Probability.ControlTime.exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hDCR n b D (hw n)

/-- Recover asymptotic `Encryption.INDCPAOn` for Paillier encryption directly from finite-control
concrete DCR security `hDCR` (`indcpaControlWithin_paillier`) and negligibility along
polynomially bounded `ControlProfile`s. -/
theorem indcpaOn_paillier_of_controlWithin {gen : ℕ → ProbComp Desc}
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n)) WithinDCRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    INDCPAOn validMessages encNat (keyGen gen) encrypt := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ := indcpaControlWithin_paillier
  have hconc := hconc hsize hDCR
  intro adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinStageControl
  have _ := hneg (twoStageWrapperControlProfile kGlue sGlue c d B)
    (polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂)
  negligible using fun n => hconc n B adversary (hwB n)

/-! ### Sharpness and concrete break witnesses -/

/-- Explicit computable two-stage IND-CPA distinguisher using candidate factors `(p, q)` via
`factorToDCR` (`dcrTotientTest`) to test whether the challenge ciphertext encrypts `0` (`true`) or
`1` (`false`). -/
@[expose] def totientCPAAdv (p q : ℕ) : AdversaryOf ℕ where
  choose _ pk := pure { msg₀ := 0, msg₁ := 1, state := pk }
  guess _ pk ct := factorToDCR (fun _ _ => pure (p, q)) 0 (ofBits pk, ofBits ct)

/-- For any `(p, q)`, `totientCPAAdv p q` is uniform strict PPT. -/
theorem isPPT_totientCPAAdv (p q : ℕ) : (totientCPAAdv p q).IsPPT encNat := by
  have _ := isPPTOn_factorToDCR (F := fun _ _ => pure (p, q))
    (ComputableInPolyTime.const (encIn := encProd encUnary encNat)
      (encOut := encProd encNat encNat) (p, q)).isPPTOn
  exact ⟨by realize_ppt [totientCPAAdv], by realize_ppt [totientCPAAdv]⟩

/-- Whenever `keyGen n` produces public key `encNat d.modulus` almost surely,
`totientCPAAdv d.p d.q` distinguishes `encrypt _ 0` from `encrypt _ 1` with exact IND-CPA
advantage `1` at `n`. Callers obtain concrete `Game.IndistinguishableWithin` refutations directly
via `(isPPT_totientCPAAdv d.p d.q).exists_withinStageControl` and
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_gameOn_totientCPAAdv_eq_one
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {n : ℕ} (d : Desc)
    (hpk : (ProbComp.eval (keyGen n)).map Prod.fst = PMF.pure (encNat d.modulus)) :
    Encryption.advantage (gameOn validMessages keyGen encrypt (totientCPAAdv d.p d.q)) n = 1 := by
  have hvalid : validMessages n (encNat d.modulus) 0 1 = true := by
    simp only [validMessages, ofBits_encNat, decide_eq_true_eq]
    exact ⟨Nat.zero_lt_of_lt d.one_lt_modulus, d.one_lt_modulus⟩
  have hpow (m r : ℕ) :
      ciphertext d.modulus m (unitOrOne d.modulus r) ^ d.modulus.totient % d.modulus ^ 2 =
        1 + m * d.modulus.totient % d.modulus * d.modulus := by
    rw [← ZMod.val_one_add_natCast_mul d.one_lt_modulus,
      ← one_add_pow_mul_pow_pow_totient m (coprime_unitOrOne d.modulus r),
      ← natCast_ciphertext (NeZero.ne d.modulus), ← Nat.cast_pow, ZMod.val_natCast]
  have heval (bit : Bool) :
      ProbComp.eval (gameOn validMessages keyGen encrypt (totientCPAAdv d.p d.q) bit n) =
        PMF.pure (decide (bit = false)) := by
    rw [Encryption.eval_gameOn, hpk]
    simp only [totientCPAAdv, factorToDCR, encrypt, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, hvalid,
      ↓reduceIte, ofBits_encNat]
    refine PMF.bind_eq_pure_of_forall_mem_support fun r _ => congrArg PMF.pure ?_
    have htot : (d.p - 1) * (d.q - 1) = d.modulus.totient := d.totient_eq
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_true, dcrTotientTest, NeZero.ne d.modulus,
        htot, hpow, zero_mul, Nat.zero_mod, add_zero, decide_eq_true_eq, and_true]
      exact ⟨Nat.one_lt_two.trans d.property.two_lt_fst,
        Nat.one_lt_two.trans d.property.two_lt_snd⟩
    · have hpos : 0 < d.modulus := Nat.zero_lt_of_lt d.one_lt_modulus
      have hmul : 0 < d.modulus.totient * d.modulus :=
        Nat.mul_pos (Nat.totient_pos.mpr hpos) hpos
      simp only [↓reduceIte, Bool.true_eq_false, decide_false, dcrTotientTest, NeZero.ne d.modulus,
        htot, hpow, one_mul, Nat.mod_eq_of_lt (Nat.totient_lt d.modulus d.one_lt_modulus),
        decide_eq_false_iff_not]
      omega
  rw [Encryption.advantage, heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- For `n < 3`, `nativeKeyGen n` falls back deterministically to `balancedFallback = (5, 7)`
(`N = 35`), so `totientCPAAdv 5 7` achieves exact IND-CPA advantage `1`, witnessing why the
overall concrete IND-CPA error bound for `nativeKeyGen` cannot tighten below `1` on `n < 3` (even
though `CloseTo` to `balancedModulusSetup` holds with error `0` there, since
`balancedModulusSetup n` degenerates to fixed `N = 35`). Callers obtain concrete
`Game.IndistinguishableWithin` refutations directly via
`(isPPT_totientCPAAdv 5 7).exists_withinStageControl` and
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_nativeGame_totientCPAAdv_lt_three {n : ℕ} (hn : n < 3) :
    Encryption.advantage (gameOn validMessages nativeKeyGen encrypt (totientCPAAdv 5 7)) n = 1 := by
  let d : Desc := ⟨balancedFallback, valid_balancedFallback⟩
  have hpk : (ProbComp.eval (nativeKeyGen n)).map Prod.fst = PMF.pure (encNat d.modulus) := by
    simp only [nativeKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_map,
      eval_genBalancedModulus_lt_three hn, PMF.pure_bind]
    rfl
  exact advantage_gameOn_totientCPAAdv_eq_one d hpk

end Cslib.Crypto.Paillier
