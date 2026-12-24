/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete security for KEM–DEM hybrid encryption

Provides machine-dimension-preserving finite-control reduction profiles and concrete IND-CPA
transfers (`Game.IndistinguishableWithin`) for `Cslib.Crypto.Encryption.hybridEncrypt`
(`CslibFrontier/Crypto/Computational/Encryption/Hybrid.lean`, `#4088`, `#5285`, `#11120`),
alongside asymptotic recovery of `Cslib.Crypto.Encryption.INDCPAOf`.

Relative to [BonehShoup2023], Exercise 11.9(b) (§11.8, pp. 460–461):
* Uses `Encryption.kemRealGame` / `Encryption.kemIdealGame`, which pass the public key `pk` to KEM
  distinguishers (`WithinDistinguisherControl`), matching `Encryption.KEMINDCPA` (the corrected form
  of Exercise 11.9(b), since under the printed KEM game omitting `pk` part (b) is false).
* Provides both the unrestricted challenge-pair transfer (`indcpaControlWithin_hybrid`, for
  `demKeyGame`/`game`) and the `valid`-parameterized transfer (`indcpaControlWithin_hybridOn`, for
  `demKeyGameOn`/`gameOn` with any polynomial-time public-key-independent `valid`, including Attack
  Games 2.1 and 11.1's equal-length rule on `List Bool`), with fixed reduction overheads hoisted
  outside `keyLen`, `εKEM`, and `εDEM`.

## Main definitions

* `Cslib.Crypto.Encryption.hybridDEMChooseSteps`,
  `Cslib.Crypto.Encryption.hybridToDEMControlProfile`: finite-control `StageControlProfile`
  overheads for `Encryption.hybridToDEMAdversary`.

## Main results

* `Cslib.Crypto.Encryption.polynomiallyBounded_hybridDEMChooseSteps`: polynomial closure of the
  DEM-reduction choose step schedule.
* `Cslib.Crypto.Encryption.exists_withinControlProfile_hybridToKEMDistinguisher_restrict`,
  `Cslib.Crypto.Encryption.exists_withinControlProfile_hybridToKEMDistinguisher`,
  `Cslib.Crypto.Encryption.exists_withinStageControl_hybridToDEMAdversary`: fixed finite-control
  reduction overheads independent of the adversary and security parameter.
* `Cslib.Crypto.Encryption.indcpaControlWithin_hybrid`,
  `Cslib.Crypto.Encryption.indcpaControlWithin_hybridOn`: finite-control concrete IND-CPA transfers
  `2 * εKEM + εDEM` for `hybridEncrypt encaps encryptSym` (unrestricted and `valid`-restricted),
  with reduction overheads hoisted outside `keyLen`, `εKEM`, and `εDEM`.
* `Cslib.Crypto.Encryption.indcpaOf_hybrid_of_controlWithin`: recover uniform strict-PPT
  `Encryption.INDCPAOf` from negligible finite-control KEM and DEM bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Exercise 11.9 (pp. 460–461).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- Step schedule achieved by the three-stage `hybridToDEMAdversary.choose` wrapper
(`keyGen`, `adversary.choose`, `encaps`, and output pairing) with glue constants `(c, d)`. -/
@[expose] def hybridDEMChooseSteps (c d : ℕ) (tChoose : ℕ → ℕ) : ℕ → ℕ :=
  seqTime
    (seqTime (seqTime (fun m => 2 * gluePoly c d m) (twoStageStep1 c d tChoose))
      (fun m => 2 * gluePoly c d m))
    (gluePoly c d)

/-- Finite-control `StageControlProfile` lifted across `Encryption.hybridToDEMAdversary`. -/
@[expose] def hybridToDEMControlProfile (kC sC cC dC kG sG cG dG : ℕ)
    (B : StageControlProfile) : StageControlProfile where
  choose := ⟨B.choose.tapes + kC, B.choose.states + sC, hybridDEMChooseSteps cC dC B.choose.profile⟩
  guess := prepareControlProfile kG sG cG dG B.guess

/-- Polynomial closure of `hybridDEMChooseSteps`. -/
theorem polynomiallyBounded_hybridDEMChooseSteps {c d : ℕ} {tChoose : ℕ → ℕ}
    (ht : PolynomiallyBounded tChoose) :
    PolynomiallyBounded (hybridDEMChooseSteps c d tChoose) :=
  let hg := polynomiallyBounded_gluePoly c d
  polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime
      (polynomiallyBounded_seqTime ((PolynomiallyBounded.const 2).mul hg)
        (polynomiallyBounded_twoStageStep1 ht))
      ((PolynomiallyBounded.const 2).mul hg))
    hg

/-- Finite-control wrapper transfer for
`Encryption.hybridToKEMDistinguisher encryptSym (adversary.restrict valid)`. -/
theorem exists_withinControlProfile_hybridToKEMDistinguisher_restrict
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : AdversaryOf Msg) (B : StageControlProfile) (bit : Bool),
        WithinStageControl encMsg n B adversary →
        WithinDistinguisherControl n (twoStageWrapperControlProfile kGlue sGlue c d B)
          (hybridToKEMDistinguisher encryptSym (adversary.restrict valid) bit) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_twoStageWrapper_bool_controlTime
    (encX := encProd encUnary encBits) (encΓ := encBits) (encOut := encBool) (encMsg := encMsg)
    (prepChoose := fun x => (x.1, undelimit x.2))
    (glue := fun bit ⟨x, choice⟩ =>
      encryptSym x.1 (undelimit (dropDelimited x.2)) (if bit then choice.msg₁ else choice.msg₀))
    (prepGuess := fun _ ⟨⟨x, choice⟩, ctDem⟩ =>
      (x.1, choice.state, encProd encBits encBits (dropDelimited (dropDelimited x.2), ctDem)))
    (post := fun ⟨⟨⟨x, choice⟩, _⟩, b⟩ =>
      valid x.1 (undelimit x.2) choice.msg₀ choice.msg₁ && b)
    (by realize_ppt) (fun bit => by cases bit <;> realize_ppt) (fun _ => by realize_ppt)
    (by realize_ppt)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n adversary B bit hA =>
    (hwrap n adversary B bit hA).congr fun x => ?_⟩
  simp only [eval_hybridToKEMDistinguisher, AdversaryOf.restrict, List.headD_cons,
    List.tail_cons, apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun choice => congrArg _ (funext fun ctDem => ?_))
  cases valid x.1 (undelimit x.2) choice.msg₀ choice.msg₁ <;>
    simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.bind_pure,
      PMF.bind_const]

/-- Finite-control wrapper transfer for `Encryption.hybridToKEMDistinguisher encryptSym`. -/
theorem exists_withinControlProfile_hybridToKEMDistinguisher
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : AdversaryOf Msg) (B : StageControlProfile) (bit : Bool),
        WithinStageControl encMsg n B adversary →
        WithinDistinguisherControl n (twoStageWrapperControlProfile kGlue sGlue c d B)
          (hybridToKEMDistinguisher encryptSym adversary bit) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_withinControlProfile_hybridToKEMDistinguisher_restrict
      (valid := fun _ _ _ _ => true) (ComputableInPolyTime.const true) hencryptSym
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n adversary B bit hA =>
    (hwrap n adversary B bit hA).congr fun x => ?_⟩
  simp only [eval_hybridToKEMDistinguisher, AdversaryOf.restrict, List.headD_cons,
    List.tail_cons, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]

/-- Finite-control wrapper transfer for `Encryption.hybridToDEMAdversary keyGen encaps`. -/
theorem exists_withinStageControl_hybridToDEMAdversary
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2)) :
    ∃ kC sC cC dC kG sG cG dG : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ (n : ℕ) (adversary : AdversaryOf Msg) (B : StageControlProfile),
        WithinStageControl encMsg n B adversary →
        WithinStageControl encMsg n (hybridToDEMControlProfile kC sC cC dC kG sG cG dG B)
          (hybridToDEMAdversary keyGen encaps adversary) := by
  have hkg : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits) (fun x => keyGen x.1) :=
    hkeyGen.preprocess (by fun_prop)
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_keep_ppt_controlTime hkg
  have hp₂ : ComputableInPolyTime (fun z : (ℕ × List Bool) × (List Bool × List Bool) =>
      (z.1.1, z.2.1)) (encProd (encProd encUnary encBits) (encProd encBits encBits))
      (encProd encUnary encBits) := by realize_ppt
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keep_prep_controlTime hp₂
  have hencapsPrep := hencaps.preprocess
    (input := encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
      (encChoiceOut encMsg)) (prepare := fun z => (z.1.1.1, z.1.2.1)) (by fun_prop)
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_keep_ppt_controlTime hencapsPrep
  have hp₄ : ComputableInPolyTime (fun z : (((ℕ × List Bool) × (List Bool × List Bool)) ×
      ChoiceOut Msg) × (List Bool × List Bool) => (⟨z.1.2.toMessagePair, encProd encBits encBits
      (z.2.2, z.1.2.state)⟩ : ChoiceOut Msg)) (encProd (encProd (encProd (encProd encUnary encBits)
      (encProd encBits encBits)) (encChoiceOut encMsg)) (encProd encBits encBits))
      (encChoiceOut encMsg) := by realize_ppt
  obtain ⟨t₄, s₄, c₄, d₄, hc₄, hd₄, h4⟩ := exists_pure_controlTime hp₄
  have hpG : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
      (x.1, dropDelimited x.2.1, encProd encBits encBits (undelimit x.2.1, x.2.2)))
      encGuessInput encGuessInput := by realize_ppt
  obtain ⟨kG, sG, cG, dG, hcG, hdG, hguess⟩ := exists_withinControlProfile_prepare hpG
  let cC := c₁ + c₂ + c₃ + c₄
  let dC := d₁ + d₂ + d₃ + d₄
  refine ⟨t₄ + (t₃ + (t₂ + t₁ + 2) + 2) + 2,
    s₁ + s₂ + compOverheadStates + s₃ + compOverheadStates + s₄ + compOverheadStates,
    cC, dC, kG, sG, cG, dG, by omega, by omega, hcG, hdG,
    fun n adversary B ⟨hchoose, hguessB⟩ => ?_⟩
  have hs1 := h1.mono le_rfl le_rfl fun _ =>
    Nat.mul_le_mul_left 2 (gluePoly_mono (c' := cC) (d' := dC) (by omega) (by omega) le_rfl)
  have hs2 := (h2 hchoose).mono le_rfl le_rfl fun _ =>
    twoStageStep1_le (c' := cC) (d' := dC) (by omega) (by omega) (fun _ => le_rfl) _
  have hs12 := hs1.bind_seqTime (t₁ := fun m => 2 * gluePoly cC dC m)
    (twoStageStep1_mono cC dC B.choose.profile) hs2
  have hs3 := h3.mono le_rfl le_rfl fun _ =>
    Nat.mul_le_mul_left 2 (gluePoly_mono (c' := cC) (d' := dC) (by omega) (by omega) le_rfl)
  have hs123 := hs12.bind_seqTime
    (fun _ _ h => Nat.mul_le_mul_left 2 (gluePoly_mono_right cC dC h)) hs3
  have hs4 := h4.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := cC) (d' := dC) (by omega) (by omega) le_rfl
  have hcomb := (hs123.bind_seqTime (gluePoly_mono_right cC dC) hs4).mono
    (tapes₂ := B.choose.tapes + (t₄ + (t₃ + (t₂ + t₁ + 2) + 2) + 2))
    (states₂ := B.choose.states + (s₁ + s₂ + compOverheadStates + s₃ + compOverheadStates + s₄ +
      compOverheadStates)) (by omega) (by omega) (fun _ => le_rfl)
  refine ⟨hcomb.congr fun _ => by
      simp only [eval_hybridToDEMAdversary_choose, ProbComp.eval_bind, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def],
    (hguess n B.guess (fun x => adversary.guess x.1 x.2.1 x.2.2) hguessB).congr fun _ => rfl⟩

/-- **Finite-control concrete IND-CPA transfer for KEM–DEM hybrid encryption**
(`hybridEncrypt encaps encryptSym`), lifting any concrete KEM bound `WithinDistinguisherControl`
and one-time DEM bound `WithinStageControl` with fixed overheads hoisted outside `keyLen`, `εKEM`,
and `εDEM` into `2 * εKEM + εDEM` (corrected [BonehShoup2023], Exercise 11.9(b), pp. 460–461,
giving KEM distinguishers `pk` over unrestricted challenge pairs in both the DEM hypothesis and
the conclusion; see `indcpaControlWithin_hybridOn` for `valid`-restricted challenges such as
Attack Games 2.1 and 11.1's equal-length rule on `List Bool`). -/
theorem indcpaControlWithin_hybrid
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    ∃ (kT sT cT dT kC sC cC dC kG sG cG dG : ℕ),
      1 ≤ cT ∧ 1 ≤ dT ∧ 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ {keyLen : ℕ → ℕ} {εKEM : ℕ → ControlProfile → ℝ≥0}
        {εDEM : ℕ → StageControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun D n => ProbComp.eval (kemRealGame keyGen encaps D n))
          (fun D n => ProbComp.eval (kemIdealGame keyLen keyGen encaps D n))
          WithinDistinguisherControl εKEM →
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval (demKeyGame keyLen encryptSym A false n))
          (fun A n => ProbComp.eval (demKeyGame keyLen encryptSym A true n))
          (WithinStageControl encMsg) εDEM →
        Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval (game keyGen (hybridEncrypt encaps encryptSym) adversary false n))
          (fun adversary n =>
            ProbComp.eval (game keyGen (hybridEncrypt encaps encryptSym) adversary true n))
          (WithinStageControl encMsg)
          fun n B =>
            2 * εKEM n (twoStageWrapperControlProfile kT sT cT dT B) +
              εDEM n (hybridToDEMControlProfile kC sC cC dC kG sG cG dG B) := by
  obtain ⟨kT, sT, cT, dT, hcT, hdT, hkemWrap⟩ :=
    exists_withinControlProfile_hybridToKEMDistinguisher hencryptSym
  obtain ⟨kC, sC, cC, dC, kG, sG, cG, dG, hcC, hdC, hcG, hdG, hdemWrap⟩ :=
    exists_withinStageControl_hybridToDEMAdversary (Msg := Msg) (encMsg := encMsg) hkeyGen hencaps
  refine ⟨kT, sT, cT, dT, kC, sC, cC, dC, kG, sG, cG, dG, hcT, hdT, hcC, hdC, hcG, hdG,
    fun {keyLen _ _} hKEM hDEM n B adversary hA => ?_⟩
  refine (advantage_hybridGame_le keyLen keyGen encaps encryptSym adversary n).trans ?_
  dsimp only
  rw [two_mul]
  exact add_le_add
    (add_le_add
      (hKEM n _ _ (hkemWrap n adversary B false hA))
      (hKEM n _ _ (hkemWrap n adversary B true hA)))
    (hDEM n _ _ (hdemWrap n adversary B hA))

private theorem eval_demKeyGame_hybridToDEMAdversary_restrict_eq_on {Msg : Type}
    (keyLen : ℕ → ℕ) (valid : ℕ → List Bool → Msg → Msg → Bool)
    (hpk : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = valid n [] m₀ m₁)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (demKeyGame keyLen encryptSym
        (hybridToDEMAdversary keyGen encaps (adversary.restrict valid)) bit n) =
      ProbComp.eval (demKeyGameOn valid keyLen encryptSym
        (hybridToDEMAdversary keyGen encaps adversary) bit n) := by
  simp only [demKeyGame, demKeyGameOn, ↓reduceIte, ProbComp.eval_bind,
    eval_hybridToDEMAdversary_choose]
  simp only [hybridToDEMAdversary, KEM.hybridCipherAdversary, AdversaryOf.toHybridTwoStage,
    AdversaryOf.restrict, apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, undelimit_encProd_encBits, dropDelimited_encProd_encBits]
  congr 1 with k : 1
  congr 1 with keys : 1
  congr 1 with choice : 1
  rw [hpk n keys.1]
  cases valid n [] choice.msg₀ choice.msg₁ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, PMF.bind_const]

/-- **Finite-control concrete IND-CPA transfer for KEM–DEM hybrid encryption under a
public-key-independent admissibility predicate `valid`** (`gameOn valid`, `demKeyGameOn valid`),
with fixed reduction overheads hoisted outside `keyLen`, `εKEM`, and `εDEM` (corrected
[BonehShoup2023], Exercise 11.9(b), pp. 460–461, giving KEM distinguishers `pk`; specializing
`valid` to `fun _ _ m₀ m₁ => m₀.length == m₁.length` recovers Attack Games 2.1 and 11.1's
equal-length rule on `List Bool`). -/
theorem indcpaControlWithin_hybridOn
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hpk : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = valid n [] m₀ m₁)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    ∃ (kT sT cT dT kC sC cC dC kG sG cG dG : ℕ),
      1 ≤ cT ∧ 1 ≤ dT ∧ 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ {keyLen : ℕ → ℕ} {εKEM : ℕ → ControlProfile → ℝ≥0}
        {εDEM : ℕ → StageControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun D n => ProbComp.eval (kemRealGame keyGen encaps D n))
          (fun D n => ProbComp.eval (kemIdealGame keyLen keyGen encaps D n))
          WithinDistinguisherControl εKEM →
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval (demKeyGameOn valid keyLen encryptSym A false n))
          (fun A n => ProbComp.eval (demKeyGameOn valid keyLen encryptSym A true n))
          (WithinStageControl encMsg) εDEM →
        Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval
              (gameOn valid keyGen (hybridEncrypt encaps encryptSym) adversary false n))
          (fun adversary n =>
            ProbComp.eval
              (gameOn valid keyGen (hybridEncrypt encaps encryptSym) adversary true n))
          (WithinStageControl encMsg)
          fun n B =>
            2 * εKEM n (twoStageWrapperControlProfile kT sT cT dT B) +
              εDEM n (hybridToDEMControlProfile kC sC cC dC kG sG cG dG B) := by
  obtain ⟨kT, sT, cT, dT, hcT, hdT, hkemWrap⟩ :=
    exists_withinControlProfile_hybridToKEMDistinguisher_restrict hvalid hencryptSym
  obtain ⟨kC, sC, cC, dC, kG, sG, cG, dG, hcC, hdC, hcG, hdG, hdemWrap⟩ :=
    exists_withinStageControl_hybridToDEMAdversary (Msg := Msg) (encMsg := encMsg) hkeyGen hencaps
  refine ⟨kT, sT, cT, dT, kC, sC, cC, dC, kG, sG, cG, dG, hcT, hdT, hcC, hdC, hcG, hdG,
    fun {keyLen _ _} hKEM hDEM n B adversary hA => ?_⟩
  have hle := advantage_hybridGame_le keyLen keyGen encaps encryptSym (adversary.restrict valid) n
  simp only [eval_game_restrict,
    eval_demKeyGame_hybridToDEMAdversary_restrict_eq_on keyLen valid hpk] at hle
  refine hle.trans ?_
  dsimp only
  rw [two_mul]
  exact add_le_add
    (add_le_add
      (hKEM n _ _ (hkemWrap n adversary B false hA))
      (hKEM n _ _ (hkemWrap n adversary B true hA)))
    (hDEM n _ _ (hdemWrap n adversary B hA))

/-- Recover uniform strict-PPT `Encryption.INDCPAOf` for `hybridEncrypt encaps encryptSym` from
finite-control KEM and DEM bounds that are negligible on every polynomially bounded profile. -/
theorem indcpaOf_hybrid_of_controlWithin
    {keyLen : ℕ → ℕ} {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {εKEM : ℕ → ControlProfile → ℝ≥0} {εDEM : ℕ → StageControlProfile → ℝ≥0}
    (hKEM : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (kemRealGame keyGen encaps D n))
      (fun D n => ProbComp.eval (kemIdealGame keyLen keyGen encaps D n))
      WithinDistinguisherControl εKEM)
    (hnegKEM : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εKEM n b)
    (hDEM : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (demKeyGame keyLen encryptSym A false n))
      (fun A n => ProbComp.eval (demKeyGame keyLen encryptSym A true n))
      (WithinStageControl encMsg) εDEM)
    (hnegDEM : ∀ b : StageControlProfile,
      PolynomiallyBounded b.choose.profile → PolynomiallyBounded b.guess.profile →
        Negligible fun n => εDEM n b)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    INDCPAOf encMsg keyGen (hybridEncrypt encaps encryptSym) := by
  obtain ⟨kT, sT, cT, dT, kC, sC, cC, dC, kG, sG, cG, dG, -, -, -, -, -, -, hconc⟩ :=
    indcpaControlWithin_hybrid hkeyGen hencaps hencryptSym
  have hconc' := hconc hKEM hDEM
  intro adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinStageControl
  have _ := hnegKEM (twoStageWrapperControlProfile kT sT cT dT B)
    (polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂)
  have _ := hnegDEM (hybridToDEMControlProfile kC sC cC dC kG sG cG dG B)
    (polynomiallyBounded_hybridDEMChooseSteps hB₁) (polynomiallyBounded_prepareSteps hB₂)
  negligible using fun n => hconc' n B adversary (hwB n)

end Cslib.Crypto.Encryption
