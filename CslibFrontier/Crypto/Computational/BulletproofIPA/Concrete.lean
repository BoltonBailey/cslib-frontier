/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Security
import CslibFrontier.Crypto.Computational.BulletproofIPA.ForkCommon
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Security and Tightness Bounds for Bulletproofs IPA

Concrete finite-control (`ControlTime.ControlProfile`) security transfers, explicit slack terms,
asymptotic recovery, and unconditional/complexity-theoretic tightness witnesses for
`CslibFrontier/Crypto/Computational/BulletproofIPA/Security.lean` over any
`F : PrimeOrderGroupFamily`:

1. **Concrete slack quantities (`ipaStepSlack`, `ipaRound1Slack`):**
   * `ipaStepSlack n m k = m⁻¹ + 3 * (2 * 2 ^ (k n + 1) + 1) / 2 ^ n` (strictly below `1` in
     concrete regimes such as `2 ≤ m` and `6 * (2 * 2 ^ (k n + 1) + 1) < 2 ^ n`).
   * `ipaRound1Slack n m = 12 / (m - 1) + 4 / 2 ^ n` (strictly below `1` in concrete regimes such
     as `25 ≤ m` and `4 ≤ n`).
2. **Finite-control admissibility and single-step reduction (`WithinIPAStepControl`,
   `ipaStepSound_succWithin_of_control`, `negligible_ipaStepSound_of_controlWithin`):**
   Lifts any finite-control `WithinIPAStepControl` step adversary through `ipaStepToDLAdversary`
   via `exists_withinControlProfile_vectorRelationToDLAdversary` to obtain a
   concrete `Game.SuccWithin` transfer from `WithinDiscreteLogControl` and recover asymptotic
   `Negligible` soundness (`negligible_ipaStepSound_of_controlWithin`).
3. **Finite-control 1-round (`2 → 1`) tree-forking extraction (`IPARound1ControlProfile`,
   `WithinIPARound1Control`, `exists_withinIPAStepControl_proverToStepAdversary`,
   `ipaTreeExtractFail_succWithin_of_control`, `pow_four_ipaRound1Accept_le_of_control`):**
   Composes `P.commit`, four fair-coin nonzero challenge samples, and four forked calls to
   `P.respond` with fixed finite-control overheads, yielding explicit 4th-power concrete extraction
   bounds and asymptotic recovery.
4. **Sharpness and impossibility witnesses:**
   * `zeroGensStepAdversary`, `inv_sq_sub_le_succProbability_ipaStepSoundGame`,
     `not_ipaStepSound_succWithin_const`: unconditional constant-profile attack outputting `P = 0`,
     `(L, R) = (0, 0)`, challenges `[1, 2, 3, 4]`, and witnesses `([1], [0]), ([2], [0]),
     ([3], [0]), ([0], [0])`, winning whenever the first two sampled `g`-generators collide to `0`
     (probability at least `M⁻² - 5 / 2 ^ n` for primes `11 ≤ q ≤ M`).
   * `ipaTreeExtractSuccGame_eq_zero_of_order_le_seven`: unconditional impossibility showing that
     for every setup producing groups of order at most `7`, no prover ever succeeds in
     `ipaTreeExtractSuccGame` (since at most `3` nonzero squares exist modulo `q ≤ 7`), witnessing
     sharpness of the `12 / (m - 1)` term in `pow_four_succProbability_ipaRound1AcceptGame_le`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.ipaStepSlack`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ipaRound1Slack`: concrete slack terms in `ℝ≥0`.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinIPAStepControl`,
  `Cslib.Crypto.PrimeOrderGroupFamily.IPARound1ControlProfile`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinIPARound1Control`: finite-control resource predicates.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaStepToDLSteps`,
  `ipaStepToDLControlProfile`, `proverToStepSteps`, `proverToStepControlProfile`,
  `ipaTreeExtractControlProfile`: lifted finite-control profiles.
* `Cslib.Crypto.PrimeOrderGroupFamily.zeroGensStepAdversary`: unconditional collision witness.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinDiscreteLogControl_ipaStepToDLAdversary`,
  `.ipaStepSound_succWithin_of_control`, `.negligible_ipaStepSound_of_controlWithin`.
* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinIPAStepControl_proverToStepAdversary`,
  `.ipaTreeExtractFail_succWithin_of_control`, `.pow_four_ipaRound1Accept_le_of_control`,
  `.succProbability_ipaRound1Accept_pow_four_of_controlWithin`.
* `Cslib.Crypto.PrimeOrderGroupFamily.inv_sq_sub_le_succProbability_ipaStepSoundGame`,
  `.not_ipaStepSound_succWithin_const`, `.ipaTreeExtractSuccGame_eq_zero_of_order_le_seven`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM Protocols.BulletproofIPA
open scoped ENNReal NNReal BigOperators

/-! ## Concrete slack definitions -/

/-- Concrete single-step 4-transcript IPA soundness slack
`1 / m + 3 * (2 * 2 ^ (k n + 1) + 1) / 2 ^ n` against group-order lower bound `m`. -/
@[expose] noncomputable def ipaStepSlack (n m : ℕ) (k : ℕ → ℕ) : ℝ≥0 :=
  (m : ℝ≥0)⁻¹ + 3 * ((2 * 2 ^ (k n + 1) + 1 : ℕ) : ℝ≥0) / 2 ^ n

/-- Concrete 1-round (`2 → 1`) tree-forking challenge-collision slack
`12 / (m - 1) + 4 / 2 ^ n` against group-order lower bound `m`. -/
@[expose] noncomputable def ipaRound1Slack (n m : ℕ) : ℝ≥0 :=
  (12 : ℝ≥0) / ((m - 1 : ℕ) : ℝ≥0) + (4 : ℝ≥0) / 2 ^ n

variable (F : PrimeOrderGroupFamily)

/-! ## Finite-control admissibility predicates -/

/-- A single-step 4-transcript IPA adversary over `F` runs within finite-control profile `B`. -/
abbrev WithinIPAStepControl (n : ℕ) (B : ControlProfile)
    (adversary : F.IPAStepAdversary) : Prop :=
  WithinControlProfile (encProd encUnary (encProd F.encDesc encIPAGensWord))
    encIPAStepTranscriptWord n B fun p => adversary p.1 p.2

/-- Every uniform strict-PPT single-step IPA adversary admits a fixed polynomially bounded
finite-control profile across all security parameters `n`. -/
theorem IPAStepAdversary.IsPPT.exists_withinIPAStepControl {F : PrimeOrderGroupFamily}
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ ∀ n, F.WithinIPAStepControl n B A :=
  exists_withinControlProfile_of_isPPTOn hA

/-- Joint finite-control profile for a two-stage 1-round (`2 → 1`) prover `(commit, respond)`. -/
@[ext] structure IPARound1ControlProfile where
  /-- Finite-control profile for `commit`. -/
  commit : ControlProfile
  /-- Finite-control profile for `respond`. -/
  respond : ControlProfile

/-- A two-stage 1-round (`2 → 1`) IPA prover over `F` runs within finite-control profile `B`. -/
abbrev WithinIPARound1Control (n : ℕ) (B : IPARound1ControlProfile)
    (P : F.IPARound1Prover) : Prop :=
  WithinControlProfile (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encProd encBits (encProd encIPARoundWord encBits)) n B.commit
      (fun ⟨m, inp⟩ => P.commit m inp) ∧
    WithinControlProfile
      (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord)) (encProd encBits encNat))
      encIPAWitnessWord n B.respond (fun ⟨⟨m, inp⟩, ⟨st, x⟩⟩ => P.respond m inp st x)

/-- Every uniform strict-PPT 1-round IPA prover admits fixed polynomially bounded finite-control
profiles for `commit` and `respond` across all `n`. -/
theorem IPARound1Prover.IsPPT.exists_withinIPARound1Control {F : PrimeOrderGroupFamily}
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    ∃ B : IPARound1ControlProfile,
      PolynomiallyBounded B.commit.profile ∧
      PolynomiallyBounded B.respond.profile ∧
      ∀ n, F.WithinIPARound1Control n B P := by
  obtain ⟨Bc, hcB, hcW⟩ := exists_withinControlProfile_of_isPPTOn hP.1
  obtain ⟨Br, hrB, hrW⟩ := exists_withinControlProfile_of_isPPTOn hP.2
  exact ⟨⟨Bc, Br⟩, hcB, hrB, fun n => ⟨hcW n, hrW n⟩⟩

/-! ## Finite-control single-step 4-transcript soundness -/

/-- Combined step schedule lifting `WithinIPAStepControl` through `ipaStepToDLAdversary`. -/
@[expose] def ipaStepToDLSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  vectorRelControlSteps c d (keepPrepPostSteps c d t)

/-- Combined profile lifting `WithinIPAStepControl` through `ipaStepToDLAdversary`. -/
@[expose] def ipaStepToDLControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := ipaStepToDLSteps c d B.profile

private theorem vectorRelControlSteps_mono (c d : ℕ) (t : ℕ → ℕ) :
    Monotone (vectorRelControlSteps c d t) :=
  seqTime_mono
    (seqTime_mono (fun _ _ h => Nat.mul_le_mul_left 2 (gluePoly_mono_right c d h))
      ((gluePoly_mono_right c d).add (prepareSteps_mono c d t)))
    (gluePoly_mono_right c d)

private theorem vectorRelControlSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ}
    (hc : c ≤ c') (hd : d ≤ d') (ht : ∀ m, t m ≤ t' m) (m : ℕ) :
    vectorRelControlSteps c d t m ≤ vectorRelControlSteps c' d' t' m :=
  seqTime_le
    (seqTime_le (fun _ => Nat.mul_le_mul_left 2 (gluePoly_mono hc hd le_rfl))
      (fun _ => Nat.add_le_add (gluePoly_mono hc hd le_rfl) (prepareSteps_le hc hd ht _))
      ((gluePoly_mono_right c' d').add (prepareSteps_mono c' d' t')))
    (fun _ => gluePoly_mono hc hd le_rfl) (gluePoly_mono_right c' d') m

/-- `ipaStepToDLSteps` is monotone. -/
theorem ipaStepToDLSteps_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (ipaStepToDLSteps c d t) :=
  vectorRelControlSteps_mono c d (keepPrepPostSteps c d t)

/-- Pointwise dominance of `ipaStepToDLSteps` in `(c, d)` and `t`. -/
theorem ipaStepToDLSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) : ipaStepToDLSteps c d t m ≤ ipaStepToDLSteps c' d' t' m :=
  vectorRelControlSteps_le hc hd (keepPrepPostSteps_le hc hd ht) m

/-- `ipaStepToDLSteps` preserves polynomial boundedness. -/
theorem polynomiallyBounded_ipaStepToDLSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : Cslib.PolynomiallyBounded t) :
    Cslib.PolynomiallyBounded (ipaStepToDLSteps c d t) :=
  polynomiallyBounded_vectorRelControlSteps (polynomiallyBounded_keepPrepPostSteps ht)

private noncomputable def ipaStepVecAdapter (k : ℕ → ℕ) (A : F.IPAStepAdversary) :
    F.VectorRelAdversary := fun n inp => do
  let gw := ipaGensFromList (2 ^ (k n + 1)) inp.2
  let tr ← A n (inp.1, gw)
  return (F.ipaExtractStepWord inp.1
    (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
    (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
    (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
    (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.elim
    ⟨0, []⟩ fun rel => ⟨0, rel.a ++ rel.b ++ [rel.z]⟩

private theorem ipaStepVecAdapter_prep {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × F.Desc × List (List Bool) =>
        (p.1, (p.2.1, ipaGensFromList (2 ^ (k p.1 + 1)) p.2.2)))
      (encProd encUnary (encProd F.encDesc (encList encBits)))
      (encProd encUnary (encProd F.encDesc encIPAGensWord)) := by
  have hk1 : ComputableInPolyTime (fun n => 2 ^ (k n + 1)) encUnary encUnary :=
    (by polytime : ComputableInPolyTime (fun n => 2 * 2 ^ k n) encUnary encUnary).of_enc_eq
      fun n => by rw [Nat.pow_succ, Nat.mul_comm]
  realize_ppt [ipaGensFromList]

private theorem ipaStepVecAdapter_post :
    ComputableInPolyTime
      (fun r : F.Desc × IPAStepTranscriptWord =>
        (F.ipaExtractStepWord r.1
          (r.2.challenges.getD 0 0) (r.2.challenges.getD 1 0)
          (r.2.challenges.getD 2 0) (r.2.challenges.getD 3 0)
          (r.2.witnesses.getD 0 ⟨[], []⟩) (r.2.witnesses.getD 1 ⟨[], []⟩)
          (r.2.witnesses.getD 2 ⟨[], []⟩) (r.2.witnesses.getD 3 ⟨[], []⟩)).relation?.elim
          ⟨0, []⟩ fun rel => ⟨0, rel.a ++ rel.b ++ [rel.z]⟩)
      (encProd F.encDesc encIPAStepTranscriptWord) encVectorRelWord := by
  have _ := F.computableInPolyTime_ipaExtractStepWord
    (enc := encProd F.encDesc encIPAStepTranscriptWord)
    (d := fun r => r.1) (x0 := fun r => r.2.challenges.getD 0 0)
    (x1 := fun r => r.2.challenges.getD 1 0) (x2 := fun r => r.2.challenges.getD 2 0)
    (x3 := fun r => r.2.challenges.getD 3 0)
    (w0 := fun r => r.2.witnesses.getD 0 ⟨[], []⟩)
    (w1 := fun r => r.2.witnesses.getD 1 ⟨[], []⟩)
    (w2 := fun r => r.2.witnesses.getD 2 ⟨[], []⟩)
    (w3 := fun r => r.2.witnesses.getD 3 ⟨[], []⟩)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt

private theorem exists_withinVectorRelControl_ipaStepVecAdapter {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ∃ kVec sVec c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : F.IPAStepAdversary),
        F.WithinIPAStepControl n B A →
        F.WithinVectorRelControl n (keepPrepPostControlProfile kVec sVec c d B)
          (F.ipaStepVecAdapter k A) := by
  have hkeep : ComputableInPolyTime (fun p : ℕ × F.Desc × List (List Bool) => p.2.1)
      (encProd encUnary (encProd F.encDesc (encList encBits))) F.encDesc := by realize_ppt
  obtain ⟨kVec, sVec, c, d, hc, hd, hlift⟩ :=
    exists_withinControlProfile_keepPrepPost hkeep (F.ipaStepVecAdapter_prep hk)
      F.ipaStepVecAdapter_post
  refine ⟨kVec, sVec, c, d, hc, hd, fun n B A hA => (hlift n B _ hA).congr fun p => ?_⟩
  simp only [ipaStepVecAdapter, ProbComp.eval_bind, ProbComp.eval_pure]

/-- **Finite-control single-step IPA reduction.** Fixed reduction overheads `(kGlue, sGlue, c, d)`
independent of `A`, `B`, and `n` lift any `WithinIPAStepControl` bound on `A` through
`F.ipaStepToDLAdversary k A`. -/
theorem exists_withinDiscreteLogControl_ipaStepToDLAdversary {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : F.IPAStepAdversary),
        F.WithinIPAStepControl n B A →
        F.WithinDiscreteLogControl n (ipaStepToDLControlProfile kGlue sGlue c d B)
          (F.ipaStepToDLAdversary k A) := by
  have hk1 : ComputableInPolyTime (fun n => 2 ^ (k n + 1)) encUnary encUnary :=
    (by polytime : ComputableInPolyTime (fun n => 2 * 2 ^ k n) encUnary encUnary).of_enc_eq
      fun n => by rw [Nat.pow_succ, Nat.mul_comm]
  have hlen : ComputableInPolyTime (fun n => 2 * 2 ^ (k n + 1) + 1) encUnary encUnary := by
    polytime
  obtain ⟨kVec, sVec, cv, dv, hcv, hdv, hvec⟩ :=
    F.exists_withinVectorRelControl_ipaStepVecAdapter hk
  obtain ⟨kDL, sDL, cd, dd, hcd, hdd, hdl⟩ :=
    F.exists_withinControlProfile_vectorRelationToDLAdversary hlen
  let c := cv + cd
  let d := dv + dd
  refine ⟨kVec + kDL, sVec + sDL, c, d, by omega, by omega, fun n B A hA => ?_⟩
  refine ((hdl n _ _ (hvec n B A hA)).mono
    (by dsimp [ipaStepToDLControlProfile, vectorRelControlProfile, keepPrepPostControlProfile]
        omega)
    (by dsimp [ipaStepToDLControlProfile, vectorRelControlProfile, keepPrepPostControlProfile]
        omega)
    fun _ => vectorRelControlSteps_le (by omega) (by omega)
      (keepPrepPostSteps_le (by omega) (by omega) (fun _ => le_rfl)) _).congr fun p => ?_
  exact (F.eval_ipaStepToDLAdversary k A p.1 p.2).symm

/-- **Concrete single-step 4-transcript soundness transfer.** Any `Game.SuccWithin` bound on
`discreteLogGame` with error surface `εDL` transfers concretely to `ipaStepSoundGame` with
lifted finite-control profile `ipaStepToDLControlProfile` and slack `ipaStepSlack n (m n) k`. -/
theorem ipaStepSound_succWithin_of_control {setup : ℕ → PMF F.Desc}
    {k m : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (F.ipaStepSoundGame setup k) (WithinIPAStepControl F)
        fun n B => εDL n (ipaStepToDLControlProfile kGlue sGlue c d B) +
          ipaStepSlack n (m n) k := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ :=
    F.exists_withinDiscreteLogControl_ipaStepToDLAdversary hk
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  have hbd := F.succProbability_ipaStepSoundGame_le setup k A n (m n) (hm0 n) (hm n)
  have hdl := NNReal.coe_le_coe.mpr (hdlog n _ (F.ipaStepToDLAdversary k A) (hlift n B A hA))
  rw [← NNReal.coe_le_coe]
  have hslack : (ipaStepSlack n (m n) k : ℝ) =
      (m n : ℝ)⁻¹ + 3 * (2 * (2 : ℝ) ^ (k n + 1) + 1) / (2 : ℝ) ^ n := by
    simp only [ipaStepSlack]
    push_cast
    rfl
  rw [NNReal.coe_add, hslack]
  rw [one_div] at hbd
  linarith

/-- Recover asymptotic single-step 4-transcript soundness from `WithinDiscreteLogControl`
bounds whose error surface is negligible for every polynomially bounded step profile. -/
theorem negligible_ipaStepSound_of_controlWithin {setup : ℕ → PMF F.Desc}
    {k : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDL n B)
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.ipaStepSoundGame setup k A n) :=
  (F.discreteLog_of_controlWithin hdlog hneg).negligible_ipaStepSoundGame hk hA

/-! ## Finite-control 1-round (`2 → 1`) tree-forking extraction -/

/-- Step schedule lifting a 1-round prover profile `(tc, tr)` through `proverToStepAdversary`. -/
@[expose] def proverToStepSteps (c d : ℕ) (tc tr : ℕ → ℕ) : ℕ → ℕ :=
  let step := keepPrepPostSteps c d tr
  seqTime (keepPrepSteps c d tc)
    (seqTime (gluePoly c d) (seqTime (seqTime step (seqTime step (seqTime step step)))
      (gluePoly c d)))

/-- Finite-control profile lifted from `IPARound1ControlProfile` through `proverToStepAdversary`. -/
@[expose] def proverToStepControlProfile (kGlue sGlue c d : ℕ)
    (B : IPARound1ControlProfile) : ControlProfile where
  tapes := B.commit.tapes + 4 * B.respond.tapes + kGlue
  states := B.commit.states + 4 * B.respond.states + sGlue
  profile := proverToStepSteps c d B.commit.profile B.respond.profile

/-- Combined finite-control profile lifted from `IPARound1ControlProfile` through
`ipaStepToDLAdversary ∘ proverToStepAdversary`. -/
@[expose] def ipaTreeExtractControlProfile (kGlue sGlue c d : ℕ)
    (B : IPARound1ControlProfile) : ControlProfile where
  tapes := B.commit.tapes + 4 * B.respond.tapes + kGlue
  states := B.commit.states + 4 * B.respond.states + sGlue
  profile := ipaStepToDLSteps c d (proverToStepSteps c d B.commit.profile B.respond.profile)

/-- Monotonicity of `proverToStepSteps c d tc tr`. -/
theorem proverToStepSteps_mono (c d : ℕ) (tc tr : ℕ → ℕ) :
    Monotone (proverToStepSteps c d tc tr) :=
  let hs := keepPrepPostSteps_mono c d tr
  seqTime_mono (keepPrepSteps_mono c d tc)
    (seqTime_mono (gluePoly_mono_right c d)
      (seqTime_mono (seqTime_mono hs (seqTime_mono hs (seqTime_mono hs hs)))
        (gluePoly_mono_right c d)))

/-- Pointwise dominance of `proverToStepSteps` in `(c, d)` and `(tc, tr)`. -/
theorem proverToStepSteps_le {c d c' d' : ℕ} {tc tr tc' tr' : ℕ → ℕ}
    (hc : c ≤ c') (hd : d ≤ d') (htc : ∀ m, tc m ≤ tc' m) (htr : ∀ m, tr m ≤ tr' m) (m : ℕ) :
    proverToStepSteps c d tc tr m ≤ proverToStepSteps c' d' tc' tr' m :=
  let hs := keepPrepPostSteps_mono c' d' tr'
  let hsl := keepPrepPostSteps_le hc hd htr
  let hg := gluePoly_mono_right c' d'
  let hgl := fun k => gluePoly_mono hc hd (le_refl k)
  seqTime_le (keepPrepSteps_le hc hd htc)
    (seqTime_le hgl
      (seqTime_le (seqTime_le hsl (seqTime_le hsl (seqTime_le hsl hsl hs) (seqTime_mono hs hs))
        (seqTime_mono hs (seqTime_mono hs hs))) hgl hg)
      (seqTime_mono (seqTime_mono hs (seqTime_mono hs (seqTime_mono hs hs))) hg))
    (seqTime_mono hg
      (seqTime_mono (seqTime_mono hs (seqTime_mono hs (seqTime_mono hs hs))) hg)) m

/-- `proverToStepSteps` preserves polynomial boundedness whenever `tc` and `tr` are polynomially
bounded. -/
theorem polynomiallyBounded_proverToStepSteps {c d : ℕ} {tc tr : ℕ → ℕ}
    (htc : Cslib.PolynomiallyBounded tc) (htr : Cslib.PolynomiallyBounded tr) :
    Cslib.PolynomiallyBounded (proverToStepSteps c d tc tr) :=
  let hs := polynomiallyBounded_keepPrepPostSteps (c := c) (d := d) htr
  let hg := polynomiallyBounded_gluePoly c d
  polynomiallyBounded_seqTime (polynomiallyBounded_keepPrepSteps htc)
    (polynomiallyBounded_seqTime hg
      (polynomiallyBounded_seqTime
        (polynomiallyBounded_seqTime hs (polynomiallyBounded_seqTime hs
          (polynomiallyBounded_seqTime hs hs)))
        hg))

private abbrev Round1ForkState (F : PrimeOrderGroupFamily) :=
  ((ℕ × F.Desc × IPAGensWord) × (List Bool × IPARoundWord × List Bool)) ×
    (List ℕ × List IPAWitnessWord)

private def encRound1ForkState (F : PrimeOrderGroupFamily) :
    Round1ForkState F ↪ List Bool :=
  encProd
    (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encProd encBits (encProd encIPARoundWord encBits)))
    (encProd (encList encNat) (encList encIPAWitnessWord))

private noncomputable def forkRespondStep (P : F.IPARound1Prover)
    (st : Round1ForkState F) : ProbComp (Round1ForkState F) := do
  let w ← P.respond st.1.1.1 st.1.1.2 st.1.2.2.2 (st.2.1.getD st.2.2.length 0)
  return (st.1, st.2.1, st.2.2 ++ [w])

private theorem proverToStep_respond_prep :
    ComputableInPolyTime
      (fun st : Round1ForkState F =>
        (st.1.1, (st.1.2.2.2, st.2.1.getD st.2.2.length 0)))
      (encRound1ForkState F)
      (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord)) (encProd encBits encNat)) := by
  dsimp only [encRound1ForkState]; realize_ppt

private theorem proverToStep_respond_post :
    ComputableInPolyTime
      (fun p : Round1ForkState F × IPAWitnessWord => (p.1.1, p.1.2.1, p.1.2.2 ++ [p.2]))
      (encProd (encRound1ForkState F) encIPAWitnessWord) (encRound1ForkState F) := by
  dsimp only [encRound1ForkState]; realize_ppt

/-- **Finite-control 1-round (`2 → 1`) prover-forking lift.** Fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of `P`, `B`, and `n` lift any `WithinIPARound1Control` prover
profile through `F.proverToStepAdversary P`. -/
theorem exists_withinIPAStepControl_proverToStepAdversary :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : IPARound1ControlProfile) (P : F.IPARound1Prover),
        F.WithinIPARound1Control n B P →
        F.WithinIPAStepControl n (proverToStepControlProfile kGlue sGlue c d B)
          (F.proverToStepAdversary P) := by
  let EIn := encProd encUnary (encProd F.encDesc encIPAGensWord)
  let EC := encProd EIn (encProd encBits (encProd encIPARoundWord encBits))
  obtain ⟨kc, sc, cc, dc, _, _, hc⟩ := ControlTime.exists_keepPrep_controlTime
    (ComputableInPolyTime.of_eq (f := id) (encIn := EIn) fun _ => rfl)
    (ComputableInPolyTime.of_eq (f := id) (encIn := EIn) fun _ => rfl)
  have hsamp : IsPPTOn EC (encRound1ForkState F) (fun z =>
      let q := F.order z.1.2.1
      (fun xs => (z, [xs.getD 0 0 % q, xs.getD 1 0 % q,
        xs.getD 2 0 % q, xs.getD 3 0 % q], ([] : List IPAWitnessWord))) <$>
        OracleComp.replicate 4 (F.sampleNonzeroExp z.1.1 z.1.2.1)) := by
    dsimp only [EC, encRound1ForkState]; realize_ppt
  obtain ⟨ks, ss, cs, ds, _, _, hs⟩ := exists_computesInControlTimeOn_of_isPPTOn hsamp
  obtain ⟨kr, sr, cr, dr, _, _, hr⟩ := ControlTime.exists_keepPrepPost_controlTime
    (ComputableInPolyTime.of_eq (f := id) (encIn := encRound1ForkState F) fun _ => rfl)
    F.proverToStep_respond_prep F.proverToStep_respond_post
  have hfin : ComputableInPolyTime
      (fun st : Round1ForkState F =>
        (⟨st.1.2.1, st.1.2.2.1, st.2.1, st.2.2⟩ : IPAStepTranscriptWord))
      (encRound1ForkState F) encIPAStepTranscriptWord := by
    dsimp only [encRound1ForkState]; realize_ppt
  obtain ⟨kf, sf, cf, df, _, _, hfinC⟩ := exists_pure_controlTime hfin
  let c := cc + cs + cr + cf
  let d := dc + ds + dr + df
  refine ⟨kf + ((kr + kr + kr + kr + 6) + (ks + kc + 2) + 2) + 2,
    sc + ss + (sr + sr + sr + sr + 3 * compOverheadStates) + sf + 3 * compOverheadStates,
    c, d, by omega, by omega, fun n B P hP => ?_⟩
  let step := keepPrepPostSteps c d B.respond.profile
  have hstep : Monotone step := keepPrepPostSteps_mono c d B.respond.profile
  have hr1 : ComputesInControlTimeOn (encRound1ForkState F) (encRound1ForkState F)
      (B.respond.tapes + kr) (B.respond.states + sr)
      (fun st => step (encRound1ForkState F st).length) (F.forkRespondStep P) :=
    ((hr hP.2).mono le_rfl le_rfl fun _ =>
      keepPrepPostSteps_le (by omega) (by omega) (fun _ => le_rfl) _).congr fun _ => rfl
  have h4 := (hr1.bind_seqTime hstep hr1)
  have h4' := hr1.bind_seqTime (seqTime_mono hstep (seqTime_mono hstep hstep))
    (hr1.bind_seqTime (seqTime_mono hstep hstep) h4)
  have hfin' : ComputesInControlTimeOn (encRound1ForkState F) encIPAStepTranscriptWord kf sf
      (fun st => gluePoly c d (encRound1ForkState F st).length) _ :=
    hfinC.mono le_rfl le_rfl fun _ => gluePoly_mono (by omega) (by omega) le_rfl
  have hF := h4'.bind_seqTime (gluePoly_mono_right c d) hfin'
  have hs' : ComputesInControlTimeOn EC (encRound1ForkState F) ks ss
      (fun z => gluePoly c d (EC z).length) _ :=
    hs.mono le_rfl le_rfl fun _ => gluePoly_mono (by omega) (by omega) le_rfl
  have hmF := seqTime_mono (seqTime_mono hstep (seqTime_mono hstep (seqTime_mono hstep hstep)))
    (gluePoly_mono_right c d)
  have hc' : ComputesInControlTimeOn EIn EC (B.commit.tapes + kc) (B.commit.states + sc)
      (fun x => keepPrepSteps c d B.commit.profile (EIn x).length) _ :=
    (hc hP.1).mono le_rfl le_rfl fun _ => keepPrepSteps_le (by omega) (by omega) (fun _ => le_rfl) _
  have hcsF := hc'.bind_seqTime (seqTime_mono (gluePoly_mono_right c d) hmF)
    (hs'.bind_seqTime hmF hF)
  refine (hcsF.mono (by dsimp [proverToStepControlProfile]; omega)
    (by dsimp [proverToStepControlProfile]; omega) fun _ => by
      dsimp only [proverToStepControlProfile, proverToStepSteps, step]; exact le_rfl).congr
    fun _ => ?_
  simp only [proverToStepAdversary, forkRespondStep, pmf_norm, Function.comp_def, id_eq,
    List.length_nil, List.length_cons, List.getD_cons_zero, List.getD_cons_succ,
    List.nil_append, List.cons_append]

/-- **Concrete 1-round tree-extraction failure bound.** Any `Game.SuccWithin` bound on
`discreteLogGame` transfers concretely to `ipaTreeExtractFailGame` at
`ipaTreeExtractControlProfile` with slack `ipaStepSlack n (m n) (fun _ => 0)`. -/
theorem ipaTreeExtractFail_succWithin_of_control {setup : ℕ → PMF F.Desc}
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (F.ipaTreeExtractFailGame setup) (WithinIPARound1Control F)
        fun n B => εDL n (ipaTreeExtractControlProfile kGlue sGlue c d B) +
          ipaStepSlack n (m n) (fun _ => 0) := by
  obtain ⟨kDL, sDL, cDL, dDL, _, _, hstepDL⟩ :=
    F.exists_withinDiscreteLogControl_ipaStepToDLAdversary (k := fun _ => 0) (.const 1)
  obtain ⟨kP, sP, cP, dP, _, _, hprov⟩ := F.exists_withinIPAStepControl_proverToStepAdversary
  let c := cDL + cP
  let d := dDL + dP
  refine ⟨kP + kDL, sP + sDL, c, d, by omega, by omega, fun n B P hP => ?_⟩
  rw [F.ipaTreeExtractFailGame_eq_ipaStepSoundGame]
  have hdlCtrl : F.WithinDiscreteLogControl n
      (ipaTreeExtractControlProfile (kP + kDL) (sP + sDL) c d B)
      (F.ipaStepToDLAdversary (fun _ => 0) (F.proverToStepAdversary P)) :=
    (hstepDL n _ _ (hprov n B P hP)).mono
      (by
        dsimp [ipaTreeExtractControlProfile, ipaStepToDLControlProfile, proverToStepControlProfile]
        omega)
      (by
        dsimp [ipaTreeExtractControlProfile, ipaStepToDLControlProfile, proverToStepControlProfile]
        omega)
      fun _ => ipaStepToDLSteps_le (by omega) (by omega)
        (proverToStepSteps_le (by omega) (by omega) (fun _ => le_rfl) (fun _ => le_rfl)) _
  have hbd := F.succProbability_ipaStepSoundGame_le setup (fun _ => 0)
    (F.proverToStepAdversary P) n (m n) (hm0 n) (hm n)
  have hdl := NNReal.coe_le_coe.mpr (hdlog n _ _ hdlCtrl)
  rw [← NNReal.coe_le_coe, NNReal.coe_add]
  have hslack : (ipaStepSlack n (m n) (fun _ => 0) : ℝ) = (m n : ℝ)⁻¹ + 15 / (2 : ℝ) ^ n := by
    simp only [ipaStepSlack]; norm_num
  have hpow : (1 : ℝ) / m n + 3 * (2 * (2 : ℝ) ^ (0 + 1) + 1) / (2 : ℝ) ^ n =
      (m n : ℝ)⁻¹ + 15 / (2 : ℝ) ^ n := by
    rw [one_div]; norm_num
  rw [hslack]
  linarith

/-- **Concrete 1-round (`2 → 1`) finite-control knowledge extraction bound.** For any
`Game.SuccWithin` discrete-log bound `εDL`, every finite-control prover `P` under `B` satisfies
`(ε_accept n)^4 ≤ succProb(ipaTreeExtractSuccGame n) + εDL(n, B_DL) + ipaStepSlack(n, m, 0) +
ipaRound1Slack(n, m)`. -/
theorem pow_four_ipaRound1Accept_le_of_control {setup : ℕ → PMF F.Desc}
    {m : ℕ → ℕ} (hm1 : ∀ n, 1 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL) :
    ∃ Bmap : IPARound1ControlProfile → ControlProfile,
      (∀ B, PolynomiallyBounded B.commit.profile → PolynomiallyBounded B.respond.profile →
        PolynomiallyBounded (Bmap B).profile) ∧
      ∀ (n : ℕ) (B : IPARound1ControlProfile) (P : F.IPARound1Prover),
        F.WithinIPARound1Control n B P →
        (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
          Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
            εDL n (Bmap B) + ipaStepSlack n (m n) (fun _ => 0) + ipaRound1Slack n (m n) := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hfail⟩ :=
    F.ipaTreeExtractFail_succWithin_of_control (fun n => lt_trans Nat.zero_lt_one (hm1 n)) hm hdlog
  refine ⟨ipaTreeExtractControlProfile kGlue sGlue c d, fun B hc hr => ?_, fun n B P hP => ?_⟩
  · exact polynomiallyBounded_ipaStepToDLSteps (polynomiallyBounded_proverToStepSteps hc hr)
  · have h4 := F.pow_four_succProbability_ipaRound1AcceptGame_le setup P n (m n) (hm1 n) (hm n)
    have hf := NNReal.coe_le_coe.mpr (hfail n B P hP)
    have hm_sub : (((m n - 1 : ℕ) : ℝ≥0) : ℝ) = (m n : ℝ) - 1 := by
      have := hm1 n
      rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_one]
    have hrslack : (ipaRound1Slack n (m n) : ℝ) =
        12 / ((m n : ℝ) - 1) + 4 / (2 : ℝ) ^ n := by
      simp only [ipaRound1Slack, NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_pow,
        hm_sub]
    rw [NNReal.coe_add] at hf
    rw [hrslack]
    linarith

/-- Recover asymptotic 1-round (`2 → 1`) knowledge extraction under finite-control `DiscreteLog`. -/
theorem succProbability_ipaRound1Accept_pow_four_of_controlWithin {setup : ℕ → PMF F.Desc}
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDL n B)
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
      (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
        Game.succProbability (F.ipaTreeExtractSuccGame setup P n) + ν n :=
  (F.discreteLog_of_controlWithin hdlog hneg).succProbability_ipaRound1AcceptGame_pow_four_le hP

/-! ## Sharpness and impossibility witnesses -/

/-- Unconditional single-step adversary emitting `P = 0`, `(L, R) = (0, 0)`, challenges
`[1, 2, 3, 4]`, and witnesses `([1], [0]), ([2], [0]), ([3], [0]), ([0], [0])`. -/
@[expose] def zeroGensStepAdversary (_ : ℕ) (input : F.Desc × IPAGensWord) :
    ProbComp IPAStepTranscriptWord :=
  let zero := F.encode input.1 0
  return ⟨zero, ⟨zero, zero⟩, [1, 2, 3, 4],
    [⟨[1], [0]⟩, ⟨[2], [0]⟩, ⟨[3], [0]⟩, ⟨[0], [0]⟩]⟩

/-- `F.zeroGensStepAdversary` is uniform strict PPT. -/
theorem isPPT_zeroGensStepAdversary : IPAStepAdversary.IsPPT F F.zeroGensStepAdversary := by
  dsimp only [IPAStepAdversary.IsPPT, zeroGensStepAdversary]
  realize_ppt

private def zeroGensStepChallenges (q : ℕ) [Fact q.Prime] (hq11 : 11 ≤ q) :
    Fin 4 → (ZMod q)ˣ :=
  fun j => Units.mk0 ((j.val + 1 : ℕ) : ZMod q) fun h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (Nat.succ_pos j.val) h
    omega

private lemma zeroGensStep_sq_pairwise {q : ℕ} [Fact q.Prime] (hq11 : 11 ≤ q) :
    Pairwise (fun i j =>
      (zeroGensStepChallenges q hq11 i).val ^ 2 ≠
        (zeroGensStepChallenges q hq11 j).val ^ 2) := by
  intro i j hij heq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
  · have hq := Int.natCast_dvd.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub (j.val + 1 : ℤ)
      (i.val + 1 : ℤ) q).mp (by simpa [zeroGensStepChallenges] using h.symm))
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) hq; omega
  · have h0 : ((i.val + j.val + 2 : ℕ) : ZMod q) = 0 := by
      have := congrArg (· + ((j.val + 1 : ℕ) : ZMod q)) h
      simp only [zeroGensStepChallenges, Units.val_mk0, neg_add_cancel] at this
      rw [show ((i.val + j.val + 2 : ℕ) : ZMod q) =
        (((i.val + 1 : ℕ) : ZMod q) + ((j.val + 1 : ℕ) : ZMod q)) by push_cast; ring, this]
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0; omega

private lemma zeroGensStep_verifies (d : F.Desc) (hq11 : 11 ≤ F.order d)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (hg0 : gens.g 0 = 0) (hg1 : gens.g 1 = 0) :
    ∀ j : Fin 4,
      letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
      ipaCommit (ipaFoldGenerators (k := 0) gens (zeroGensStepChallenges (F.order d) hq11 j))
        (wordToWitness (F.order d) 1
          (([⟨[1], [0]⟩, ⟨[2], [0]⟩, ⟨[3], [0]⟩, ⟨[0], [0]⟩] : List IPAWitnessWord).getD
            j.val ⟨[], []⟩)) =
        ipaFoldTarget (0 : F.Carrier d) ⟨0, 0⟩ (zeroGensStepChallenges (F.order d) hq11 j) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro j
  have hgl : (⟨(0 : Fin (2 ^ 0)).val, by decide⟩ : Fin 2) = 0 := rfl
  have hgr : (⟨2 ^ 0 + (0 : Fin (2 ^ 0)).val, by decide⟩ : Fin 2) = 1 := rfl
  have hb0 : (wordToWitness (F.order d) 1
      (([⟨[1], [0]⟩, ⟨[2], [0]⟩, ⟨[3], [0]⟩, ⟨[0], [0]⟩] : List IPAWitnessWord).getD
        j.val ⟨[], []⟩)).b 0 = 0 := by fin_cases j <;> simp [wordToWitness]
  simp only [ipaCommit, dotProduct, show (Finset.univ : Finset (Fin (2 ^ 0))) = {0} from by decide,
    Finset.sum_singleton, ipaFoldGenerators, leftHalf, rightHalf, leftIdx, rightIdx, hgl, hgr,
    hg0, hg1, hb0, zero_smul, smul_zero, add_zero, mul_zero, ipaFoldTarget]

private lemma zeroGensStep_no_witness (d : F.Desc) (hq11 : 11 ≤ F.order d) :
    ¬ ∃ w : IPAWitness (ZMod (F.order d)) 2,
      ∀ j : Fin 4,
        letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
        wordToWitness (F.order d) 1
          (([⟨[1], [0]⟩, ⟨[2], [0]⟩, ⟨[3], [0]⟩, ⟨[0], [0]⟩] : List IPAWitnessWord).getD
            j.val ⟨[], []⟩) =
          ipaFoldWitness (k := 0) w (zeroGensStepChallenges (F.order d) hq11 j) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rintro ⟨w, hw⟩
  have hnz (j : Fin 4) : ((j.val + 1 : ℕ) : ZMod (F.order d)) ≠ 0 := by
    simpa [zeroGensStepChallenges] using (zeroGensStepChallenges (F.order d) hq11 j).ne_zero
  have heq (j : Fin 4) :
      ((j.val + 1 : ℕ) : ZMod (F.order d)) ^ 2 * w.a 0 + w.a 1 =
        ((j.val + 1 : ℕ) : ZMod (F.order d)) *
          (([1, 2, 3, 0] : List ℕ).getD j.val 0 : ZMod (F.order d)) := by
    have hj := congrArg (fun u => ((j.val + 1 : ℕ) : ZMod (F.order d)) * u.a 0) (hw j).symm
    simp only [ipaFoldWitness, leftHalf, rightHalf, leftIdx, rightIdx,
      zeroGensStepChallenges, Units.val_inv_eq_inv_val, Units.val_mk0] at hj
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hnz j), one_mul] at hj
    fin_cases j <;> simp [wordToWitness] at hj ⊢ <;> linear_combination hj
  have h0 : w.a 0 + w.a 1 = 1 := by simpa using heq 0
  have h1 : 4 * w.a 0 + w.a 1 = 4 := by have h := heq 1; norm_num at h; exact h
  have h3 : 16 * w.a 0 + w.a 1 = 0 := by have h := heq 3; norm_num at h; exact h
  have ha0 : w.a 0 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination h1 - h0 : 3 * (w.a 0 - 1) = 0)).resolve_left (by simpa using hnz 2))
  exact pow_ne_zero 4 (by simpa using hnz 1) (by
    linear_combination h3 - h0 - 15 * ha0 : (2 : ZMod (F.order d)) ^ 4 = 0)

private lemma zeroGensStep_wins_of_g01_eq_zero (d : F.Desc) (hq11 : 11 ≤ F.order d)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (hg0 : gens.g 0 = 0) (hg1 : gens.g 1 = 0) :
    F.ipaStepTranscriptsProp d 0 gens
        ⟨F.encode d 0, ⟨F.encode d 0, F.encode d 0⟩, [1, 2, 3, 4],
          [⟨[1], [0]⟩, ⟨[2], [0]⟩, ⟨[3], [0]⟩, ⟨[0], [0]⟩]⟩ ∧
      (F.ipaExtractStepWord d 1 2 3 4
        ⟨[1], [0]⟩ ⟨[2], [0]⟩ ⟨[3], [0]⟩ ⟨[0], [0]⟩).relation?.isSome = true := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let tr : IPAStepTranscriptWord := ⟨F.encode d 0, ⟨F.encode d 0, F.encode d 0⟩, [1, 2, 3, 4],
    [⟨[1], [0]⟩, ⟨[2], [0]⟩, ⟨[3], [0]⟩, ⟨[0], [0]⟩]⟩
  have hsq := zeroGensStep_sq_pairwise hq11
  have hch : ∀ j : Fin 4, (tr.challenges.getD j.val 0 : ZMod (F.order d)) =
      (zeroGensStepChallenges (F.order d) hq11 j).val := fun j => by
    fin_cases j <;> simp [tr, zeroGensStepChallenges]
  have hws : ∀ j : Fin 4,
      (tr.witnesses.getD j.val ⟨[], []⟩).a.length = 2 ^ 0 ∧
      (tr.witnesses.getD j.val ⟨[], []⟩).b.length = 2 ^ 0 := fun j => by fin_cases j <;> simp [tr]
  have hver := F.zeroGensStep_verifies d hq11 gens hg0 hg1
  refine ⟨⟨0, ⟨0, 0⟩, zeroGensStepChallenges (F.order d) hq11, hsq, rfl, rfl, rfl, rfl,
    hch, hws, hver⟩, ?_⟩
  rw [show (F.ipaExtractStepWord d 1 2 3 4 ⟨[1], [0]⟩ ⟨[2], [0]⟩ ⟨[3], [0]⟩ ⟨[0], [0]⟩) =
    F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
      (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
      (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
      (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩) from rfl,
    F.ipaStepSound_relation_iff_not_exists_witness d gens 0 ⟨0, 0⟩ _ hsq tr hch hws hver]
  rintro ⟨w, _, hw⟩
  exact F.zeroGensStep_no_witness d hq11 ⟨w, hw⟩

private lemma prob_idealGens_g01_zero (d : F.Desc) :
    ((F.ipaIdealGensLaw d 2).bind fun gens =>
        PMF.pure (decide (gens.g 0 = 0 ∧ gens.g 1 = 0))) true =
      ((F.order d : ℝ≥0∞) ^ 2)⁻¹ := by
  classical
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let f : (Fin 5 → ZMod (F.order d)) →+ (ZMod (F.order d) × ZMod (F.order d)) :=
    ⟨⟨fun e => (e 0, e 1), by simp⟩, fun a b => by simp⟩
  have hmap := Probability.PMF.uniformOfFintype_map_addHom f fun ⟨a, b⟩ =>
    ⟨fun i => if i = 0 then a else if i = 1 then b else 0, by simp [f]⟩
  have hinj : ∀ s : ZMod (F.order d), s • F.generator d = 0 ↔ s = 0 := fun s => by
    simpa [zero_smul] using (F.smul_generator_injective d).eq_iff (a := s) (b := 0)
  have h_eq : ((F.ipaIdealGensLaw d 2).bind fun gens =>
        PMF.pure (decide (gens.g 0 = 0 ∧ gens.g 1 = 0))) =
      ((PMF.uniformOfFintype (Fin 5 → ZMod (F.order d))).map f).bind fun p =>
        PMF.pure (decide (p = (0, 0))) := by
    simp only [ipaIdealGensLaw, PMF.bind_map, Function.comp_def, ipaGensOfExps]
    congr 1 with e; simp [f, hinj]
  rw [h_eq, hmap, PMF.bind_apply, tsum_eq_single (0, 0) fun p hp => by simp [hp]]
  simp [Probability.PMF.uniformOfFintype_apply, ZMod.card, sq]

/-- **Unconditional single-step collision lower bound:** on any setup generating prime orders in
`[11, M]`, `F.zeroGensStepAdversary` wins `F.ipaStepSoundGame setup (fun _ => 0)` with
probability at least `(M : ℝ)⁻¹ ^ 2 - 5 / 2 ^ n`. -/
theorem inv_sq_sub_le_succProbability_ipaStepSoundGame (setup : ℕ → PMF F.Desc) {n M : ℕ}
    (hq11 : ∀ d ∈ (setup n).support, 11 ≤ F.order d)
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    ((M : ℝ)⁻¹ ^ 2 - 5 / (2 : ℝ) ^ n : ℝ) ≤
      Game.succProbability (F.ipaStepSoundGame setup (fun _ => 0) F.zeroGensStepAdversary n) := by
  classical
  let cont : F.Desc → IPAGensWord → Game := fun d gw => do
    let tr ← ProbComp.eval (F.zeroGensStepAdversary n (d, gw))
    return decide (∃ gens' : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (0 + 1)),
      gens'.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens' tr ∧
      (F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0) (tr.witnesses.getD 0 ⟨[], []⟩)
        (tr.witnesses.getD 1 ⟨[], []⟩) (tr.witnesses.getD 2 ⟨[], []⟩)
        (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome)
  let idealGame : Game := (setup n).bind fun d => (F.ipaIdealGensLaw d 2).bind fun gens =>
    cont d (gens.toWord F d)
  have hclose : CloseTo idealGame
      (F.ipaStepSoundGame setup (fun _ => 0) F.zeroGensStepAdversary n)
      (((5 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    refine CloseTo.bind_right (setup n) fun d _ => ?_
    rw [show (((5 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) = (2 * ((2 : ℕ) : ℝ≥0) + 1) / 2 ^ n by norm_num]
    simpa [idealGame, cont, ipaStepSoundGame, PMF.map_bind, PMF.bind_map, Function.comp_def]
      using (F.closeTo_ipaSampleGensWord n d 2).bind_left (cont d)
  have hsub : (Game.succProbability idealGame : ℝ) - 5 / (2 : ℝ) ^ n ≤
      Game.succProbability (F.ipaStepSoundGame setup (fun _ => 0) F.zeroGensStepAdversary n) := by
    have hpt := hclose {true}
    simp only [PMF.toOuterMeasure_apply_singleton] at hpt
    ennreal_to_real at hpt
    push_cast [Game.coe_succProbability] at hpt ⊢; linarith
  have hideal : ((M : ℝ≥0∞) ^ 2)⁻¹ ≤ idealGame true := by
    refine Cslib.Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
    have hinv : ((M : ℝ≥0∞) ^ 2)⁻¹ ≤ ((F.order d : ℝ≥0∞) ^ 2)⁻¹ :=
      ENNReal.inv_le_inv.mpr (pow_le_pow_left₀ zero_le (Nat.cast_le.mpr (hM d hd)) 2)
    refine hinv.trans ((F.prob_idealGens_g01_zero d).symm.trans_le ?_)
    simp only [cont, PMF.bind_apply, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      zeroGensStepAdversary, ProbComp.eval_pure, PMF.pure_bind]
    refine tsum_le_tsum fun gens => mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases hg : gens.g 0 = 0 ∧ gens.g 1 = 0
    · obtain ⟨htr, hrel⟩ := F.zeroGensStep_wins_of_g01_eq_zero d (hq11 d hd) gens hg.1 hg.2
      have hwin : ∃ gens' : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
          gens'.toWord F d = gens.toWord F d ∧ F.ipaStepTranscriptsProp d 0 gens' _ ∧
          (F.ipaExtractStepWord d 1 2 3 4 ⟨[1], [0]⟩ ⟨[2], [0]⟩ ⟨[3], [0]⟩
            ⟨[0], [0]⟩).relation?.isSome = true := ⟨gens, rfl, htr, hrel⟩
      simp [hg, hwin]
    · simp [hg]
  ennreal_to_real at hideal
  rw [← Game.coe_succProbability] at hideal; rw [inv_pow]; linarith

/-- **Constant-budget refutation for single-step IPA soundness:** when
`ε < (M : ℝ)⁻¹ ^ 2 - 5 / 2 ^ n` for a setup with orders in `[11, M]`, `ipaStepSoundGame`
cannot satisfy `Game.SuccWithin ... (fun _ _ => ε)`. -/
theorem not_ipaStepSound_succWithin_const (setup : ℕ → PMF F.Desc) {n M : ℕ}
    (hq11 : ∀ d ∈ (setup n).support, 11 ≤ F.order d)
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) {ε : ℝ≥0}
    (hlt : (ε : ℝ) < (M : ℝ)⁻¹ ^ 2 - 5 / (2 : ℝ) ^ n) :
    ¬ Game.SuccWithin (F.ipaStepSoundGame setup (fun _ => 0)) (WithinIPAStepControl F)
        (fun _ _ => ε) := by
  intro hsucc
  obtain ⟨B, _, hB⟩ := F.isPPT_zeroGensStepAdversary.exists_withinIPAStepControl
  have hbd := F.inv_sq_sub_le_succProbability_ipaStepSoundGame setup hq11 hM
  have hlt_nn : ε < Game.succProbability
      (F.ipaStepSoundGame setup (fun _ => 0) F.zeroGensStepAdversary n) := by
    rw [← NNReal.coe_lt_coe]
    exact hlt.trans_le hbd
  exact hsucc.not_of_lt n B F.zeroGensStepAdversary (hB n) hlt_nn

/-- **Unconditional small-order 1-round impossibility:** whenever every supported group at `n` has
prime order `q ≤ 7`, at most `3` nonzero squares exist modulo `q`, so no 1-round prover ever
triggers successful 4-fork extraction (`ipaTreeExtractSuccGame` succeeds with probability `0`). -/
theorem ipaTreeExtractSuccGame_eq_zero_of_order_le_seven (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) (h7 : ∀ d ∈ (setup n).support, F.order d ≤ 7) :
    Game.succProbability (F.ipaTreeExtractSuccGame setup P n) = 0 := by
  classical
  refine ENNReal.coe_inj.mp ((Game.coe_succProbability_ennreal _).trans ?_)
  simp only [ipaTreeExtractSuccGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_apply, ENNReal.coe_zero, tsum_eq_zero_iff]
  intro d
  by_cases hd : d ∈ (setup n).support
  · refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun gw => ?_)
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun res => ?_)
    by_cases hres : res ∈ (ProbComp.eval (F.ipaTreeExtract P n (d, gw))).support
    · refine mul_eq_zero_of_right _ ?_
      cases res with
      | none => simp [PMF.pure_apply]
      | some out =>
        exfalso
        obtain ⟨x, hx⟩ := F.exists_four_distinct_sq_of_mem_support_ipaTreeExtract P n d gw hres
        exact four_distinct_sq_false_of_prime_le_seven (F.prime_order d) (h7 d hd) x hx
    · exact mul_eq_zero_of_left ((PMF.apply_eq_zero_iff _ _).mpr hres) _
  · exact mul_eq_zero_of_left ((PMF.apply_eq_zero_iff (setup n) d).mpr hd) _

end Cslib.Crypto.PrimeOrderGroupFamily

end
