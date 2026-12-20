/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc.Security
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control bounds, runtime certificates, and refutations for BGW broadcast encryption

Equips the asymmetric word-level Boneh–Gentry–Waters (BGW) broadcast encryption reduction of
`CslibFrontier.Crypto.Computational.BGWBroadcastEnc.Security` with concrete finite-control bounds,
adversary-independent two-stage overhead transfers, and explicit adversary refutations:

* **Concrete sampling slack and `< 1` regime:** `bgwConcreteSlack n = 9 / 2 ^ n`, strictly below `1`
  whenever `4 ≤ n` (`bgwConcreteSlack_lt_one`).
* **Finite-control Decision `ℓ`-BDHE and BGW transfers:** `WithinBDHEControl` bounds
  `BDHEAdversary P` against `ControlTime.ControlProfile`, while `WithinStaticControl` bounds the
  two stages of `StaticAdversary P` (`choose` and `distinguish`) against
  `Encryption.StageControlProfile`. `exists_withinBDHEControl_bdheAdversary` lifts any
  `WithinStaticControl P n B A` to
  `WithinBDHEControl P n (bgwReductionControlProfile kGlue sGlue c d B)`
  for `bdheAdversary P A` using adversary-independent machine overheads `(kGlue, sGlue, c, d)`,
  yielding the concrete transfer `bgw_indistinguishableWithin_of_control`, two-stage profile
  extraction (`StaticAdversary.IsPPT.exists_withinStaticControl`), and asymptotic recovery
  (`decisionBDHEHard_of_controlWithin`, `staticIndCpa_of_controlWithin`).
* **Pairing discrete-log and constant-setup refutations:**
  - `bgwDLogAdversary P decodeG1Exp`: a uniform strict-PPT `StaticAdversary P` whenever
    `decodeG1Exp` is polynomial time (`isPPT_bgwDLogAdversary`), pairing `pk₁[1]` with `pk₂[ℓ]` and
    raising to `decodeG1Exp (d, hdr.c₀Word)` to achieve advantage at least `1 - (qMin⁻¹ + 2⁻ⁿ)`
    (`advantage_bgwDLogAdversary_ge`) against any setup and schedule `1 ≤ ℓ n`, refuting concrete
    `Game.IndistinguishableWithin`, `StaticINDCPA`, and `DecisionBDHEHard`.
  - `bgwIdentityTest P`: an unconditional uniform strict-PPT distinguisher (`isPPT_bgwIdentityTest`)
    breaking constant-group setups `fun _ => PMF.pure d` with advantage at least
    `(q - 1) / q ^ 2 - 3 / 2 ^ n` (`advantage_bgwIdentityTest_const`, `not_staticINDCPA_const`).

## Main definitions

* `Cslib.Crypto.BGWBroadcastEnc.bgwConcreteSlack`: concrete `sampleExp` sampling slack `9 / 2 ^ n`.
* `Cslib.Crypto.BGWBroadcastEnc.WithinBDHEControl`,
  `Cslib.Crypto.BGWBroadcastEnc.WithinStaticControl`: finite-control concrete predicates on
  `BDHEAdversary P` (`ControlProfile`) and `StaticAdversary P` (`Encryption.StageControlProfile`).
* `Cslib.Crypto.BGWBroadcastEnc.bgwReductionSteps`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwReductionControlProfile`: adversary-independent step-schedule
  and machine-dimension transform for `bdheAdversary`.
* `Cslib.Crypto.BGWBroadcastEnc.bgwDLogAdversary`: uniform strict-PPT `StaticAdversary P`
  reconstructing `bgwEncapKey` from a `G₁` discrete-log decoder `decodeG1Exp`.
* `Cslib.Crypto.BGWBroadcastEnc.bgwIdentityTest`: unconditional uniform strict-PPT adversary
  detecting zero target-group keys under constant setups.

## Main results

* `Cslib.Crypto.BGWBroadcastEnc.bgwConcreteSlack_lt_one`: `bgwConcreteSlack n < 1` for `4 ≤ n`.
* `Cslib.Crypto.BGWBroadcastEnc.polynomiallyBounded_bgwReductionSteps`,
  `Cslib.Crypto.BGWBroadcastEnc.StaticAdversary.IsPPT.exists_withinStaticControl`,
  `Cslib.Crypto.BGWBroadcastEnc.exists_withinBDHEControl_bdheAdversary`: polynomial-boundedness of
  the reduction schedule, two-stage profile extraction for strict-PPT `StaticAdversary P`, and
  adversary-independent finite-control lift for `bdheAdversary P A`.
* `Cslib.Crypto.BGWBroadcastEnc.decisionBDHEHard_of_controlWithin`: recovers `DecisionBDHEHard` from
  finite-control `WithinBDHEControl` bounds.
* `Cslib.Crypto.BGWBroadcastEnc.bgw_indistinguishableWithin_of_control`,
  `Cslib.Crypto.BGWBroadcastEnc.staticIndCpa_of_controlWithin`: concrete finite-control BGW
  indistinguishability bound
  `εBDHE n (bgwReductionControlProfile kGlue sGlue c d B) + bgwConcreteSlack n`
  and asymptotic recovery of `StaticINDCPA`.
* `Cslib.Crypto.BGWBroadcastEnc.isPPT_bgwDLogAdversary`,
  `Cslib.Crypto.BGWBroadcastEnc.advantage_bgwDLogAdversary_ge`,
  `Cslib.Crypto.BGWBroadcastEnc.not_bgw_indistinguishableWithin_of_dLog`,
  `Cslib.Crypto.BGWBroadcastEnc.not_staticINDCPA_of_dLog`,
  `Cslib.Crypto.BGWBroadcastEnc.not_decisionBDHEHard_of_dLog`: pairing discrete-log concrete
  lower bound and refutations.
* `Cslib.Crypto.BGWBroadcastEnc.isPPT_bgwIdentityTest`,
  `Cslib.Crypto.BGWBroadcastEnc.advantage_bgwIdentityTest_const`,
  `Cslib.Crypto.BGWBroadcastEnc.not_bgw_indistinguishableWithin_const`,
  `Cslib.Crypto.BGWBroadcastEnc.not_staticINDCPA_const`: unconditional constant-setup
  refutations.
-/

public section

namespace Cslib.Crypto.BGWBroadcastEnc

open Cslib Cslib.Crypto Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete sampling slack and `< 1` regime -/

/-- Concrete `sampleExp` sampling slack `9 / 2 ^ n` in the `StaticINDCPA` to Decision `ℓ`-BDHE
reduction `advantage_bgwGame_le`. -/
@[expose] noncomputable def bgwConcreteSlack (n : ℕ) : ℝ≥0 :=
  (9 : ℝ≥0) / (2 : ℝ≥0) ^ n

/-- Concrete `< 1` regime check for `bgwConcreteSlack`: holds whenever `4 ≤ n`
(`9 < 16 ≤ 2 ^ n`). -/
theorem bgwConcreteSlack_lt_one {n : ℕ} (hn : 4 ≤ n) : bgwConcreteSlack n < 1 := by
  unfold bgwConcreteSlack
  rw [div_lt_one (by positivity)]
  have h16 : (16 : ℕ) ≤ 2 ^ n := by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  exact_mod_cast (by omega : 9 < 2 ^ n)

/-! ### Finite-control Decision `ℓ`-BDHE and BGW bounds -/

/-- Finite-control concrete predicate on Decision `ℓ`-BDHE distinguishers over
`encProd encUnary (encBDHEInput P)`. -/
abbrev WithinBDHEControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (A : BDHEAdversary P) : Prop :=
  WithinControlProfile (encProd encUnary (encBDHEInput P)) encBool n B fun input =>
    A input.1 input.2

/-- Two-stage finite-control concrete predicate on `StaticAdversary P` indexed by
`Encryption.StageControlProfile`: `choose` runs within `B.choose` on `(n, d)` and `distinguish`
runs within `B.guess` on `encDistinguishInput P A.encState`. -/
@[expose] noncomputable def WithinStaticControl (P : PairingGroupFamily) (n : ℕ)
    (B : Encryption.StageControlProfile) (A : StaticAdversary P) : Prop :=
  WithinControlProfile (encProd encUnary P.G₀.encDesc) (encProd encBits A.encState) n B.choose
    (fun input => A.choose input.1 input.2) ∧
  WithinControlProfile (encDistinguishInput P A.encState) encBool n B.guess A.distinguish

/-- Step-schedule transform lifting a two-stage `StaticAdversary P` budget `(tChoose, tGuess)` to a
Decision `ℓ`-BDHE step schedule under glue overheads `(c, d)`. -/
@[expose] def bgwReductionSteps (c d : ℕ) (tChoose tGuess : ℕ → ℕ) : ℕ → ℕ :=
  seqTime
    (seqTime (fun k => 2 * gluePoly c d k) (Encryption.twoStageStep1 c d tChoose))
    (Encryption.twoStageStep1 c d tGuess)

/-- Adversary-independent `ControlProfile` obtained by running `bdheAdversary P A` on any
`StaticAdversary P` satisfying `WithinStaticControl P n B A`, with fixed machine overheads
`(kGlue, sGlue, c, d)`. -/
@[expose] def bgwReductionControlProfile (kGlue sGlue c d : ℕ)
    (B : Encryption.StageControlProfile) : ControlProfile where
  tapes := B.choose.tapes + B.guess.tapes + kGlue
  states := B.choose.states + B.guess.states + sGlue
  profile := bgwReductionSteps c d B.choose.profile B.guess.profile

/-- `bgwReductionSteps c d tChoose tGuess` is polynomially bounded whenever `tChoose` and `tGuess`
are. -/
theorem polynomiallyBounded_bgwReductionSteps (c d : ℕ) {tChoose tGuess : ℕ → ℕ}
    (ht₁ : PolynomiallyBounded tChoose) (ht₂ : PolynomiallyBounded tGuess) :
    PolynomiallyBounded (bgwReductionSteps c d tChoose tGuess) := by
  have hg := polynomiallyBounded_gluePoly c d
  have hpoly1 : ∀ {t : ℕ → ℕ}, PolynomiallyBounded t →
      PolynomiallyBounded (Encryption.twoStageStep1 c d t) := fun {t} ht => by
    have hmul : PolynomiallyBounded fun m => 3 * gluePoly c d m := by
      simpa only [show (fun m => 3 * gluePoly c d m) =
          fun m => gluePoly c d m + (gluePoly c d m + gluePoly c d m) by funext m; ring] using
        hg.add (hg.add hg)
    exact (hmul.add ((polynomiallyBounded_stepEnvelope ht).comp hg)).add
      (PolynomiallyBounded.const 4)
  have h2g : PolynomiallyBounded fun k => 2 * gluePoly c d k := by
    simpa only [two_mul] using hg.add hg
  exact polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime h2g (hpoly1 ht₁)) (hpoly1 ht₂)

/-- Every uniform strict-PPT `StaticAdversary P` admits a single `Encryption.StageControlProfile`
with polynomially bounded stage schedules witnessing `WithinStaticControl P n B A` for all `n`. -/
theorem StaticAdversary.IsPPT.exists_withinStaticControl {P : PairingGroupFamily}
    {A : StaticAdversary P} (hA : A.IsPPT) :
    ∃ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      ∀ n, WithinStaticControl P n B A := by
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hA.1
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hA.2
  exact ⟨⟨B₁, B₂⟩, hB₁, hB₂, fun n => ⟨hw₁ n, hw₂ n⟩⟩

private abbrev encBGWStage3 (P : PairingGroupFamily) {State : Type}
    (encState : State ↪ List Bool) :=
  encProd (encProd (encProd encUnary (encBDHEInput P)) encNat) (encProd encBits encState)

private noncomputable def bdhePrepDistinguish (P : PairingGroupFamily) (State : Type)
    (p : ((ℕ × BDHEInput P) × ℕ) × (List Bool × State)) : DistinguishInput P State :=
  let (pkSim, keysSim, hdrSim) := bdheSimTuple P p.1.1.2 p.2.1 p.1.2
  ⟨p.1.1.1, pkSim, keysSim, hdrSim, p.1.1.2.candWord, p.2.2⟩

attribute [local fun_prop] computableInPolyTime_bdheSimTuple

private theorem exists_bdheStage3_controlTime (P : PairingGroupFamily) :
    ∃ t₃ s₃ c₃ d₃ : ℕ, 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      ∀ (Bguess : ControlProfile) (A : StaticAdversary P) (n : ℕ),
        WithinControlProfile (encDistinguishInput P A.encState) encBool n Bguess A.distinguish →
        ComputesInControlTimeOn (encBGWStage3 P A.encState) encBool
          (Bguess.tapes + t₃ + 2) (s₃ + Bguess.states + compOverheadStates)
          (fun p => Encryption.twoStageStep1 c₃ d₃ Bguess.profile
            (encBGWStage3 P A.encState p).length)
          fun p => pure (bdhePrepDistinguish P A.State p) >>= A.distinguish := by
  have hpoly : ComputableInPolyTime (bdhePrepDistinguish P (List Bool))
      (encBGWStage3 P encBits) (encDistinguishInput P encBits) := by
    realize_ppt [bdhePrepDistinguish]
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, hPureBits⟩ := exists_pure_controlTime hpoly
  refine ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, fun Bguess A _ hGuess => ?_⟩
  let toBits : ((ℕ × BDHEInput P) × ℕ) × (List Bool × A.State) →
      ((ℕ × BDHEInput P) × ℕ) × (List Bool × List Bool) :=
    fun p => (p.1, (p.2.1, A.encState p.2.2))
  have hPure : ComputesInControlTimeOn (encBGWStage3 P A.encState)
      (encDistinguishInput P A.encState) t₃ s₃
      (fun p => gluePoly c₃ d₃ (encBGWStage3 P A.encState p).length)
      fun p => pure (bdhePrepDistinguish P A.State p) := by
    rcases hPureBits with ⟨k, S, hfin, m, hk, hs, hrun⟩
    refine ⟨k, S, hfin, m, hk, hs, fun p => ?_⟩
    have hin : encBGWStage3 P A.encState p = encBGWStage3 P encBits (toBits p) := by
      simp only [encBGWStage3, toBits, encProd_apply, encBits_apply]
    have hout : encDistinguishInput P A.encState (bdhePrepDistinguish P A.State p) =
        encDistinguishInput P encBits (bdhePrepDistinguish P (List Bool) (toBits p)) := by
      simp only [bdhePrepDistinguish, toBits, encDistinguishInput_apply,
        encDistinguishInputFields, encProd_apply, encBits_apply]
    have hev : PMF.map (⇑(encDistinguishInput P A.encState))
        (ProbComp.eval (pure (bdhePrepDistinguish P A.State p))) =
        PMF.map (⇑(encDistinguishInput P encBits))
          (ProbComp.eval (pure (bdhePrepDistinguish P (List Bool) (toBits p)))) := by
      simp only [ProbComp.eval_pure, ← PMF.bind_pure_comp, PMF.pure_bind, Function.comp_def, hout]
    rw [hin, hev]
    exact hrun (toBits p)
  refine (hPure.bind hGuess
    (t₂' := fun p => stepEnvelope Bguess.profile
      (gluePoly c₃ d₃ (encBGWStage3 P A.encState p).length))
    fun p q hq => le_stepEnvelope Bguess.profile
      (hPure.length_le p (by simpa [ProbComp.eval_pure] using hq))).mono le_rfl le_rfl fun p => by
    unfold Encryption.twoStageStep1; omega

/-- Recover asymptotic `DecisionBDHEHard P setup` from concrete `WithinBDHEControl` bounds that
are negligible along every polynomially bounded user schedule `ℓ` and `ControlProfile`. -/
theorem decisionBDHEHard_of_controlWithin {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {ε : (ℕ → ℕ) → ℕ → ControlProfile → ℝ≥0}
    (hBDHE : ∀ ℓ : ℕ → ℕ, PolynomiallyBounded ℓ → (∀ n, 1 ≤ ℓ n) →
      Game.IndistinguishableWithin (bdheRealGame P ℓ setup) (bdheRandomGame P ℓ setup)
        (WithinBDHEControl P) (ε ℓ))
    (hneg : ∀ ℓ : ℕ → ℕ, PolynomiallyBounded ℓ → (∀ n, 1 ≤ ℓ n) →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε ℓ n B) :
    DecisionBDHEHard P setup := by
  intro ℓ hpoly hℓ A hA
  obtain ⟨B, hBpoly, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg ℓ hpoly hℓ B hBpoly) fun n => hBDHE ℓ hpoly hℓ n B A (hw n)

/-- **Adversary-independent finite-control lift:** for any `PairingGroupFamily P`, there exist
universal reduction overheads `(kGlue, sGlue, c, d)` with `1 ≤ c` and `1 ≤ d` such that every
`StaticAdversary P` satisfying `WithinStaticControl P n B A` induces
`WithinBDHEControl P n (bgwReductionControlProfile kGlue sGlue c d B) (bdheAdversary P A)`. -/
theorem exists_withinBDHEControl_bdheAdversary (P : PairingGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : Encryption.StageControlProfile) (A : StaticAdversary P),
        WithinStaticControl P n B A →
        WithinBDHEControl P n (bgwReductionControlProfile kGlue sGlue c d B)
          (bdheAdversary P A) := by
  let encX := encProd encUnary (encBDHEInput P)
  let encXR := encProd encX encNat
  have hSamp : IsPPTOn encX encNat fun x : ℕ × BDHEInput P => P.G₀.sampleExp x.1 x.2.desc :=
    P.G₀.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt)
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, hS1⟩ := exists_keep_ppt_controlTime hSamp
  obtain ⟨tp₂, sp₂, cp₂, dp₂, _, _, hPrep₂⟩ := exists_prepare_controlTime
    (input := encXR) (middle := encProd encUnary P.G₀.encDesc)
    (prepare := fun xr : (ℕ × BDHEInput P) × ℕ => (xr.1.1, xr.1.2.desc)) (by realize_ppt)
  obtain ⟨tk₂, sk₂, ck₂, dk₂, _, _, hKeep₂⟩ :=
    exists_keep_controlTime (input := encXR) (keepEnc := encXR) (keep := id) (by realize_ppt)
  obtain ⟨t₃, s₃, c₃, d₃, _, _, hS3⟩ := exists_bdheStage3_controlTime P
  let c := max c₁ (max (max cp₂ ck₂) c₃)
  let d := max d₁ (max (max dp₂ dk₂) d₃)
  refine ⟨t₁ + tk₂ + tp₂ + t₃ + 8, s₁ + sk₂ + sp₂ + s₃ + 4 * compOverheadStates, c, d,
    le_trans hc₁ (le_max_left _ _), le_trans hd₁ (le_max_left _ _), fun n B A hA => ?_⟩
  have hg : ∀ {a b}, a ≤ c → b ≤ d → ∀ m, gluePoly a b m ≤ gluePoly c d m :=
    fun ha hb _ => gluePoly_mono ha hb le_rfl
  have h1 := hS1.mono le_rfl le_rfl fun x =>
    Nat.mul_le_mul_left 2 (hg (le_max_left _ _) (le_max_left _ _) _)
  have hgp : ∀ m, gluePoly cp₂ dp₂ m ≤ gluePoly c d m := hg
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have h2 := (hKeep₂ (hPrep₂ hA.1)).mono le_rfl le_rfl (t₂ := fun xr =>
    Encryption.twoStageStep1 c d B.choose.profile (encXR xr).length) fun xr => by
    have := hg (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (encXR xr).length
    have := hgp (encXR xr).length
    have := stepEnvelope_mono B.choose.profile (hgp (encXR xr).length)
    unfold Encryption.twoStageStep1; omega
  have h3 := (hS3 B.guess A n hA.2).mono le_rfl le_rfl (t₂ := fun p =>
    Encryption.twoStageStep1 c d B.guess.profile (encBGWStage3 P A.encState p).length) fun p => by
    have hg3 := hg (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)) (encBGWStage3 P A.encState p).length
    unfold Encryption.twoStageStep1
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 3 hg3)
      (stepEnvelope_mono B.guess.profile hg3)) 4
  refine (((h1.bind_seqTime (Encryption.twoStageStep1_mono c d B.choose.profile) h2).bind_seqTime
    (Encryption.twoStageStep1_mono c d B.guess.profile) h3).congr
    (program' := fun x : ℕ × BDHEInput P => bdheAdversary P A x.1 x.2) fun x => by
      dsimp only [bdheAdversary, bdhePrepDistinguish]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, Function.comp_def,
        pmf_norm]
      exact PMF.bind_comm _ _ _).mono
    (by dsimp [bgwReductionControlProfile]; omega)
    (by dsimp [bgwReductionControlProfile]; omega) fun _ => le_rfl

/-- Concrete finite-control security transfer for word-level BGW broadcast encryption: any concrete
`WithinBDHEControl` bound `εBDHE` on `bdheRealGame`/`bdheRandomGame` yields
`Game.IndistinguishableWithin` for `bgwRealGame`/`bgwRandomGame` under `WithinStaticControl` with
adversary-independent machine overheads `(kGlue, sGlue, c, d)` and loss
`εBDHE n (bgwReductionControlProfile kGlue sGlue c d B) + bgwConcreteSlack n`. -/
theorem bgw_indistinguishableWithin_of_control
    (P : PairingGroupFamily) {ℓ : ℕ → ℕ} (hℓ : ∀ n, 1 ≤ ℓ n)
    {setup : ℕ → PMF P.G₀.Desc} {εBDHE : ℕ → ControlProfile → ℝ≥0}
    (hBDHE : Game.IndistinguishableWithin (bdheRealGame P ℓ setup)
      (bdheRandomGame P ℓ setup) (WithinBDHEControl P) εBDHE) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin (bgwRealGame P ℓ setup) (bgwRandomGame P ℓ setup)
        (WithinStaticControl P)
        (fun n B => εBDHE n (bgwReductionControlProfile kGlue sGlue c d B) +
          bgwConcreteSlack n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ := exists_withinBDHEControl_bdheAdversary P
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  have hred := advantage_bgwGame_le P ℓ n (hℓ n) setup A
  have hbd := hBDHE n (bgwReductionControlProfile kGlue sGlue c d B) (bdheAdversary P A)
    (hctrl n B A hA)
  exact hred.trans (add_le_add hbd le_rfl)

/-- **Asymptotic recovery from concrete finite-control Decision `ℓ`-BDHE:** if concrete BDHE
advantage against `WithinBDHEControl P` is negligible along every polynomially bounded
`ControlProfile`, then `bgw_indistinguishableWithin_of_control` recovers
`StaticINDCPA P ℓ setup`. -/
theorem staticIndCpa_of_controlWithin {P : PairingGroupFamily} {ℓ : ℕ → ℕ} (hℓ : ∀ n, 1 ≤ ℓ n)
    {setup : ℕ → PMF P.G₀.Desc} {εBDHE : ℕ → ControlProfile → ℝ≥0}
    (hBDHE : Game.IndistinguishableWithin (bdheRealGame P ℓ setup)
      (bdheRandomGame P ℓ setup) (WithinBDHEControl P) εBDHE)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εBDHE n B) :
    StaticINDCPA P ℓ setup := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hconc⟩ := bgw_indistinguishableWithin_of_control P hℓ hBDHE
  intro A hA
  obtain ⟨B, hBc, hBg, hB⟩ := hA.exists_withinStaticControl
  have _ := hneg (bgwReductionControlProfile kGlue sGlue c d B)
    (polynomiallyBounded_bgwReductionSteps c d hBc hBg)
  negligible [bgwConcreteSlack] using fun n => hconc n B A (hB n)

/-! ### Pairing discrete-log refutation (`bgwDLogAdversary`) -/

/-- A `StaticAdversary P` attacking word-level BGW via any `G₁`-exponent extractor
`decodeG1Exp : P.G₀.Desc × List Bool → ℕ`: it selects target bitmask `[true]`, recovers
`tNat := decodeG1Exp (d, hdr.c₀Word)`, pairs `pk₁[1] = α • g₀` with `pk₂[ℓ] = α^ℓ • g₁`, raises
the pairing base to `tNat`, and checks equality with `inp.candKey`. -/
@[expose] def bgwDLogAdversary (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) : StaticAdversary P where
  State := Unit
  encState := encUnit
  choose _ _ := pure ([true], ())
  distinguish inp :=
    let tNat := decodeG1Exp (inp.pk.desc, inp.hdr.c₀Word)
    let base := P.pairEncoded (inp.pk.desc, inp.pk.pk₁.getD 1 [],
      inp.pk.pk₂.getD inp.pk.numUsers [])
    return decide (inp.candKey = P.GT.smul (inp.pk.desc, tNat, base))

/-- `bgwDLogAdversary P decodeG1Exp` is uniform strict PPT whenever `decodeG1Exp` is computable
in polynomial time. -/
theorem isPPT_bgwDLogAdversary (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (bgwDLogAdversary P decodeG1Exp).IsPPT := by
  constructor
  · realize_ppt [bgwDLogAdversary]
  · realize_ppt [bgwDLogAdversary]

private theorem bgwEncap_bind_c₀_key (P : PairingGroupFamily) (n : ℕ) (S : List Bool)
    {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (αNat γNat : ℕ)
    (f : List Bool → List Bool → PMF Bool) :
    let pk : PublicKey P := ⟨d, ℓ, bgwPk₁Table P d αNat ℓ,
      P.G₁.toFamily.powerTableWord d ℓ αNat,
      P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩
    ((ProbComp.eval (bgwEncap P n pk S)).bind fun p => f p.1.c₀Word p.2) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun tNat =>
        f (P.G₁.encode d ((tNat : ZMod (P.G₀.order d)) • P.G₁.generator d))
          (P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d)
            ℓ (αNat : ZMod (P.G₀.order d)) (tNat : ZMod (P.G₀.order d)))) := by
  intro pk
  rw [show ((ProbComp.eval (bgwEncap P n pk S)).bind fun p => f p.1.c₀Word p.2) =
      ((ProbComp.eval (bgwEncap P n pk S)).map fun p => (p.1.c₀Word, p.2)).bind
        fun q => f q.1 q.2 by rw [PMF.bind_map]; rfl,
    bgwEncap_map_c₀_key P n S hℓ αNat γNat, PMF.bind_map]
  rfl

private theorem succProb_bgwReal_dLogAdversary_ge (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ} (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) (n : ℕ)
    (hExp : ∀ d ∈ (setup n).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (hℓ : 1 ≤ ℓ n) :
    1 ≤ Game.succProbability (bgwRealGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n) := by
  have h1le : 1 ≤ 2 * ℓ n := by omega
  have h1ne : 1 ≠ ℓ n + 1 := by omega
  simp only [bgwRealGame, bgwKeyGen, bgwDLogAdversary, ProbComp.eval_bind, ProbComp.eval_pure]
  dsimp only [Bind.bind]
  simp only [PMF.pure_bind, PMF.bind_bind]
  refine Game.le_succProbability_bind_of_support (setup n) _ fun d hd => ?_
  have hinner (αNat γNat : ℕ) :
      ((ProbComp.eval (bgwEncap P n ⟨d, ℓ n, bgwPk₁Table P d αNat (ℓ n),
        P.G₁.toFamily.powerTableWord d (ℓ n) αNat,
        P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩ [true])).bind fun p =>
        PMF.pure (decide (p.2 = P.GT.smul (d, decodeG1Exp (d, p.1.c₀Word),
          P.pairEncoded (d, (bgwPk₁Table P d αNat (ℓ n)).getD 1 [],
            (P.G₁.toFamily.powerTableWord d (ℓ n) αNat).getD (ℓ n) []))))) =
        PMF.pure true := by
    rw [bgwEncap_bind_c₀_key P n [true] hℓ αNat γNat
      (f := fun c₀ key => PMF.pure (decide (key = P.GT.smul (d, decodeG1Exp (d, c₀),
        P.pairEncoded (d, (bgwPk₁Table P d αNat (ℓ n)).getD 1 [],
          (P.G₁.toFamily.powerTableWord d (ℓ n) αNat).getD (ℓ n) [])))))]
    have hpk1 : (bgwPk₁Table P d αNat (ℓ n)).getD 1 [] =
        P.G₀.encode d ((αNat : ZMod (P.G₀.order d)) • P.G₀.generator d) := by
      simpa only [bgwPk₁Table_eq_bdheG₁Powers, pkPow, pow_one] using
        getD_bdheG₁Powers P d (ℓ n) (αNat : ZMod (P.G₀.order d)) h1le h1ne
    have hpk2 : (P.G₁.toFamily.powerTableWord d (ℓ n) αNat).getD (ℓ n) [] =
        P.G₁.encode d (((αNat : ZMod (P.G₀.order d)) ^ ℓ n) • P.G₁.generator d) := by
      simpa only [P.G₁.toFamily.powerTableWord_eq_powerTable, pkPow] using
        P.G₁.toFamily.getD_powerTable d (ℓ n) (αNat : ZMod (P.G₀.order d)) (le_refl (ℓ n))
    have ht : ∀ tNat : ℕ,
        P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) (ℓ n)
          (αNat : ZMod (P.G₀.order d)) (tNat : ZMod (P.G₀.order d))) =
        P.GT.smul (d, decodeG1Exp (d, P.G₁.encode d
          ((tNat : ZMod (P.G₀.order d)) • P.G₁.generator d)),
          P.pairEncoded (d, (bgwPk₁Table P d αNat (ℓ n)).getD 1 [],
            (P.G₁.toFamily.powerTableWord d (ℓ n) αNat).getD (ℓ n) [])) := fun tNat => by
      rw [hpk1, hpk2, P.pairEncoded_encode, P.GT.smul_encode, hExp d hd]
      simp only [sessionKey, P.pair_smul_generator_smul_generator, P.pair_generator, smul_smul]
      congr 1; congr 1; ring
    simp_rw [ht, decide_true, PMF.bind_const]
  simp_rw [hinner, PMF.bind_const]
  simp [Game.succProbability]

private theorem prob_sampleExp_eq_word_le (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (expected : List Bool) :
    Game.succProbability ((ProbComp.eval (P.G₀.sampleExp n d)).map fun z =>
      decide (P.GT.smul (d, z, P.GT.encode d (P.GT.generator d)) = expected)) ≤
      (P.G₀.order d : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ n := by
  have hinj : Function.Injective fun x : ZMod (P.G₀.order d) =>
      P.GT.encode d (x • P.GT.generator d) :=
    (P.GT.encode_injective d).comp (P.GT.toFamily.smul_generator_injective d)
  rw [← PMF.bind_pure_comp]
  simp only [Function.comp_def, P.GT.smul_encode]
  by_cases hex : ∃ x₀ : ZMod (P.G₀.order d), P.GT.encode d (x₀ • P.GT.generator d) = expected
  · obtain ⟨x₀, hx₀⟩ := hex
    have hadv := P.G₀.advantage_bind_sampleExp_of_eq_of_ne n d x₀
      (fun x => PMF.pure (decide (P.GT.encode d (x • P.GT.generator d) = expected)))
      (fun _ => PMF.pure false) fun x hx => by
        have hdiff : P.GT.encode d (x • P.GT.generator d) ≠ expected := by
          rw [← hx₀]
          exact fun h => hx (hinj h)
        simp [hdiff]
    simpa only [Game.advantage_pure_false, PMF.bind_const] using hadv
  · have hzero : ∀ z : ℕ,
        decide (P.GT.encode d ((z : ZMod (P.G₀.order d)) • P.GT.generator d) = expected) =
          false := fun z =>
      decide_eq_false_iff_not.mpr fun h => hex ⟨(z : ZMod (P.G₀.order d)), h⟩
    simp [hzero, PMF.bind_const, Game.succProbability]

private theorem succProb_bgwRandom_dLogAdversary_le (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (n : ℕ) {qMin : ℕ} (hqPos : 0 < qMin)
    (hqMin : ∀ d ∈ (setup n).support, qMin ≤ P.G₀.order d) :
    Game.succProbability (bgwRandomGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n) ≤
      1 / (qMin : ℝ≥0) + 1 / (2 : ℝ≥0) ^ n := by
  simp only [bgwRandomGame, bgwDLogAdversary, ProbComp.eval_pure, Bind.bind, PMF.pure_bind]
  refine Game.succProbability_bind_le_of_support (setup n) _ fun d hd =>
    Game.succProbability_bind_le_of_support _ _ fun pksk _ =>
      Game.succProbability_bind_le_of_support _ _ fun hkey _ => ?_
  refine (prob_sampleExp_eq_word_le P n d _).trans ?_
  rw [inv_eq_one_div]
  exact add_le_add
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr hqPos) (Nat.cast_le.mpr (hqMin d hd))) le_rfl

/-- **Pairing discrete-log concrete lower bound:** whenever `decodeG1Exp` computes `G₁` discrete
logarithms modulo `P.G₀.order d` for all `d ∈ (setup n).support`, `1 ≤ ℓ n`, and every setup group
order on `(setup n).support` is at least `qMin > 0`, `bgwDLogAdversary P decodeG1Exp` distinguishes
`bgwRealGame` from `bgwRandomGame` with advantage at least `1 - (1 / qMin + 1 / 2 ^ n)`. -/
theorem advantage_bgwDLogAdversary_ge (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) (n : ℕ)
    (hExp : ∀ d ∈ (setup n).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (hℓ : 1 ≤ ℓ n)
    {qMin : ℕ} (hqPos : 0 < qMin) (hqMin : ∀ d ∈ (setup n).support, qMin ≤ P.G₀.order d) :
    (1 : ℝ≥0) - (1 / (qMin : ℝ≥0) + 1 / (2 : ℝ≥0) ^ n) ≤
      Game.advantage (bgwRealGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n)
        (bgwRandomGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n) :=
  Game.tsub_le_advantage_of_le (succProb_bgwReal_dLogAdversary_ge P ℓ setup n hExp hℓ)
    (succProb_bgwRandom_dLogAdversary_le P decodeG1Exp ℓ setup n hqPos hqMin)

/-- Concrete finite-control `Game.IndistinguishableWithin` refutation from a polynomial-time
`G₁` discrete-log extractor `decodeG1Exp`: exhibits a fixed `Encryption.StageControlProfile`
witnessing `WithinStaticControl P` for `bgwDLogAdversary P decodeG1Exp` across all `n` and refutes
`WithinStaticControl P` indistinguishability at any error `ε n B < 1 - (1 / qMin + 1 / 2 ^ n)`. -/
theorem not_bgw_indistinguishableWithin_of_dLog (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) :
    ∃ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      (∀ n, WithinStaticControl P n B (bgwDLogAdversary P decodeG1Exp)) ∧
      ∀ (n : ℕ), 1 ≤ ℓ n →
        (∀ d ∈ (setup n).support, ∀ s : ZMod (P.G₀.order d),
          (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s) →
        ∀ {qMin : ℕ}, 0 < qMin → (∀ d ∈ (setup n).support, qMin ≤ P.G₀.order d) →
        ∀ (ε : ℕ → Encryption.StageControlProfile → ℝ≥0),
          ε n B < 1 - (1 / (qMin : ℝ≥0) + 1 / (2 : ℝ≥0) ^ n) →
          ¬ Game.IndistinguishableWithin (bgwRealGame P ℓ setup) (bgwRandomGame P ℓ setup)
            (WithinStaticControl P) ε := by
  obtain ⟨B, hBc, hBg, hB⟩ := (isPPT_bgwDLogAdversary P hExpPoly).exists_withinStaticControl
  refine ⟨B, hBc, hBg, hB, fun n hℓ hExp qMin hqPos hqMin ε hε => ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt n B (bgwDLogAdversary P decodeG1Exp) (hB n)
    (lt_of_lt_of_le hε (advantage_bgwDLogAdversary_ge P ℓ setup n hExp hℓ hqPos hqMin))

/-- Asymptotic `StaticINDCPA` refutation from a polynomial-time `G₁` discrete-log extractor over
`(setup n).support`. -/
theorem not_staticINDCPA_of_dLog (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (ℓ : ℕ → ℕ) (hℓ : ∀ n, 1 ≤ ℓ n) (setup : ℕ → PMF P.G₀.Desc)
    (hExp : ∀ n, ∀ d ∈ (setup n).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s) :
    ¬ StaticINDCPA P ℓ setup := by
  intro hsec
  have hnegl := hsec (bgwDLogAdversary P decodeG1Exp) (isPPT_bgwDLogAdversary P hExpPoly)
  have hhalf : (1 : ℝ≥0) / 2 ≤ 1 - 1 / ((2 : ℕ) : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub (by norm_num)]
    norm_num
  have hle := fun n => hhalf.trans <| tsub_le_iff_right.mp <|
    (tsub_add_eq_tsub_tsub (1 : ℝ≥0) (1 / ((2 : ℕ) : ℝ≥0)) _).symm.le.trans <|
      advantage_bgwDLogAdversary_ge P ℓ setup n (hExp n) (hℓ n) (qMin := 2)
        (by norm_num) fun d _ => (P.G₀.prime_order d).two_le
  exact not_negligible_const (c := 1 / 2) (by norm_num) (by negligible using hle)

/-- Asymptotic `DecisionBDHEHard` refutation via `DecisionBDHEHard.staticIndCpa` and
`not_staticINDCPA_of_dLog`. -/
theorem not_decisionBDHEHard_of_dLog (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (setup : ℕ → PMF P.G₀.Desc)
    (hExp : ∀ n, ∀ d ∈ (setup n).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s) :
    ¬ DecisionBDHEHard P setup :=
  fun hbdhe => not_staticINDCPA_of_dLog P hExpPoly (fun _ => 1) (fun _ => le_rfl) setup hExp
    (DecisionBDHEHard.staticIndCpa hbdhe (by fun_prop) (fun _ => le_rfl))

/-! ### Unconditional constant-setup identity refutation (`bgwIdentityTest`) -/

/-- Unconditional `StaticAdversary P` testing whether the candidate session key equals the
identity element `0 : P.GT.Carrier d`. -/
@[expose] def bgwIdentityTest (P : PairingGroupFamily) : StaticAdversary P where
  State := Unit
  encState := encUnit
  choose _ _ := pure ([true], ())
  distinguish inp :=
    return decide (inp.candKey = P.GT.encode inp.pk.desc (0 : P.GT.Carrier inp.pk.desc))

/-- `bgwIdentityTest P` is uniform strict PPT for every `PairingGroupFamily P`. -/
theorem isPPT_bgwIdentityTest (P : PairingGroupFamily) : (bgwIdentityTest P).IsPPT := by
  constructor
  · realize_ppt [bgwIdentityTest]
  · realize_ppt [bgwIdentityTest]

private theorem gt_encode_smul_eq_zero_iff (P : PairingGroupFamily) (d : P.G₀.Desc)
    (z : ZMod (P.G₀.order d)) :
    (P.GT.encode d (z • P.GT.generator d) = P.GT.encode d (0 : P.GT.Carrier d)) ↔ z = 0 := by
  have hinj : Function.Injective fun α : ZMod (P.G₀.order d) =>
      P.GT.encode d (α • P.GT.generator d) :=
    (P.GT.encode_injective d).comp (P.GT.toFamily.smul_generator_injective d)
  rw [show (0 : P.GT.Carrier d) = (0 : ZMod (P.G₀.order d)) • P.GT.generator d by simp]
  exact hinj.eq_iff

private theorem eval_bgwReal_identityTest (P : PairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (n : ℕ) :
    bgwRealGame P (fun _ => ℓ) (fun _ => PMF.pure d) (bgwIdentityTest P) n =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun αNat =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun tNat =>
          PMF.pure (decide ((tNat : ZMod (P.G₀.order d)) = 0 ∨
            (αNat : ZMod (P.G₀.order d)) = 0))) := by
  simp only [bgwRealGame, bgwKeyGen, bgwIdentityTest, ProbComp.eval_bind, ProbComp.eval_pure]
  dsimp only [Bind.bind]
  simp only [PMF.pure_bind, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun αNat => ?_)
  have heach (γNat : ℕ) :
      ((ProbComp.eval (bgwEncap P n ⟨d, ℓ, bgwPk₁Table P d αNat ℓ,
        P.G₁.toFamily.powerTableWord d ℓ αNat,
        P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩ [true])).bind fun p =>
        PMF.pure (decide (p.2 = P.GT.encode d (0 : P.GT.Carrier d)))) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun tNat =>
        PMF.pure (decide ((tNat : ZMod (P.G₀.order d)) = 0 ∨
          (αNat : ZMod (P.G₀.order d)) = 0))) := by
    rw [bgwEncap_bind_c₀_key P n [true] hℓ αNat γNat
      (f := fun _ key => PMF.pure (decide (key = P.GT.encode d (0 : P.GT.Carrier d))))]
    refine congrArg (PMF.bind _) (funext fun tNat =>
      congrArg PMF.pure (decide_eq_decide.mpr ?_))
    simp only [sessionKey, P.pair_generator, gt_encode_smul_eq_zero_iff, mul_eq_zero,
      pow_eq_zero_iff (by omega : ℓ + 1 ≠ 0)]
  simp_rw [heach]
  exact PMF.bind_const _ _

private theorem eval_bgwRandom_identityTest (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ) :
    bgwRandomGame P (fun _ => ℓ) (fun _ => PMF.pure d) (bgwIdentityTest P) n =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun zNat =>
        PMF.pure (decide (0 = (zNat : ZMod (P.G₀.order d))))) := by
  simp only [bgwRandomGame, bgwKeyGen, bgwIdentityTest, ProbComp.eval_bind, ProbComp.eval_pure]
  dsimp only [Bind.bind]
  simp only [PMF.pure_bind, PMF.bind_bind]
  have hz : ∀ αNat γNat : ℕ,
      ((ProbComp.eval (bgwEncap P n ⟨d, ℓ, bgwPk₁Table P d αNat ℓ,
        P.G₁.toFamily.powerTableWord d ℓ αNat,
        P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩ [true])).bind fun _ =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun zNat =>
          PMF.pure (decide (P.GT.smul (d, zNat, P.GT.encode d (P.GT.generator d)) =
            P.GT.encode d (0 : P.GT.Carrier d)))) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun zNat =>
        PMF.pure (decide (0 = (zNat : ZMod (P.G₀.order d))))) := by
    intro αNat γNat
    rw [PMF.bind_const]
    refine congrArg (PMF.bind _) (funext fun zNat =>
      congrArg PMF.pure (decide_eq_decide.mpr ?_))
    rw [P.GT.smul_encode, gt_encode_smul_eq_zero_iff]
    exact eq_comm
  simp_rw [hz, PMF.bind_const]

/-- Unconditional concrete lower bound for `bgwIdentityTest P` against constant group setup
`fun _ => PMF.pure d` whenever `1 ≤ ℓ n`:
`((q - 1) / q ^ 2) - 3 / 2 ^ n ≤ Game.advantage ...`. -/
theorem advantage_bgwIdentityTest_const (P : PairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ → ℕ}
    (n : ℕ) (hℓ : 1 ≤ ℓ n) :
    ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ n ≤
      Game.advantage (bgwRealGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n)
        (bgwRandomGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n) := by
  let gReal0 : PMF Bool := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun t => PMF.pure (decide (t = 0 ∨ α = 0))
  let gRand0 : PMF Bool := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun z =>
    PMF.pure (decide (0 = z))
  let gR := bgwRealGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n
  let gD := bgwRandomGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n
  have hreal_g : Game.advantage gR gReal0 ≤ 2 / (2 : ℝ≥0) ^ n := by
    rw [show gR = bgwRealGame P (fun _ => ℓ n) (fun _ => PMF.pure d) (bgwIdentityTest P) n from
      rfl, eval_bgwReal_identityTest P d hℓ n]
    exact P.G₀.advantage_bind_sampleExp_pair_le n d
      (fun α t => PMF.pure (decide (t = 0 ∨ α = 0)))
  have hrand_g : Game.advantage gD gRand0 ≤ 1 / (2 : ℝ≥0) ^ n := by
    rw [show gD = bgwRandomGame P (fun _ => ℓ n) (fun _ => PMF.pure d) (bgwIdentityTest P) n from
      rfl, eval_bgwRandom_identityTest P d (ℓ n) n]
    exact P.G₀.advantage_bind_sampleExp_le n d (fun z => PMF.pure (decide (0 = z)))
  have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  have hdiff : (((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2) ≤
      Game.advantage gReal0 gRand0 := by
    have hunif_real : Game.succProbability gReal0 =
        (2 * (P.G₀.order d : ℝ≥0) - 1) / (P.G₀.order d : ℝ≥0) ^ 2 := by
      simp_rw [gReal0, or_comm]
      simpa only [Game.succProbability, ZMod.card] using
        PMF.uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal
          (0 : ZMod (P.G₀.order d)) (0 : ZMod (P.G₀.order d))
    have hunif_rand : Game.succProbability gRand0 = (P.G₀.order d : ℝ≥0)⁻¹ := by
      simp only [gRand0, Game.succProbability, PMF.uniformOfFintype_bind_decide_eq_apply_true,
        ZMod.card, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
    rw [← NNReal.coe_le_coe, Game.coe_advantage]
    refine (le_abs_self _).trans_eq' ?_
    rw [hunif_real, hunif_rand, NNReal.coe_div, NNReal.coe_div,
      NNReal.coe_sub (show (1 : ℝ≥0) ≤ 2 * P.G₀.order d by exact_mod_cast (by omega)),
      NNReal.coe_natCast, Nat.cast_sub (by omega : 1 ≤ P.G₀.order d)]
    push_cast
    have hne : (P.G₀.order d : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  refine tsub_le_iff_right.mpr (hdiff.trans ?_)
  rw [← show 2 / (2 : ℝ≥0) ^ n + Game.advantage gR gD + 1 / (2 : ℝ≥0) ^ n =
      Game.advantage gR gD + 3 / (2 : ℝ≥0) ^ n by ring]
  game_trans [gR, gD] using [hreal_g, le_rfl, hrand_g]

/-- Concrete finite-control `Game.IndistinguishableWithin` refutation for constant setups
`fun _ => PMF.pure d` via `bgwIdentityTest P`, exposing a single `Encryption.StageControlProfile`
witness `B` outside `n` and `ε`. -/
theorem not_bgw_indistinguishableWithin_const (P : PairingGroupFamily) (d : P.G₀.Desc)
    (ℓ : ℕ → ℕ) :
    ∃ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      (∀ n, WithinStaticControl P n B (bgwIdentityTest P)) ∧
      ∀ (n : ℕ), 1 ≤ ℓ n → ∀ (ε : ℕ → Encryption.StageControlProfile → ℝ≥0),
        ε n B < ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 -
          3 / (2 : ℝ≥0) ^ n →
        ¬ Game.IndistinguishableWithin (bgwRealGame P ℓ (fun _ => PMF.pure d))
          (bgwRandomGame P ℓ (fun _ => PMF.pure d)) (WithinStaticControl P) ε := by
  obtain ⟨B, hBc, hBg, hB⟩ := (isPPT_bgwIdentityTest P).exists_withinStaticControl
  refine ⟨B, hBc, hBg, hB, fun n hℓ ε hε => ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt n B (bgwIdentityTest P) (hB n)
    (lt_of_lt_of_le hε (advantage_bgwIdentityTest_const P d n hℓ))

/-- Every constant group setup `fun _ => PMF.pure d` violates `StaticINDCPA P ℓ` whenever
`∀ n, 1 ≤ ℓ n`. -/
theorem not_staticINDCPA_const (P : PairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ → ℕ}
    (hℓ : ∀ n, 1 ≤ ℓ n) : ¬ StaticINDCPA P ℓ (fun _ => PMF.pure d) := by
  intro hsec
  have hnegl := hsec (bgwIdentityTest P) (isPPT_bgwIdentityTest P)
  have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  let c : ℝ≥0 := ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    have hnum : ((P.G₀.order d - 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : (P.G₀.order d : ℝ≥0) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    exact div_ne_zero hnum hden
  refine not_negligible_const hc_ne (by
    negligible using fun n => tsub_le_iff_right.mp (advantage_bgwIdentityTest_const P d n (hℓ n)))

end Cslib.Crypto.BGWBroadcastEnc
