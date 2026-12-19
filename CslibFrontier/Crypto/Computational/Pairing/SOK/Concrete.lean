/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.ControlConcrete
public import CslibFrontier.Crypto.Computational.Pairing.SOK
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PolyTime

/-!
# Finite-control concrete security and refutations for passive single-session SOK

Formalizes an **unregistered single-session, identity-free, zero-corruption passive `KeyExchange`
step** after the single-session reduction of `CslibFrontier/Crypto/Computational/Pairing/SOK.lean`
([BonehShoup2023], Chapter 15 Exercises, Exercise 15.20, printed p. 679 / PDF p. 695; **not** the
cited adaptive multi-party ID-NIKE endpoint, using target-group ideal key `sokIdealKey` and
arbitrary `setup`), lifting it to concrete finite-control `ControlProfile` resource bounds
(`WithinSOKEavControl`, transferred to/from `WithinDBDHControl`), asymptotic
`EavSecureForTarget` recovery,
and unconditional non-vacuity refutations (`#4088`, `#5285`).

Full multi-party ID-NIKE adversaries with `Extract` / `Reveal` queries and random-oracle identity
hashing remain open in `#5739` and `#4894`. `[SakaiOhgishiKasahara2000]` is cited for scheme
attribution only without locally verified SCIS 2000 locators.

## Main definitions

* `Cslib.Crypto.PairingGroupFamily.WithinSOKEavControl` (original): finite-control concrete
  admissibility predicate for passive SOK eavesdroppers over `KeyExchange.encEavInput`.
* `Cslib.Crypto.PairingGroupFamily.dbdhToSOKEav` (original): inverse view map sending a Decision
  BDH distinguisher to a passive SOK eavesdropper.
* `Cslib.Crypto.PairingGroupFamily.sokZeroKeyTester` (original): uniform strict-PPT eavesdropper
  (`P.dbdhToSOKEav P.dbdhIdentityTest`) checking whether `masterPubZero = 0` and `key = 0`.

## Main results

* `Cslib.Crypto.PairingGroupFamily.isPPT_dbdhToSOKEav`,
  `Cslib.Crypto.PairingGroupFamily.exists_withinDBDHControl_sokEavToDBDH`,
  `Cslib.Crypto.PairingGroupFamily.exists_withinSOKEavControl_dbdhToSOKEav` (original): PPT
  preservation for `dbdhToSOKEav` and uniform `prepareControlProfile` resource lifts between
  `WithinSOKEavControl` and `WithinDBDHControl`.
* `Cslib.Crypto.PairingGroupFamily.sokKeyExchangeProb_controlWithin_of_dbdh` (original):
  self-contained finite-control passive SOK bound under `WithinDBDHControl` with `6 / 2 ^ n`
  sampling loss (overheads independent of `setup` and `εDBDH`).
* `Cslib.Crypto.PairingGroupFamily.eavSecure_of_withinSOKEavControl` (original): asymptotic
  recovery of `KeyExchange.EavSecureForTarget` from `WithinSOKEavControl` for any `protocol`
  and `idealKey`.
* `Cslib.Crypto.PairingGroupFamily.dbdh_controlWithin_of_sokKeyExchangeProb` (original): converse
  finite-control `WithinDBDHControl` transfer from `WithinSOKEavControl` SOK security (overheads
  independent of `setup` and `εSOK`).
* `Cslib.Crypto.PairingGroupFamily.exists_withinSOKEavControl_sokZeroKeyTester`,
  `Cslib.Crypto.PairingGroupFamily.expected_inv_order_le_sokKeyExchangeProb_advantage`,
  `Cslib.Crypto.PairingGroupFamily.not_sokKeyExchangeProb_controlWithin_lt`,
  `Cslib.Crypto.PairingGroupFamily.not_sokKeyExchangeProb_eavSecure_const` (original): concrete
  expected-inverse-order lower bound `(∑' d, setup n d * (P.G₀.order d)⁻¹).toNNReal ≤ 2 * adv +
  4 / 2 ^ n`, finite-control refutation below that threshold, and unconditional fixed-group
  `EavSecureForTarget` refutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.6.3.2 (Attack Game 15.8 & Definition 15.12,
  pp. 649–650) and Chapter 15 Exercises (Exercise 15.20, printed p. 679 / PDF p. 695).
* [R. Sakai, K. Ohgishi, M. Kasahara, *Cryptosystems Based on Pairing*,
  SCIS 2000][SakaiOhgishiKasahara2000].
-/

public section

namespace Cslib.Crypto.PairingGroupFamily

open KeyExchange Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (P : PairingGroupFamily)

/-! ### Section 1: Finite-control `WithinSOKEavControl` and two-way DBDH transfers -/

/-- Finite-control concrete admissibility predicate for passive SOK eavesdroppers over
`KeyExchange.encEavInput P.encSOKTranscript P.encSOKKey` (original). -/
abbrev WithinSOKEavControl (n : ℕ) (B : ControlProfile)
    (adversary : KeyExchange.Eavesdropper P.SOKTranscript P.SOKKey) : Prop :=
  WithinControlProfile (encEavInput P.encSOKTranscript P.encSOKKey) encBool n B fun input =>
    adversary input.1 input.2

/-- Inverse view map turning a Decision BDH distinguisher into a passive SOK eavesdropper by
unpacking `SOKTranscript` and `SOKKey` (original). -/
@[expose] def dbdhToSOKEav (distinguisher : P.DBDHDistinguisher) :
    Eavesdropper P.SOKTranscript P.SOKKey :=
  fun n view =>
    distinguisher n view.transcript.groupParameters view.transcript.masterPubZero
      view.transcript.masterPubOne view.transcript.aliceShare view.transcript.bobShare view.key

private def dbdhInputToSOKInput (x : P.DBDHInput) :
    ℕ × View P.SOKTranscript P.SOKKey :=
  (x.secParam,
    ⟨⟨x.groupParameters, x.leftZero, x.leftOne, x.rightZero, x.thirdOne⟩, x.candidateTarget⟩)

private def sokInputToDBDHInput (input : ℕ × View P.SOKTranscript P.SOKKey) :
    P.DBDHInput :=
  ⟨input.1, input.2.transcript.groupParameters, input.2.transcript.masterPubZero,
    input.2.transcript.masterPubOne, input.2.transcript.aliceShare,
    input.2.transcript.bobShare, input.2.key⟩

private theorem computableInPolyTime_dbdhInputToSOKInput :
    ComputableInPolyTime P.dbdhInputToSOKInput
      P.encDBDHInput (encEavInput P.encSOKTranscript P.encSOKKey) := by
  have hkey : ComputableInPolyTime
      (fun x : P.DBDHInput => P.encSOKKey
        ⟨x.groupParameters, x.leftZero, x.leftOne, x.rightZero, x.thirdOne⟩
        x.candidateTarget)
      P.encDBDHInput encBits :=
    P.computableInPolyTime_encSOKKey (by polytime)
  polytime [dbdhInputToSOKInput]

private theorem computableInPolyTime_sokInputToDBDHInput :
    ComputableInPolyTime P.sokInputToDBDHInput
      (encEavInput P.encSOKTranscript P.encSOKKey) P.encDBDHInput := by
  have hkey : ComputableInPolyTime
      (fun input : ℕ × View P.SOKTranscript P.SOKKey =>
        P.GT.encode input.2.transcript.groupParameters input.2.key)
      (encEavInput P.encSOKTranscript P.encSOKKey) encBits := by
    change ComputableInPolyTime
      (fun input : ℕ × View P.SOKTranscript P.SOKKey =>
        P.encSOKKey input.2.transcript input.2.key) _ _
    fun_prop
  polytime [sokInputToDBDHInput]

/-- `dbdhToSOKEav` preserves uniform strict PPT (original). -/
theorem isPPT_dbdhToSOKEav {distinguisher : P.DBDHDistinguisher}
    (hD : distinguisher.IsPPT) :
    (P.dbdhToSOKEav distinguisher).IsPPT P.encSOKTranscript P.encSOKKey :=
  IsPPTOn.preprocess hD P.computableInPolyTime_sokInputToDBDHInput

/-- Fixed `prepareControlProfile` resource lift from `WithinSOKEavControl` to
`WithinDBDHControl` for `P.sokEavToDBDH`: reduction overheads `(kGlue, sGlue, c, d)` are
independent of both the eavesdropper and the security parameter `n` (original). -/
theorem exists_withinDBDHControl_sokEavToDBDH :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Eavesdropper P.SOKTranscript P.SOKKey),
        P.WithinSOKEavControl n B adversary →
        P.WithinDBDHControl n (prepareControlProfile kGlue sGlue c d B)
          (P.sokEavToDBDH adversary) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprep⟩ :=
    exists_withinControlProfile_prepare P.computableInPolyTime_dbdhInputToSOKInput
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hadv => ?_⟩
  exact hprep n B (fun input => adversary input.1 input.2) hadv

/-- Fixed `prepareControlProfile` resource lift from `WithinDBDHControl` to
`WithinSOKEavControl` for `P.dbdhToSOKEav` (original). -/
theorem exists_withinSOKEavControl_dbdhToSOKEav :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (distinguisher : P.DBDHDistinguisher),
        P.WithinDBDHControl n B distinguisher →
        P.WithinSOKEavControl n (prepareControlProfile kGlue sGlue c d B)
          (P.dbdhToSOKEav distinguisher) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprep⟩ :=
    exists_withinControlProfile_prepare P.computableInPolyTime_sokInputToDBDHInput
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B distinguisher hdist => ?_⟩
  exact hprep n B _ hdist

/-- **Self-contained concrete finite-control passive SOK transfer under `WithinDBDHControl`**
(original; unregistered single-session, identity-free passive step after [BonehShoup2023],
Exercise 15.20, not the cited adaptive ID-NIKE endpoint, tracking `#5739` and `#4894`):
for fixed overheads `(kGlue, sGlue, c, d)` independent of `setup` and `εDBDH`, any
`WithinDBDHControl` bound `εDBDH` yields a `WithinSOKEavControl` bound for
`P.sokKeyExchangeProb setup` with `6 / 2 ^ n` sampling loss. -/
theorem sokKeyExchangeProb_controlWithin_of_dbdh :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {setup : ℕ → PMF P.G₀.Desc} {εDBDH : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (P.dbdhRealGame setup) (P.dbdhRandomGame setup)
          (WithinDBDHControl P) εDBDH →
        Game.IndistinguishableWithin
          (P.sokKeyExchangeProb setup).realGame
          ((P.sokKeyExchangeProb setup).idealGame fun _ => P.sokIdealKey)
          (WithinSOKEavControl P)
          (fun n B => εDBDH n (prepareControlProfile kGlue sGlue c d B) + 6 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ := P.exists_withinDBDHControl_sokEavToDBDH
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun hDBDH n B adversary hadv => ?_⟩
  exact (P.advantage_eavGame_sokKeyExchangeProb_le _ adversary n).trans
    (add_le_add (hDBDH n _ _ (hctrl n B adversary hadv)) le_rfl)

/-- **Asymptotic recovery of passive `KeyExchange.EavSecureForTarget`** for an arbitrary protocol
`protocol` and ideal key `idealKey` from any `WithinSOKEavControl` bound negligible on
polynomially bounded step profiles (original). -/
theorem eavSecure_of_withinSOKEavControl {P : PairingGroupFamily}
    {protocol : KeyExchange P.SOKTranscript P.SOKKey}
    {idealKey : ℕ → (tr : P.SOKTranscript) → PMF (P.SOKKey tr)}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      protocol.realGame (protocol.idealGame idealKey) (WithinSOKEavControl P) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    protocol.EavSecureForTarget P.encSOKTranscript P.encSOKKey idealKey := by
  intro adversary hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hB) fun n => hsec n B adversary (hw n)

/-- **Converse concrete finite-control transfer** (original): for fixed overheads
`(kGlue, sGlue, c, d)` independent of `setup` and `εSOK`, any `WithinSOKEavControl` eavesdropper
bound for `P.sokKeyExchangeProb setup` implies a `WithinDBDHControl` bound with `6 / 2 ^ n`
sampling loss. -/
theorem dbdh_controlWithin_of_sokKeyExchangeProb :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {setup : ℕ → PMF P.G₀.Desc} {εSOK : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (P.sokKeyExchangeProb setup).realGame
          ((P.sokKeyExchangeProb setup).idealGame fun _ => P.sokIdealKey)
          (WithinSOKEavControl P) εSOK →
        Game.IndistinguishableWithin
          (P.dbdhRealGame setup) (P.dbdhRandomGame setup)
          (WithinDBDHControl P)
          (fun n B => εSOK n (prepareControlProfile kGlue sGlue c d B) + 6 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ := P.exists_withinSOKEavControl_dbdhToSOKEav
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {setup _} hSOK n B distinguisher hdist => ?_⟩
  have hreal : Game.advantage
      ((P.sokKeyExchangeProb setup).realGame (P.dbdhToSOKEav distinguisher) n)
      (P.dbdhRealGame setup distinguisher n) ≤ 3 / 2 ^ n := by
    rw [show P.dbdhRealGame setup distinguisher n =
        (P.sokKeyExchange setup).realGame (P.dbdhToSOKEav distinguisher) n from
      (P.realGame_sokKeyExchange setup (P.dbdhToSOKEav distinguisher) n).symm]
    simpa only [KeyExchange.realGame, Game.withSetup, KeyExchange.realView, pmf_norm] using
      P.advantage_bind_sokKeyExchangeProb_le setup n
        (fun outcome => ProbComp.eval
          (P.dbdhToSOKEav distinguisher n ⟨outcome.transcript, outcome.aliceKey⟩))
  have hideal : Game.advantage
      ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey)
        (P.dbdhToSOKEav distinguisher) n)
      (P.dbdhRandomGame setup distinguisher n) ≤ 3 / 2 ^ n := by
    rw [show P.dbdhRandomGame setup distinguisher n =
        (P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey)
          (P.dbdhToSOKEav distinguisher) n from
      (P.idealGame_sokKeyExchange setup (P.dbdhToSOKEav distinguisher) n).symm]
    simpa only [KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView, pmf_norm] using
      P.advantage_bind_sokKeyExchangeProb_le setup n
        (fun outcome => (P.sokIdealKey outcome.transcript).bind fun key =>
          ProbComp.eval (P.dbdhToSOKEav distinguisher n ⟨outcome.transcript, key⟩))
  game_trans using [hreal, hSOK n _ _ (hctrl n B distinguisher hdist), hideal]

/-! ### Section 2: Concrete expected-order lower bound and non-vacuity refutations -/

/-- Uniform strict-PPT eavesdropper testing whether `masterPubZero = 0` and `key = 0` (original),
defined via `P.dbdhToSOKEav P.dbdhIdentityTest`. -/
@[expose] def sokZeroKeyTester : Eavesdropper P.SOKTranscript P.SOKKey :=
  P.dbdhToSOKEav P.dbdhIdentityTest

/-- Finite-control admissibility witness for `sokZeroKeyTester` across all `n` (original). -/
theorem exists_withinSOKEavControl_sokZeroKeyTester :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, P.WithinSOKEavControl n B P.sokZeroKeyTester :=
  exists_withinControlProfile_of_isPPTOn (P.isPPT_dbdhToSOKEav P.isPPT_dbdhIdentityTest)

private theorem sokZeroKeyTester_real_close (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) :
    Game.advantage ((P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n)
      ((P.sokKeyExchange setup).realGame P.sokZeroKeyTester n) ≤ 1 / 2 ^ n := by
  have hcond {q : ℕ} (a b c : ZMod q) :
      (decide (a = 0) && decide (a * b * c = 0)) = decide (a = 0) := by
    by_cases ha : a = 0 <;> simp [ha]
  have hprob : (P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n =
      (setup n).bind fun d => (ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
        PMF.pure (decide ((a : ZMod (P.G₀.order d)) = 0)) := by
    simp only [KeyExchange.realGame, Game.withSetup, sokKeyExchangeProb, KeyExchange.realView,
      sokExecutionProb, sokZeroKeyTester, dbdhToSOKEav, dbdhIdentityTest, pmf_norm, smul_smul,
      P.pair_smul_generator_smul_generator, smul_eq_zero, P.G₀.generator_ne_zero,
      P.GT.generator_ne_zero, or_false, hcond, PMF.bind_const]
  have hideal : (P.sokKeyExchange setup).realGame P.sokZeroKeyTester n =
      (setup n).bind fun d => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        PMF.pure (decide (α = 0)) := by
    simp only [KeyExchange.realGame, Game.withSetup, sokKeyExchange, KeyExchange.realView,
      sokExecution, sokZeroKeyTester, dbdhToSOKEav, dbdhIdentityTest, pmf_norm, smul_smul,
      P.pair_smul_generator_smul_generator, smul_eq_zero, P.G₀.generator_ne_zero,
      P.GT.generator_ne_zero, or_false, hcond, PMF.bind_const]
  rw [hprob, hideal]
  exact Game.advantage_bind_le (setup n) _ _ fun d =>
    P.G₀.advantage_bind_sampleExp_le n d fun α => PMF.pure (decide (α = 0))

private theorem sokZeroKeyTester_ideal_close (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) :
    Game.advantage
      ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey) P.sokZeroKeyTester n)
      ((P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey) P.sokZeroKeyTester n) ≤
      1 / 2 ^ n := by
  have hprob : (P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey)
      P.sokZeroKeyTester n =
      (setup n).bind fun d => (ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
          PMF.pure (decide ((a : ZMod (P.G₀.order d)) = 0) && decide (δ = 0)) := by
    simp only [KeyExchange.idealGame, Game.withSetup, sokKeyExchangeProb, KeyExchange.idealView,
      sokExecutionProb, sokIdealKey, sokZeroKeyTester, dbdhToSOKEav, dbdhIdentityTest, pmf_norm,
      smul_eq_zero, P.G₀.generator_ne_zero, P.GT.generator_ne_zero, or_false]
    refine PMF.bind_congr_on_support _ _ _ fun d _ => PMF.bind_congr_on_support _ _ _ fun a _ =>
      (PMF.bind_congr_on_support _ _ _ fun _ _ => (PMF.bind_congr_on_support _ _ _ fun _ _ => by
        congr!).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  have hideal : (P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey)
      P.sokZeroKeyTester n =
      (setup n).bind fun d => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
          PMF.pure (decide (α = 0) && decide (δ = 0)) := by
    simp only [KeyExchange.idealGame, Game.withSetup, sokKeyExchange, KeyExchange.idealView,
      sokExecution, sokIdealKey, sokZeroKeyTester, dbdhToSOKEav, dbdhIdentityTest, pmf_norm,
      smul_eq_zero, P.G₀.generator_ne_zero, P.GT.generator_ne_zero, or_false]
    refine PMF.bind_congr_on_support _ _ _ fun d _ => PMF.bind_congr_on_support _ _ _ fun α _ =>
      (PMF.bind_congr_on_support _ _ _ fun _ _ => (PMF.bind_congr_on_support _ _ _ fun _ _ => by
        congr!).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  rw [hprob, hideal]; exact Game.advantage_bind_le (setup n) _ _ fun d =>
    P.G₀.advantage_bind_sampleExp_le n d fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
        PMF.pure (decide (α = 0) && decide (δ = 0))

/-- **Concrete expected inverse group-order lower bound** (original): over any setup distribution
`setup`, `(∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal` is bounded by twice
`sokZeroKeyTester`'s distinguishing advantage against `P.sokKeyExchangeProb setup` plus
`4 / 2 ^ n`. -/
theorem expected_inv_order_le_sokKeyExchangeProb_advantage (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) :
    (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.advantage
          ((P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n)
          ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey) P.sokZeroKeyTester n) +
        4 / 2 ^ n := by
  have hideal := P.expected_inv_order_le_two_mul_advantage_dbdh setup n
  have htest : P.sokEavToDBDH P.sokZeroKeyTester = P.dbdhIdentityTest := rfl
  rw [← htest, ← P.realGame_sokKeyExchange setup P.sokZeroKeyTester n,
    ← P.idealGame_sokKeyExchange setup P.sokZeroKeyTester n] at hideal
  have hadv : Game.advantage ((P.sokKeyExchange setup).realGame P.sokZeroKeyTester n)
        ((P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey) P.sokZeroKeyTester n) ≤
      Game.advantage ((P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n)
        ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey)
          P.sokZeroKeyTester n) + 2 / 2 ^ n := by
    game_trans using
      [P.sokZeroKeyTester_real_close setup n, le_rfl, P.sokZeroKeyTester_ideal_close setup n]
  exact hideal.trans ((mul_le_mul_of_nonneg_left hadv zero_le_two).trans (by ring_nf; rfl))

/-- **Concrete finite-control refutation** (original): at any `(n₀, B₀)` where `sokZeroKeyTester`
is `WithinSOKEavControl`-admissible, no `Game.IndistinguishableWithin` bound `ε` satisfying
`2 * ε n₀ B₀ + 4 / 2 ^ n₀ < (∑' d, setup n₀ d * (P.G₀.order d)⁻¹).toNNReal` can hold. -/
theorem not_sokKeyExchangeProb_controlWithin_lt (setup : ℕ → PMF P.G₀.Desc)
    {n₀ : ℕ} {B₀ : ControlProfile} {ε : ℕ → ControlProfile → ℝ≥0}
    (hw : P.WithinSOKEavControl n₀ B₀ P.sokZeroKeyTester)
    (hlt : 2 * ε n₀ B₀ + 4 / 2 ^ n₀ <
      (∑' d, setup n₀ d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal) :
    ¬ Game.IndistinguishableWithin
      (P.sokKeyExchangeProb setup).realGame
      ((P.sokKeyExchangeProb setup).idealGame fun _ => P.sokIdealKey)
      (WithinSOKEavControl P) ε := by
  have hlt_mul : 2 * ε n₀ B₀ < 2 * Game.advantage
      ((P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n₀)
      ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey) P.sokZeroKeyTester n₀) :=
    (add_lt_add_iff_right _).mp
      (hlt.trans_le (P.expected_inv_order_le_sokKeyExchangeProb_advantage setup n₀))
  exact Game.IndistinguishableWithin.not_of_lt n₀ B₀ P.sokZeroKeyTester hw
    (lt_of_mul_lt_mul_left hlt_mul zero_le_two)

/-- **Unconditional fixed-group asymptotic refutation** (original): over any fixed pairing group
`d`, the fair-coin SOK protocol `P.sokKeyExchangeProb fun _ => PMF.pure d` fails
`KeyExchange.EavSecureForTarget` because `sokZeroKeyTester` achieves non-negligible distinguishing
advantage. -/
theorem not_sokKeyExchangeProb_eavSecure_const (d : P.G₀.Desc) :
    ¬ (P.sokKeyExchangeProb fun _ => PMF.pure d).EavSecureForTarget
        P.encSOKTranscript P.encSOKKey fun _ => P.sokIdealKey := by
  intro hsec
  have hneg := hsec P.sokZeroKeyTester (P.isPPT_dbdhToSOKEav P.isPPT_dbdhIdentityTest)
  have hsum : (∑' d', (PMF.pure d) d' * (P.G₀.order d' : ℝ≥0∞)⁻¹).toNNReal =
      (P.G₀.order d : ℝ≥0)⁻¹ := by
    simp [PMF.pure_apply]
  have hgap : ∀ n : ℕ, (P.G₀.order d : ℝ≥0)⁻¹ ≤
      2 * Game.advantage
          ((P.sokKeyExchangeProb fun _ => PMF.pure d).realGame P.sokZeroKeyTester n)
          ((P.sokKeyExchangeProb fun _ => PMF.pure d).idealGame
            (fun _ => P.sokIdealKey) P.sokZeroKeyTester n) + 4 / 2 ^ n := fun n =>
    hsum ▸ P.expected_inv_order_le_sokKeyExchangeProb_advantage (fun _ => PMF.pure d) n
  have hconst := negligible_of_le ((hneg.const_mul 2).add (negligible_const_div_two_pow 4)) hgap
  exact not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) hconst

end Cslib.Crypto.PairingGroupFamily
