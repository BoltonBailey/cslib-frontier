/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.BonehBoyenIBE
public import CslibFrontier.Crypto.Computational.Pairing.ControlConcrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Efficiency
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete query-cap bounds, finite-control recovery, and refutations for `BB₁`

Packages the Boneh–Boyen `BB₁` selective-ID Decision BDH reduction of
`CslibFrontier.Crypto.Computational.BonehBoyenIBE.Security` and
`CslibFrontier.Crypto.Computational.BonehBoyenIBE.Efficiency` into pointwise query-cap and
oracle-clock advantage inequalities, finite-control Decision BDH certificates and asymptotic
recovery, and `0`-query sharpness/refutation witnesses ([BonehBoyen2004], [BonehShoup2023]):

## Scope and honest caveats

* This module is an **unregistered development step** after `[BonehBoyen2004]` (the primary
  EUROCRYPT 2004 PDF was not inspected locally, so no internal section or theorem locators are
  asserted; full adaptive/symmetric-pairing verification and theorem-level source registration
  remain tracked in `#5739`).
* `advantage_bb1WordIBE_le_of_computesOracleInTimeAndQueriesOn` and
  `advantage_bb1WordIBE_le_of_computesOracleInTimeOn` are pointwise advantage inequalities tracking
  the exact `sampleExp` slack `bb1ConcreteSlack`; they do not compute a concrete `ControlProfile`
  overhead map for `bb1SelectiveToDBDH` from adversary stage resources (`#4088`, `#5285`).
* `exists_withinDBDHControl_bb1SelectiveToDBDH` unpacks asymptotic `isPPT_bb1SelectiveToDBDH`
  existentially rather than deriving an explicit finite-control overhead map from adversary stage
  resources.

## Main additions

* **Explicit stage input-length envelopes and query-cap advantage inequalities**:
  `bb1ChooseInputLen`, `bb1GuessInputLen`, and
  `bb1ConcreteSlack q₁ q₂ n = (10 + 4 * (q₁ + q₂)) / 2 ^ n`, lifting explicit query caps
  (`advantage_bb1WordIBE_le_of_queryBounds`), stage-1 `ComputesOracleInTimeAndQueriesOn` plus a
  fixed-`n` stage-2 query bound (`advantage_bb1WordIBE_le_of_computesOracleInTimeAndQueriesOn`),
  and native `ComputesOracleInTimeOn` clocks (`advantage_bb1WordIBE_le_of_computesOracleInTimeOn`)
  with zero duplicated hybrid proofs.
* **Finite-control DBDH extraction & asymptotic recovery**: existential finite-control extraction
  `exists_withinDBDHControl_bb1SelectiveToDBDH` from `isPPT_bb1SelectiveToDBDH`, and asymptotic
  recovery `ibeSelectiveOn_bb1WordIBE_of_controlWithin` via `PairingGroupFamily.WithinDBDHControl`
  and `PairingGroupFamily.dbdh_of_controlWithin`
  (`CslibFrontier.Crypto.Computational.Pairing.ControlConcrete`).
* **Non-vacuous `< 1` slack regimes and `0`-query sharpness/refutation witnesses**: explicit `< 1`
  error regimes (`bb1ConcreteSlack_lt_one`) and a `0`-query uniform strict-PPT selective adversary
  `bb1ZeroQueryDLogAdversary` achieving exact advantage `1` whenever `G₁` generator exponents are
  efficiently decodable (`advantage_bb1ZeroQueryDLogAdversary_eq_one`), refuting concrete selective
  `Game.IndistinguishableWithin` below `1`
  (`not_bb1WordIBE_indistinguishableWithin_of_zeroQueryDLog`) and refuting
  `Encryption.IBESelectiveOn` (`not_ibeSelectiveOn_bb1WordIBE_of_zeroQueryDLog`).

## Main definitions

* `Cslib.Crypto.BonehBoyenIBE.bb1ConcreteSlack`: concrete `sampleExp` sampling slack
  `((10 + 4 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n`.
* `Cslib.Crypto.BonehBoyenIBE.bb1ChooseInputLen`,
  `Cslib.Crypto.BonehBoyenIBE.bb1GuessInputLen`: explicit encoded input-length envelopes for the
  adversary's `choose` and `guess` stages inside `bb1SelectiveToDBDH`.
* `Cslib.Crypto.BonehBoyenIBE.bb1ZeroQueryDLogAdversary`: `0`-query uniform strict-PPT selective
  adversary exploiting efficiently decodable `G₁` generator exponents.

## Main results

* `Cslib.Crypto.BonehBoyenIBE.advantage_bb1WordIBE_le_of_computesOracleInTimeAndQueriesOn`,
  `Cslib.Crypto.BonehBoyenIBE.advantage_bb1WordIBE_le_of_computesOracleInTimeOn`: pointwise
  selective-to-DBDH advantage inequalities from native oracle time/query clocks.
* `Cslib.Crypto.BonehBoyenIBE.exists_withinDBDHControl_bb1SelectiveToDBDH`: existential
  `PairingGroupFamily.WithinDBDHControl` extraction unpacking `isPPT_bb1SelectiveToDBDH`.
* `Cslib.Crypto.BonehBoyenIBE.ibeSelectiveOn_bb1WordIBE_of_controlWithin`: asymptotic recovery of
  `Encryption.IBESelectiveOn` from concrete finite-control `WithinDBDHControl` bounds.
* `Cslib.Crypto.BonehBoyenIBE.advantage_bb1ZeroQueryDLogAdversary_eq_one`,
  `Cslib.Crypto.BonehBoyenIBE.not_bb1WordIBE_indistinguishableWithin_of_zeroQueryDLog`,
  `Cslib.Crypto.BonehBoyenIBE.not_ibeSelectiveOn_bb1WordIBE_of_zeroQueryDLog`: `0`-query
  sharpness and refutation witnesses.

## References

* [D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004][BonehBoyen2004].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 3.11 (p. 82), 15.6.1–15.6.2 (pp. 645–647), and
  15.6.3.2 (pp. 649–650).
-/

public section

namespace Cslib.Crypto.BonehBoyenIBE

open Cslib Cslib.Crypto Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete slack, stage input-length envelopes, and query-cap bounds -/

/-- Concrete `sampleExp` sampling slack for `bb1WordIBE` at security parameter `n` with stage query
caps `(q₁, q₂)`: `2 * (5 + 2 * (q₁ + q₂)) / 2 ^ n = (10 + 4 * (q₁ + q₂)) / 2 ^ n`. -/
@[expose] noncomputable def bb1ConcreteSlack (q₁ q₂ n : ℕ) : ℝ≥0 :=
  ((10 + 4 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n

private theorem two_mul_bb1HalfSlack_eq (q₁ q₂ n : ℕ) :
    (((5 + 2 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n + ((5 + 2 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n) =
      bb1ConcreteSlack q₁ q₂ n := by
  simp only [bb1ConcreteSlack]
  push_cast
  ring

/-- Concrete `< 1` regime criterion for `bb1ConcreteSlack`. -/
theorem bb1ConcreteSlack_lt_one {q₁ q₂ n : ℕ} (h : 10 + 4 * (q₁ + q₂) < 2 ^ n) :
    bb1ConcreteSlack q₁ q₂ n < 1 := by
  unfold bb1ConcreteSlack
  rw [div_lt_one (by positivity)]
  exact_mod_cast h

/-- Encoded input-length envelope passed to `A.choose` in `bb1WordIBE` / `bb1SelectiveToDBDH`
given target state length `≤ LT`, group-parameter encoding length `≤ LD`, `G₁` encoding length
`≤ LE₁`, and `G_T` encoding length `≤ LET`. -/
@[expose] def bb1ChooseInputLen (n LT LD LE₁ LET : ℕ) : ℕ :=
  2 * n + 1 + (2 * LT + 1 + (2 * LD + 1 + (2 * LE₁ + 1 + (2 * LE₁ + 1 + LET))))

/-- Encoded input-length envelope passed to `A.guess` given saved state length `≤ LO`, `G₁`
encoding length `≤ LE₁`, and `G_T` encoding length `≤ LET`. -/
@[expose] def bb1GuessInputLen (n LO LE₁ LET : ℕ) : ℕ :=
  2 * n + 1 + (2 * LO + 1 + (2 * LE₁ + 1 + (2 * LE₁ + 1 + LET)))

private theorem length_chooseInput_le (P : PairingGroupFamily) (n : ℕ) {LT LD LE₁ LET : ℕ}
    {d : P.G₀.Desc} {st : List Bool} {u₁ h₁ : P.G₁.Carrier d} {T : P.GT.Carrier d}
    (hst : st.length ≤ LT) (hd : (P.G₀.encDesc d).length ≤ LD)
    (hu : (P.G₁.encode d u₁).length ≤ LE₁) (hh : (P.G₁.encode d h₁).length ≤ LE₁)
    (hT : (P.GT.encode d T).length ≤ LET) :
    (encProd encUnary (encProd encBits encBits)
      (n, st, encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁, P.GT.encode d T))).length ≤
      bb1ChooseInputLen n LT LD LE₁ LET := by
  dsimp only [bb1ChooseInputLen, encBB1MPK]
  enc_len

private theorem length_guessInput_le (P : PairingGroupFamily) (n : ℕ) {LO LE₁ LET : ℕ}
    {d : P.G₀.Desc} {st : List Bool} {c₀ c₁ : P.G₁.Carrier d} {c₂ : P.GT.Carrier d}
    (hst : st.length ≤ LO) (hc₀ : (P.G₁.encode d c₀).length ≤ LE₁)
    (hc₁ : (P.G₁.encode d c₁).length ≤ LE₁) (hc₂ : (P.GT.encode d c₂).length ≤ LET) :
    (Encryption.encGuessInput
      (n, st, encBB1CT (P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂))).length ≤
      bb1GuessInputLen n LO LE₁ LET := by
  dsimp only [bb1GuessInputLen, Encryption.encGuessInput, encBB1CT]
  enc_len

/-- **Pointwise selective-to-Decision-BDH advantage inequality from stage-1
`ComputesOracleInTimeAndQueriesOn` and a stage-2 oracle query cap**: tracks the exact
`stepEnvelope`-bounded stage query counts `(Q₁, Q₂)` induced by `bb1ChooseInputLen` and
`bb1GuessInputLen` without existential schedule unpacking or a redundant halting certificate on
`A.guess`. -/
theorem advantage_bb1WordIBE_le_of_computesOracleInTimeAndQueriesOn
    (P : BiDecodablePairingGroupFamily) {gen : ℕ → ProbComp P.G₀.Desc}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (n : ℕ)
    {LT LD LE₁ LET : ℕ} {t₁ q₁ q₂ : ℕ → ℕ}
    (hTarget : ∀ t ∈ (ProbComp.eval (A.target n)).support, t.2.length ≤ LT)
    (hGroup : ∀ d ∈ (ProbComp.eval (gen n)).support,
      (P.G₀.encDesc d).length ≤ LD ∧
        (∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ LE₁) ∧
        (∀ x : P.GT.Carrier d, (P.GT.encode d x).length ≤ LET))
    (hChoose : ComputesOracleInTimeAndQueriesOn (encProd encUnary (encProd encBits encBits))
      (Encryption.encChoiceOut encBits)
      (fun x => t₁ (encProd encUnary (encProd encBits encBits) x).length)
      (fun x => q₁ (encProd encUnary (encProd encBits encBits) x).length)
      (fun ⟨k, st, mpk⟩ => A.choose k st mpk))
    (hGuess : ∀ st ct,
      (A.guess n st ct).IsQueryBounded (q₂ (Encryption.encGuessInput (n, st, ct)).length)) :
    let I₁ := bb1ChooseInputLen n LT LD LE₁ LET
    let Q₁ := stepEnvelope q₁ I₁
    let LO := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope q₂ (bb1GuessInputLen n LO LE₁ LET)
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P.toPairingGroupFamily isElemT)
        (bb1WordIBE P gen) A.toAdaptive.toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P.toPairingGroupFamily isElemT)
        (bb1WordIBE P gen) A.toAdaptive.toPrivate true n)) ≤
      Game.advantage
          (P.toPairingGroupFamily.dbdhRealGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A false) n)
          (P.toPairingGroupFamily.dbdhRandomGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A false) n) +
        Game.advantage
          (P.toPairingGroupFamily.dbdhRealGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A true) n)
          (P.toPairingGroupFamily.dbdhRandomGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A true) n) +
        bb1ConcreteSlack Q₁ Q₂ n := by
  intro I₁ Q₁ LO Q₂
  have hbound := advantage_bb1WordIBE_le_of_queryBounds P hTsound A n Q₁ Q₂
    (fun d hd t ht u₁ h₁ T => by
      obtain ⟨hdLen, hE₁, hET⟩ := hGroup d hd
      have hlen := length_chooseInput_le P.toPairingGroupFamily n (hTarget t ht) hdLen (hE₁ u₁)
        (hE₁ h₁) (hET T)
      exact (hChoose.2 (n, t.2, encBB1MPK P.toPairingGroupFamily (d, P.G₁.encode d u₁,
        P.G₁.encode d h₁, P.GT.encode d T))).mono (le_stepEnvelope q₁ hlen))
    (fun d hd t ht u₁ h₁ T O out₁ hout _ _ c₀ c₁ c₂ => by
      obtain ⟨hdLen, hE₁, hET⟩ := hGroup d hd
      have hlen₁ := length_chooseInput_le P.toPairingGroupFamily n (hTarget t ht) hdLen (hE₁ u₁)
        (hE₁ h₁) (hET T)
      have houtLen : (Encryption.encChoiceOut encBits out₁.1).length ≤
          t₁ (encProd encUnary (encProd encBits encBits) (n, t.2,
            encBB1MPK P.toPairingGroupFamily (d, P.G₁.encode d u₁, P.G₁.encode d h₁,
              P.GT.encode d T))).length :=
        hChoose.1.length_le _ O [] out₁.2 (by simpa using hout)
      have hstLen : out₁.1.state.length ≤ LO :=
        (Encryption.encChoiceOut_state_length_le encBits out₁.1).trans
          (houtLen.trans (le_stepEnvelope t₁ hlen₁))
      have hlen₂ := length_guessInput_le P.toPairingGroupFamily n hstLen (hE₁ c₀) (hE₁ c₁)
        (hET c₂)
      exact (hGuess out₁.1.state
        (encBB1CT (P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂))).mono
        (le_stepEnvelope q₂ hlen₂))
  rwa [two_mul_bb1HalfSlack_eq] at hbound

/-- **Pointwise selective-to-Decision-BDH advantage inequality from native `ComputesOracleInTimeOn`
clocks alone**: derives the stage query caps directly from `ComputesOracleInTimeOn.isQueryBounded`
and `ComputesInTimeOn.length_le`. -/
theorem advantage_bb1WordIBE_le_of_computesOracleInTimeOn
    (P : BiDecodablePairingGroupFamily) {gen : ℕ → ProbComp P.G₀.Desc}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (n : ℕ)
    {LD LE₁ LET : ℕ} {tTarget t₁ t₂ : ℕ → ℕ}
    (hTarget : ComputesInTimeOn encUnary (encProd encBits encBits)
      (fun k => tTarget (encUnary k).length) A.target)
    (hGroup : ∀ d ∈ (ProbComp.eval (gen n)).support,
      (P.G₀.encDesc d).length ≤ LD ∧
        (∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ LE₁) ∧
        (∀ x : P.GT.Carrier d, (P.GT.encode d x).length ≤ LET))
    (hChoose : ComputesOracleInTimeOn (encProd encUnary (encProd encBits encBits))
      (Encryption.encChoiceOut encBits)
      (fun x => t₁ (encProd encUnary (encProd encBits encBits) x).length)
      (fun ⟨k, st, mpk⟩ => A.choose k st mpk))
    (hGuess : ComputesOracleInTimeOn Encryption.encGuessInput encBool
      (fun x => t₂ (Encryption.encGuessInput x).length)
      (fun ⟨k, st, ct⟩ => A.guess k st ct)) :
    let I₁ := bb1ChooseInputLen n (tTarget n) LD LE₁ LET
    let Q₁ := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope t₂ (bb1GuessInputLen n Q₁ LE₁ LET)
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P.toPairingGroupFamily isElemT)
        (bb1WordIBE P gen) A.toAdaptive.toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P.toPairingGroupFamily isElemT)
        (bb1WordIBE P gen) A.toAdaptive.toPrivate true n)) ≤
      Game.advantage
          (P.toPairingGroupFamily.dbdhRealGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A false) n)
          (P.toPairingGroupFamily.dbdhRandomGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A false) n) +
        Game.advantage
          (P.toPairingGroupFamily.dbdhRealGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A true) n)
          (P.toPairingGroupFamily.dbdhRandomGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A true) n) +
        bb1ConcreteSlack Q₁ Q₂ n := by
  refine advantage_bb1WordIBE_le_of_computesOracleInTimeAndQueriesOn P hTsound A n
    (fun t ht => ?_) hGroup ⟨hChoose, fun _ => hChoose.isQueryBounded _⟩
    (fun st ct => hGuess.isQueryBounded (n, st, ct))
  have hlen := hTarget.length_le n ht
  simp only [encUnary_apply, List.length_replicate] at hlen
  enc_len at hlen ⊢

/-! ### Finite-control DBDH extraction and asymptotic recovery -/

/-- Existential finite-control `WithinDBDHControl` extraction unpacking asymptotic
`isPPT_bb1SelectiveToDBDH` for a uniform strict-PPT adversary `A` and polynomial-time `isElemT`
(yielding some polynomially bounded `ControlProfile` for both `bit ∈ {false, true}`, rather than an
explicit concrete overhead map from adversary stage resources). -/
theorem exists_withinDBDHControl_bb1SelectiveToDBDH
    (P : PairingGroupFamily) {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n bit, PairingGroupFamily.WithinDBDHControl P n B (bb1SelectiveToDBDH P isElemT A bit) := by
  obtain ⟨b₀, hb₀, hw₀⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_bb1SelectiveToDBDH P hT hA false)
  obtain ⟨b₁, hb₁, hw₁⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_bb1SelectiveToDBDH P hT hA true)
  let B : ControlProfile :=
    ⟨max b₀.tapes b₁.tapes, max b₀.states b₁.states, fun m => b₀.profile m + b₁.profile m⟩
  refine ⟨B, hb₀.add hb₁, fun n bit => ?_⟩
  cases bit
  · exact (hw₀ n).mono (le_max_left _ _) (le_max_left _ _) fun _ => Nat.le_add_right _ _
  · exact (hw₁ n).mono (le_max_right _ _) (le_max_right _ _) fun _ => Nat.le_add_left _ _

/-- **Asymptotic recovery from concrete finite-control DBDH**: whenever concrete DBDH advantage
against `PairingGroupFamily.WithinDBDHControl P` is negligible along every polynomially bounded
`ControlProfile`, `PairingGroupFamily.dbdh_of_controlWithin` together with
`ibeSelectiveOn_bb1WordIBE` recovers `Encryption.IBESelectiveOn`. -/
theorem ibeSelectiveOn_bb1WordIBE_of_controlWithin
    (P : BiDecodablePairingGroupFamily) {gen : ℕ → ProbComp P.G₀.Desc}
    (hgen : IsPPTOn encUnary P.G₀.encDesc gen)
    {εDBDH : ℕ → ControlProfile → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin
      (P.toPairingGroupFamily.dbdhRealGame fun n => ProbComp.eval (gen n))
      (P.toPairingGroupFamily.dbdhRandomGame fun n => ProbComp.eval (gen n))
      (PairingGroupFamily.WithinDBDHControl P.toPairingGroupFamily) εDBDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εDBDH n B)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d)) :
    Encryption.IBESelectiveOn (bb1Valid P.toPairingGroupFamily isElemT) encBits
      (bb1WordIBE P gen) :=
  ibeSelectiveOn_bb1WordIBE P hgen (PairingGroupFamily.dbdh_of_controlWithin hDBDH hneg) hT hTsound

/-! ### `0`-query uniform strict-PPT sharpness and refutation witnesses -/

/-- A `0`-query selective adversary exploiting any deterministic `G₁`-exponent extractor
`decodeG1Exp` and MPK word decoder `decodeMPK`: it targets `encNat 0`, saves `mpk` in its state,
chooses `(m₀ d, m₁ d)`, extracts `(d, _, _, T)` and `(c₀, _, c₂)`, computes
`P.GT.add (d, P.GT.smul (d, decodeG1Exp (d, c₀), T), m₁ d)`, and outputs `c₂ == expected`. -/
@[expose] def bb1ZeroQueryDLogAdversary (P : PairingGroupFamily)
    (decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool)
    (m₀ m₁ : P.G₀.Desc → List Bool)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) :
    Encryption.SelectiveIBEAdversaryOf (List Bool) where
  target _ := pure (encNat 0, [])
  choose _ _ mpk :=
    let d := (decodeMPK mpk).1
    pure ⟨⟨m₀ d, m₁ d⟩, mpk⟩
  guess _ mpk ct :=
    let (d, _, _, T) := decodeMPK mpk
    let (c₀, _, c₂) := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode ct
    let expected := P.GT.add (d, P.GT.smul (d, decodeG1Exp (d, c₀), T), m₁ d)
    pure (c₂ == expected)

/-- `bb1ZeroQueryDLogAdversary` makes `0` key-oracle queries in both stages. -/
theorem isQueryBounded_bb1ZeroQueryDLogAdversary (P : PairingGroupFamily)
    (decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool)
    (m₀ m₁ : P.G₀.Desc → List Bool) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ)
    (n : ℕ) (st mpk ct : List Bool) :
    ((bb1ZeroQueryDLogAdversary P decodeMPK m₀ m₁ decodeG1Exp).choose n st mpk).IsQueryBounded 0 ∧
      ((bb1ZeroQueryDLogAdversary P decodeMPK m₀ m₁ decodeG1Exp).guess n st ct).IsQueryBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- `bb1ZeroQueryDLogAdversary` is uniform strict (oracle) PPT whenever `decodeMPK`, `m₀`, `m₁`,
and `decodeG1Exp` are computable in polynomial time. -/
theorem isPPT_bb1ZeroQueryDLogAdversary (P : PairingGroupFamily)
    {decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool}
    {m₀ m₁ : P.G₀.Desc → List Bool} {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hMPK : ComputableInPolyTime decodeMPK encBits
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
    (hm₀ : ComputableInPolyTime m₀ P.G₀.encDesc encBits)
    (hm₁ : ComputableInPolyTime m₁ P.G₀.encDesc encBits)
    (hExp : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (bb1ZeroQueryDLogAdversary P decodeMPK m₀ m₁ decodeG1Exp).IsPPT encBits where
  target := by realize_ppt [bb1ZeroQueryDLogAdversary]
  choose :=
    let hmpk : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => (decodeMPK x.2.2).1)
        (encProd encUnary (encProd encBits encBits)) P.G₀.encDesc :=
      (hMPK.comp ComputableInPolyTime.id'.snd'.snd').fst'
    let hmsg : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          (⟨m₀ (decodeMPK x.2.2).1, m₁ (decodeMPK x.2.2).1⟩ : MessagePair (List Bool)))
        (encProd encUnary (encProd encBits encBits)) (encMessagePair encBits) :=
      ((hm₀.comp hmpk).prod (hm₁.comp hmpk)).of_enc_eq fun _ => rfl
    ((Encryption.encChoiceOut_mk_polyTime encBits hmsg
      (ComputableInPolyTime.id'.snd'.snd')).of_enc_eq fun _ => rfl).isOraclePPTOn
  guess := by
    have _ : ComputableInPolyTime
        (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode encBits
        (encProd encBits (encProd encBits encBits)) :=
      (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).computableInPolyTime
    realize_ppt [bb1ZeroQueryDLogAdversary]

private theorem eval_bb1ZeroQueryDLogAdversary_ct
    (P : PairingGroupFamily) {d : P.G₀.Desc} {a b δ : ℕ}
    {m₀ m₁ : P.G₀.Desc → List Bool} {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    {x₀ x₁ : P.GT.Carrier d} (hxne : x₀ ≠ x₁)
    (hx₀ : m₀ d = P.GT.encode d x₀) (hx₁ : m₁ d = P.GT.encode d x₁) (bit : Bool) (s : ℕ) :
    let mpk := bb1MPKOf P ⟨(a : ZMod (P.G₀.order d)), (b : ZMod (P.G₀.order d)),
      (δ : ZMod (P.G₀.order d))⟩
    let ct := encBB1CT (P.G₁.encode d ((s : ZMod (P.G₀.order d)) • P.G₁.generator d),
      P.G₁.encode d ((s : ZMod (P.G₀.order d)) •
        ((ofBits (encNat 0) : ZMod (P.G₀.order d)) • mpk.u₁ + mpk.h₁)),
      P.GT.add (d, P.GT.encode d ((s : ZMod (P.G₀.order d)) • mpk.targetT),
        if bit then m₁ d else m₀ d))
    let decCT := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode ct
    (decCT.2.2 == P.GT.add (d, P.GT.encode d ((decodeG1Exp (d, decCT.1) : ZMod (P.G₀.order d)) •
      mpk.targetT), m₁ d)) = bit := by
  intro mpk ct decCT
  have hdecCT : decCT = (P.G₁.encode d ((s : ZMod (P.G₀.order d)) • P.G₁.generator d),
      P.G₁.encode d ((s : ZMod (P.G₀.order d)) •
        ((ofBits (encNat 0) : ZMod (P.G₀.order d)) • mpk.u₁ + mpk.h₁)),
      P.GT.add (d, P.GT.encode d ((s : ZMod (P.G₀.order d)) • mpk.targetT),
        if bit then m₁ d else m₀ d)) :=
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode_enc _
  dsimp only [decCT] at hdecCT ⊢
  rw [hdecCT]
  dsimp only
  rw [hExp (s : ZMod (P.G₀.order d))]
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, hx₀, hx₁, P.GT.add_encode]
    have hne : P.GT.encode d ((s : ZMod (P.G₀.order d)) • mpk.targetT + x₀) ≠
        P.GT.encode d ((s : ZMod (P.G₀.order d)) • mpk.targetT + x₁) :=
      fun h => hxne (add_left_cancel ((P.GT.encode_injective d) h))
    rw [beq_eq_false_iff_ne.2 hne]
  · simp only [↓reduceIte, hx₁, P.GT.add_encode, beq_self_eq_true]

private theorem eval_bb1ZeroQueryDLogAdversary
    (P : BiDecodablePairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool}
    (hMPK : ∀ d u₁ h₁ T,
      decodeMPK (encBB1MPK P.toPairingGroupFamily (d, u₁, h₁, T)) = (d, u₁, h₁, T))
    {m₀ m₁ : P.G₀.Desc → List Bool}
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ} (n : ℕ)
    (hExp : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (hmValid : ∀ d ∈ (ProbComp.eval (gen n)).support,
      isElemT (d, m₀ d) = true ∧ isElemT (d, m₁ d) = true)
    (hmGt : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∃ x₀ x₁ : P.GT.Carrier d, x₀ ≠ x₁ ∧ m₀ d = P.GT.encode d x₀ ∧ m₁ d = P.GT.encode d x₁)
    (bit : Bool) :
    ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P.toPairingGroupFamily isElemT)
        (bb1WordIBE P gen)
        (bb1ZeroQueryDLogAdversary P.toPairingGroupFamily decodeMPK m₀ m₁
          decodeG1Exp).toAdaptive.toPrivate bit n) =
      PMF.pure bit := by
  rw [Encryption.eval_privateIBEGameOn_toAdaptive]
  simp only [bb1ZeroQueryDLogAdversary, ProbComp.eval_pure, PMF.pure_bind,
    OracleComp.run_interpret_pure, ProbComp.eval_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  obtain ⟨d, a, b, δ, hkeysEq, _⟩ := bb1WordIBE_correct P gen n keys hkeys
  have hd : d ∈ (ProbComp.eval (gen n)).support := by
    simp only [bb1WordIBE, ProbComp.eval_bind, ProbComp.eval_pure] at hkeys
    supp_cases hkeys with ⟨d', hd', a', -, b', -, δ', -, hEq⟩
    rw [hkeysEq] at hEq
    cases congrArg Prod.fst ((encBB1MSK P.toPairingGroupFamily).injective (congrArg Prod.snd hEq))
    exact hd'
  obtain ⟨hm₀v, hm₁v⟩ := hmValid d hd
  obtain ⟨x₀, x₁, hxne, hx₀, hx₁⟩ := hmGt d hd
  have hdecMPK : decodeMPK (bb1MPKWord P.toPairingGroupFamily d a b δ) =
      (d, P.G₁.encode d (bb1MPKOf P.toPairingGroupFamily ⟨(a : ZMod (P.G₀.order d)),
          (b : ZMod (P.G₀.order d)), (δ : ZMod (P.G₀.order d))⟩).u₁,
        P.G₁.encode d (bb1MPKOf P.toPairingGroupFamily ⟨(a : ZMod (P.G₀.order d)),
          (b : ZMod (P.G₀.order d)), (δ : ZMod (P.G₀.order d))⟩).h₁,
        P.GT.encode d (bb1MPKOf P.toPairingGroupFamily ⟨(a : ZMod (P.G₀.order d)),
          (b : ZMod (P.G₀.order d)), (δ : ZMod (P.G₀.order d))⟩).targetT) :=
    hMPK d _ _ _
  have h0 : isCanonicalIdWord (P.G₀.order d) (encNat 0) = true := by
    simpa only [ZMod.val_zero] using isCanonicalIdWord_encNat_val (q := P.G₀.order d) 0
  have hvalid : bb1Valid P.toPairingGroupFamily isElemT n
      (bb1MPKWord P.toPairingGroupFamily d a b δ) (encNat 0, m₀ d) (encNat 0, m₁ d) =
      true := by
    simp only [bb1Valid, bb1MPKWord,
      Function.partialInv_left (encBB1MPK P.toPairingGroupFamily).injective,
      beq_self_eq_true, h0, hm₀v, hm₁v, Bool.and_self]
  rw [hkeysEq]
  dsimp only
  rw [hdecMPK, hvalid]
  simp only [bb1WordIBE, bb1MPKWord,
    Function.partialInv_left (encBB1MPK P.toPairingGroupFamily).injective, h0,
    BiDecodablePairingGroupFamily.isElem₁, BiDecodablePairingGroupFamily.G₁Dec,
    DecodablePrimeOrderGroupFamily.isElem, P.decode₁_encode, Option.isSome_some, Bool.and_self,
    ↓reduceIte, ProbComp.eval_map, ProbComp.eval_bind, PMF.bind_map, bb1EncryptWord,
    Option.getD_some, P.G₁.smul_encode, P.G₁.add_encode, P.GT.smul_encode]
  refine PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
  simp only [ProbComp.eval_pure, PMF.pure_bind, List.contains_nil, Bool.not_false,
    Bool.and_true, Function.comp_def]
  rw [eval_bb1ZeroQueryDLogAdversary_ct P.toPairingGroupFamily (hExp d hd) hxne hx₀ hx₁ bit s]

/-- `bb1ZeroQueryDLogAdversary` achieves exact selective advantage `1`. -/
theorem advantage_bb1ZeroQueryDLogAdversary_eq_one
    (P : BiDecodablePairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool}
    (hMPK : ∀ d u₁ h₁ T,
      decodeMPK (encBB1MPK P.toPairingGroupFamily (d, u₁, h₁, T)) = (d, u₁, h₁, T))
    {m₀ m₁ : P.G₀.Desc → List Bool}
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ} (n : ℕ)
    (hExp : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (hmValid : ∀ d ∈ (ProbComp.eval (gen n)).support,
      isElemT (d, m₀ d) = true ∧ isElemT (d, m₁ d) = true)
    (hmGt : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∃ x₀ x₁ : P.GT.Carrier d, x₀ ≠ x₁ ∧ m₀ d = P.GT.encode d x₀ ∧ m₁ d = P.GT.encode d x₁) :
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P.toPairingGroupFamily isElemT)
        (bb1WordIBE P gen)
        (bb1ZeroQueryDLogAdversary P.toPairingGroupFamily decodeMPK m₀ m₁
          decodeG1Exp).toAdaptive.toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P.toPairingGroupFamily isElemT)
        (bb1WordIBE P gen)
        (bb1ZeroQueryDLogAdversary P.toPairingGroupFamily decodeMPK m₀ m₁
          decodeG1Exp).toAdaptive.toPrivate true n)) =
      1 := by
  rw [eval_bb1ZeroQueryDLogAdversary P gen hMPK n hExp hmValid hmGt false,
    eval_bb1ZeroQueryDLogAdversary P gen hMPK n hExp hmValid hmGt true]
  simp [Game.succProbability]

/-- Any concrete resource predicate `Within` admitting `bb1ZeroQueryDLogAdversary` at `(n, r)`
cannot satisfy `Game.IndistinguishableWithin` below `1`. -/
theorem not_bb1WordIBE_indistinguishableWithin_of_zeroQueryDLog
    (P : BiDecodablePairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool}
    (hMPK : ∀ d u₁ h₁ T,
      decodeMPK (encBB1MPK P.toPairingGroupFamily (d, u₁, h₁, T)) = (d, u₁, h₁, T))
    {m₀ m₁ : P.G₀.Desc → List Bool}
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    {Resource : Type*}
    {Within : ℕ → Resource → Encryption.SelectiveIBEAdversaryOf (List Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hW : Within n r
      (bb1ZeroQueryDLogAdversary P.toPairingGroupFamily decodeMPK m₀ m₁ decodeG1Exp))
    (hExp : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (hmValid : ∀ d ∈ (ProbComp.eval (gen n)).support,
      isElemT (d, m₀ d) = true ∧ isElemT (d, m₁ d) = true)
    (hmGt : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∃ x₀ x₁ : P.GT.Carrier d, x₀ ≠ x₁ ∧ m₀ d = P.GT.encode d x₀ ∧ m₁ d = P.GT.encode d x₁)
    (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (Encryption.privateIBEGameOn
        (bb1Valid P.toPairingGroupFamily isElemT) (bb1WordIBE P gen)
        A.toAdaptive.toPrivate false k))
      (fun A k => ProbComp.eval (Encryption.privateIBEGameOn
        (bb1Valid P.toPairingGroupFamily isElemT) (bb1WordIBE P gen)
        A.toAdaptive.toPrivate true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r
    (bb1ZeroQueryDLogAdversary P.toPairingGroupFamily decodeMPK m₀ m₁ decodeG1Exp) hW (by
      rwa [advantage_bb1ZeroQueryDLogAdversary_eq_one P gen hMPK n hExp hmValid hmGt])

/-- Asymptotic selective-ID refutation via `advantage_bb1ZeroQueryDLogAdversary_eq_one`: any
efficient `G₁` exponent decoder refutes `Encryption.IBESelectiveOn` for `bb1WordIBE`. -/
theorem not_ibeSelectiveOn_bb1WordIBE_of_zeroQueryDLog
    (P : BiDecodablePairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool}
    (hMPKpoly : ComputableInPolyTime decodeMPK encBits
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
    (hMPK : ∀ d u₁ h₁ T,
      decodeMPK (encBB1MPK P.toPairingGroupFamily (d, u₁, h₁, T)) = (d, u₁, h₁, T))
    {m₀ m₁ : P.G₀.Desc → List Bool}
    (hm₀poly : ComputableInPolyTime m₀ P.G₀.encDesc encBits)
    (hm₁poly : ComputableInPolyTime m₁ P.G₀.encDesc encBits)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (hmValid : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      isElemT (d, m₀ d) = true ∧ isElemT (d, m₁ d) = true)
    (hmGt : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∃ x₀ x₁ : P.GT.Carrier d, x₀ ≠ x₁ ∧ m₀ d = P.GT.encode d x₀ ∧ m₁ d = P.GT.encode d x₁) :
    ¬ Encryption.IBESelectiveOn (bb1Valid P.toPairingGroupFamily isElemT) encBits
        (bb1WordIBE P gen) := by
  intro hSel
  have hAdvPPT :=
    isPPT_bb1ZeroQueryDLogAdversary P.toPairingGroupFamily hMPKpoly hm₀poly hm₁poly hExpPoly
  refine not_negligible_const (c := 1) one_ne_zero ?_
  refine (hSel _ hAdvPPT).congr fun n => ?_
  exact advantage_bb1ZeroQueryDLogAdversary_eq_one P gen hMPK n (hExp n) (hmValid n) (hmGt n)

end Cslib.Crypto.BonehBoyenIBE
