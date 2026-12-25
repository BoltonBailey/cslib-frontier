/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
public import CslibFrontier.Crypto.Computational.BBSPlusSig.Security
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete EUF-CMA Bounds and Refutations for Vector BBS+ Signatures

Concrete query-cap reduction inequalities, per-adversary finite-control extraction, fixed-arity
asymptotic recovery, and zero-query refutations complementing
`CslibFrontier.Crypto.Computational.BBSPlusSig.Security`. These bounds are library-level/original
results (not a registered cited theorem); fixed-arity asymptotic EUF-CMA recovery reduces to
`BonehBoyenSig.QSDHHard` (`BonehBoyenSig.qsdhGame`), which is registered as **novel** to this
library (`manual/programs-crypto-and-probability/assumptions.md`).

1. **Concrete EUF-CMA query-cap bounds and per-adversary `(qMax + 1)`-SDH recovery**
   (`Cslib.Crypto.BBSPlusSig`):
   * `succProbability_bbsVectorEufCmaGame_le`,
     `succProbability_bbsVectorEufCmaGame_le_of_queryBounded`, and
     `succProbability_bbsVectorEufCmaGame_le_of_computesOracleInTime`: per-parameter `ℝ≥0` EUF-CMA
     query-cap reduction inequalities to `(qMax + 1)`-SDH and `qsdhGuessGen` (including query-cap
     instantiation via `stepEnvelope` and `bbsPKUpper` from `ComputesOracleInTime`, without bounding
     the running time of `bbsToQSDHAdversary`; oracle finite-control lifting remains tracked under
     `#5285` / `#4088`).
   * `exists_withinQSDHControl_bbsToQSDHAdversary` and `bbsVectorEufCma_of_qsdhControlWithin`:
     per-adversary `WithinQSDHControl` profile extraction for `bbsToQSDHAdversary` from
     `IsOraclePPT`, and fixed-arity asymptotic recovery of vector BBS+ EUF-CMA security from
     concrete `WithinQSDHControl` bounds against the library-novel `BonehBoyenSig.QSDHHard`
     assumption (`BonehBoyenSig.qsdhHard_of_controlWithin`).
2. **Word-level zero-query tightness and refutations**:
   * `bbsZeroKeyGuessForger`: uniform oracle-PPT `0`-query forger exploiting `g₀ = 0`, matching the
     `E[1 / order d]` guess-order term (whose multiplier `qMax * qMax + 6 * qMax + 2` is `2` at
     `qMax = 0`) up to `2⁻ⁿ`, refuting any admitting concrete resource class below that expectation
     and refuting fixed-group asymptotic security.
   * `bbsZeroQueryDLogForger`: `0`-query forger using polytime descriptor decoding `decDesc` and an
     exact deterministic `G₁` discrete-log solver `solveX` (without modular inversion, setting
     `e = 1 - x` and `A = g₀`), winning with probability `1` and refuting concrete
     `Game.SuccWithin`, while `not_bbsVectorEufCma_of_zeroQueryDLog` extends any exact
     `ComputableInPolyTime` solver `solveX` via `ComputableInPolyTime.exists_bits_extension`
     without requiring `decDesc`.

## Main definitions

* `Cslib.Crypto.BBSPlusSig.bbsConcreteSlack`: `2⁻ⁿ` slack term in the concrete EUF-CMA bound.
* `Cslib.Crypto.BBSPlusSig.bbsZeroKeyGuessForger`: `0`-query forger exploiting `g₀ = 0`.
* `Cslib.Crypto.BBSPlusSig.bbsZeroQueryDLogForger`: `0`-query DLog-solver-backed forger.

## Main results

* `Cslib.Crypto.BBSPlusSig.succProbability_bbsVectorEufCmaGame_le`,
  `.succProbability_bbsVectorEufCmaGame_le_of_queryBounded`,
  `.succProbability_bbsVectorEufCmaGame_le_of_computesOracleInTime`: concrete EUF-CMA query-cap
  reduction inequalities to `(qMax + 1)`-SDH and `qsdhGuessGen`.
* `Cslib.Crypto.BBSPlusSig.exists_withinQSDHControl_bbsToQSDHAdversary`,
  `.bbsVectorEufCma_of_qsdhControlWithin`: per-adversary finite-control extraction and fixed-arity
  asymptotic EUF-CMA recovery under the library-novel `BonehBoyenSig.QSDHHard` assumption.
* `Cslib.Crypto.BBSPlusSig.isQueryBounded_bbsZeroKeyGuessForger`,
  `.isOraclePPT_bbsZeroKeyGuessForger`,
  `.guess_sub_two_pow_le_succProbability_bbsVectorEufCmaGame_zeroKeyGuess`,
  `.not_bbsVectorEufCma_succWithin_of_zeroKeyGuess`,
  `.not_bbsVectorEufCma_of_const_setup`: `0`-query key-guess tightness and refutations.
* `Cslib.Crypto.BBSPlusSig.isQueryBounded_bbsZeroQueryDLogForger`,
  `.isOraclePPT_bbsZeroQueryDLogForger`,
  `.bbsVectorEufCmaGame_bbsZeroQueryDLogForger_eq_pure_true`,
  `.not_bbsVectorEufCma_succWithin_of_zeroQueryDLog`,
  `.not_bbsVectorEufCma_of_zeroQueryDLog`: `0`-query DLog-solver win laws and refutations.
-/

public section

namespace Cslib.Crypto.BBSPlusSig

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Concrete EUF-CMA bounds and per-adversary finite-control recovery -/

/-- Explicit exponential slack term in the concrete fixed-arity vector BBS+ EUF-CMA reduction. -/
@[expose] noncomputable def bbsConcreteSlack (r qMax n : ℕ) : ℝ≥0 :=
  ((2 * qMax + r + 3 + (4 * qMax + 6) * (qMax + 2 * r + 4) : ℕ) : ℝ≥0) / 2 ^ n

/-- Concrete per-parameter `ℝ≥0` EUF-CMA advantage bound for fixed-arity vector BBS+ against any
forger making at most `qMax` signing-oracle queries on every supported descriptor and valid public
key: wins reduce to `(4 * qMax + 6)` times the `(qMax + 1)`-SDH game of
`bbsToQSDHAdversary`, plus the explicit `qsdhGuessGen` (`qMax * qMax + 6 * qMax + 2` multiplier,
which is `2` at `qMax = 0`) and `bbsConcreteSlack` terms. -/
theorem succProbability_bbsVectorEufCmaGame_le (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ d ∈ (setup n).support, ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
      (x : ZMod (P.G₀.order d)),
      (adversary n (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
        P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
        P.G₁.encode d (x • P.G₁.generator d)⟩))).IsQueryBounded qMax) :
    let red := bbsToQSDHAdversary P r adversary
    Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) ≤
      ((4 * qMax + 6 : ℕ) : ℝ≥0) *
        Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily
          (fun _ => qMax + 1) setup red n) +
      ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0) *
        Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
          (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) +
      bbsConcreteSlack r qMax n := by
  have hcoe := bbsVectorEufCma_mass_le P setup r n qMax adversary hQ
  simp only [← Game.coe_succProbability_ennreal] at hcoe
  refine ENNReal.coe_le_coe.mp (hcoe.trans_eq ?_)
  simp only [bbsConcreteSlack, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast]

/-- Concrete `ℝ≥0` EUF-CMA advantage bound against any forger whose oracle query count on encoded
`(d, pk)` inputs of length at most `bbsPKUpper c₀ c₁ d₀ d₁ r L` is bounded by `q inp.length`,
instantiating the query cap via `Probability.ControlTime.stepEnvelope q`. -/
theorem succProbability_bbsVectorEufCmaGame_le_of_queryBounded
    (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (r n : ℕ)
    {c₀ c₁ d₀ d₁ : ℕ}
    (hbound₀ : ∀ d ∈ (setup n).support, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (hbound₁ : ∀ d ∈ (setup n).support, ∀ u : P.G₁.Carrier d,
      (P.G₁.encode d u).length ≤ c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁)
    {L : ℕ} (hdesc : ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ L)
    (q : ℕ → ℕ) (adversary : Forger)
    (hq : ∀ inp, inp.length ≤ bbsPKUpper c₀ c₁ d₀ d₁ r L →
      (adversary n inp).IsQueryBounded (q inp.length)) :
    let qMax := Probability.ControlTime.stepEnvelope q (bbsPKUpper c₀ c₁ d₀ d₁ r L)
    let red := bbsToQSDHAdversary P r adversary
    Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) ≤
      ((4 * qMax + 6 : ℕ) : ℝ≥0) *
        Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily
          (fun _ => qMax + 1) setup red n) +
      ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0) *
        Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
          (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) +
      bbsConcreteSlack r qMax n := by
  intro qMax
  refine succProbability_bbsVectorEufCmaGame_le P setup r n qMax adversary fun d hd g₀ h₀ h x => ?_
  have hlen₀ := bbsPKWord_length_le P.toPairingGroupFamily d (hbound₀ d hd) (hbound₁ d hd) r
    g₀ h₀ h (x • P.G₁.generator d)
  have hL := hdesc d hd
  have hup : bbsPKUpper c₀ c₁ d₀ d₁ r (P.G₀.encDesc d).length ≤
      bbsPKUpper c₀ c₁ d₀ d₁ r L := by
    dsimp only [bbsPKUpper]
    gcongr
  have hlen : (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
      P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
      P.G₁.encode d (x • P.G₁.generator d)⟩)).length ≤
      bbsPKUpper c₀ c₁ d₀ d₁ r L := hlen₀.trans hup
  exact (hq _ hlen).mono (Probability.ControlTime.le_stepEnvelope q hlen)

/-- Concrete query-cap `ℝ≥0` EUF-CMA reduction inequality against any halting oracle machine
satisfying `ComputesOracleInTime (encProd encBits encBits) t adversary`, instantiating the
signing-query cap via `hcomp.isQueryBounded` and
`Probability.ControlTime.stepEnvelope (t n) (bbsPKUpper c₀ c₁ d₀ d₁ r L)`. This does not bound the
running time of `bbsToQSDHAdversary`; oracle finite-control lifting remains tracked under `#5285`
/ `#4088`. -/
theorem succProbability_bbsVectorEufCmaGame_le_of_computesOracleInTime
    (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (r n : ℕ)
    {c₀ c₁ d₀ d₁ : ℕ}
    (hbound₀ : ∀ d ∈ (setup n).support, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (hbound₁ : ∀ d ∈ (setup n).support, ∀ u : P.G₁.Carrier d,
      (P.G₁.encode d u).length ≤ c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁)
    {L : ℕ} (hdesc : ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ L)
    {t : ℕ → ℕ → ℕ} {adversary : Forger}
    (hcomp : ComputesOracleInTime (encProd encBits encBits) t adversary) :
    let qMax := Probability.ControlTime.stepEnvelope (t n) (bbsPKUpper c₀ c₁ d₀ d₁ r L)
    let red := bbsToQSDHAdversary P r adversary
    Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) ≤
      ((4 * qMax + 6 : ℕ) : ℝ≥0) *
        Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily
          (fun _ => qMax + 1) setup red n) +
      ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0) *
        Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
          (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) +
      bbsConcreteSlack r qMax n :=
  succProbability_bbsVectorEufCmaGame_le_of_queryBounded P setup r n hbound₀ hbound₁ hdesc (t n)
    adversary fun inp _ => hcomp.isQueryBounded n inp

/-- Per-adversary finite-control extraction: any uniform oracle-PPT vector BBS+ forger yields an
adversary-dependent polynomially bounded `ControlProfile` `B` satisfied by
`bbsToQSDHAdversary P r adversary` across all security parameters `n`. -/
theorem exists_withinQSDHControl_bbsToQSDHAdversary (P : BiDecodablePairingGroupFamily)
    (r : ℕ) (adversary : Forger)
    (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ B : Probability.ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, BonehBoyenSig.WithinQSDHControl P.toPairingGroupFamily n B
        (bbsToQSDHAdversary P r adversary) :=
  Probability.ControlTime.exists_withinControlProfile_of_isPPTOn
    (isPPT_bbsToQSDHAdversary P r adversary hadv)

/-- Fixed-arity concrete-to-asymptotic EUF-CMA recovery: concrete `WithinQSDHControl` advantage
bounds `ε deg` whose per-profile schedules are negligible recover asymptotic `bbsVectorEufCmaGame`
security at fixed message-vector length `r` for all uniform oracle-PPT forgers, reducing to the
library-novel `BonehBoyenSig.QSDHHard` (`BonehBoyenSig.qsdhGame`) assumption
(`manual/programs-crypto-and-probability/assumptions.md`). -/
theorem bbsVectorEufCma_of_qsdhControlWithin (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (ε : (ℕ → ℕ) → ℕ → Probability.ControlTime.ControlProfile → ℝ≥0)
    (hQSDH : ∀ deg, PolynomiallyBounded deg →
      Game.SuccWithin (BonehBoyenSig.qsdhGame P.toPairingGroupFamily deg setup)
        (BonehBoyenSig.WithinQSDHControl P.toPairingGroupFamily) (ε deg))
    (hneg : ∀ deg, PolynomiallyBounded deg → ∀ B,
      PolynomiallyBounded B.profile → Negligible fun n => ε deg n B)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible fun n => Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) :=
  bbsVectorEufCma_of_qsdhHard P setup r hdescBound
    (BonehBoyenSig.qsdhHard_of_controlWithin hQSDH hneg) adversary hadv

/-! ### Zero-query tightness, DLog-backed forgery, and parameter refutations -/

/-- Zero-query forger exploiting `g₀ = 0`: reads `g₀Word` from the framed `(d, pkWord)` input and
outputs `(encList encNat (List.replicate r 0), (g₀Word, 1, 0))`, succeeding whenever key generation
draws `g₀ = 0`. -/
@[expose] def bbsZeroKeyGuessForger (r : ℕ) : Forger := fun _ inp =>
  let mW := encList encNat (List.replicate r 0)
  let sigW :=
    match pkPayloadDecoder.decode (dropDelimited inp) with
    | none => []
    | some pk => encSigPayloadWord ⟨pk.triple.g₀Word, 1, 0⟩
  pure (mW, sigW)

/-- `bbsZeroKeyGuessForger` makes zero signing-oracle queries on every input. -/
theorem isQueryBounded_bbsZeroKeyGuessForger (r n : ℕ) (inp : List Bool) :
    (bbsZeroKeyGuessForger r n inp).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `bbsZeroKeyGuessForger` is uniformly strict oracle PPT. -/
theorem isOraclePPT_bbsZeroKeyGuessForger (r : ℕ) :
    IsOraclePPT (encProd encBits encBits) (bbsZeroKeyGuessForger r) := by
  have hdrop : ComputableInPolyTime (fun p : ℕ × List Bool => dropDelimited p.2)
      (encProd encUnary encBits) encBits := by polytime
  have hdec : ComputableInPolyTime
      (fun p : ℕ × List Bool => pkPayloadDecoder.decode (dropDelimited p.2))
      (encProd encUnary encBits) (encSilentOption encPKPayloadWord) :=
    pkPayloadDecoder.computable.comp hdrop
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × PKPayloadWord =>
        encSigPayloadWord ⟨q.2.triple.g₀Word, 1, 0⟩)
      (encProd (encProd encUnary encBits) encPKPayloadWord) encBits := by
    realize_ppt [encSigPayloadWord]
  have hsig : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        match pkPayloadDecoder.decode (dropDelimited p.2) with
        | none => []
        | some pk => encSigPayloadWord ⟨pk.triple.g₀Word, 1, 0⟩)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.optionElimWithInput hdec (ComputableInPolyTime.const ([] : List Bool))
      (body := fun _ pk => encSigPayloadWord ⟨pk.triple.g₀Word, 1, 0⟩)
      hbody).of_enc_eq fun p =>
      congrArg encBits (by cases pkPayloadDecoder.decode (dropDelimited p.2) <;> rfl)
  exact ((ComputableInPolyTime.const _).prod hsig).isPPTOn.isOraclePPTOn

private theorem encodeMsgVector_zero (q r : ℕ) :
    encodeMsgVector (fun _ : Fin r => (0 : ZMod q)) = encList encNat (List.replicate r 0) := by
  unfold encodeMsgVector
  congr 1
  simp

private theorem isMsgVector_replicate_zero (q r : ℕ) (hq : 0 < q) :
    isMsgVector q r (encList encNat (List.replicate r 0)) = true := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [← encodeMsgVector_zero q r, isMsgVector_eq_isSome_decodeMsgVector, decodeMsgVector_encode]
  rfl

private theorem verify_dlog_one_sub_x (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (x : ZMod (P.G₀.order d)) (hx0 : x ≠ 0) {xGuess : ℕ}
    (hx : (xGuess : ZMod (P.G₀.order d)) = x) :
    let q := P.G₀.order d
    let pkWord := encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d (x • P.G₁.generator d)⟩
    let eNat := (q + 1 - xGuess % q) % q
    bbsVectorVerify P d r pkWord (encList encNat (List.replicate r 0))
      (encSigPayloadWord ⟨P.G₀.encode d g₀, eNat, 0⟩) = true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < P.G₀.order d := hprime.elim.pos
  have : NeZero (P.G₀.order d) := ⟨hqPos.ne'⟩
  intro q pkWord eNat
  have hpk0 : x • P.G₁.generator d ≠ 0 := fun h =>
    hx0 (P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h))
  have heCast : (eNat : ZMod q) = 1 - x := by
    dsimp only [eNat]
    rw [Nat.add_comm q 1, ZMod.natCast_add_sub_mod_eq_sub q 1 xGuess, Nat.cast_one, hx]
  have heVal : ((1 - x : ZMod q)).val = eNat := by
    rw [← heCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hqPos)]
  rw [← encodeMsgVector_zero q r, ← heVal, ← ZMod.val_zero (n := q)]
  refine (bbsVectorVerify_encode_iff P d r g₀ h₀ h (x • P.G₁.generator d)
    (fun _ => 0) ⟨g₀, 1 - x, 0⟩).mpr ⟨hpk0, ?_⟩
  dsimp only [Verify, msgCommit, toBBSParams]
  simp only [zero_smul, Finset.sum_const_zero, add_zero]
  rw [← add_smul, add_sub_cancel, one_smul]

private theorem eval_bbsVectorEufCmaFixed_zeroKeyGuess_ge (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n : ℕ) :
    (P.G₀.order d : ℝ≥0∞)⁻¹ ≤
      (bbsVectorEufCmaFixed P d r (bbsZeroKeyGuessForger r) n) true +
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < P.G₀.order d := hprime.elim.pos
  have : NeZero (P.G₀.order d) := ⟨hqPos.ne'⟩
  let q := P.G₀.order d
  have hev_le : ((P.G₀.sampleExp n d).eval.bind fun z => PMF.pure (decide ((z : ZMod q) = 0)))
        true ≤
      (bbsVectorEufCmaFixed P d r (bbsZeroKeyGuessForger r) n) true := by
    rw [← PMF.piFin_map_eval (fun _ : Fin (r + 3) => (P.G₀.sampleExp n d).eval) 0,
      PMF.bind_map]
    dsimp only [bbsVectorEufCmaFixed, Function.comp_def]
    rw [bbsVectorKeyGen_eval_eq, PMF.bind_map]
    simp only [bbsZeroKeyGuessForger, dropDelimited_encProd_encBits, pkPayloadDecoder.decode_enc,
      ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind, Function.comp_def]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun zs => ?_
    by_cases hz : (zs 0 : ZMod q) = 0
    · have hm := isMsgVector_replicate_zero (P.G₀.order d) r hqPos
      let x : ZMod q := if (zs 2 : ZMod q) = 0 then 1 else (zs 2 : ZMod q)
      have hx0 : x ≠ 0 := by
        dsimp only [x]
        split_ifs with h0
        · exact one_ne_zero
        · exact h0
      have hpk0 : x • P.G₁.generator d ≠ 0 := fun h =>
        hx0 (P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h))
      have hv : bbsVectorVerify P d r
          (encPKPayloadWord ⟨⟨P.G₀.encode d (0 : P.G₀.Carrier d),
            P.G₀.encode d ((zs 1 : ZMod q) • P.G₀.generator d),
            List.ofFn fun i : Fin r =>
              P.G₀.encode d ((zs ⟨i.val + 3, by omega⟩ : ZMod q) • P.G₀.generator d)⟩,
            P.G₁.encode d (x • P.G₁.generator d)⟩)
          (encList encNat (List.replicate r 0))
          (encSigPayloadWord ⟨P.G₀.encode d (0 : P.G₀.Carrier d), 1, 0⟩) = true := by
        rw [← encodeMsgVector_zero q r,
          show (1 : ℕ) = (1 : ZMod q).val from (ZMod.val_one q).symm,
          ← ZMod.val_zero (n := q)]
        refine (bbsVectorVerify_encode_iff P d r 0 ((zs 1 : ZMod q) • P.G₀.generator d)
          (fun i : Fin r => (zs ⟨i.val + 3, by omega⟩ : ZMod q) • P.G₀.generator d)
          (x • P.G₁.generator d) (fun _ => 0) ⟨0, 1, 0⟩).mpr ⟨hpk0, ?_⟩
        simp only [Verify, msgCommit, toBBSParams, zero_smul, Finset.sum_const_zero, add_zero,
          map_zero, LinearMap.zero_apply]
      dsimp only [x] at hv
      simp only [hz, zero_smul, decide_true, hm, hv, List.contains_nil, Bool.not_false,
        Bool.and_self]
      rfl
    · simp [hz]
  have hadv := (Game.apply_true_le_of_advantage_le (P.G₀.advantage_bind_sampleExp_le n d
    fun z : ZMod (P.G₀.order d) => PMF.pure (decide (z = 0)))).2
  have hunif : ((PMF.uniformOfFintype (ZMod q)).bind fun z =>
      PMF.pure (decide (z = 0))) true = (q : ℝ≥0∞)⁻¹ := by
    simpa only [eq_comm, ZMod.card] using
      Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
  rw [hunif] at hadv
  exact hadv.trans (add_le_add hev_le le_rfl)

/-- Concrete zero-query tightness lower bound for `bbsZeroKeyGuessForger`: for any setup family
`setup`, `bbsZeroKeyGuessForger r` succeeds with probability at least the `qsdhGuessGen` expectation
`E_{d ← setup n}[1 / order d]` minus `1 / 2 ^ n`, matching the guess-order term of
`succProbability_bbsVectorEufCmaGame_le` (whose multiplier `qMax * qMax + 6 * qMax + 2` is `2`
at `qMax = 0`). -/
theorem guess_sub_two_pow_le_succProbability_bbsVectorEufCmaGame_zeroKeyGuess
    (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (r n : ℕ) :
    Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
        (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) - (1 / 2 ^ n : ℝ≥0) ≤
      Game.succProbability (bbsVectorEufCmaGame P setup r (bbsZeroKeyGuessForger r) n) := by
  have henn :
      (Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
        (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) : ℝ≥0∞) ≤
      (Game.succProbability (bbsVectorEufCmaGame P setup r (bbsZeroKeyGuessForger r) n) : ℝ≥0∞) +
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal,
      BonehBoyenSig.qsdhGame_qsdhGuessGen_apply_true, bbsVectorEufCmaGame, PMF.bind_apply]
    have hconst : ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
        ∑' d : P.G₀.Desc, setup n d * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [hconst, ← tsum_add]
    refine tsum_le_tsum fun d => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (eval_bbsVectorEufCmaFixed_zeroKeyGuess_ge P d r n) zero_le
  exact tsub_le_iff_right.mpr (ENNReal.coe_le_coe.mp (henn.trans_eq (by simp)))

/-- Concrete parameter refutation via `bbsZeroKeyGuessForger`: for any resource predicate
`Within` admitting `bbsZeroKeyGuessForger r` at `(n₀, res₀)`, `bbsVectorEufCmaGame` cannot satisfy
a concrete error bound `ε n₀ res₀` with `ε n₀ res₀ + 2⁻ⁿ⁰` strictly below the guess-order
expectation `E_{d ← setup n₀}[1 / order d]`. -/
theorem not_bbsVectorEufCma_succWithin_of_zeroKeyGuess (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) {Resource : Type*}
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n₀ : ℕ} {res₀ : Resource}
    (hw : Within n₀ res₀ (bbsZeroKeyGuessForger r))
    (hlt : ε n₀ res₀ + (1 / 2 ^ n₀ : ℝ≥0) <
      Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
        (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n₀)) :
    ¬ Game.SuccWithin (bbsVectorEufCmaGame P setup r) Within ε :=
  Game.SuccWithin.not_of_lt n₀ res₀ (bbsZeroKeyGuessForger r) hw <|
    add_lt_add_iff_right _ |>.mp <| hlt.trans_le <|
      tsub_le_iff_right.mp
        (guess_sub_two_pow_le_succProbability_bbsVectorEufCmaGame_zeroKeyGuess P setup r n₀)

/-- Asymptotic fixed-group parameter refutation: on a constant group descriptor
`fun _ => PMF.pure d₀`, produces a uniform oracle-PPT forger whose win probability is
non-negligible (the `0`-query and `(order d₀)⁻¹ - 2⁻ⁿ` properties hold of the existential
proof witness `bbsZeroKeyGuessForger r`). -/
theorem not_bbsVectorEufCma_of_const_setup (P : BiDecodablePairingGroupFamily)
    (d₀ : P.G₀.Desc) (r : ℕ) :
    ∃ A : Forger, IsOraclePPT (encProd encBits encBits) A ∧
      ¬ Negligible fun n =>
        Game.succProbability (bbsVectorEufCmaGame P (fun _ => PMF.pure d₀) r A n) := by
  refine ⟨bbsZeroKeyGuessForger r, isOraclePPT_bbsZeroKeyGuessForger r, fun hneg => ?_⟩
  have hprime : Fact (P.G₀.order d₀).Prime := ⟨P.G₀.prime_order d₀⟩
  have hinvNe : (P.G₀.order d₀ : ℝ≥0)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hprime.elim.ne_zero)
  refine not_negligible_const hinvNe (negligible_of_le
    (hneg.add_fun negligible_one_div_two_pow) fun n => ?_)
  have hlow := guess_sub_two_pow_le_succProbability_bbsVectorEufCmaGame_zeroKeyGuess P
    (fun _ => PMF.pure d₀) r n
  have hguess :
      Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0)
        (fun _ => PMF.pure d₀) (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) =
        (P.G₀.order d₀ : ℝ≥0)⁻¹ := by
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal,
      BonehBoyenSig.qsdhGame_qsdhGuessGen_apply_true]
    simp [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hprime.elim.ne_zero)]
  rw [hguess] at hlow
  exact tsub_le_iff_right.mp hlow

/-- Zero-query forger backed by a `G₁` discrete-log solver `solveX` (without modular inversion):
recovers `d, pk` from `(d, pkWord)`, sets `e = (q + 1 - solveX d pk.xWord % q) % q`
(`1 - x` in `ZMod q`), `s = 0`, and `A = g₀`, winning whenever `solveX` is exact. -/
@[expose] def bbsZeroQueryDLogForger (P : PairingGroupFamily)
    (decDesc : PartialDecoder P.G₀.encDesc) (r : ℕ)
    (solveX : P.G₀.Desc → List Bool → ℕ) : Forger := fun _ inp =>
  let mW := encList encNat (List.replicate r 0)
  let sigW :=
    match (PartialDecoder.pair decDesc (PartialDecoder.ofDecoder Decoder.bits)).decode inp with
    | none => []
    | some (d, pkWord) =>
      match pkPayloadDecoder.decode pkWord with
      | none => []
      | some pk =>
        let q := P.G₀.order d
        let eNat := (q + 1 - solveX d pk.xWord % q) % q
        encSigPayloadWord ⟨pk.triple.g₀Word, eNat, 0⟩
  pure (mW, sigW)

/-- `bbsZeroQueryDLogForger` makes zero signing-oracle queries on every input. -/
theorem isQueryBounded_bbsZeroQueryDLogForger (P : PairingGroupFamily)
    (decDesc : PartialDecoder P.G₀.encDesc) (r : ℕ)
    (solveX : P.G₀.Desc → List Bool → ℕ) (n : ℕ) (inp : List Bool) :
    (bbsZeroQueryDLogForger P decDesc r solveX n inp).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- Whenever `solveX` is polynomial-time computable in `(d, pk₁Word)`, `bbsZeroQueryDLogForger`
is uniformly strict oracle PPT. -/
theorem isOraclePPT_bbsZeroQueryDLogForger (P : PairingGroupFamily)
    (decDesc : PartialDecoder P.G₀.encDesc) (r : ℕ)
    (solveX : P.G₀.Desc → List Bool → ℕ)
    (hsolve : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => solveX p.1 p.2)
      (encProd P.G₀.encDesc encBits) encNat) :
    IsOraclePPT (encProd encBits encBits) (bbsZeroQueryDLogForger P decDesc r solveX) := by
  have _ := (PartialDecoder.pair decDesc (PartialDecoder.ofDecoder Decoder.bits)).computable
  have _ := pkPayloadDecoder.computable
  have _ := hsolve
  have _ := P.G₀.computableInPolyTime_order
  realize_ppt [bbsZeroQueryDLogForger]

private theorem bbsVectorEufCmaGame_pure_dlog_eq_pure_true
    (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (solveX : P.G₀.Desc → List Bool → ℕ) (n : ℕ) (A : Forger)
    (hsolve : ∀ d ∈ (setup n).support, ∀ x : ZMod (P.G₀.order d),
      (solveX d (P.G₁.encode d (x • P.G₁.generator d)) : ZMod (P.G₀.order d)) = x)
    (hA : ∀ d ∈ (setup n).support, ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
      (x : ZMod (P.G₀.order d)),
      A n (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
        P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
        P.G₁.encode d (x • P.G₁.generator d)⟩)) =
        pure (encList encNat (List.replicate r 0),
          encSigPayloadWord ⟨P.G₀.encode d g₀,
            (P.G₀.order d + 1 -
              solveX d (P.G₁.encode d (x • P.G₁.generator d)) % P.G₀.order d) %
              P.G₀.order d, 0⟩)) :
    bbsVectorEufCmaGame P setup r A n = PMF.pure true := by
  dsimp only [bbsVectorEufCmaGame]
  refine PMF.bind_eq_pure_of_forall_mem_support fun d hd => ?_
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < P.G₀.order d := hprime.elim.pos
  dsimp only [bbsVectorEufCmaFixed]
  rw [bbsVectorKeyGen_eval_eq, PMF.bind_map]
  refine PMF.bind_eq_pure_of_forall_mem_support fun zs _ => ?_
  dsimp only [Function.comp_def]
  let x : ZMod (P.G₀.order d) :=
    if (zs 2 : ZMod (P.G₀.order d)) = 0 then 1 else (zs 2 : ZMod (P.G₀.order d))
  have hx0 : x ≠ 0 := by
    dsimp only [x]
    split_ifs with h0
    · exact one_ne_zero
    · exact h0
  rw [hA d hd _ _ _ x]
  have hm := isMsgVector_replicate_zero (P.G₀.order d) r hqPos
  have hv := verify_dlog_one_sub_x P d r
    ((zs 0 : ZMod (P.G₀.order d)) • P.G₀.generator d)
    ((zs 1 : ZMod (P.G₀.order d)) • P.G₀.generator d)
    (fun i : Fin r => (zs ⟨i.val + 3, by omega⟩ : ZMod (P.G₀.order d)) • P.G₀.generator d)
    x hx0 (hsolve d hd x)
  dsimp only [x] at hv ⊢
  simp only [ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind, Function.comp_def, hm, hv,
    List.contains_nil, Bool.not_false, Bool.and_self]

/-- Whenever `solveX` recovers `x` modulo `P.G₀.order d` on every descriptor in `(setup n).support`,
`bbsZeroQueryDLogForger` wins `bbsVectorEufCmaGame` with exact probability `1` (`= PMF.pure true`)
in `0` queries. -/
theorem bbsVectorEufCmaGame_bbsZeroQueryDLogForger_eq_pure_true
    (P : BiDecodablePairingGroupFamily) (decDesc : PartialDecoder P.G₀.encDesc)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) (solveX : P.G₀.Desc → List Bool → ℕ) (n : ℕ)
    (hsolve : ∀ d ∈ (setup n).support, ∀ x : ZMod (P.G₀.order d),
      (solveX d (P.G₁.encode d (x • P.G₁.generator d)) : ZMod (P.G₀.order d)) = x) :
    bbsVectorEufCmaGame P setup r
        (bbsZeroQueryDLogForger P.toPairingGroupFamily decDesc r solveX) n =
      PMF.pure true := by
  refine bbsVectorEufCmaGame_pure_dlog_eq_pure_true P setup r solveX n _ hsolve ?_
  intro d _ g₀ h₀ h x
  dsimp only [bbsZeroQueryDLogForger]
  rw [PartialDecoder.decode_enc]
  dsimp only
  rw [pkPayloadDecoder.decode_enc]

/-- Concrete parameter refutation when `G₁` discrete logarithms are solvable: for any resource
predicate `Within` admitting `bbsZeroQueryDLogForger P.toPairingGroupFamily decDesc r solveX`
at `(n₀, res₀)` and exact deterministic solver `solveX` on `(setup n₀).support`,
`bbsZeroQueryDLogForger` wins in `0` queries with probability `1`, refuting
`Game.SuccWithin (bbsVectorEufCmaGame P setup r) Within ε` for any bound `ε n₀ res₀ < 1`. -/
theorem not_bbsVectorEufCma_succWithin_of_zeroQueryDLog
    (P : BiDecodablePairingGroupFamily) (decDesc : PartialDecoder P.G₀.encDesc)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) (solveX : P.G₀.Desc → List Bool → ℕ)
    {Resource : Type*} {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n₀ : ℕ} {res₀ : Resource}
    (hw : Within n₀ res₀ (bbsZeroQueryDLogForger P.toPairingGroupFamily decDesc r solveX))
    (hsolve : ∀ d ∈ (setup n₀).support, ∀ x : ZMod (P.G₀.order d),
      (solveX d (P.G₁.encode d (x • P.G₁.generator d)) : ZMod (P.G₀.order d)) = x)
    (hlt : ε n₀ res₀ < 1) :
    ¬ Game.SuccWithin (bbsVectorEufCmaGame P setup r) Within ε :=
  Game.SuccWithin.not_of_lt n₀ res₀
    (bbsZeroQueryDLogForger P.toPairingGroupFamily decDesc r solveX) hw <| by
    rw [bbsVectorEufCmaGame_bbsZeroQueryDLogForger_eq_pure_true P decDesc setup r solveX n₀
      hsolve]
    simpa [Game.succProbability] using hlt

/-- Asymptotic EUF-CMA refutation from an exact deterministic `ComputableInPolyTime` `G₁`
discrete-log solver `solveX` on `(setup n).support` (an exact polynomial-time solver assumption
rather than mere negation of `DiscreteLog`): extends `solveX` via
`ComputableInPolyTime.exists_bits_extension` without requiring a descriptor decoder, producing a
uniform oracle-PPT forger whose EUF-CMA win probability is non-negligible (the `0`-query and
probability-`1` properties hold of the existential proof witness). -/
theorem not_bbsVectorEufCma_of_zeroQueryDLog
    (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) (solveX : P.G₀.Desc → List Bool → ℕ)
    (hpoly : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => solveX p.1 p.2)
      (encProd P.G₀.encDesc encBits) encNat)
    (hsolve : ∀ n, ∀ d ∈ (setup n).support, ∀ x : ZMod (P.G₀.order d),
      (solveX d (P.G₁.encode d (x • P.G₁.generator d)) : ZMod (P.G₀.order d)) = x) :
    ∃ A : Forger, IsOraclePPT (encProd encBits encBits) A ∧
      ¬ Negligible fun n => Game.succProbability (bbsVectorEufCmaGame P setup r A n) := by
  let f : P.G₀.Desc × PKPayloadWord → List Bool := fun dp =>
    let q := P.G₀.order dp.1
    encSigPayloadWord ⟨dp.2.triple.g₀Word, (q + 1 - solveX dp.1 dp.2.xWord % q) % q, 0⟩
  have hf : ComputableInPolyTime f (encProd P.G₀.encDesc encPKPayloadWord) encBits := by
    have _ := P.G₀.computableInPolyTime_order
    have _ := hpoly
    realize_ppt [f, encSigPayloadWord]
  obtain ⟨g, hg, hagree⟩ := hf.exists_bits_extension
  let A : Forger := fun _ inp => pure (encList encNat (List.replicate r 0), g inp)
  have hA : IsOraclePPT (encProd encBits encBits) A :=
    ((ComputableInPolyTime.const (encList encNat (List.replicate r 0))).prod
      (hg.comp (ComputableInPolyTime.snd encUnary encBits))).isPPTOn.isOraclePPTOn
  refine ⟨A, hA, fun hneg => not_negligible_const (c := 1) one_ne_zero ?_⟩
  have hwin : ∀ n, bbsVectorEufCmaGame P setup r A n = PMF.pure true := fun n => by
    refine bbsVectorEufCmaGame_pure_dlog_eq_pure_true P setup r solveX n A (hsolve n) ?_
    intro d _ g₀ h₀ h x
    let pk : PKPayloadWord := ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d (x • P.G₁.generator d)⟩
    have henc : encProd P.G₀.encDesc encBits (d, encPKPayloadWord pk) =
        encProd P.G₀.encDesc encPKPayloadWord (d, pk) := by
      simp [encProd_apply, encBits_apply]
    change pure (encList encNat (List.replicate r 0),
        g (encProd P.G₀.encDesc encBits (d, encPKPayloadWord pk))) =
      pure (encList encNat (List.replicate r 0), f (d, pk))
    rw [henc, hagree (d, pk), encBits_apply]
  simpa [hwin, Game.succProbability] using hneg

end Cslib.Crypto.BBSPlusSig
