/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig.Word
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
public import CslibFrontier.Crypto.Computational.Signature
import CslibFrontier.Crypto.Computational.BBSPlusSig.Security.Type1
import CslibFrontier.Crypto.Computational.BBSPlusSig.Security.Type2
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible

/-!
# EUF-CMA Security of Word-Level BBS+ Vector Signatures

This module defines the adaptive EUF-CMA game for the word-level BBS+ vector signature algorithms
in `CslibFrontier.Crypto.Computational.BBSPlusSig.Word` (handing `(d, pkWord)` to the forger via
`encProd P.G₀.encDesc encBits (d, pkWord)`), exposes the direct standard-model uniform strict-PPT
reduction `bbsToQSDHAdversary` with its witness `isPPT_bbsToQSDHAdversary`, and combines the
privately-imported internal proof modules under `Cslib.Crypto.BBSPlusSig.Internal`
(`Security.Reduction`, `Security.OracleHops`, `Security.Fiber`, `Security.Type1`, `Security.Type2`)
into `bbsVectorEufCma_mass_le` and `bbsVectorEufCma_of_qsdhHard` under `BonehBoyenSig.QSDHHard`
for any fixed vector length `r`.

## Main definitions

* `Cslib.Crypto.BBSPlusSig.bbsPKUpper`: polynomial upper bound on encoded `(d, pkWord)` input
  lengths.
* `Cslib.Crypto.BBSPlusSig.bbsVectorEufCmaFixed`: fixed-group adaptive EUF-CMA experiment for
  word-level BBS+ signatures over canonical `r`-message vectors.
* `Cslib.Crypto.BBSPlusSig.bbsVectorEufCmaGame`: setup-randomized adaptive EUF-CMA security game.
* `Cslib.Crypto.BBSPlusSig.bbsToQSDHAdversary`: direct uniform strict-PPT reduction (per fixed `r`)
  turning any adaptive BBS+ forger into a `(q + 1)`-SDH solver via Type-1 / Type-2 guessing.

## Main results

* `Cslib.Crypto.BBSPlusSig.isPPT_bbsToQSDHAdversary`: strict-PPT witness for
  `bbsToQSDHAdversary` at each fixed arity `r`.
* `Cslib.Crypto.BBSPlusSig.bbsPKWord_length_le`: bit-length bound for encoded `(d, pkWord)` inputs.
* `Cslib.Crypto.BBSPlusSig.bbsVectorEufCma_mass_le`: concrete per-parameter `ℝ≥0∞` EUF-CMA mass
  bound against query-bounded forgers.
* `Cslib.Crypto.BBSPlusSig.bbsVectorEufCma_of_qsdhHard`: adaptive EUF-CMA security of word-level
  BBS+ vector signatures under `BonehBoyenSig.QSDHHard` (for fixed `r`, uniform in the security
  parameter `n` and adversary/query-bound polynomial).

## Scope

* **Standard EUF-CMA (not strong EUF-CMA):** the winning predicate checks that the forged canonical
  message vector was never submitted to the signing oracle (`!queried.contains msgWord`);
  re-randomizing an existing signature on a queried message is out of scope.
* **Fixed arity `r`:** the reduction `bbsToQSDHAdversary`, its strict-PPT certificate
  `isPPT_bbsToQSDHAdversary`, and `bbsVectorEufCma_of_qsdhHard` hold for each fixed message-vector
  arity `r : ℕ`, with polynomial runtime/query bounds depending on `r` rather than uniform in `r`.
* **Full-`ZMod q` generator sampling and nonzero key/signing remaps:** `bbsVectorKeyGen` draws the
  exponents of `g₀, h₀, h_i` from full `ZMod q` (including `0`) via `P.G₀.sampleExp` and remaps
  `x ≡ 0 (mod q)` to `1` (`1 / q` statistical distance from uniform) so every generated public key
  satisfies the verifier's non-identity check `xWord != P.G₁.encode d 0`, while `bbsVectorSign`
  remaps `x + eRaw ≡ 0 (mod q)` to `1 - x` (`1 / q` statistical distance from a uniform draw).
* **Assumption status:** security is proved relative to the library-novel predicate
  `BonehBoyenSig.QSDHHard`, with no verified primary-source theorem locator registered.
-/

public section

namespace Cslib.Crypto.BBSPlusSig

open Internal Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF BonehBoyenSig

/-- Fixed-group adaptive EUF-CMA experiment for word-level BBS+ vector signatures over `r`-message
vectors in `(ZMod (P.G₀.order d)) ^ r`, passing `(d, pkWord)` to the forger via
`encProd P.G₀.encDesc encBits`. -/
@[expose] noncomputable def bbsVectorEufCmaFixed (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (ProbComp.eval (bbsVectorKeyGen P.toDecodablePairingGroupFamily d r n)).bind
    fun (pkWord, skWord) =>
      (ProbOracleComp.runWith
        (fun req queried => ProbComp.eval
          (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
            (bbsVectorSign P.toDecodablePairingGroupFamily n d r) skWord req queried))
        (adversary n
          (encProd P.G₀.encDesc encBits (d, pkWord))) []).map fun ((msgWord, sigWord), queried) =>
        isMsgVector (P.G₀.order d) r msgWord &&
          !queried.contains msgWord &&
          bbsVectorVerify P d r pkWord msgWord sigWord

/-- Asymptotic adaptive EUF-CMA security game for word-level BBS+ vector signatures relative to
group parameter setup `setup : ℕ → PMF P.G₀.Desc`. -/
@[expose] noncomputable def bbsVectorEufCmaGame (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (setup n).bind fun d => bbsVectorEufCmaFixed P d r adversary n

/-- Polynomial upper bound on the encoded BBS+ public-key length as a function of encoding
parameters `(c₀, c₁, d₀, d₁)`, message-vector arity `r`, and group-description length `L`. -/
@[expose] def bbsPKUpper (c₀ c₁ d₀ d₁ r L : ℕ) : ℕ :=
  let B₀ := c₀ * (L + 1) ^ d₀
  let B₁ := c₁ * (L + 1) ^ d₁
  2 * L + 2 + (2 * (2 * B₀ + 2 * (2 * B₀ + r * (2 * B₀ + 1) + 2) + 2) + B₁ + 2)

/-- Length upper bound on an encoded `(d, pkWord)` pair fed to a BBS+ forger when group
element encodings at descriptor `d` satisfy polynomial bounds `(c₀, d₀)` and `(c₁, d₁)`. -/
theorem bbsPKWord_length_le (P : PairingGroupFamily) {c₀ c₁ d₀ d₁ : ℕ}
    (d : P.G₀.Desc)
    (hbound₀ : ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (hbound₁ : ∀ u : P.G₁.Carrier d,
      (P.G₁.encode d u).length ≤ c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁)
    (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (pk₁ : P.G₁.Carrier d) :
    (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk₁⟩)).length ≤
      bbsPKUpper c₀ c₁ d₀ d₁ r (P.G₀.encDesc d).length := by
  have hg₀ := hbound₀ g₀
  have hh₀ := hbound₀ h₀
  have hpk := hbound₁ pk₁
  have hh := length_encList_le encBits (List.ofFn fun i : Fin r => P.G₀.encode d (h i))
    (b := c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀) fun w hw => by
      rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩
      exact hbound₀ (h i)
  simp only [List.length_ofFn] at hh
  unfold bbsPKUpper
  enc_len [encPKPayloadWord_apply, encGroupTripleWord_apply]

/-- Direct standard-model uniform strict-PPT reduction turning any adaptive word-level BBS+
forger into a `(q + 1)`-SDH solver for a fixed message-vector arity `r` (runtime and query bounds
depend on `r`). -/
noncomputable def bbsToQSDHAdversary (P : BiDecodablePairingGroupFamily) (r : ℕ)
    (adversary : Forger) : BonehBoyenSig.QSDHAdversary P.toPairingGroupFamily :=
  bbsToQSDHAdversaryImpl P r adversary

/-- `bbsToQSDHAdversary` is uniformly strict PPT (for each fixed arity `r`, with polynomial bounds
depending on `r`) whenever the input word forger is uniform oracle PPT. -/
theorem isPPT_bbsToQSDHAdversary (P : BiDecodablePairingGroupFamily) (r : ℕ) (adversary : Forger)
    (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    BonehBoyenSig.QSDHAdversary.IsPPT (bbsToQSDHAdversary P r adversary) :=
  isPPT_bbsToQSDHAdversaryImpl P r adversary hadv

private theorem bbsVectorEufCmaFixed_apply_true_le (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (x : ZMod (P.G₀.order d)),
      (adversary n (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
        P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
        P.G₁.encode d (x • P.G₁.generator d)⟩))).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (bbsVectorEufCmaFixed P d r adversary n) true ≤
      ((4 * qMax + 6 : ℕ) : ℝ≥0∞) *
        (qsdhExperimentAt P.toPairingGroupFamily d qMax (bbsToQSDHAdversary P r adversary) n) true +
      ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ +
      ((((2 * qMax + r + 3 + (4 * qMax + 6) * (qMax + 2 * r + 4) : ℕ) : ℝ≥0) /
        2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hprime.elim.ne_zero
  have hdiv2 : ∀ k : ℕ, (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      (k : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := fun k => by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_one_div]
  have hgame1 : (bbsVectorEufCmaFixed P d r adversary n) true ≤
      (bbsUniformWordGame P d r adversary n) true +
        (((r + 3 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
          (qMax : ℝ≥0∞) * (((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + (q : ℝ≥0∞)⁻¹) + (q : ℝ≥0∞)⁻¹) := by
    have h := (Game.apply_true_le_of_advantage_le (Game.closeTo_iff_advantage_le.mp
      (bbsVectorEufCmaFixed_closeTo_uniform P n d r qMax adversary hQ))).2
    refine h.trans_eq (congrArg _ ?_)
    simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, hdiv2, one_div,
      ENNReal.coe_inv hq0, q]
  have hgame2 : (bbsQsdhIdealVecGame P r n d qMax adversary) true ≤
      (qsdhExperimentAt P.toPairingGroupFamily d qMax (bbsToQSDHAdversary P r adversary) n) true +
        ((qMax + 2 * r + 4 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have h := (Game.apply_true_le_of_advantage_le (Game.closeTo_iff_advantage_le.mp
      (bbsQsdhExp_closeTo_vecGame P r n d qMax adversary))).1
    rwa [hdiv2] at h
  have htwo := qsdhIdealVecGame_two_mul_apply_true P r n d qMax adversary
  have hmul : (dyadicSize qMax : ℝ≥0∞) *
      (bbsQsdhIdealVecBranch P r n d qMax adversary true) true ≤
      ((4 * qMax + 4 : ℕ) : ℝ≥0∞) * (bbsQsdhIdealVecGame P r n d qMax adversary) true :=
    (mul_le_mul (Nat.cast_le.mpr (dyadicSize_le qMax)) (le_add_self.trans_eq htwo.symm)
      zero_le zero_le).trans_eq (by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring)
  have hcomb : (bbsUniformWordGame P d r adversary n) true ≤
      ((4 * qMax + 6 : ℕ) : ℝ≥0∞) * (bbsQsdhIdealVecGame P r n d qMax adversary) true +
        (((2 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ +
          (((qMax * qMax + 3 * qMax : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ +
            (qMax : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))) :=
    ((bbsUniformWordGame_apply_true_le_type1_add_type2 P d r adversary n).trans
      (add_le_add ((bbsRed_false_avg_type1_le P d r n qMax adversary (fun x w => hQ _ _ _ x)).trans
          (add_le_add (le_self_add.trans_eq htwo.symm) le_rfl))
        ((bbsRed_true_avg_type2_le P d r n qMax adversary (fun x w => hQ _ _ _ x)).trans
          (add_le_add hmul le_rfl)))).trans_eq (by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring)
  refine (hgame1.trans (add_le_add
    (hcomb.trans (add_le_add (mul_le_mul_of_nonneg_left hgame2 zero_le) le_rfl))
    le_rfl)).trans_eq ?_
  rw [hdiv2]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Concrete per-security-parameter probability bound for fixed-arity vector BBS+ EUF-CMA
against any query-bounded forger (`qMax` signing-oracle queries on every supported group and valid
public key): the win probability reduces to `(4 * qMax + 6)` times the `(qMax + 1)`-SDH experiment
with the extracted reduction `bbsToQSDHAdversary`, plus the explicit guess-order and `2⁻ⁿ` slack
terms. -/
theorem bbsVectorEufCma_mass_le (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ d ∈ (setup n).support, ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
      (x : ZMod (P.G₀.order d)),
      (adversary n (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
        P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
        P.G₁.encode d (x • P.G₁.generator d)⟩))).IsQueryBounded qMax) :
    let red := bbsToQSDHAdversary P r adversary
    (bbsVectorEufCmaGame P setup r adversary n) true ≤
      ((4 * qMax + 6 : ℕ) : ℝ≥0∞) *
        (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => qMax + 1) setup red n) true +
      ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0∞) *
        (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
          (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) true +
      ((((2 * qMax + r + 3 + (4 * qMax + 6) * (qMax + 2 * r + 4) : ℕ) : ℝ≥0) /
        2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro red
  have hconst (c : ℝ≥0∞) : c = ∑' d : P.G₀.Desc, setup n d * c := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [BonehBoyenSig.qsdhGame_qsdhGuessGen_apply_true, bbsVectorEufCmaGame,
    BonehBoyenSig.qsdhGame]
  simp only [PMF.monad_bind_eq_bind]
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    hconst ((((2 * qMax + r + 3 + (4 * qMax + 6) * (qMax + 2 * r + 4) : ℕ) : ℝ≥0) /
      2 ^ n : ℝ≥0) : ℝ≥0∞), ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun d => ?_
  by_cases hd : d ∈ (setup n).support
  · have henn := bbsVectorEufCmaFixed_apply_true_le P d r n qMax adversary (hQ d hd)
    simp only [qsdhExperimentAt, BonehBoyenSig.qsdhGame, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind] at henn
    refine (mul_le_mul_of_nonneg_left henn zero_le).trans_eq ?_
    simp only [mul_add, mul_left_comm (setup n d), PMF.monad_pure_eq_pure, red]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hd]

/-- Fixed-arity word-level adaptive EUF-CMA security of vector BBS+ signatures under the
library-novel predicate `BonehBoyenSig.QSDHHard` (the reduction and polynomial bounds depend on
the fixed message-vector arity `r`, so uniformity over `r` is not claimed here): against any
uniform oracle-PPT word forger `adversary` receiving `(d, pk)` and querying the vector signing
oracle over `(ZMod (P.G₀.order d)) ^ r`, for any setup distribution `setup` with polynomially
bounded group descriptions, the probability of a valid forgery on an unqueried message vector is
negligible. -/
theorem bbsVectorEufCma_of_qsdhHard (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (hHard : BonehBoyenSig.QSDHHard P.toPairingGroupFamily setup)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible fun n => Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) := by
  obtain ⟨c₀, d₀, hbound₀⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, d₁, hbound₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cq, dq, hqb⟩ := hadv.query_bounds
  obtain ⟨upper, hupperPoly, hupper⟩ := hdescBound
  let polyQ : ℕ → ℕ := fun n => cq * (n + bbsPKUpper c₀ c₁ d₀ d₁ r (upper n) + 2) ^ dq
  have _hpkPoly : PolynomiallyBounded fun n => bbsPKUpper c₀ c₁ d₀ d₁ r (upper n) := by
    dsimp only [bbsPKUpper]
    fun_prop
  have _hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  let red := bbsToQSDHAdversary P r adversary
  have hredNeg : Negligible fun n =>
      Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily
        (fun n => polyQ n + 1) setup red n) :=
    hHard (fun n => polyQ n + 1) (by fun_prop) red
      (isPPT_bbsToQSDHAdversary P r adversary hadv)
  have hguessNeg : Negligible fun n =>
      Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
        (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) :=
    hHard (fun _ => 0) (by fun_prop) (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily)
      (BonehBoyenSig.isPPT_qsdhGuessGen P.toPairingGroupFamily)
  have hle : ∀ n, (Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) : ℝ) ≤
      ((4 * polyQ n + 6 : ℕ) : ℝ) *
        (Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily
          (fun n => polyQ n + 1) setup red n) : ℝ) +
      ((polyQ n * polyQ n + 6 * polyQ n + 2 : ℕ) : ℝ) *
        (Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
          (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) : ℝ) +
      ((2 * polyQ n + r + 3 + (4 * polyQ n + 6) * (polyQ n + 2 * r + 4) : ℕ) : ℝ) / 2 ^ n := by
    intro n
    have hQ : ∀ d ∈ (setup n).support, ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
        (x : ZMod (P.G₀.order d)),
        (adversary n (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
          P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
          P.G₁.encode d (x • P.G₁.generator d)⟩))).IsQueryBounded (polyQ n) := fun d hd g₀ h₀ h x =>
      have hlen := bbsPKWord_length_le P.toPairingGroupFamily d (hbound₀ d) (hbound₁ d) r
        g₀ h₀ h (x • P.G₁.generator d)
      have hup : bbsPKUpper c₀ c₁ d₀ d₁ r (P.G₀.encDesc d).length ≤
          bbsPKUpper c₀ c₁ d₀ d₁ r (upper n) := by
        have := hupper n d hd
        dsimp only [bbsPKUpper]
        gcongr
      ((hqb n _).1).mono (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
    have hcoe := bbsVectorEufCma_mass_le P setup r n (polyQ n) adversary hQ
    simp only [← Game.coe_succProbability_ennreal] at hcoe
    ennreal_to_real at hcoe
    exact_mod_cast hcoe
  negligible using hle

end Cslib.Crypto.BBSPlusSig
