/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Security
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security, finite-control bounds, and sharpness for `DesignatedVerifierSig`

Provides finite-control discrete-logarithm EUF-CMA bounds, non-vacuous `< 1` parameter regimes,
unconditional query-bounded floors, small-key/small-order refutations, and adaptive interactive
non-transferability bounds and bias witnesses complementing
`CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Scheme` and
`CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Security`:

* **Finite-control EUF-CMA bounds and asymptotic recovery (`dvsNativeROMScheme`):**
  - `dvsConcreteError` captures the concrete discrete-log EUF-CMA loss surface matching
    `DecodablePrimeOrderGroupFamily.eufCma_dvsNative_pointwise_le`, with no `2 ^ w ≤ F.order d`
    restriction, and `dvsConcreteError_lt_one` verifies an explicit `< 1` regime.
  - `exists_wordEufCmaGame_dvsNative_le_of_controlWithin` unpacks any uniform strict oracle-PPT
    word forger `A` into a compiled saved-coin budget `savedCoinBudget c e keyC keyD n` and
    extracts a finite-control `ControlProfile` `B` existentially *after* `A` and `description` via
    `exists_withinControlProfile_of_isPPTOn` (`WithinDiscreteLogControl`); an explicit `(t, q) ↦ B`
    control-overhead map from an adversary's finite budget remains open under `#4088` and `#5285`.
  - `eufCma_dvsNativeROMScheme_of_controlWithin` recovers asymptotic `ROMSignature.EUFCMA` from
    concrete `WithinDiscreteLogControl` bounds via `discreteLog_of_controlWithin`.
* **Query-bounded EUF-CMA floors, weak-key attacks, and small-order refutations** (original
  concrete witnesses):
  - `succProbability_wordEufCmaGame_dvsNative_zeroQuery_le` bounds any `0`-query (possibly
    uncomputable) forger unconditionally by `(F.order d)⁻¹ + (2 ^ w)⁻¹`, tightening to exact
    `(2 ^ w)⁻¹` when `2 ^ w ≤ F.order d`
    (`succProbability_wordEufCmaGame_dvsNative_zeroQuery_le_of_le`).
  - `dvsZeroQueryForger` (`0` queries) wins with probability at least `(2 ^ w)⁻¹` (exact when
    `2 ^ w ≤ F.order d`), refuting `ROMSignature.EUFCMA` whenever `(2 ^ width ·)⁻¹` is not
    negligible (`not_wordEUFCMA_dvsNative_of_not_negligible`).
  - `dvsZeroKeyForger` (`1` external hash query) reads `d` from `DVSPublicKey.descWord` via
    `decodeDesc` and exploits degenerate `skS = 0 ∨ skV = 0` keys, winning with probability at
    least `(2 * q - 1) / q ^ 2` under ideal keys and `(2 * q - 1) / q ^ 2 - 2 / 2 ^ n` against
    `dvsNativeROMScheme`, strictly beating the `0`-query upper bound `q⁻¹ + (2 ^ w)⁻¹` whenever
    `2 * q < 2 ^ w` and `n` is large enough.
  - `dvsBruteForger` (`1` external hash query) reads `d` from `DVSPublicKey.descWord` via
    `decodeDesc` and recovers `skS` via `findExpAux` when `F.order (description n) ≤ M`, winning
    with probability `1` under ideal keys and at least `1 - 2 / 2 ^ n` against
    `dvsNativeROMScheme`, refuting `ROMSignature.EUFCMA` on any bounded-order schedule without
    assuming `ComputableInPolyTime description` (`not_wordEUFCMA_dvsNative_of_bounded_order`).
* **Concrete adaptive interactive non-transferability (`dvsSignOrROOracle`):**
  - `dvsNonTransfer_indistinguishableWithin_of_signQueries` packages
    `advantage_dvsROMSign_simSign_le` as `Game.IndistinguishableWithin` with concrete error
    `6 * Q / 2 ^ n` for `Q` adaptive signing queries and arbitrarily many adaptive RO queries.
  - `dvsOneSignZeroS1Distinguisher` (`1` signing query at fixed `skS = skV = 1` and deterministic
    all-zero RO reply, checking `s₁ = 0`) achieves exact distinguishing advantage
    `((q - M % q) * (M / q)) / M ^ 2` (`M := 2 ^ (n + (encNat q).length)`), strictly positive
    for every `n : ℕ` whenever `3 ≤ q`. Because this advantage is strictly smaller than `1 / M`
    (`< 1 / (q * 2 ^ n)`), it establishes non-zero `sampleExp` bias (refuting exact `ε = 0` for
    arbitrary `reply`, and scaling as `Θ_q(2⁻ⁿ)` at fixed `q`) rather than `Ω(1 / 2 ^ n)`
    uniformly in `q` or against a uniform RO for `w > 0`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.dvsConcreteError`
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsZeroQueryForger`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dvsZeroKeyForger`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dvsBruteForger`
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsNonTransferRealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dvsNonTransferSimGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dvsOneSignZeroS1Distinguisher`

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.dvsConcreteError_lt_one`,
  `DecodablePrimeOrderGroupFamily.exists_wordEufCmaGame_dvsNative_le_of_controlWithin`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.eufCma_dvsNativeROMScheme_of_controlWithin`
* `DecodablePrimeOrderGroupFamily.succProbability_wordEufCmaGame_dvsNative_zeroQuery_le`,
  `DecodablePrimeOrderGroupFamily.succProbability_wordEufCmaGame_dvsNative_zeroQuery_le_of_le`
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_wordEUFCMA_dvsNative_of_not_negligible`,
  `DecodablePrimeOrderGroupFamily.inv_two_pow_le_succProbability_wordEufCmaGame_dvsZeroQueryForger`,
  `DecodablePrimeOrderGroupFamily.succProbability_wordEufCmaGame_dvsIdeal_dvsZeroKeyForger_ge`,
  `DecodablePrimeOrderGroupFamily.succProbability_wordEufCmaGame_dvsNative_dvsZeroKeyForger_ge`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.wordEufCmaGame_dvsIdeal_dvsBruteForger_eq_pure_true`,
  `DecodablePrimeOrderGroupFamily.succProbability_wordEufCmaGame_dvsNative_dvsBruteForger_ge`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_wordEUFCMA_dvsNative_of_bounded_order`
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsNonTransfer_indistinguishableWithin_of_signQueries`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_dvsNonTransfer_oneSignZeroS1_eq`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_dvsNonTransfer_oneSignZeroS1_pos`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 10.5 (`DiscreteLog`) and 19.6.1.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

variable (F : PrimeOrderGroupFamily)

/-! ### 1. Finite-control discrete-log EUF-CMA bounds and `< 1` regime -/

/-- Concrete discrete-logarithm EUF-CMA security loss for `dvsNativeROMScheme` matching
`eufCma_dvsNative_pointwise_le` at saved-coin query budget `budget`, security parameter `n`,
challenge bit-width `w`, group order `order`, and discrete-logarithm bound `εDL`. -/
@[expose] noncomputable def dvsConcreteError (budget n w order : ℕ) (εDL : ℝ) : ℝ :=
  ((9 * budget + 2 : ℕ) : ℝ) / 2 ^ n + (budget + 1 : ℝ) / 2 ^ w +
    √((budget + 1 : ℝ) * (2 * (εDL + 1 / 2 ^ n) + (1 / (order : ℝ) + 1 / 2 ^ w))) +
    (2 * budget * budget : ℝ) / order

/-- Explicit non-vacuous `< 1` regime check for `dvsConcreteError`: under `0 < order` and
`0 ≤ εDL`, once the linear, square-root, and collision error terms satisfy the `1 / 8`, `1 / 4`,
and `1 / 8` bounds, `(budget + 1 : ℝ) / 2 ^ w < 1 / 4` follows automatically and
`dvsConcreteError < 1`. -/
theorem dvsConcreteError_lt_one {budget n w order : ℕ} {εDL : ℝ}
    (hord : 0 < order) (hDL : 0 ≤ εDL)
    (h1 : ((9 * budget + 2 : ℕ) : ℝ) / 2 ^ n ≤ 1 / 8)
    (h3 : (budget + 1 : ℝ) * (2 * (εDL + 1 / 2 ^ n) + (1 / (order : ℝ) + 1 / 2 ^ w)) ≤ 1 / 4)
    (h4 : (2 * budget * budget : ℝ) / order ≤ 1 / 8) :
    dvsConcreteError budget n w order εDL < 1 := by
  have hord_pos : (0 : ℝ) < order := by exact_mod_cast hord
  have hpos : (0 : ℝ) < (budget + 1 : ℝ) * (2 * (εDL + 1 / 2 ^ n) + 1 / order) := by positivity
  have h2 : (budget + 1 : ℝ) / 2 ^ w < 1 / 4 := by
    have : (budget + 1 : ℝ) / 2 ^ w =
        (budget + 1 : ℝ) * (2 * (εDL + 1 / 2 ^ n) + (1 / (order : ℝ) + 1 / 2 ^ w)) -
          (budget + 1 : ℝ) * (2 * (εDL + 1 / 2 ^ n) + 1 / order) := by ring
    linarith
  have hsqrt :
      √((budget + 1 : ℝ) * (2 * (εDL + 1 / 2 ^ n) + (1 / (order : ℝ) + 1 / 2 ^ w))) ≤ 1 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  unfold dvsConcreteError
  linarith

/-- Explicit `0`-query uniform strict oracle-PPT word forger outputting an empty message and the
all-zero signature `encDVSSigWord ⟨[], [], [], []⟩`. -/
@[expose] def dvsZeroQueryForger (_ : ℕ) (_ : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) :=
  pure ([], encDVSSigWord ⟨[], [], [], []⟩)

/-- `dvsZeroQueryForger` is uniform strict oracle-PPT. -/
theorem isOraclePPT_dvsZeroQueryForger :
    IsOraclePPT (encProd encBits encBits) dvsZeroQueryForger := by
  realize_ppt [dvsZeroQueryForger]

/-- `dvsZeroQueryForger` issues zero external oracle queries at every `(n, pk)`. -/
theorem isQueryBounded_dvsZeroQueryForger (n : ℕ) (pk : List Bool) :
    (dvsZeroQueryForger n pk).IsQueryBounded 0 :=
  .pure _ 0

/-! ### 1b. `1`-query weak-key and bounded-order brute-force forger programs -/

/-- Explicit `1`-hash-query (`0`-signing-query) weak-key forger exploiting degenerate `skS = 0` or
`skV = 0` keys from `dvsNativeKeyGen` by decoding `d` from `DVSPublicKey.descWord`, setting
commitments `(R₁, R₂) = (0 • g, 0 • g)`, and signing the resulting challenge on whichever public
key equals `F.encode d (0 • g)`. -/
@[expose] def dvsZeroKeyForger (decodeDesc : List Bool → F.Desc) (width : ℕ → ℕ) (n : ℕ)
    (pkWord : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let pk := dvsPKDecoder.decode pkWord
  let d := decodeDesc pk.descWord
  let zeroPk := F.schnorrCommitBits (d, [])
  let c ← List.take (width n) <$>
    ProbOracleComp.query
      (true, encDVSHashQuery ⟨pk.descWord, pk.pkSWord, pk.pkVWord, zeroPk, zeroPk, []⟩)
  let cWord := (ofBits c % F.order d).bits
  if pk.pkSWord == zeroPk then
    return ([], encDVSSigWord ⟨cWord, [], [], []⟩)
  else
    return ([], encDVSSigWord ⟨[], [], cWord, []⟩)

/-- Encoding the zero commitment `F.schnorrCommitBits (decodeDesc pk.descWord, [])` is computable
in polynomial time. -/
private theorem computableInPolyTime_schnorrCommitZero {decodeDesc : List Bool → F.Desc}
    (hDesc : ComputableInPolyTime decodeDesc encBits F.encDesc) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        F.schnorrCommitBits (decodeDesc (dvsPKDecoder.decode p.2).descWord, []))
      (encProd encUnary encBits) encBits := by
  have hd : ComputableInPolyTime
      (fun p : ℕ × List Bool => decodeDesc (dvsPKDecoder.decode p.2).descWord)
      (encProd encUnary encBits) F.encDesc :=
    hDesc.comp (by fun_prop)
  fun_prop

private theorem schnorrCommitBits_nil_eq_zero (d : F.Desc) :
    F.schnorrCommitBits (d, []) =
      F.encode d ((0 : ZMod (F.order d)) • F.generator d) := by
  have h0 : ([] : List Bool) = F.encScalar d 0 := by
    simp [PrimeOrderGroupFamily.encScalar, encNat]
  rw [h0, F.schnorrCommitBits_encScalar]

/-- `dvsZeroKeyForger` is uniform strict oracle-PPT whenever `decodeDesc` and `width` are
computable in polynomial time (without assuming the group schedule is computable). -/
theorem isOraclePPT_dvsZeroKeyForger {decodeDesc : List Bool → F.Desc}
    (hDesc : ComputableInPolyTime decodeDesc encBits F.encDesc)
    {width : ℕ → ℕ} (hWidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (F.dvsZeroKeyForger decodeDesc width) := by
  have hd : ComputableInPolyTime
      (fun p : ℕ × List Bool => decodeDesc (dvsPKDecoder.decode p.2).descWord)
      (encProd encUnary encBits) F.encDesc :=
    hDesc.comp (by fun_prop)
  have hcom := F.computableInPolyTime_schnorrCommitZero hDesc
  realize_ppt [dvsZeroKeyForger]

/-- `dvsZeroKeyForger` makes at most `1` external query on every `pk`. -/
theorem isQueryBounded_dvsZeroKeyForger (decodeDesc : List Bool → F.Desc) (width : ℕ → ℕ)
    (n : ℕ) (pk : List Bool) :
    (F.dvsZeroKeyForger decodeDesc width n pk).IsQueryBounded 1 := by
  unfold dvsZeroKeyForger
  dsimp only
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) _ (1 + 0)
  refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isCostBounded_query (fun _ => 1) _)).bind fun _ => ?_
  split_ifs <;> exact .pure _ 0

/-- Explicit `1`-hash-query (`0`-signing-query) brute-force discrete-logarithm forger decoding `d`
from `DVSPublicKey.descWord`, recovering `skS` via `F.findExpAux` on `pkS` up to bound `M`,
querying `(descWord, pkS, pkV, 0 • g, 0 • g, [])` once, and emitting a valid `c₁`-branch forgery. -/
@[expose] def dvsBruteForger (M : ℕ) (decodeDesc : List Bool → F.Desc) (width : ℕ → ℕ) (n : ℕ)
    (pkWord : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let pk := dvsPKDecoder.decode pkWord
  let d := decodeDesc pk.descWord
  let skWords := F.findExpAux d pk.pkSWord M
  let zeroPk := F.schnorrCommitBits (d, [])
  let c ← List.take (width n) <$>
    ProbOracleComp.query
      (true, encDVSHashQuery ⟨pk.descWord, pk.pkSWord, pk.pkVWord, zeroPk, zeroPk, []⟩)
  let cWord := (ofBits c % F.order d).bits
  let sWord := F.schnorrRespondBits (d, skWords, [], cWord)
  return ([], encDVSSigWord ⟨cWord, sWord, [], []⟩)

/-- `dvsBruteForger` is uniform strict oracle-PPT for each fixed bound `M` whenever `decodeDesc`
and `width` are computable in polynomial time (without assuming the group schedule is
computable). -/
theorem isOraclePPT_dvsBruteForger (M : ℕ) {decodeDesc : List Bool → F.Desc}
    (hDesc : ComputableInPolyTime decodeDesc encBits F.encDesc)
    {width : ℕ → ℕ} (hWidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (F.dvsBruteForger M decodeDesc width) := by
  have hd : ComputableInPolyTime
      (fun p : ℕ × List Bool => decodeDesc (dvsPKDecoder.decode p.2).descWord)
      (encProd encUnary encBits) F.encDesc :=
    hDesc.comp (by fun_prop)
  have hcom := F.computableInPolyTime_schnorrCommitZero hDesc
  realize_ppt [dvsBruteForger]

/-- `dvsBruteForger` makes at most `1` external query on every public key. -/
theorem isQueryBounded_dvsBruteForger (M : ℕ) (decodeDesc : List Bool → F.Desc) (width : ℕ → ℕ)
    (n : ℕ) (pk : List Bool) :
    (F.dvsBruteForger M decodeDesc width n pk).IsQueryBounded 1 := by
  unfold dvsBruteForger
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isCostBounded_query _ _)).bind fun _ => .pure _ 0

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature Cslib.Crypto.PrimeOrderGroupFamily
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

variable (F : DecodablePrimeOrderGroupFamily)

/-- **Existential finite-control concrete EUF-CMA bound for `dvsNativeROMScheme`:** for every
uniform strict oracle-PPT word forger `A` (receiving `F.encDesc (description n)` in
`DVSPublicKey.descWord`), polynomial-length deterministic group schedule `description`, and
polynomial-time challenge width `width`, unpacking `A` gives a compiled saved-coin native machine
and budget `savedCoinBudget c e keyC keyD` and extracts a polynomially bounded `ControlProfile` `B`
(existentially after `A` and `description`, independent of `εDL`; an explicit `(t, q) ↦ B`
overhead map remains open under `#4088` and `#5285`) bounding `wordEufCmaGame` at every `n` by
`dvsConcreteError` for every `WithinDiscreteLogControl` bound `εDL` (with no
`2 ^ width n ≤ F.order (description n)` assumption). Randomized setups are out of scope. -/
theorem exists_wordEufCmaGame_dvsNative_le_of_controlWithin
    {description : ℕ → F.Desc}
    (hDesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hWidth : ComputableInPolyTime width encUnary encUnary)
    {A : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hA : IsOraclePPT (encProd encBits encBits) A) :
    ∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ {εDL : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (F.discreteLogGame fun m => PMF.pure (description m))
          F.WithinDiscreteLogControl εDL →
        ∀ n : ℕ,
          (Game.succProbability (wordEufCmaGame (encBitString (width n))
              (F.dvsNativeROMScheme n (description n) (width n)) (A n)) : ℝ) ≤
            dvsConcreteError (savedCoinBudget c e keyC keyD n) n (width n)
              (F.order (description n)) (εDL n B) := by
  obtain ⟨keyC, keyD, hkeyLen⟩ := F.exists_dvsNativeKeyGen_length_bound description hDesc
  obtain ⟨k, Control, _, machine, c, e, -, hgame⟩ :=
    ROMSignature.exists_eufCmaGame_savedCoinForger hkeyLen hA
  obtain ⟨B, hBpoly, hBwithin⟩ := exists_withinControlProfile_of_isPPTOn
    (F.isPPTOn_dvsForkingAdversary machine c e keyC keyD hWidth)
  refine ⟨c, e, keyC, keyD, B, hBpoly, fun {εDL} hDL n => ?_⟩
  obtain ⟨-, hword⟩ := hgame n (BitString (width n)) (encBitString (width n))
    (F.dvsNativeROMScheme n (description n) (width n)) rfl
  rw [hword]
  refine (F.eufCma_dvsNative_pointwise_le description machine c e keyC keyD width n).trans ?_
  have hdl := NNReal.coe_le_coe.mpr (hDL n B _ (hBwithin n))
  unfold dvsConcreteError
  gcongr

/-- **Asymptotic EUF-CMA recovery from finite-control `WithinDiscreteLogControl` bounds:**
if `F.discreteLogGame` on the deterministic setup `PMF.pure (description n)` obeys a concrete
`Game.SuccWithin` bound `εDL` that is negligible for every polynomially bounded `ControlProfile`,
then `dvsNativeROMScheme` (embedding `F.encDesc (description n)` in `DVSPublicKey.descWord`)
satisfies `ROMSignature.EUFCMA`. Randomized setups are out of scope. -/
theorem eufCma_dvsNativeROMScheme_of_controlWithin
    {description : ℕ → F.Desc}
    (hDesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hWidthNeg : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hDL : Game.SuccWithin (F.discreteLogGame fun m => PMF.pure (description m))
      F.WithinDiscreteLogControl εDL)
    (hNeg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDL n B) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.dvsNativeROMScheme n (description n) (width n)) :=
  DiscreteLog.eufCma_dvsNativeROMScheme (F.discreteLog_of_controlWithin hDL hNeg)
    hDesc hWidth hWidthNeg

/-! ### 2. Unconditional `0`-query bounds and guessing sharpness -/

private theorem wordEufCmaGame_dvsEncoded_zeroQuery_eq (d : F.Desc) (w : ℕ)
    (keyLaw : PMF (List Bool × List Bool))
    (randLaw : PMF (DesignatedVerifierSig.Rand (F.order d)))
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hzero : ∀ pk : List Bool, (adv pk).IsQueryBounded 0) :
    wordEufCmaGame (encBitString w) (F.dvsEncodedROMScheme d w keyLaw randLaw) adv =
      keyLaw.bind fun keys =>
        (ProbOracleComp.runWith (fun (_ : Bool × List Bool)
          (st : List (List Bool × BitString w) × List (List Bool)) => PMF.pure ([], st))
          (adv keys.1) ([], [])).bind fun res =>
            (PMF.uniformOfFintype (BitString w)).bind fun c =>
              PMF.pure
                (F.dvsPublicKeyValid d keys.1 && F.dvsVerifyBits d res.1.2 (List.ofFn c)) := by
  rw [wordEufCmaGame_eq_handler_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  dsimp only
  let dummyRaw : Bool × List Bool →
      StateT (List (List Bool × BitString w) × List (List Bool)) PMF (List Bool) :=
    fun _ st => PMF.pure ([], st)
  rw [run_interpret_routeWordProgram,
    ProbOracleComp.runWith_of_isQueryBounded_zero _ dummyRaw (hzero pk) ([], [])]
  refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  have hst := ProbOracleComp.snd_eq_of_mem_support_runWith_zero dummyRaw (hzero pk) ([], []) hx
  dsimp only [dvsEncodedROMScheme, dvsVerifyIdeal]
  by_cases hvalid : F.dvsPublicKeyValid d pk && F.dvsSigWordValid d x.1.2
  · have hpk : F.dvsPublicKeyValid d pk = true := (Bool.and_eq_true _ _).mp hvalid |>.1
    have hsig : F.dvsSigWordValid d x.1.2 = true := (Bool.and_eq_true _ _).mp hvalid |>.2
    simp only [hpk, hsig, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.true_and, hst, OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.monad_map_eq_map]
    rw [ROMSignature.run_oracle_of_lookup_eq_none (cache := []) rfl]
    simp only [pmf_norm, List.contains_nil, Bool.not_false, Bool.and_true]
  · have hrej : ∀ c : BitString w,
        (F.dvsPublicKeyValid d pk && F.dvsVerifyBits d x.1.2 (List.ofFn c)) = false := fun c => by
      simp only [dvsVerifyBits, ← Bool.and_assoc]
      rw [Bool.eq_false_iff.mpr hvalid, Bool.false_and]
    simp [hvalid, hst, hrej]

/-- **Unconditional `0`-query EUF-CMA upper bound for `dvsNativeROMScheme`:** every `0`-query
word forger (making neither signing nor hash queries, regardless of runtime) succeeds with
probability at most `(F.order d)⁻¹ + (2 ^ w)⁻¹`, with no `2 ^ w ≤ F.order d` restriction. -/
theorem succProbability_wordEufCmaGame_dvsNative_zeroQuery_le
    (n : ℕ) (d : F.Desc) (w : ℕ)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hzero : ∀ pk : List Bool, (adv pk).IsQueryBounded 0) :
    Game.succProbability (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w) adv) ≤
      (F.order d : ℝ≥0)⁻¹ + (2 ^ w : ℝ≥0)⁻¹ := by
  have hle :
      (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w) adv) true ≤
        (((F.order d : ℝ≥0)⁻¹ + (2 ^ w : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [dvsNativeROMScheme, F.wordEufCmaGame_dvsEncoded_zeroQuery_eq d w _ _ adv hzero]
    refine Probability.PMF.bind_apply_le_on_support _ fun keys _ =>
      Probability.PMF.bind_apply_le_on_support _ fun x _ => ?_
    let sw := dvsSigWordDecoder.decode x.1.2
    let r : ZMod (F.order d) := ofBits sw.c1Word + ofBits sw.c2Word
    refine (Probability.PMF.bind_apply_mono_on_support
      (g := fun c => PMF.pure (decide (r = (ofBits (List.ofFn c) : ZMod (F.order d)))))
      _ true fun c _ => ?_).trans ?_
    · by_cases h : F.dvsPublicKeyValid d keys.1 && F.dvsVerifyBits d x.1.2 (List.ofFn c)
      · have hv := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).2).2
        have hr : r = (ofBits (List.ofFn c) : ZMod (F.order d)) := by
          simpa only [r, sw, beq_iff_eq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_add] using hv
        simp [h, hr]
      · simp [h]
    · rw [show (fun c : BitString w =>
            PMF.pure (decide (r = (ofBits (List.ofFn c) : ZMod (F.order d))))) =
          PMF.pure ∘ fun c => decide (r = (ofBits (List.ofFn c) : ZMod (F.order d))) from rfl,
        PMF.bind_pure_comp]
      simpa [one_div, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne (F.order d))),
        ENNReal.coe_inv (pow_ne_zero w two_ne_zero)] using bad_dvsChallenge_le (F.order d) w r
  ennreal_to_nnreal at hle
  simpa [Game.succProbability] using hle

/-- Tighter unconditional `0`-query EUF-CMA upper bound when `2 ^ w ≤ F.order d`: without
modular wrap-around, every `0`-query forger wins with probability at most `(2 ^ w)⁻¹`, matching
`dvsZeroQueryForger`. -/
theorem succProbability_wordEufCmaGame_dvsNative_zeroQuery_le_of_le
    (n : ℕ) (d : F.Desc) (w : ℕ) (hw : 2 ^ w ≤ F.order d)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hzero : ∀ pk : List Bool, (adv pk).IsQueryBounded 0) :
    Game.succProbability (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w) adv) ≤
      (2 ^ w : ℝ≥0)⁻¹ := by
  have hle :
      (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w) adv) true ≤
        (Fintype.card (BitString w) : ℝ≥0∞)⁻¹ := by
    rw [dvsNativeROMScheme, F.wordEufCmaGame_dvsEncoded_zeroQuery_eq d w _ _ adv hzero]
    refine Probability.PMF.bind_apply_le_on_support _ fun keys _ =>
      Probability.PMF.bind_apply_le_on_support _ fun x _ => ?_
    have hsub : {c : BitString w |
        (F.dvsPublicKeyValid d keys.1 &&
          F.dvsVerifyBits d x.1.2 (List.ofFn c)) = true}.Subsingleton := by
      intro c₁ hc₁ c₂ hc₂
      simp only [Set.mem_ofPred_eq, dvsVerifyBits, Bool.and_eq_true, beq_iff_eq,
        ← ZMod.natCast_eq_natCast_iff'] at hc₁ hc₂
      exact (F.challengeEmbedding d hw).injective (hc₁.2.2.symm.trans hc₂.2.2)
    exact Probability.PMF.uniformOfFintype_bind_pure_apply_true_le hsub
  ennreal_to_nnreal at hle
  simpa [Game.succProbability, BitString] using hle

/-- **`0`-query guessing lower bound:** `dvsZeroQueryForger` wins `wordEufCmaGame` on
`dvsNativeROMScheme n d w` with probability at least `(2 ^ w)⁻¹` across all `n, d, w` (exact
`(2 ^ w)⁻¹` whenever `2 ^ w ≤ F.order d`). -/
theorem inv_two_pow_le_succProbability_wordEufCmaGame_dvsZeroQueryForger
    (n : ℕ) (d : F.Desc) (w : ℕ) :
    (2 ^ w : ℝ≥0)⁻¹ ≤
      Game.succProbability (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w)
        (dvsZeroQueryForger n)) := by
  have hle :
      (((2 ^ w : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
        (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w)
          (dvsZeroQueryForger n)) true := by
    rw [dvsNativeROMScheme, F.wordEufCmaGame_dvsEncoded_zeroQuery_eq d w _ _ (dvsZeroQueryForger n)
      (isQueryBounded_dvsZeroQueryForger n)]
    refine Probability.PMF.le_bind_apply_on_support _ fun keys hkeys => ?_
    have hpk : F.dvsPublicKeyValid d keys.1 = true := by
      supp_cases hkeys [PrimeOrderGroupFamily.eval_dvsNativeKeyGen] with ⟨_, -, _, -, rfl⟩
      rw [F.dvsPublicKeyValid_encDVSPublicKey]
      simp [F.isElem_encode]
    simp only [dvsZeroQueryForger, ProbOracleComp.runWith_pure, PMF.pure_bind, hpk, Bool.true_and]
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (fun _ : Fin w => false))
    have h0 : ofBits [] = 0 := ofBits_replicate_false 0
    have hb0 : (0 : ℕ).bits = [] := rfl
    rw [dvsVerifyBits, dvsSigWordValid_encDVSSigWord, dvsSigWordDecoder.decode_enc,
      List.ofFn_const, ofBits_replicate_false]
    simp [h0, hb0, (F.prime_order d).pos, BitString,
      ENNReal.coe_inv (pow_ne_zero w two_ne_zero)]
  ennreal_to_nnreal at hle
  simpa [Game.succProbability] using hle

/-- **Necessity of negligible challenge-guessing error:** any `dvsNativeROMScheme` family
whose challenge width does not make `(2 ^ width n)⁻¹` negligible fails `ROMSignature.EUFCMA` via
`dvsZeroQueryForger`. -/
theorem not_wordEUFCMA_dvsNative_of_not_negligible (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (hWidthNeg : ¬ Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ¬ ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.dvsNativeROMScheme n (description n) (width n)) :=
  fun hsec => hWidthNeg <| negligible_of_le
    (hsec.negligible dvsZeroQueryForger isOraclePPT_dvsZeroQueryForger) fun n => by
      simpa [one_div] using F.inv_two_pow_le_succProbability_wordEufCmaGame_dvsZeroQueryForger
        n (description n) (width n)

/-! ### 3. `1`-query weak-key attack and bounded-order brute-force refutations -/

private theorem closeTo_wordEufCmaGame_dvsIdeal_dvsNative (n : ℕ) (d : F.Desc) (w : ℕ)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    CloseTo
      (wordEufCmaGame (encBitString w)
        (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (F.dvsSampledRand n d)) adv)
      (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w) adv)
      (2 / 2 ^ n : ℝ≥0) := by
  rw [wordEufCmaGame_eq_handler_bind, wordEufCmaGame_eq_handler_bind, dvsNativeROMScheme]
  exact (F.closeTo_dvsNativeKeyGen n d).bind_left _

private theorem eufCma_oneHash_world_eq_one (d : F.Desc) (w : ℕ)
    (keyLaw : PMF (List Bool × List Bool))
    (randLaw : PMF (DesignatedVerifierSig.Rand (F.order d)))
    (pkS pkV skWord : List Bool) (mkSig : List Bool → List Bool)
    (hpkS : F.isElem (d, pkS) = true) (hpkV : F.isElem (d, pkV) = true)
    (hcom : ∀ c : List Bool, F.dvsCommitWords d pkS pkV (dvsSigWordDecoder.decode (mkSig c)) =
      (F.schnorrCommitBits (d, []), F.schnorrCommitBits (d, [])))
    (hver : ∀ c : BitString w, F.dvsVerifyBits d (mkSig (List.ofFn c)) (List.ofFn c) = true) :
    let pkWord := encDVSPublicKey ⟨F.encDesc d, pkS, pkV⟩
    let zeroPk := F.schnorrCommitBits (d, [])
    let pt := encDVSHashQuery ⟨F.encDesc d, pkS, pkV, zeroPk, zeroPk, []⟩
    let prog : FunctionOracleComp Bool (List Bool × List Bool) := do
      let c ← List.take w <$> ProbOracleComp.query (true, pt)
      return ([], mkSig c)
    ((ProbOracleComp.runWith
        (ROMSignature.handler (F.dvsEncodedROMScheme d w keyLaw randLaw) skWord)
        (routeWordProgram (encBitString w) prog) ([], [])).bind fun forged =>
      ((OracleComp.interpret (ROMSignature.oracle (BitString w))
        ((F.dvsEncodedROMScheme d w keyLaw randLaw).verify pkWord forged.1.1 forged.1.2)).run
          forged.2.1).bind
        fun verified => PMF.pure (verified.1 && !forged.2.2.contains forged.1.1)) =
      PMF.pure true := by
  intro pkWord zeroPk pt prog
  have htake (c : BitString w) : List.take w (List.ofFn c) = List.ofFn c :=
    List.take_of_length_le (by simp)
  have hor0 : ROMSignature.oracle (BitString w) pt [] =
      (PMF.uniformOfFintype (BitString w)).bind fun c => PMF.pure (c, [(pt, c)]) :=
    ROMSignature.run_oracle_of_lookup_eq_none (cache := []) rfl
  dsimp only [prog]
  rw [run_interpret_routeWordProgram, ProbOracleComp.runWith_eq_run_interpret]
  simp only [wordQuery, interp_norm, ROMSignature.handler]
  simp only [StateT.run, Functor.map, PMF.monad_bind_eq_bind, Function.comp_def, hor0,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, encBitString_apply, htake]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c _ => ?_
  have hsigV : F.dvsSigWordValid d (mkSig (List.ofFn c)) = true :=
    ((Bool.and_eq_true _ _).mp (hver c)).1
  simp only [dvsEncodedROMScheme, dvsVerifyIdeal, pkWord, dvsPublicKeyValid_encDVSPublicKey,
    beq_self_eq_true, hpkS, hpkV, hsigV, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, dvsPKDecoder.decode_enc, hcom]
  rw [OracleComp.interpret_map, OracleComp.interpret_query]
  let : BEq (List Bool) := instBEqOfDecidableEq
  have hor1 : ROMSignature.oracle (BitString w) pt [(pt, c)] = PMF.pure (c, [(pt, c)]) :=
    ROMSignature.run_oracle_of_lookup_eq_some List.lookup_cons_self
  dsimp only [pt, zeroPk] at hor1 ⊢
  simp only [Functor.map, StateT.map, hor1, pmf_norm, PMF.pure_bind,
    List.contains_nil, Bool.not_false, Bool.and_true, hver c]

/-- **`1`-query weak-key attack lower bound (ideal keys):** under `dvsIdealKeyGen`, when
`decodeDesc (F.encDesc (description n)) = description n`, `dvsZeroKeyForger` wins `wordEufCmaGame`
with probability at least `(2 * q - 1) / q ^ 2` (`q := F.order (description n)`). -/
theorem succProbability_wordEufCmaGame_dvsIdeal_dvsZeroKeyForger_ge
    (decodeDesc : List Bool → F.Desc) (description : ℕ → F.Desc) (width : ℕ → ℕ) (n : ℕ)
    (hDec : decodeDesc (F.encDesc (description n)) = description n) :
    (2 * (F.order (description n) : ℝ≥0) - 1) / (F.order (description n) : ℝ≥0) ^ 2 ≤
      Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.dvsEncodedROMScheme (description n) (width n) (F.dvsIdealKeyGen (description n))
          (F.dvsSampledRand n (description n)))
        (F.dvsZeroKeyForger decodeDesc width n)) := by
  let d := description n
  let q := F.order d
  let w := width n
  have hpos := (F.prime_order d).pos
  have hzeroPk := F.toPrimeOrderGroupFamily.schnorrCommitBits_nil_eq_zero d
  have h0enc : F.encode d (0 : F.Carrier d) = F.schnorrCommitBits (d, []) := by
    rw [hzeroPk, zero_smul]
  have h0bits : ofBits [] = 0 := ofBits_replicate_false 0
  have hb0 : (0 : ℕ).bits = [] := rfl
  rw [show F.order (description n) = Fintype.card (ZMod q) from (ZMod.card q).symm,
    ← Probability.PMF.uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal (0 : ZMod q) 0]
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  rw [wordEufCmaGame_eq_handler_bind,
    show (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (F.dvsSampledRand n d)).keyGen =
      F.dvsIdealKeyGen d from rfl]
  simp only [dvsIdealKeyGen, pmf_norm, Function.comp_def]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun skS _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun skV _ => ?_
  by_cases h0 : skS = 0 ∨ skV = 0
  · simp only [h0, decide_true, PMF.pure_apply, ↓reduceIte]
    let sigB (c : List Bool) : List Bool :=
      if skS = 0 then encDVSSigWord ⟨(ofBits c % q).bits, [], [], []⟩
      else encDVSSigWord ⟨[], [], (ofBits c % q).bits, []⟩
    have hver (c : BitString w) :
        F.dvsVerifyBits d (sigB (List.ofFn c)) (List.ofFn c) = true := by
      by_cases hs : skS = 0 <;>
        (simp only [sigB, hs, ↓reduceIte, dvsVerifyBits, dvsSigWordValid_encDVSSigWord,
          dvsSigWordDecoder.decode_enc]
         simp [ofBits_bits, h0bits, hb0, hpos, Nat.mod_lt _ hpos, q])
    have hcom (c : List Bool) :
        F.dvsCommitWords d (F.encode d (skS • F.generator d)) (F.encode d (skV • F.generator d))
          (dvsSigWordDecoder.decode (sigB c)) =
          (F.schnorrCommitBits (d, []), F.schnorrCommitBits (d, [])) := by
      rw [F.dvsCommitWords_encode]
      by_cases hs : skS = 0
      · simp only [sigB, hs, ↓reduceIte, dvsSigWordDecoder.decode_enc,
          DesignatedVerifierSig.commitOfSig, dvsSigOfWords]
        simp [h0bits, h0enc]
      · simp only [sigB, hs, ↓reduceIte, dvsSigWordDecoder.decode_enc,
          DesignatedVerifierSig.commitOfSig, dvsSigOfWords]
        simp [h0bits, h0.resolve_left hs, h0enc]
    have hpk :
        (F.encode d (skS • F.generator d) == F.schnorrCommitBits (d, [])) = decide (skS = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, hzeroPk,
        (F.encode_injective d).eq_iff, (F.smul_generator_injective d).eq_iff]
    have hbranch (c : List Bool) :
        (if decide (skS = 0) = true then
          (pure ([], encDVSSigWord ⟨(ofBits c % q).bits, [], [], []⟩) :
            FunctionOracleComp Bool (List Bool × List Bool))
        else pure ([], encDVSSigWord ⟨[], [], (ofBits c % q).bits, []⟩)) = pure ([], sigB c) := by
      by_cases hs : skS = 0 <;> simp [hs, sigB]
    dsimp only [dvsZeroKeyForger]
    dsimp only [d, q] at hbranch
    rw [dvsPKDecoder.decode_enc, hDec, hpk]
    simp_rw [hbranch]
    rw [F.eufCma_oneHash_world_eq_one d w _ (F.dvsSampledRand n d)
      (F.encode d (skS • F.generator d)) (F.encode d (skV • F.generator d)) _ sigB
      (F.isElem_encode _ _) (F.isElem_encode _ _) hcom hver]
    simp
  · simp [h0]

/-- **`1`-query weak-key attack lower bound (`dvsNativeROMScheme`):** via
`closeTo_dvsNativeKeyGen`, when `decodeDesc (F.encDesc (description n)) = description n`,
`dvsZeroKeyForger` wins `wordEufCmaGame` against `dvsNativeROMScheme` with probability at least
`(2 * q - 1) / q ^ 2 - 2 / 2 ^ n`. -/
theorem succProbability_wordEufCmaGame_dvsNative_dvsZeroKeyForger_ge
    (decodeDesc : List Bool → F.Desc) (description : ℕ → F.Desc) (width : ℕ → ℕ) (n : ℕ)
    (hDec : decodeDesc (F.encDesc (description n)) = description n) :
    (2 * (F.order (description n) : ℝ≥0) - 1) / (F.order (description n) : ℝ≥0) ^ 2 -
        2 / 2 ^ n ≤
      Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.dvsNativeROMScheme n (description n) (width n))
        (F.dvsZeroKeyForger decodeDesc width n)) := by
  have hclose := F.closeTo_wordEufCmaGame_dvsIdeal_dvsNative n (description n) (width n)
    (F.dvsZeroKeyForger decodeDesc width n) {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hclose
  ennreal_to_nnreal at hclose
  exact (tsub_le_iff_right.mpr hclose).trans'
    (tsub_le_tsub_right (F.succProbability_wordEufCmaGame_dvsIdeal_dvsZeroKeyForger_ge
      decodeDesc description width n hDec) _)

/-- **Bounded-order EUF-CMA break (ideal keys):** whenever `decodeDesc` recovers `description n`
from `F.encDesc (description n)` and `F.order (description n) ≤ M`, `dvsBruteForger` wins
`wordEufCmaGame` under `dvsIdealKeyGen` with probability `1` (`PMF.pure true`). -/
theorem wordEufCmaGame_dvsIdeal_dvsBruteForger_eq_pure_true (M : ℕ)
    (decodeDesc : List Bool → F.Desc) (description : ℕ → F.Desc) (width : ℕ → ℕ) (n : ℕ)
    (hDec : decodeDesc (F.encDesc (description n)) = description n)
    (hM : F.order (description n) ≤ M) :
    wordEufCmaGame (encBitString (width n))
        (F.dvsEncodedROMScheme (description n) (width n) (F.dvsIdealKeyGen (description n))
          (F.dvsSampledRand n (description n)))
        (F.dvsBruteForger M decodeDesc width n) = PMF.pure true := by
  let d := description n
  let q := F.order d
  let w := width n
  have hpos := (F.prime_order d).pos
  rw [wordEufCmaGame_eq_handler_bind,
    show (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (F.dvsSampledRand n d)).keyGen =
      F.dvsIdealKeyGen d from rfl]
  simp only [dvsIdealKeyGen, pmf_norm, Function.comp_def]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun skS _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun skV _ => ?_
  let skWords := F.findExpAux d (F.encode d (skS • F.generator d)) M
  let mkSig (c : List Bool) := encDVSSigWord ⟨(ofBits c % q).bits,
    F.schnorrRespondBits (d, skWords, [], (ofBits c % q).bits), [], []⟩
  have hzeroPk := F.toPrimeOrderGroupFamily.schnorrCommitBits_nil_eq_zero d
  have hsk : (ofBits skWords : ZMod q) = skS :=
    F.ofBits_findExpAux_eq d skS M (skS.val_lt.le.trans hM)
  have hcom (c : List Bool) :
      F.dvsCommitWords d (F.encode d (skS • F.generator d)) (F.encode d (skV • F.generator d))
        (dvsSigWordDecoder.decode (mkSig c)) =
        (F.schnorrCommitBits (d, []), F.schnorrCommitBits (d, [])) := by
    rw [F.dvsCommitWords_encode]
    simp only [mkSig, dvsSigWordDecoder.decode_enc, DesignatedVerifierSig.commitOfSig,
      dvsSigOfWords, schnorrRespondBits, ofBits_bits, ZMod.natCast_mod, Nat.cast_mul, hsk,
      hzeroPk, show ofBits [] = 0 from ofBits_replicate_false 0, Nat.cast_zero, zero_add,
      zero_smul, sub_self, mul_smul]
  have hver (c : BitString w) :
      F.dvsVerifyBits d (mkSig (List.ofFn c)) (List.ofFn c) = true := by
    have h0 : ofBits [] = 0 := ofBits_replicate_false 0
    have hb0 : (0 : ℕ).bits = [] := rfl
    simp only [mkSig, dvsVerifyBits, dvsSigWordValid_encDVSSigWord, dvsSigWordDecoder.decode_enc]
    simp [schnorrRespondBits, ofBits_bits, h0, hb0, hpos, Nat.mod_lt _ hpos, q]
  dsimp only [dvsBruteForger]
  rw [dvsPKDecoder.decode_enc, hDec]
  exact F.eufCma_oneHash_world_eq_one d w (F.dvsIdealKeyGen d) (F.dvsSampledRand n d)
    _ _ _ mkSig (F.isElem_encode _ _) (F.isElem_encode _ _) hcom hver

/-- **Bounded-order EUF-CMA break (`dvsNativeROMScheme`):** whenever `decodeDesc` recovers
`description n` from `F.encDesc (description n)` and `F.order (description n) ≤ M`,
`dvsBruteForger` wins `wordEufCmaGame` against `dvsNativeROMScheme` with probability at least
`1 - 2 / 2 ^ n`. -/
theorem succProbability_wordEufCmaGame_dvsNative_dvsBruteForger_ge (M : ℕ)
    (decodeDesc : List Bool → F.Desc) (description : ℕ → F.Desc) (width : ℕ → ℕ) (n : ℕ)
    (hDec : decodeDesc (F.encDesc (description n)) = description n)
    (hM : F.order (description n) ≤ M) :
    1 - 2 / 2 ^ n ≤
      Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.dvsNativeROMScheme n (description n) (width n))
        (F.dvsBruteForger M decodeDesc width n)) := by
  have hclose := F.closeTo_wordEufCmaGame_dvsIdeal_dvsNative n (description n) (width n)
    (F.dvsBruteForger M decodeDesc width n) {true}
  rw [F.wordEufCmaGame_dvsIdeal_dvsBruteForger_eq_pure_true M decodeDesc description width n hDec
      hM,
    PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    PMF.pure_apply] at hclose
  ennreal_to_nnreal at hclose
  simpa [Game.succProbability] using tsub_le_iff_right.mpr hclose

/-- **Bounded-order EUF-CMA refutation without computable schedule:** whenever `decodeDesc`
inverts `F.encDesc` in polynomial time on a bounded-order schedule `description` (which need not
be polynomial-time computable) and `width` is polynomial-time computable in unary,
`dvsBruteForger` breaks `ROMSignature.EUFCMA` on `dvsNativeROMScheme`. -/
theorem not_wordEUFCMA_dvsNative_of_bounded_order (M : ℕ) {decodeDesc : List Bool → F.Desc}
    (hDesc : ComputableInPolyTime decodeDesc encBits F.encDesc)
    (description : ℕ → F.Desc)
    (hDec : ∀ n, decodeDesc (F.encDesc (description n)) = description n)
    (hM : ∀ n, F.order (description n) ≤ M)
    {width : ℕ → ℕ} (hWidth : ComputableInPolyTime width encUnary encUnary) :
    ¬ ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.dvsNativeROMScheme n (description n) (width n)) := by
  intro hsec
  refine not_negligible_of_eventually_ge (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
    (hsec.negligible (F.dvsBruteForger M decodeDesc width)
      (F.isOraclePPT_dvsBruteForger M hDesc hWidth))
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  refine le_trans ?_
    (F.succProbability_wordEufCmaGame_dvsNative_dvsBruteForger_ge M decodeDesc description width n
      (hDec n) (hM n))
  have hpow : (4 : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (show 2 ^ 2 ≤ 2 ^ n from Nat.pow_le_pow_right (by norm_num) hn)
  rw [← NNReal.coe_le_coe]
  have hle : (2 / 2 ^ n : ℝ≥0) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (by linarith : (2 : ℝ) ≤ 2 ^ n)
  rw [NNReal.coe_sub hle]
  push_cast
  have hdiv : (2 : ℝ) / 2 ^ n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

end Cslib.Crypto.DecodablePrimeOrderGroupFamily

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

variable (F : PrimeOrderGroupFamily)

/-! ### 4. Concrete adaptive interactive non-transferability and `sampleExp` bias witness -/

/-- Real-signer adaptive interactive non-transferability experiment (`dvsSignOrROOracle` backed by
`dvsROMSign` using `skS`). -/
@[expose] noncomputable def dvsNonTransferRealGame (n : ℕ) (d : F.Desc) (w : ℕ)
    (skS skV : ZMod (F.order d)) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (st₀ : Store)
    (D : ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString w)) Bool) :
    Game :=
  let skWord := encDVSSecretKey
    ⟨F.encScalar d skS, F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩
  (ProbOracleComp.runWith (dvsSignOrROOracle w reply (F.dvsROMSign n d w skWord)) D st₀).map
    Prod.fst

/-- Verifier-simulated adaptive interactive non-transferability experiment (`dvsSignOrROOracle`
backed by `dvsROMSimSign` using `skV`). -/
@[expose] noncomputable def dvsNonTransferSimGame (n : ℕ) (d : F.Desc) (w : ℕ)
    (skS skV : ZMod (F.order d)) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (st₀ : Store)
    (D : ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString w)) Bool) :
    Game :=
  let pkWord := encDVSPublicKey ⟨F.encDesc d, F.encode d (skS • F.generator d),
    F.encode d (skV • F.generator d)⟩
  (ProbOracleComp.runWith
    (dvsSignOrROOracle w reply (F.dvsROMSimSign n d w (F.encScalar d skV) pkWord)) D st₀).map
    Prod.fst

/-- **Concrete query-bounded interactive non-transferability:** any distinguisher making at most
`Q n r` adaptive signing queries (and arbitrarily many adaptive RO queries to any stateful
`reply`) satisfies `Game.IndistinguishableWithin` with concrete error `6 * Q n r / 2 ^ n`. -/
theorem dvsNonTransfer_indistinguishableWithin_of_signQueries {Resource : Type*}
    (d : F.Desc) (w : ℕ) (skS skV : ZMod (F.order d)) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (st₀ : Store)
    (Within : ℕ → Resource →
      ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString w)) Bool → Prop)
    (Q : ℕ → Resource → ℕ)
    (hQ : ∀ n r D, Within n r D →
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (signingCost (M := List Bool) (Query := List Bool))) D (Q n r)) :
    Game.IndistinguishableWithin
      (fun D n => F.dvsNonTransferRealGame n d w skS skV reply st₀ D)
      (fun D n => F.dvsNonTransferSimGame n d w skS skV reply st₀ D)
      Within (fun n r => 6 * (Q n r : ℝ≥0) / 2 ^ n) :=
  fun n r D hW => F.advantage_dvsROMSign_simSign_le n d w (Q n r) skS skV reply st₀ D (hQ n r D hW)

/-- Explicit `1`-signing-query non-transferability distinguisher requesting a signature on `[]` and
checking whether `s1Word` is empty (`s₁ = 0`). -/
@[expose] def dvsOneSignZeroS1Distinguisher (w : ℕ) :
    ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString w)) Bool := do
  let sig ← ProbOracleComp.query
    (spec := ForgerSpec (List Bool) (List Bool) (List Bool) (BitString w))
    (Sum.inl ([] : List Bool))
  return (dvsSigWordDecoder.decode sig).s1Word == []

/-- `dvsOneSignZeroS1Distinguisher` makes at most `1` signing query under `signingCost`. -/
theorem isCostBounded_dvsOneSignZeroS1Distinguisher (w : ℕ) :
    (dvsOneSignZeroS1Distinguisher w).IsCostBounded
      (Sum.elim (fun _ => 0) (signingCost (M := List Bool) (Query := List Bool))) 1 := by
  unfold dvsOneSignZeroS1Distinguisher
  exact (ProbOracleComp.isCostBounded_query
    (signingCost (M := List Bool) (Query := List Bool)) (Sum.inl [])).bind fun _ => .pure _ 0

private theorem dvsNonTransfer_oneSignZeroS1_sim (n : ℕ) (d : F.Desc) (w : ℕ) :
    let q := F.order d
    let μ : PMF (ZMod q) := (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)
    (F.dvsNonTransferSimGame n d w 1 1 (fun _ s => PMF.pure (fun _ => false, s)) ()
      (dvsOneSignZeroS1Distinguisher w)) true = μ 0 := by
  intro q μ
  have hnil (x : ZMod q) : (F.encScalar d x == []) = decide (x = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    simp [PrimeOrderGroupFamily.encScalar, encNat_apply, Nat.bits_eq_nil, ZMod.val_eq_zero]
  dsimp only [dvsNonTransferSimGame, dvsOneSignZeroS1Distinguisher]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, dvsSignOrROOracle_inl,
    F.runWith_dvsROMSimSign n d w (F.encScalar d 1) _ []
      (fun (_ : List Bool) (s : Unit) => PMF.pure (fun _ : Fin w => false, s)) ()]
  simp_rw [ProbOracleComp.runWith_pure]
  simp only [pmf_norm, PMF.pure_map, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
    dvsSampledRand, dvsSimSignIdeal, OracleComp.runWith_map, OracleComp.runWith_query,
    Prod.map_apply, id_eq, dvsSimSignWords, dvsSigWordDecoder.decode_enc, hnil, PMF.bind_const]
  simpa [μ, PMF.bind_map, Function.comp_def] using
    Probability.PMF.bind_pure_decide_eq_apply_true' μ 0

private theorem dvsNonTransfer_oneSignZeroS1_real (n : ℕ) (d : F.Desc) (w : ℕ) :
    let q := F.order d
    let μ : PMF (ZMod q) := (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)
    (F.dvsNonTransferRealGame n d w 1 1 (fun _ s => PMF.pure (fun _ => false, s)) ()
      (dvsOneSignZeroS1Distinguisher w)) true = ∑ x : ZMod q, μ x * μ x := by
  intro q μ
  have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
  have hnil (x : ZMod q) : (F.encScalar d x == []) = decide (x = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    simp [PrimeOrderGroupFamily.encScalar, encNat_apply, Nat.bits_eq_nil, ZMod.val_eq_zero]
  have hsub (cSim : ZMod q) :
      (subModNat (F.order d) 0 cSim.val).bits = F.encScalar d (-cSim) := by
    simpa [ZMod.val_zero, PrimeOrderGroupFamily.encScalar, q] using
      congrArg Nat.bits (subModNat_cast (q := q) 0 cSim)
  have hof (x : ZMod q) : (ofBits (F.encScalar d x) : ZMod q) = x := by
    simp [PrimeOrderGroupFamily.encScalar, encNat_apply, ofBits_bits]
  dsimp only [dvsNonTransferRealGame, dvsOneSignZeroS1Distinguisher]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, dvsSignOrROOracle_inl,
    F.runWith_dvsROMSign n d w _ []
      (fun (_ : List Bool) (s : Unit) => PMF.pure (fun _ : Fin w => false, s)) ()]
  simp_rw [ProbOracleComp.runWith_pure]
  simp only [pmf_norm, dvsSignIdeal, dvsSKDecoder.decode_enc, OracleComp.runWith_map,
    OracleComp.runWith_query, Prod.map_apply, id_eq, PMF.pure_map, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind, dvsSampledRand, List.ofFn_const, ofBits_replicate_false, dvsSignWords,
    dvsSigWordDecoder.decode_enc, hsub, schnorrRespondBits_encScalar, hof, mul_one, hnil,
    PMF.bind_const, ← sub_eq_add_neg, sub_eq_zero]
  rw [show ((F.sampleExp n d).eval.bind fun r =>
      (F.sampleExp n d).eval.bind fun cSim =>
        PMF.pure (decide ((r : ZMod q) = (cSim : ZMod q)))) =
      μ.bind fun r => μ.bind fun cSim => PMF.pure (decide (r = cSim)) from by
    simp only [μ, PMF.bind_map, Function.comp_def]]
  rw [PMF.bind_apply, tsum_fintype]
  simp only [Probability.PMF.bind_pure_decide_eq_apply_true]

private theorem sampleExp_zero_sub_sum_sq_eq (n : ℕ) (d : F.Desc) (hq3 : 3 ≤ F.order d) :
    let q := F.order d
    let M := 2 ^ (n + (encNat q).length)
    let μ : PMF (ZMod q) := (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)
    (μ 0).toReal - ∑ x : ZMod q, (μ x).toReal * (μ x).toReal =
      (((q - M % q) * (M / q) : ℕ) : ℝ) / (M : ℝ) ^ 2 := by
  intro q M μ
  have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
  have : NeZero M := ⟨pow_ne_zero _ two_ne_zero⟩
  have hmod_pos : 0 < M % q := Nat.pos_of_ne_zero fun h => by
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num)
      ((F.prime_order d).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
    omega
  have hμx (x : ZMod q) : (μ x).toReal =
      ((M / q + if x.val < M % q then 1 else 0 : ℕ) : ℝ) / M := by
    simpa [μ, PrimeOrderGroupFamily.sampleExp, ProbComp.eval_sampleModNat, PMF.map_comp,
      Function.comp_def, ZMod.natCast_mod, M, q] using
      Probability.PMF.toReal_map_natCast_apply M q x
  have hμ0 : (μ 0).toReal = ((M / q + 1 : ℕ) : ℝ) / M := by simp [hμx, hmod_pos]
  have hcomb : (μ 0).toReal - ∑ x : ZMod q, (μ x).toReal * (μ x).toReal =
      ∑ x : ZMod q, (μ x).toReal * ((μ 0).toReal - (μ x).toReal) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  have hterm (x : ZMod q) : (μ x).toReal * ((μ 0).toReal - (μ x).toReal) =
      if M % q ≤ x.val then ((M / q : ℕ) : ℝ) / (M : ℝ) ^ 2 else 0 := by
    rw [hμx x, hμ0]
    by_cases hx : M % q ≤ x.val
    · simp only [hx, Nat.not_lt.mpr hx, ↓reduceIte, Nat.add_zero]
      push_cast
      ring
    · simp [hx, Nat.lt_of_not_ge hx]
  have hcard : (Finset.univ.filter (fun x : ZMod q => M % q ≤ x.val)).card = q - M % q := by
    refine (Finset.card_bij (fun (x : ZMod q) _ => (⟨x.val, ZMod.val_lt x⟩ : Fin q))
      (fun x hx => by simpa [Finset.mem_filter] using hx)
      (fun _ _ _ _ h => ZMod.val_injective q (congrArg Fin.val h))
      fun y hy => ⟨(y.val : ZMod q), ?_, Fin.ext (ZMod.val_cast_of_lt y.isLt)⟩).trans
      (Cslib.ForMathlib.Fin.card_filter_le_val (n := q) (M % q))
    simpa [Finset.mem_filter, ZMod.val_cast_of_lt y.isLt] using hy
  simp only [hcomb, hterm, ← Finset.sum_filter (p := fun x : ZMod q => M % q ≤ x.val),
    Finset.sum_const, hcard, nsmul_eq_mul, mul_div_assoc', ← Nat.cast_mul, mul_comm (q - M % q)]

/-- **Exact `1`-signing-query non-transferability bias witness:** at fixed `skS = 1, skV = 1` and
deterministic all-zero RO replies `fun _ s => PMF.pure (fun _ => false, s)`,
`dvsOneSignZeroS1Distinguisher` achieves distinguishing advantage `((q - M % q) * (M / q)) / M ^ 2`
where `q := F.order d` and `M := 2 ^ (n + (encNat q).length)` (strictly `< 1 / (q * 2 ^ n)`). -/
theorem advantage_dvsNonTransfer_oneSignZeroS1_eq (n : ℕ) (d : F.Desc) (w : ℕ)
    (hq3 : 3 ≤ F.order d) :
    let q := F.order d
    let M := 2 ^ (n + (encNat q).length)
    Game.advantage
      (F.dvsNonTransferRealGame n d w 1 1 (fun _ s => PMF.pure (fun _ => false, s)) ()
        (dvsOneSignZeroS1Distinguisher w))
      (F.dvsNonTransferSimGame n d w 1 1 (fun _ s => PMF.pure (fun _ => false, s)) ()
        (dvsOneSignZeroS1Distinguisher w)) =
      (((q - M % q) * (M / q) : ℕ) : ℝ≥0) / (M : ℝ≥0) ^ 2 := by
  intro q M
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    F.dvsNonTransfer_oneSignZeroS1_real n d w, F.dvsNonTransfer_oneSignZeroS1_sim n d w]
  ennreal_to_real
  rw [abs_sub_comm, F.sampleExp_zero_sub_sum_sq_eq n d hq3, abs_of_nonneg (by positivity)]
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]
  rfl

/-- **Non-zero `1`-signing-query bias witness:** for every prime-order group with `3 ≤ F.order d`
and every `n : ℕ`, `dvsOneSignZeroS1Distinguisher` at fixed `skS = 1, skV = 1` and the
deterministic all-zero RO reply `fun _ s => PMF.pure (fun _ => false, s)` achieves strictly
positive advantage (`((q - M % q) * (M / q)) / M ^ 2 > 0` by
`advantage_dvsNonTransfer_oneSignZeroS1_eq`), witnessing that exact `ε = 0` fails over arbitrary
handlers `reply` (`Θ_q(2⁻ⁿ)` scaling for fixed `q`). -/
theorem advantage_dvsNonTransfer_oneSignZeroS1_pos (n : ℕ) (d : F.Desc) (w : ℕ)
    (hq3 : 3 ≤ F.order d) :
    0 < Game.advantage
      (F.dvsNonTransferRealGame n d w 1 1 (fun _ s => PMF.pure (fun _ => false, s)) ()
        (dvsOneSignZeroS1Distinguisher w))
      (F.dvsNonTransferSimGame n d w 1 1 (fun _ s => PMF.pure (fun _ => false, s)) ()
        (dvsOneSignZeroS1Distinguisher w)) := by
  rw [F.advantage_dvsNonTransfer_oneSignZeroS1_eq n d w hq3]
  set q := F.order d
  set M := 2 ^ (n + (encNat q).length)
  have hprime := F.prime_order d
  have hsub_pos : 0 < q - M % q := Nat.sub_pos_of_lt (Nat.mod_lt M hprime.pos)
  have hsz : q < 2 ^ (encNat q).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.lt_size_self q
  have hdiv_pos : 0 < M / q :=
    Nat.div_pos (hsz.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))).le hprime.pos
  positivity

end Cslib.Crypto.PrimeOrderGroupFamily
