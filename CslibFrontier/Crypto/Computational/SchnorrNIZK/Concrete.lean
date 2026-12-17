/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Computational.SchnorrNIZK.PoK
public import CslibFrontier.Crypto.Computational.SchnorrNIZK.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Positivity

/-!
# Concrete PoK, Witness-Gated Extraction, Finite-Control Transfers, and Tightness for Schnorr NIZK

Concrete quantitative security bounds, `< 1` parameter-regime threshold certificates, finite-control
`WithinDiscreteLogControl` transfers, and `0`-query / `1`-query tightness and
boundary refutations over `CslibFrontier.Crypto.Computational.SchnorrNIZK.PoK` and
`CslibFrontier.Crypto.Computational.SchnorrNIZK.Security`:

1. **Concrete error formulas & single-parameter bounds**: explicit non-negative real error
   expressions `schnorrNIZKPokConcreteError` and `schnorrNIZKRealExtConcreteError` bounding
   `wordNIZKPokGame`, `schnorrNativeNIZKRealExtGameOn`, and `schnorrNativeNIZKRealExtGame` at any
   single security parameter `n` for concrete saved-coin machines.
2. **Concrete `< 1` regime thresholds**: arithmetic regimes `schnorrNIZKPokConcreteError_lt_one` and
   `schnorrNIZKRealExtConcreteError_lt_one` guaranteeing non-trivial (`< 1`) concrete PoK and
   witness-gated real-prove extraction bounds once `width n` and `n` exceed explicit polynomial
   coin-budget thresholds and the discrete-log reduction probability satisfies
   `4 * (B + 1) * dlProb < 1`.
3. **Finite-control discrete-log transfers (`WithinDiscreteLogControl`)**: lifts the forking
   adversary `schnorrNIZKPokForkingAdversary` and adaptive extractors `schnorrNIZKSimExtractor` /
   `schnorrNIZKSimPiExtractor` into fixed polynomial `ControlProfile`s via
   `ControlTime.exists_withinControlProfile_of_isPPTOn`, yielding concrete
   `WithinDiscreteLogControl` bounds and asymptotic recovery (`negligible_*_of_controlWithin`).
4. **`0`-query & `1`-query tightness and boundary refutations**: explicit `IsOraclePPT` `0`-query
   guessing provers (`schnorrNIZKZeroGuessProver` polymorphic over oracle operation `Op`, and
   `schnorrNIZKZeroGuessExtOnProver`) achieving success probability at least `1 / 2 ^ m` (and `1`
   at `m = 0`), plus a `1`-query `IsOraclePPT` prover (`schnorrNIZKOneQueryGuessProver`) achieving
   `2 / 2 ^ m - (1 / 2 ^ m) ^ 2` in `wordNIZKPokGame` (strictly exceeding `1 / 2 ^ m` for
   `1 ≤ m`), paired with `Game.SuccWithin.not_of_lt` refutations.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKPokConcreteError`: concrete PoK error expression.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKRealExtConcreteError`: concrete witness-gated
  real-prove extraction error expression (for witness-free adaptive simulation-extractability, see
  `schnorrNativeNIZKSimExtGameOn` and `schnorrNativeNIZKSimExtGame` in
  `CslibFrontier.Crypto.Computational.SchnorrNIZK.Security`).
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKZeroGuessProver`: `0`-query `IsOraclePPT` guessing
  prover for `wordNIZKPokGame` and `schnorrNativeNIZKRealExtGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKOneQueryGuessProver`: `1`-query `IsOraclePPT`
  guessing prover for `wordNIZKPokGame`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKZeroGuessExtOnProver`: `0`-query
  `IsOraclePPT` guessing prover for `schnorrNativeNIZKRealExtGameOn`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKPokConcreteError_lt_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKRealExtConcreteError_lt_one`: explicit `< 1`
  concrete parameter-regime certificates.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_wordNIZKPokGame_le`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_schnorrNativeNIZKRealExtGameOn_le`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_schnorrNativeNIZKRealExtGame_le`:
  single-parameter concrete bounds in terms of `schnorrNIZKPokConcreteError` and
  `schnorrNIZKRealExtConcreteError`.
* `PrimeOrderGroupFamily.exists_controlProfile_wordNIZKPokGame_le`,
  `DecodablePrimeOrderGroupFamily.exists_controlProfile_schnorrNativeNIZKRealExtGameOn_le`,
  `DecodablePrimeOrderGroupFamily.exists_controlProfile_schnorrNativeNIZKRealExtGame_le`:
  finite-control `WithinDiscreteLogControl` single-`n` transfers.
* `PrimeOrderGroupFamily.negligible_wordNIZKPokGame_of_controlWithin`,
  `DecodablePrimeOrderGroupFamily.negligible_schnorrNativeNIZKRealExtGameOn_of_controlWithin`,
  `DecodablePrimeOrderGroupFamily.negligible_schnorrNativeNIZKRealExtGame_of_controlWithin`:
  asymptotic recovery from finite-control `WithinDiscreteLogControl` discrete-log security.
* `PrimeOrderGroupFamily.inv_pow_le_succProbability_wordNIZKPokGame_zeroGuess`,
  `PrimeOrderGroupFamily.two_sub_sq_inv_pow_le_succProbability_wordNIZKPokGame_oneQuery`,
  and the `DecodablePrimeOrderGroupFamily` floors
  `inv_pow_le_succProbability_schnorrNativeNIZKRealExtGameOn_zeroGuess`,
  `inv_pow_le_succProbability_schnorrNativeNIZKRealExtGame_zeroGuess`:
  explicit `0`-query and `1`-query tightness lower bounds and `Game.SuccWithin.not_of_lt`
  refutations.

## References

* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 20.3.4–20.3.5.
* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems*][FiatShamir1986].
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols.ROMSignature
open scoped ENNReal NNReal

namespace PrimeOrderGroupFamily

/-! ### Concrete error expressions and `< 1` parameter-regime thresholds -/

private theorem coe_nnreal_sqrt_mul (a b : ℝ≥0) :
    (NNReal.sqrt (a * b) : ℝ) = √((a : ℝ) * b) := by
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (NNReal.coe_nonneg _), ← NNReal.coe_pow,
    NNReal.sq_sqrt, NNReal.coe_mul]

/-- Concrete single-parameter PoK error expression for `wordNIZKPokGame`:
`(B + 1) / 2 ^ m + √((B + 1) * dlProb) + 1 / 2 ^ n`, where `B` is the saved-coin budget,
`m = width n` is the challenge bitwidth, `n` is the security parameter, and `dlProb` is the
discrete-logarithm success probability of the forking reduction. -/
@[expose] noncomputable def schnorrNIZKPokConcreteError (B n m : ℕ) (dlProb : ℝ≥0) : ℝ≥0 :=
  (B + 1 : ℝ≥0) / 2 ^ m + NNReal.sqrt ((B + 1 : ℝ≥0) * dlProb) + 1 / 2 ^ n

/-- Coercion of `schnorrNIZKPokConcreteError` to `ℝ`. -/
theorem coe_schnorrNIZKPokConcreteError (B n m : ℕ) (dlProb : ℝ≥0) :
    (schnorrNIZKPokConcreteError B n m dlProb : ℝ) =
      (B + 1 : ℝ) / 2 ^ m + √((B + 1 : ℝ) * dlProb) + 1 / 2 ^ n := by
  simp only [schnorrNIZKPokConcreteError]
  push_cast [coe_nnreal_sqrt_mul]
  rfl

/-- Monotonicity of `schnorrNIZKPokConcreteError` in the discrete-log success probability. -/
theorem schnorrNIZKPokConcreteError_mono {B n m : ℕ} {p₁ p₂ : ℝ≥0} (h : p₁ ≤ p₂) :
    schnorrNIZKPokConcreteError B n m p₁ ≤ schnorrNIZKPokConcreteError B n m p₂ := by
  rw [← NNReal.coe_le_coe, coe_schnorrNIZKPokConcreteError, coe_schnorrNIZKPokConcreteError]
  gcongr

/-- Concrete `< 1` regime certificate for `schnorrNIZKPokConcreteError`: when `4 * (B + 1) ≤ 2 ^ m`,
`4 ≤ 2 ^ n`, and `4 * (B + 1) * dlProb < 1`, the concrete PoK error is strictly below `1`. -/
theorem schnorrNIZKPokConcreteError_lt_one {B n m : ℕ} {dlProb : ℝ≥0}
    (hm : 4 * (B + 1) ≤ 2 ^ m) (hn : 4 ≤ 2 ^ n)
    (hdl : 4 * (B + 1 : ℝ) * dlProb < 1) :
    schnorrNIZKPokConcreteError B n m dlProb < 1 := by
  rw [← NNReal.coe_lt_coe, coe_schnorrNIZKPokConcreteError, NNReal.coe_one]
  have h1 : (B + 1 : ℝ) / 2 ^ m ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : (B + 1) * 4 ≤ 1 * 2 ^ m)
  have h2 : (1 : ℝ) / 2 ^ n ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : 1 * 4 ≤ 1 * 2 ^ n)
  have h3 : √((B + 1 : ℝ) * dlProb) < 1 / 2 := by
    have hmul : (B + 1 : ℝ) * dlProb < (1 / 2 : ℝ) ^ 2 := by linarith
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      Real.sqrt_lt_sqrt (by positivity) hmul
  linarith

/-- Concrete single-parameter witness-gated real-prove extraction error expression for
`schnorrNativeNIZKRealExtGameOn` and `schnorrNativeNIZKRealExtGame`:
`B * (B + B) / 2 ^ m + B / 2 ^ n + (B + 1) / 2 ^ m + √((B + 1) * dlProb) + (B + 1) / 2 ^ n`. -/
@[expose] noncomputable def schnorrNIZKRealExtConcreteError (B n m : ℕ) (dlProb : ℝ≥0) : ℝ≥0 :=
  (B * (B + B) : ℝ≥0) / 2 ^ m + (B : ℝ≥0) / 2 ^ n + (B + 1 : ℝ≥0) / 2 ^ m +
    NNReal.sqrt ((B + 1 : ℝ≥0) * dlProb) + (B + 1 : ℝ≥0) / 2 ^ n

/-- Coercion of `schnorrNIZKRealExtConcreteError` to `ℝ`. -/
theorem coe_schnorrNIZKRealExtConcreteError (B n m : ℕ) (dlProb : ℝ≥0) :
    (schnorrNIZKRealExtConcreteError B n m dlProb : ℝ) =
      (B : ℝ) * (B + B) / 2 ^ m + B / 2 ^ n + (B + 1) / 2 ^ m +
        √((B + 1 : ℝ) * dlProb) + (B + 1) / 2 ^ n := by
  simp only [schnorrNIZKRealExtConcreteError]
  push_cast [coe_nnreal_sqrt_mul]
  rfl

/-- Monotonicity of `schnorrNIZKRealExtConcreteError` in the discrete-log success probability. -/
theorem schnorrNIZKRealExtConcreteError_mono {B n m : ℕ} {p₁ p₂ : ℝ≥0} (h : p₁ ≤ p₂) :
    schnorrNIZKRealExtConcreteError B n m p₁ ≤ schnorrNIZKRealExtConcreteError B n m p₂ := by
  rw [← NNReal.coe_le_coe, coe_schnorrNIZKRealExtConcreteError, coe_schnorrNIZKRealExtConcreteError]
  gcongr

/-- Concrete `< 1` regime certificate for `schnorrNIZKRealExtConcreteError`: when
`4 * (2 * B * B + B + 1) ≤ 2 ^ m`, `4 * (2 * B + 1) ≤ 2 ^ n`, and
`4 * (B + 1) * dlProb < 1`, the concrete witness-gated real-prove extraction error is strictly below
`1`. -/
theorem schnorrNIZKRealExtConcreteError_lt_one {B n m : ℕ} {dlProb : ℝ≥0}
    (hm : 4 * (2 * B * B + B + 1) ≤ 2 ^ m) (hn : 4 * (2 * B + 1) ≤ 2 ^ n)
    (hdl : 4 * (B + 1 : ℝ) * dlProb < 1) :
    schnorrNIZKRealExtConcreteError B n m dlProb < 1 := by
  rw [← NNReal.coe_lt_coe, coe_schnorrNIZKRealExtConcreteError, NNReal.coe_one]
  have h1 : ((B : ℝ) * (B + B) + (B + 1)) / 2 ^ m ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : (B * (B + B) + (B + 1)) * 4 ≤ 1 * 2 ^ m := by nlinarith
    exact_mod_cast hnat
  have h2 : ((B : ℝ) + (B + 1)) / 2 ^ n ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : (B + (B + 1)) * 4 ≤ 1 * 2 ^ n)
  have h3 : √((B + 1 : ℝ) * dlProb) < 1 / 2 := by
    have hmul : (B + 1 : ℝ) * dlProb < (1 / 2 : ℝ) ^ 2 := by linarith
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      Real.sqrt_lt_sqrt (by positivity) hmul
  have hsplit : (B : ℝ) * (B + B) / 2 ^ m + B / 2 ^ n + (B + 1) / 2 ^ m +
      √((B + 1 : ℝ) * dlProb) + (B + 1) / 2 ^ n =
      ((B : ℝ) * (B + B) + (B + 1)) / 2 ^ m + ((B : ℝ) + (B + 1)) / 2 ^ n +
        √((B + 1 : ℝ) * dlProb) := by ring
  linarith

/-! ### Single-parameter PoK bounds, `< 1` regimes, and finite-control transfers -/

variable (F : PrimeOrderGroupFamily)

/-- Concrete single-parameter bound for `wordNIZKPokGame` packaged via
`schnorrNIZKPokConcreteError`. -/
theorem succProbability_wordNIZKPokGame_le {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (prover : List Bool → FunctionOracleComp Unit (List Bool × List Bool)) (n : ℕ)
    (hwq : 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ pksk ∈ (ProbComp.eval (F.schnorrSigKeyGen n (description n))).support,
      pksk.fst.length ≤ keyC * (n + 1) ^ keyD)
    (hsaved : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s) :
    Game.succProbability (F.wordNIZKPokGame n (description n) (width n) prover) ≤
      schnorrNIZKPokConcreteError (savedCoinBudget c e keyC keyD n) n (width n)
        (Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
          (F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width) n)) := by
  rw [← NNReal.coe_le_coe, coe_schnorrNIZKPokConcreteError]
  exact F.succProbability_wordNIZKPokGame_bound machine c e keyC keyD description width prover n
    hwq hpk hsaved

/-- Every uniform saved-coin PoK forking reduction `F.schnorrNIZKPokForkingAdversary` satisfies
`F.WithinDiscreteLogControl` for a fixed finite-control profile `b` with polynomially bounded
step profile `b.profile`. -/
theorem exists_withinDiscreteLogControl_schnorrNIZKPok {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile ∧
      ∀ n, F.WithinDiscreteLogControl n b
        (F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width) :=
  ControlTime.exists_withinControlProfile_of_isPPTOn
    (F.isPPTOn_schnorrNIZKPokForkingAdversary machine c e keyC keyD hwidth)

/-- Concrete `WithinDiscreteLogControl` single-`n` transfer for `wordNIZKPokGame`: for any
saved-coin machine `(machine, c, e, keyC, keyD)` and any concrete `Game.SuccWithin` bound `ε_dl`
on `F.WithinDiscreteLogControl`, there exists a fixed polynomial-step finite-control profile `b`
such that `wordNIZKPokGame` at every `n` with `2 ^ width n ≤ F.order (description n)` and
bounded generated `pk` length is bounded by
`schnorrNIZKPokConcreteError (savedCoinBudget c e keyC keyD n) n (width n) (ε_dl n b)`. -/
theorem exists_controlProfile_wordNIZKPokGame_le {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (description : ℕ → F.Desc) {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {ε_dl : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame fun n => PMF.pure (description n))
      F.WithinDiscreteLogControl ε_dl) :
    ∃ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile ∧
      ∀ (n : ℕ) (prover : List Bool → FunctionOracleComp Unit (List Bool × List Bool)),
        2 ^ width n ≤ F.order (description n) →
        (∀ pksk ∈ (ProbComp.eval (F.schnorrSigKeyGen n (description n))).support,
          pksk.fst.length ≤ keyC * (n + 1) ^ keyD) →
        (∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
          ∀ (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
            ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
              (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
                ProbOracleComp.runWith oracle
                  (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                    (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                    (encProd encUnary encBits (n, pk))) s) →
        Game.succProbability (F.wordNIZKPokGame n (description n) (width n) prover) ≤
          schnorrNIZKPokConcreteError (savedCoinBudget c e keyC keyD n) n (width n) (ε_dl n b) := by
  obtain ⟨b, hbpoly, hbw⟩ :=
    F.exists_withinDiscreteLogControl_schnorrNIZKPok machine c e keyC keyD hwidth
  refine ⟨b, hbpoly, fun n prover hwq hpk hsaved => ?_⟩
  exact (F.succProbability_wordNIZKPokGame_le machine c e keyC keyD description width prover n
    hwq hpk hsaved).trans (schnorrNIZKPokConcreteError_mono (hdlog n b _ (hbw n)))

variable {F} in
/-- Concrete-to-asymptotic recovery for `wordNIZKPokGame`: concrete `WithinDiscreteLogControl`
discrete-log security (with negligible error along every polynomially bounded `ControlProfile`)
implies asymptotic `wordNIZKPokGame` proof-of-knowledge security against every uniform `IsOraclePPT`
word prover. -/
theorem negligible_wordNIZKPokGame_of_controlWithin {description : ℕ → F.Desc}
    {ε_dl : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame fun n => PMF.pure (description n))
      F.WithinDiscreteLogControl ε_dl)
    (hneg : ∀ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => ε_dl n b)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    (prover : ℕ → List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    (hprover : IsOraclePPT (encProd encBits encBits) prover) :
    Negligible fun n =>
      Game.succProbability (F.wordNIZKPokGame n (description n) (width n) (prover n)) :=
  DiscreteLog.negligible_wordNIZKPokGame (F.discreteLog_of_controlWithin hdlog hneg) hdescription
    hwidth hwq hchallenge prover hprover

end PrimeOrderGroupFamily

namespace DecodablePrimeOrderGroupFamily

open PrimeOrderGroupFamily

/-! ### Witness-gated real-prove extraction concrete bounds and finite-control transfers -/

variable (F : DecodablePrimeOrderGroupFamily)

/-- Concrete single-parameter bound for `schnorrNativeNIZKRealExtGameOn` packaged via
`schnorrNIZKRealExtConcreteError`. -/
theorem succProbability_schnorrNativeNIZKRealExtGameOn_le {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (n : ℕ) (hm : 2 ^ width n ≤ F.order (description n))
    (hkey : ∀ u : F.Carrier (description n),
      (F.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD)
    (hsaved : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s) :
    Game.succProbability (F.schnorrNativeNIZKRealExtGameOn n (description n) (width n) prover) ≤
      schnorrNIZKRealExtConcreteError (savedCoinBudget c e keyC keyD n) n (width n)
        (Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
          (F.schnorrNIZKSimExtractor machine c e keyC keyD width) n)) := by
  rw [← NNReal.coe_le_coe, coe_schnorrNIZKRealExtConcreteError]
  exact F.succProbability_schnorrNativeNIZKRealExtGameOn_bound machine c e keyC keyD description
    width prover n hm hkey hsaved

/-- Concrete single-parameter bound for `schnorrNativeNIZKRealExtGame` packaged via
`schnorrNIZKRealExtConcreteError`. -/
theorem succProbability_schnorrNativeNIZKRealExtGame_le {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (n : ℕ) (hm : 2 ^ width n ≤ F.order (description n))
    (hkey : ∀ u : F.Carrier (description n),
      (F.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD)
    (hsaved : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s) :
    Game.succProbability (F.schnorrNativeNIZKRealExtGame n (description n) (width n) prover) ≤
      schnorrNIZKRealExtConcreteError (savedCoinBudget c e keyC keyD n) n (width n)
        (Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
          (F.schnorrNIZKSimPiExtractor machine c e keyC keyD width) n)) := by
  rw [← NNReal.coe_le_coe, coe_schnorrNIZKRealExtConcreteError]
  exact F.succProbability_schnorrNativeNIZKRealExtGame_bound machine c e keyC keyD description
    width prover n hm hkey hsaved

/-- Every uniform saved-coin adaptive extractor `F.schnorrNIZKSimExtractor` satisfies
`F.toPrimeOrderGroupFamily.WithinDiscreteLogControl` for a fixed finite-control profile `b` with
polynomially bounded `b.profile`. -/
theorem exists_withinDiscreteLogControl_schnorrNIZKSimExtractor {k : ℕ} {Control : Type}
    [Finite Control] (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile ∧
      ∀ n, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n b
        (F.schnorrNIZKSimExtractor machine c e keyC keyD width) :=
  ControlTime.exists_withinControlProfile_of_isPPTOn
    (F.isPPTOn_schnorrNIZKSimExtractor machine c e keyC keyD hwidth)

/-- Every uniform saved-coin adaptive extractor `F.schnorrNIZKSimPiExtractor` satisfies
`F.toPrimeOrderGroupFamily.WithinDiscreteLogControl` for a fixed finite-control profile `b` with
polynomially bounded `b.profile`. -/
theorem exists_withinDiscreteLogControl_schnorrNIZKSimPiExtractor {k : ℕ} {Control : Type}
    [Finite Control] (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile ∧
      ∀ n, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n b
        (F.schnorrNIZKSimPiExtractor machine c e keyC keyD width) :=
  ControlTime.exists_withinControlProfile_of_isPPTOn
    (F.isPPTOn_schnorrNIZKSimPiExtractor machine c e keyC keyD hwidth)

/-- Concrete `WithinDiscreteLogControl` single-`n` transfer for
`schnorrNativeNIZKRealExtGameOn`. -/
theorem exists_controlProfile_schnorrNativeNIZKRealExtGameOn_le {k : ℕ} {Control : Type}
    [Finite Control] (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (description : ℕ → F.Desc) {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {ε_dl : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin
      (F.toPrimeOrderGroupFamily.discreteLogGame fun n => PMF.pure (description n))
      F.toPrimeOrderGroupFamily.WithinDiscreteLogControl ε_dl) :
    ∃ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile ∧
      ∀ (n : ℕ) (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool)),
        2 ^ width n ≤ F.order (description n) →
        (∀ u : F.Carrier (description n),
          (F.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD) →
        (∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
          ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
            ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
              (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
                ProbOracleComp.runWith oracle
                  (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                    (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                    (encProd encUnary encBits (n, pk))) s) →
        Game.succProbability (F.schnorrNativeNIZKRealExtGameOn n (description n) (width n) prover) ≤
          schnorrNIZKRealExtConcreteError (savedCoinBudget c e keyC keyD n) n (width n)
            (ε_dl n b) := by
  obtain ⟨b, hbpoly, hbw⟩ :=
    F.exists_withinDiscreteLogControl_schnorrNIZKSimExtractor machine c e keyC keyD hwidth
  refine ⟨b, hbpoly, fun n prover hwq hkey hsaved => ?_⟩
  exact (F.succProbability_schnorrNativeNIZKRealExtGameOn_le machine c e keyC keyD description width
    prover n hwq hkey hsaved).trans (schnorrNIZKRealExtConcreteError_mono (hdlog n b _ (hbw n)))

/-- Concrete `WithinDiscreteLogControl` single-`n` transfer for `schnorrNativeNIZKRealExtGame`. -/
theorem exists_controlProfile_schnorrNativeNIZKRealExtGame_le {k : ℕ} {Control : Type}
    [Finite Control] (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (description : ℕ → F.Desc) {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {ε_dl : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin
      (F.toPrimeOrderGroupFamily.discreteLogGame fun n => PMF.pure (description n))
      F.toPrimeOrderGroupFamily.WithinDiscreteLogControl ε_dl) :
    ∃ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile ∧
      ∀ (n : ℕ) (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool)),
        2 ^ width n ≤ F.order (description n) →
        (∀ u : F.Carrier (description n),
          (F.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD) →
        (∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
          ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
            ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
              (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
                ProbOracleComp.runWith oracle
                  (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                    (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                    (encProd encUnary encBits (n, pk))) s) →
        Game.succProbability (F.schnorrNativeNIZKRealExtGame n (description n) (width n) prover) ≤
          schnorrNIZKRealExtConcreteError (savedCoinBudget c e keyC keyD n) n (width n)
            (ε_dl n b) := by
  obtain ⟨b, hbpoly, hbw⟩ :=
    F.exists_withinDiscreteLogControl_schnorrNIZKSimPiExtractor machine c e keyC keyD hwidth
  refine ⟨b, hbpoly, fun n prover hwq hkey hsaved => ?_⟩
  exact (F.succProbability_schnorrNativeNIZKRealExtGame_le machine c e keyC keyD description width
    prover n hwq hkey hsaved).trans (schnorrNIZKRealExtConcreteError_mono (hdlog n b _ (hbw n)))

variable {F} in
/-- Concrete-to-asymptotic recovery for `schnorrNativeNIZKRealExtGameOn`: concrete
`WithinDiscreteLogControl` discrete-log security implies asymptotic witness-gated real-prove
extraction on target statements against every uniform `IsOraclePPT` adaptive prover. -/
theorem negligible_schnorrNativeNIZKRealExtGameOn_of_controlWithin {description : ℕ → F.Desc}
    {ε_dl : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin
      (F.toPrimeOrderGroupFamily.discreteLogGame fun n => PMF.pure (description n))
      F.toPrimeOrderGroupFamily.WithinDiscreteLogControl ε_dl)
    (hneg : ∀ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => ε_dl n b)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {prover : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprover : IsOraclePPT (encProd encBits encBits) prover) :
    Negligible fun n => Game.succProbability
      (F.schnorrNativeNIZKRealExtGameOn n (description n) (width n) (prover n)) :=
  DiscreteLog.negligible_schnorrNativeNIZKRealExtGameOn
    (F.toPrimeOrderGroupFamily.discreteLog_of_controlWithin hdlog hneg)
    hdescription hwidth hwq hchallenge hprover

variable {F} in
/-- Concrete-to-asymptotic recovery for `schnorrNativeNIZKRealExtGame`: concrete
`WithinDiscreteLogControl` discrete-log security implies asymptotic lazy-two-pass witness-gated
real-prove extraction against every uniform `IsOraclePPT` adaptive prover. -/
theorem negligible_schnorrNativeNIZKRealExtGame_of_controlWithin {description : ℕ → F.Desc}
    {ε_dl : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin
      (F.toPrimeOrderGroupFamily.discreteLogGame fun n => PMF.pure (description n))
      F.toPrimeOrderGroupFamily.WithinDiscreteLogControl ε_dl)
    (hneg : ∀ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => ε_dl n b)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {prover : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprover : IsOraclePPT (encProd encBits encBits) prover) :
    Negligible fun n => Game.succProbability
      (F.schnorrNativeNIZKRealExtGame n (description n) (width n) (prover n)) :=
  DiscreteLog.negligible_schnorrNativeNIZKRealExtGame
    (F.toPrimeOrderGroupFamily.discreteLog_of_controlWithin hdlog hneg)
    hdescription hwidth hwq hchallenge hprover

end DecodablePrimeOrderGroupFamily

/-! ### `0`-query & `1`-query guessing sharpness and boundary refutations -/

section TightnessAndRefutations

private theorem zero_challenge_verifies (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (u : F.Carrier d) :
    F.encodeSchnorrVerify d (F.encode d u) (F.encode d (F.generator d))
      (List.ofFn fun _ : Fin m => false) (encNat 1) = true := by
  rw [F.encodeSchnorrVerify_encode d u (F.encode d (F.generator d))
    (List.ofFn fun _ : Fin m => false) (encNat 1), List.ofFn_const, ofBits_replicate_false,
    ofBits_encNat]
  simp

private theorem two_smul_generator_verifies (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (u : F.Carrier d) :
    F.encodeSchnorrVerify d (F.encode d u) (F.smul (d, 2, F.encode d (F.generator d)))
      (List.ofFn fun _ : Fin m => false)
      (if F.order d == 2 then [] else [false, true]) = true := by
  rw [F.smul_encode, F.encodeSchnorrVerify_encode, List.ofFn_const, ofBits_replicate_false]
  by_cases h2 : F.order d = 2
  · simp only [h2, beq_self_eq_true, ↓reduceIte, ofBits, List.foldr_nil, Nat.cast_zero, zero_smul,
      sub_zero]
    have h2z : ((2 : ℕ) : ZMod (F.order d)) = 0 :=
      (ZMod.natCast_eq_zero_iff 2 (F.order d)).mpr (by rw [h2])
    rw [h2z, zero_smul]
    simp
  · have hbeq : (F.order d == 2) = false := beq_false_of_ne h2
    have hb : ofBits [false, true] = 2 := by decide
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hb, Nat.cast_zero, zero_smul, sub_zero,
      Nat.cast_smul_eq_nsmul, decide_true]

private theorem generator_ne_two_smul_generator (F : PrimeOrderGroupFamily) (d : F.Desc) :
    F.generator d ≠ (2 : ℕ) • F.generator d := by
  intro h
  have h1 : (1 : ZMod (F.order d)) • F.generator d = (2 : ZMod (F.order d)) • F.generator d := by
    rw [one_smul, show (2 : ZMod (F.order d)) = 1 + 1 from by norm_num, add_smul, one_smul,
      ← two_nsmul]
    exact h
  have hinj : (1 : ZMod (F.order d)) = 2 := F.smul_generator_injective d h1
  have h10 : (1 : ZMod (F.order d)) = 0 := by
    calc (1 : ZMod (F.order d)) = 2 - 1 := by ring
      _ = 1 - 1 := by rw [← hinj]
      _ = 0 := sub_self 1
  exact one_ne_zero h10

private theorem schnorrSigKeyGen_pk_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {pk sk : List Bool} (hmem : (pk, sk) ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support) :
    ∃ u : F.Carrier d, pk = F.encode d u := by
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hmem
  obtain ⟨α, -, hα⟩ := hmem
  exact ⟨α • F.generator d, (Prod.mk.injEq _ _ _ _ |>.mp hα).1.symm⟩

private theorem bind_uniform_bitString_zero_ge {m : ℕ} {f : BitString m → Game}
    (hf : 1 ≤ f (fun _ => false) true) :
    (1 / 2 ^ m : ℝ≥0) ≤ Game.succProbability ((PMF.uniformOfFintype (BitString m)).bind f) := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  have hcard : (Fintype.card (BitString m) : ℝ≥0∞) = 2 ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hle : ((1 / 2 ^ m : ℝ≥0) : ℝ≥0∞) = (2 ^ m : ℝ≥0∞)⁻¹ * 1 := by simp [one_div]
  rw [hle, PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ fun _ => false)
  rw [PMF.uniformOfFintype_apply, hcard]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

private theorem inv_pow_le_succProbability_zeroGuess_of_eq_bind (F : PrimeOrderGroupFamily)
    (d : F.Desc) (n m : ℕ) {g : Game}
    (hg : g = (ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun p =>
      (PMF.uniformOfFintype (BitString m)).bind fun c =>
        PMF.pure (F.encodeSchnorrVerify d p.1 (F.encode d (F.generator d)) (List.ofFn c)
          (encNat 1))) :
    (1 / 2 ^ m : ℝ≥0) ≤ Game.succProbability g := by
  rw [hg]
  refine Game.le_succProbability_bind_of_support _ _ fun ⟨pk, sk⟩ hmem => ?_
  obtain ⟨u, rfl⟩ := schnorrSigKeyGen_pk_eq F n d hmem
  exact bind_uniform_bitString_zero_ge (by
    simp only [zero_challenge_verifies, PMF.pure_apply, ite_true, le_rfl])

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

/-- Explicit `0`-query `IsOraclePPT` guessing prover for `wordNIZKPokGame` and
`schnorrNativeNIZKRealExtGame` that outputs
`(F.encode (description n) (F.generator (description n)), encNat 1)` without querying the oracle. -/
@[expose] def schnorrNIZKZeroGuessProver {Op : Type} (description : ℕ → F.Desc) (n : ℕ)
    (_ : List Bool) : FunctionOracleComp Op (List Bool × List Bool) :=
  pure (F.encode (description n) (F.generator (description n)), encNat 1)

/-- `schnorrNIZKZeroGuessProver` makes `0` external oracle queries. -/
theorem isQueryBounded_schnorrNIZKZeroGuessProver {Op : Type} (description : ℕ → F.Desc) (n : ℕ)
    (pk : List Bool) :
    (F.schnorrNIZKZeroGuessProver (Op := Op) description n pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `schnorrNIZKZeroGuessProver` is uniform strict oracle-PPT whenever `description` is
polynomial-time computable. -/
theorem isOraclePPT_schnorrNIZKZeroGuessProver {Op : Type} [Finite Op] [DecidableEq Op]
    {description : ℕ → F.Desc} (hdesc : ComputableInPolyTime description encUnary F.encDesc) :
    IsOraclePPT (encProd encBits encBits)
      (F.schnorrNIZKZeroGuessProver (Op := Op) description) := by
  have _ := F.computableInPolyTime_generator
  realize_ppt [PrimeOrderGroupFamily.schnorrNIZKZeroGuessProver]

private theorem wordNIZKPokGame_zeroGuess_eq_bind (description : ℕ → F.Desc) (n m : ℕ) :
    F.wordNIZKPokGame n (description n) m (F.schnorrNIZKZeroGuessProver description n) =
      (ProbComp.eval (F.schnorrSigKeyGen n (description n))).bind fun p =>
        (PMF.uniformOfFintype (BitString m)).bind fun c =>
          PMF.pure (F.encodeSchnorrVerify (description n) p.1
            (F.encode (description n) (F.generator (description n))) (List.ofFn c) (encNat 1)) := by
  dsimp only [wordNIZKPokGame]
  rw [PMF.monad_bind_eq_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hmem => ?_
  obtain ⟨u, rfl⟩ := schnorrSigKeyGen_pk_eq F n (description n) hmem
  dsimp only
  rw [schnorrNIZKZeroGuessProver, ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind,
    PMF.pure_bind]
  dsimp only
  rw [PMF.monad_bind_eq_bind, run_oracle_of_lookup_eq_none (by rfl), PMF.bind_bind]
  simp only [PMF.monad_pure_eq_pure, PMF.pure_bind]

/-- `1 / 2 ^ m` guessing lower bound for `wordNIZKPokGame`: `schnorrNIZKZeroGuessProver` succeeds
with probability at least `1 / 2 ^ m` for every `description`, `n`, and `m`. -/
theorem inv_pow_le_succProbability_wordNIZKPokGame_zeroGuess (description : ℕ → F.Desc)
    (n m : ℕ) :
    (1 / 2 ^ m : ℝ≥0) ≤
      Game.succProbability (F.wordNIZKPokGame n (description n) m
        (F.schnorrNIZKZeroGuessProver description n)) :=
  inv_pow_le_succProbability_zeroGuess_of_eq_bind F (description n) n m
    (F.wordNIZKPokGame_zeroGuess_eq_bind description n m)

/-- At zero challenge width (`m = 0`), `schnorrNIZKZeroGuessProver` breaks `wordNIZKPokGame` with
exact probability `1`, witnessing the necessity of non-trivial challenge width for `< 1` PoK. -/
theorem succProbability_wordNIZKPokGame_zeroGuess_zero_width (description : ℕ → F.Desc) (n : ℕ) :
    Game.succProbability (F.wordNIZKPokGame n (description n) 0
        (F.schnorrNIZKZeroGuessProver description n)) = 1 :=
  le_antisymm (Game.succProbability_le_one _)
    (by simpa only [pow_zero, div_one] using
      F.inv_pow_le_succProbability_wordNIZKPokGame_zeroGuess description n 0)

/-- Refutation of any PoK concrete bound strictly below `1 / 2 ^ (width n)` under any resource
predicate `Within` admitting `schnorrNIZKZeroGuessProver`. -/
theorem not_succWithin_wordNIZKPokGame_lt_inv_pow {Resource : Type*}
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Unit (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (F.schnorrNIZKZeroGuessProver description))
    (hlt : ε n r < 1 / 2 ^ width n) :
    ¬ Game.SuccWithin (fun prover k => F.wordNIZKPokGame k (description k) (width k) (prover k))
      Within ε :=
  Game.SuccWithin.not_of_lt n r (F.schnorrNIZKZeroGuessProver description) hw
    (hlt.trans_le (F.inv_pow_le_succProbability_wordNIZKPokGame_zeroGuess description n (width n)))

/-- Explicit `1`-query `IsOraclePPT` guessing prover for `wordNIZKPokGame`: queries
`(pk, F.encode (description n) (F.generator (description n)))` once, retaining `width n` reply
bits; if the challenge is all-zero it outputs `(g, 1)`, and otherwise falls back to `(2 • g, 2)`
on a fresh commitment point. -/
@[expose] def schnorrNIZKOneQueryGuessProver (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (n : ℕ) (pk : List Bool) : FunctionOracleComp Unit (List Bool × List Bool) :=
  (List.take (width n) <$>
    ProbOracleComp.query ((), encProd encBits encBits
      (pk, F.encode (description n) (F.generator (description n))))) >>= fun c₀ =>
    if c₀ == List.replicate (width n) false then
      pure (F.encode (description n) (F.generator (description n)), encNat 1)
    else
      pure (F.smul (description n, 2, F.encode (description n) (F.generator (description n))),
        if F.order (description n) == 2 then [] else [false, true])

/-- `schnorrNIZKOneQueryGuessProver` makes at most `1` external oracle query. -/
theorem isQueryBounded_schnorrNIZKOneQueryGuessProver (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (n : ℕ) (pk : List Bool) :
    (F.schnorrNIZKOneQueryGuessProver description width n pk).IsQueryBounded 1 := by
  unfold schnorrNIZKOneQueryGuessProver
  have hq :
      (List.take (width n) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encProd encBits encBits
            (pk, F.encode (description n) (F.generator (description n))))).IsQueryBounded 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have hk : ∀ c₀,
      (if c₀ == List.replicate (width n) false then
        pure (F.encode (description n) (F.generator (description n)), encNat 1)
      else
        pure (F.smul (description n, 2, F.encode (description n) (F.generator (description n))),
          if F.order (description n) == 2 then [] else [false, true]) :
        FunctionOracleComp Unit (List Bool × List Bool)).IsQueryBounded 0 := fun c₀ => by
    split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
  simpa only [add_zero] using hq.bind hk

/-- `schnorrNIZKOneQueryGuessProver` is uniform strict oracle-PPT whenever `description` and
`width` are polynomial-time computable. -/
theorem isOraclePPT_schnorrNIZKOneQueryGuessProver {description : ℕ → F.Desc} {width : ℕ → ℕ}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (F.schnorrNIZKOneQueryGuessProver description width) := by
  have _ := F.computableInPolyTime_generator
  have _ := F.computableInPolyTime_smul
  have _ := F.computableInPolyTime_order
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun a : ℕ × List Bool => List.take (width a.1) <$>
        ProbOracleComp.query ((), encProd encBits encBits
          (a.2, F.encode (description a.1) (F.generator (description a.1))))) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  exact hq.bind_with (by realize_ppt)

private theorem list_take_ofFn_eq_replicate (m : ℕ) (c₀ : BitString m) :
    (List.take m (List.ofFn c₀) == List.replicate m false) =
      decide (c₀ = fun _ => false) := by
  have hrep : List.ofFn (fun _ : Fin m => false) = List.replicate m false := List.ofFn_const m false
  rw [List.take_of_length_le (by simp)]
  by_cases hc : c₀ = fun _ => false
  · subst hc; simp
  · have hne : List.ofFn c₀ ≠ List.replicate m false := fun h =>
      hc (List.ofFn_inj.mp (h.trans hrep.symm))
    simp [hc, hne]

private theorem two_sub_sq_inv_pow_sum_le (m : ℕ) :
    ((2 / 2 ^ m - (1 / 2 ^ m : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞) ≤
      ∑ c₀ : BitString m,
        (PMF.uniformOfFintype (BitString m) c₀) *
          (if c₀ = fun _ => false then (1 : ℝ≥0∞) else (1 / 2 ^ m : ℝ≥0∞)) := by
  let z : BitString m := fun _ => false
  have hcard : Fintype.card (BitString m) = 2 ^ m := by simp
  have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (BitString m))
    (fun c₀ => (PMF.uniformOfFintype (BitString m) c₀) *
      (if c₀ = z then (1 : ℝ≥0∞) else (1 / 2 ^ m : ℝ≥0∞))) (Finset.mem_univ z)).symm
  have hrest : (∑ c₀ ∈ Finset.univ.erase z,
      (PMF.uniformOfFintype (BitString m) c₀) *
        (if c₀ = z then (1 : ℝ≥0∞) else (1 / 2 ^ m : ℝ≥0∞))) =
      ((2 ^ m - 1 : ℕ) : ℝ≥0∞) * ((2 ^ m : ℝ≥0∞)⁻¹ * (1 / 2 ^ m : ℝ≥0∞)) := by
    calc (∑ c₀ ∈ Finset.univ.erase z,
          (PMF.uniformOfFintype (BitString m) c₀) *
            (if c₀ = z then (1 : ℝ≥0∞) else (1 / 2 ^ m : ℝ≥0∞)))
        = ∑ _ ∈ Finset.univ.erase z, ((2 ^ m : ℝ≥0∞)⁻¹ * (1 / 2 ^ m : ℝ≥0∞)) :=
          Finset.sum_congr rfl fun c₀ hc₀ => by
            have hne0 : c₀ ≠ z := (Finset.mem_erase.mp hc₀).1
            simp [PMF.uniformOfFintype_apply, hcard, hne0]
      _ = ((2 ^ m - 1 : ℕ) : ℝ≥0∞) * ((2 ^ m : ℝ≥0∞)⁻¹ * (1 / 2 ^ m : ℝ≥0∞)) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z),
            Finset.card_univ, hcard, nsmul_eq_mul]
  have hm1 : 1 ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hnn : (2 / 2 ^ m - (1 / 2 ^ m : ℝ≥0) ^ 2 : ℝ≥0) =
      (2 ^ m : ℝ≥0)⁻¹ * 1 +
        ((2 ^ m - 1 : ℕ) : ℝ≥0) * ((2 ^ m : ℝ≥0)⁻¹ * (1 / 2 ^ m : ℝ≥0)) := by
    refine tsub_eq_of_eq_add (NNReal.coe_inj.mp ?_)
    have hcast : (((2 ^ m - 1 : ℕ) : ℝ≥0) : ℝ) = (2 : ℝ) ^ m - 1 := by
      rw [NNReal.coe_natCast, Nat.cast_sub hm1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_pow,
      NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_one, hcast]
    have h2p : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2p]
    ring
  rw [hsplit, hrest]
  simp only [PMF.uniformOfFintype_apply, hcard, ↓reduceIte]
  rw [hnn]
  push_cast
  rfl

/-- Tight `1`-query lower bound for `wordNIZKPokGame`: `schnorrNIZKOneQueryGuessProver` succeeds
with probability at least `2 / 2 ^ (width n) - (1 / 2 ^ (width n)) ^ 2` (which strictly exceeds
`1 / 2 ^ (width n)` whenever `1 ≤ width n`), witnessing that the `(B + 1) / 2 ^ (width n)`
query-budget factor in `schnorrNIZKPokConcreteError` cannot be reduced to a `0`-query constant
`1 / 2 ^ (width n)`. -/
theorem two_sub_sq_inv_pow_le_succProbability_wordNIZKPokGame_oneQuery
    (description : ℕ → F.Desc) (width : ℕ → ℕ) (n : ℕ) :
    (2 / 2 ^ width n - (1 / 2 ^ width n : ℝ≥0) ^ 2 : ℝ≥0) ≤
      Game.succProbability (F.wordNIZKPokGame n (description n) (width n)
        (F.schnorrNIZKOneQueryGuessProver description width n)) := by
  refine Game.le_succProbability_bind_of_support _ _ fun ⟨pk, sk⟩ hmem => ?_
  obtain ⟨u, rfl⟩ := schnorrSigKeyGen_pk_eq F n (description n) hmem
  let d := description n
  let m := width n
  let gW := F.encode d (F.generator d)
  let t₂W := F.smul (d, 2, gW)
  have hne : (encProd encBits encBits (F.encode d u, t₂W)) ≠
      (encProd encBits encBits (F.encode d u, gW)) := by
    intro h
    have heq := (encProd encBits encBits).injective h
    have ht : t₂W = gW := (Prod.mk.injEq _ _ _ _ |>.mp heq).2
    dsimp only [t₂W, gW] at ht
    rw [F.smul_encode, Nat.cast_smul_eq_nsmul] at ht
    exact (generator_ne_two_smul_generator F d) (F.encode_injective d ht).symm
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  simp only [schnorrNIZKOneQueryGuessProver, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, wordNIZKHashHandler,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind]
  rw [show (oracle (BitString m) (encProd encBits encBits (F.encode d u, gW)) [] :
      PMF (BitString m × List (List Bool × BitString m))) =
      (oracle (BitString m) (encProd encBits encBits (F.encode d u, gW))).run [] from rfl,
    run_oracle_of_lookup_eq_none (by rfl), PMF.map_bind, PMF.map_bind, PMF.bind_bind]
  refine (two_sub_sq_inv_pow_sum_le m).trans ?_
  rw [PMF.bind_apply, tsum_fintype]
  refine Finset.sum_le_sum fun c₀ _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [pmf_norm, Prod.map_apply, id_eq, list_take_ofFn_eq_replicate (width n) c₀]
  by_cases hc : c₀ = (fun _ : Fin m => false)
  · subst hc
    have hdec : decide ((fun _ : Fin m => false) = (fun _ : Fin (width n) => false)) = true :=
      decide_eq_true rfl
    simp only [hdec, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind]
    rw [run_oracle_of_lookup_eq_some (c := (fun _ : Fin (width n) => false)) (by
      change @List.lookup (List Bool) (BitString (width n)) instBEqOfDecidableEq
        (encProd encBits encBits (F.encode d u, gW))
        [(encProd encBits encBits (F.encode d u, gW), (fun _ : Fin (width n) => false))] =
        some (fun _ : Fin (width n) => false)
      dsimp only [List.lookup]
      rw [@beq_self_eq_true _ instBEqOfDecidableEq _])]
    simp only [PMF.pure_bind, zero_challenge_verifies, PMF.pure_apply, ite_true, le_rfl]
  · have hdec : decide (c₀ = (fun _ : Fin (width n) => false)) = false := decide_eq_false hc
    rw [hdec]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind]
    rw [run_oracle_of_lookup_eq_none (by
      change @List.lookup (List Bool) (BitString (width n)) instBEqOfDecidableEq
        (encProd encBits encBits (F.encode d u, t₂W))
        [(encProd encBits encBits (F.encode d u, gW), c₀)] = none
      dsimp only [List.lookup]
      rw [@beq_false_of_ne _ instBEqOfDecidableEq _ _ _ hne]), PMF.bind_bind]
    simp only [PMF.pure_bind, hc, ↓reduceIte]
    have hge := ENNReal.coe_le_coe.mpr <| bind_uniform_bitString_zero_ge (m := m) (f := fun c₁ =>
      PMF.pure (F.encodeSchnorrVerify d (F.encode d u) t₂W (List.ofFn c₁)
        (if F.order d == 2 then [] else [false, true])))
      (by
        rw [two_smul_generator_verifies]
        simp only [PMF.pure_apply, ite_true, le_rfl])
    simpa only [d, m, t₂W, gW, Game.coe_succProbability_ennreal,
      ENNReal.coe_inv (by positivity : (2 ^ width n : ℝ≥0) ≠ 0),
      ENNReal.coe_pow, ENNReal.coe_ofNat, one_div] using hge

end PrimeOrderGroupFamily

end TightnessAndRefutations

namespace DecodablePrimeOrderGroupFamily

open PrimeOrderGroupFamily

section AdaptiveTightness

/-- Explicit `0`-query `IsOraclePPT` guessing prover for `schnorrNativeNIZKRealExtGameOn` that
outputs `(pk, encProd encBits encBits (F.encode (description n) (F.generator (description n)),
encNat 1))` without querying either channel. -/
@[expose] def schnorrNIZKZeroGuessExtOnProver (F : DecodablePrimeOrderGroupFamily)
    (description : ℕ → F.Desc) (n : ℕ) (pk : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) :=
  pure (pk, encProd encBits encBits
    (F.encode (description n) (F.generator (description n)), encNat 1))

/-- `schnorrNIZKZeroGuessExtOnProver` makes `0` external oracle queries. -/
theorem isQueryBounded_schnorrNIZKZeroGuessExtOnProver (F : DecodablePrimeOrderGroupFamily)
    (description : ℕ → F.Desc) (n : ℕ) (pk : List Bool) :
    (F.schnorrNIZKZeroGuessExtOnProver description n pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `schnorrNIZKZeroGuessExtOnProver` is uniform strict oracle-PPT whenever `description` is
polynomial-time computable. -/
theorem isOraclePPT_schnorrNIZKZeroGuessExtOnProver (F : DecodablePrimeOrderGroupFamily)
    {description : ℕ → F.Desc} (hdesc : ComputableInPolyTime description encUnary F.encDesc) :
    IsOraclePPT (encProd encBits encBits) (F.schnorrNIZKZeroGuessExtOnProver description) := by
  have _ := F.computableInPolyTime_generator
  realize_ppt [DecodablePrimeOrderGroupFamily.schnorrNIZKZeroGuessExtOnProver]

private theorem schnorrNativeNIZKRealExtGameOn_zeroGuess_eq_bind
    (F : DecodablePrimeOrderGroupFamily) (description : ℕ → F.Desc) (n m : ℕ) :
    F.schnorrNativeNIZKRealExtGameOn n (description n) m
        (F.schnorrNIZKZeroGuessExtOnProver description n) =
      (ProbComp.eval (F.schnorrSigKeyGen n (description n))).bind fun p =>
        (PMF.uniformOfFintype (BitString m)).bind fun c =>
          PMF.pure (F.encodeSchnorrVerify (description n) p.1
            (F.encode (description n) (F.generator (description n))) (List.ofFn c) (encNat 1)) := by
  dsimp only [schnorrNativeNIZKRealExtGameOn]
  rw [PMF.monad_bind_eq_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hmem => ?_
  obtain ⟨u, rfl⟩ := schnorrSigKeyGen_pk_eq F.toPrimeOrderGroupFamily n (description n) hmem
  dsimp only
  rw [schnorrNIZKZeroGuessExtOnProver, ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind,
    PMF.pure_bind]
  dsimp only
  have hdec : (Decoder.bits.pair Decoder.bits).decode
      (encProd encBits encBits (F.encode (description n) (F.generator (description n)),
        encNat 1)) =
      (F.encode (description n) (F.generator (description n)), encNat 1) :=
    Decoder.decode_enc _ _
  simp only [hdec, F.decode_encode, beq_self_eq_true, Bool.true_and, List.contains_nil,
    Bool.not_false, Bool.and_true, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [show (oracle (BitString m) (u, some (F.generator (description n))) [] :
        PMF (BitString m ×
          List ((F.Carrier (description n) × Option (F.Carrier (description n))) ×
            BitString m))) =
      (oracle (BitString m) (u, some (F.generator (description n)))).run [] from rfl,
    run_oracle_of_lookup_eq_none (by rfl), PMF.bind_bind]
  simp only [PMF.pure_bind]

/-- `1 / 2 ^ m` guessing lower bound for `schnorrNativeNIZKRealExtGameOn`. -/
theorem inv_pow_le_succProbability_schnorrNativeNIZKRealExtGameOn_zeroGuess
    (F : DecodablePrimeOrderGroupFamily) (description : ℕ → F.Desc) (n m : ℕ) :
    (1 / 2 ^ m : ℝ≥0) ≤
      Game.succProbability (F.schnorrNativeNIZKRealExtGameOn n (description n) m
        (F.schnorrNIZKZeroGuessExtOnProver description n)) :=
  inv_pow_le_succProbability_zeroGuess_of_eq_bind F.toPrimeOrderGroupFamily (description n) n m
    (F.schnorrNativeNIZKRealExtGameOn_zeroGuess_eq_bind description n m)

/-- At zero challenge width (`m = 0`), `schnorrNIZKZeroGuessExtOnProver` breaks
`schnorrNativeNIZKRealExtGameOn` with exact probability `1`. -/
theorem succProbability_schnorrNativeNIZKRealExtGameOn_zeroGuess_zero_width
    (F : DecodablePrimeOrderGroupFamily) (description : ℕ → F.Desc) (n : ℕ) :
    Game.succProbability (F.schnorrNativeNIZKRealExtGameOn n (description n) 0
        (F.schnorrNIZKZeroGuessExtOnProver description n)) = 1 :=
  le_antisymm (Game.succProbability_le_one _)
    (by simpa only [pow_zero, div_one] using
      F.inv_pow_le_succProbability_schnorrNativeNIZKRealExtGameOn_zeroGuess description n 0)

/-- Refutation of any concrete `schnorrNativeNIZKRealExtGameOn` bound strictly below
`1 / 2 ^ (width n)` under any resource predicate `Within` admitting
`schnorrNIZKZeroGuessExtOnProver`. -/
theorem not_succWithin_schnorrNativeNIZKRealExtGameOn_lt_inv_pow
    (F : DecodablePrimeOrderGroupFamily) {Resource : Type*} (description : ℕ → F.Desc)
    (width : ℕ → ℕ)
    {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (F.schnorrNIZKZeroGuessExtOnProver description))
    (hlt : ε n r < 1 / 2 ^ width n) :
    ¬ Game.SuccWithin
      (fun prover k => F.schnorrNativeNIZKRealExtGameOn k (description k) (width k) (prover k))
      Within ε :=
  Game.SuccWithin.not_of_lt n r (F.schnorrNIZKZeroGuessExtOnProver description) hw
    (hlt.trans_le
      (F.inv_pow_le_succProbability_schnorrNativeNIZKRealExtGameOn_zeroGuess description n
        (width n)))

private theorem schnorrNativeNIZKRealExtGame_zeroGuess_eq_bind
    (F : DecodablePrimeOrderGroupFamily) (description : ℕ → F.Desc) (n m : ℕ) :
    F.schnorrNativeNIZKRealExtGame n (description n) m
        (F.toPrimeOrderGroupFamily.schnorrNIZKZeroGuessProver description n) =
      (ProbComp.eval (F.schnorrSigKeyGen n (description n))).bind fun p =>
        (PMF.uniformOfFintype (BitString m)).bind fun c =>
          PMF.pure (F.encodeSchnorrVerify (description n) p.1
            (F.encode (description n) (F.generator (description n))) (List.ofFn c) (encNat 1)) := by
  dsimp only [schnorrNativeNIZKRealExtGame]
  rw [PMF.monad_bind_eq_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hmem => ?_
  obtain ⟨u, rfl⟩ := schnorrSigKeyGen_pk_eq F.toPrimeOrderGroupFamily n (description n) hmem
  dsimp only
  rw [schnorrNIZKZeroGuessProver, ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind,
    PMF.pure_bind]
  dsimp only
  rw [F.decode_encode, F.decode_encode]
  dsimp only
  rw [PMF.monad_bind_eq_bind,
    show (oracle (BitString m) (u, some (F.generator (description n))) [] :
      PMF (BitString m ×
        List ((F.Carrier (description n) × Option (F.Carrier (description n))) ×
          BitString m))) =
      (oracle (BitString m) (u, some (F.generator (description n)))).run [] from rfl,
    run_oracle_of_lookup_eq_none (by rfl), PMF.bind_bind]
  simp only [List.contains_nil, Bool.not_false, Bool.and_true, PMF.monad_pure_eq_pure,
    PMF.pure_bind]

/-- `1 / 2 ^ m` guessing lower bound for `schnorrNativeNIZKRealExtGame`. -/
theorem inv_pow_le_succProbability_schnorrNativeNIZKRealExtGame_zeroGuess
    (F : DecodablePrimeOrderGroupFamily) (description : ℕ → F.Desc) (n m : ℕ) :
    (1 / 2 ^ m : ℝ≥0) ≤
      Game.succProbability (F.schnorrNativeNIZKRealExtGame n (description n) m
        (F.toPrimeOrderGroupFamily.schnorrNIZKZeroGuessProver description n)) :=
  inv_pow_le_succProbability_zeroGuess_of_eq_bind F.toPrimeOrderGroupFamily (description n) n m
    (F.schnorrNativeNIZKRealExtGame_zeroGuess_eq_bind description n m)

/-- At zero challenge width (`m = 0`), `schnorrNIZKZeroGuessProver` breaks
`schnorrNativeNIZKRealExtGame` with exact probability `1`. -/
theorem succProbability_schnorrNativeNIZKRealExtGame_zeroGuess_zero_width
    (F : DecodablePrimeOrderGroupFamily) (description : ℕ → F.Desc) (n : ℕ) :
    Game.succProbability (F.schnorrNativeNIZKRealExtGame n (description n) 0
        (F.toPrimeOrderGroupFamily.schnorrNIZKZeroGuessProver description n)) = 1 :=
  le_antisymm (Game.succProbability_le_one _)
    (by simpa only [pow_zero, div_one] using
      F.inv_pow_le_succProbability_schnorrNativeNIZKRealExtGame_zeroGuess description n 0)

/-- Refutation of any concrete `schnorrNativeNIZKRealExtGame` bound strictly below
`1 / 2 ^ (width n)` under any resource predicate `Within` admitting
`schnorrNIZKZeroGuessProver`. -/
theorem not_succWithin_schnorrNativeNIZKRealExtGame_lt_inv_pow
    (F : DecodablePrimeOrderGroupFamily) {Resource : Type*} (description : ℕ → F.Desc)
    (width : ℕ → ℕ)
    {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (F.toPrimeOrderGroupFamily.schnorrNIZKZeroGuessProver description))
    (hlt : ε n r < 1 / 2 ^ width n) :
    ¬ Game.SuccWithin
      (fun prover k => F.schnorrNativeNIZKRealExtGame k (description k) (width k) (prover k))
      Within ε :=
  Game.SuccWithin.not_of_lt n r (F.toPrimeOrderGroupFamily.schnorrNIZKZeroGuessProver description)
    hw (hlt.trans_le
      (F.inv_pow_le_succProbability_schnorrNativeNIZKRealExtGame_zeroGuess description n
        (width n)))

end AdaptiveTightness

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
