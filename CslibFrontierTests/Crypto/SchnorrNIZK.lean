/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.SchnorrNIZK.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Tests for computational Schnorr NIZK proofs of knowledge under discrete log

An ordinary `module` client of `CslibFrontier.Crypto.Computational.SchnorrNIZK.PoK`:

1. **Injective word-pair hash routing (`parseHashWord`)**: exercises canonical pair decoding,
   malformed-word isolation, and non-collision between malformed and encoded queries.
2. **Verifier boundary (`schnorrNIZKWordSigma`)**: confirms that a valid transcript is accepted,
   a bad response is rejected, and a malformed `(false, w)` tag can never satisfy
   `(F.schnorrNIZKWordSigma d m).verify`.
3. **Forking resolver (`schnorrForkResolve`)**: checks table-hit, cache-miss bank-consume,
   bad-response rejection, and programmed-entry rejection over the order-`11` Schnorr group `d23`.
4. **Certified asymptotic clients (`DiscreteLog.negligible_wordNIZKPokGame`)**: certifies an
   adaptive, input-reading, parameter-growing `IsOraclePPT` native prover `nativeProver` and
   applies the discrete-log reduction over Schnorr groups and an abstract family. The separate
   Bertrand-prime example refutes the hardness assumption.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.SchnorrNIZK

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal

/-! ### 1. Hash-word routing and tag rejection -/

example :
    parseHashWord (encProd encBits encBits ([true, false], [true, true])) =
      ([true, false], (true, [true, true])) := by
  decide

example : parseHashWord (encProd encBits encBits ([], [])) = ([], (true, [])) := by
  decide

example : parseHashWord [true] = ([], (false, [true])) := by
  decide

example : parseHashWord [] = ([], (false, [])) := by
  decide

example :
    parseHashWord [true] ≠ parseHashWord (encProd encBits encBits ([], [true])) := by
  decide

example (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (pk w z : List Bool) (c : BitString m) :
    (F.schnorrNIZKWordSigma d m).verify pk (false, w) c z = false := by
  simp [schnorrNIZKWordSigma]

/-! ### 2. Native NIZK resolver and verifier boundary over `d23` -/

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def testPk : List Bool := Nat.bits 8

private def testCommit : List Bool := Nat.bits 9

private def testChallenge : List Bool := [true, false, true]

private def testResponse : List Bool := Nat.bits 9

-- Valid and invalid transcript instances on `schnorrNIZKWordSigma`.
example :
    schnorrGroups.encodeSchnorrVerify d23 testPk testCommit testChallenge testResponse = true ∧
      schnorrGroups.encodeSchnorrVerify d23 testPk testCommit testChallenge (Nat.bits 4) =
        false := by
  decide

-- Cached table entry with tag `1` verifies and returns `(1, challenge, response)`.
example :
    schnorrGroups.schnorrForkResolve d23 testPk [testChallenge, [false, false, false]]
      (encProd encBits encBits (testPk, testCommit)) testCommit testResponse true
      { table := [⟨encProd encBits encBits (testPk, testCommit), testChallenge, 1⟩],
        log := [], count := 1, used := 1 } =
      (1, testChallenge, testResponse) := by
  decide

-- Cache miss draws `answers[0]`, verifies, and returns tag `1`.
example :
    schnorrGroups.schnorrForkResolve d23 testPk [testChallenge]
      (encProd encBits encBits (testPk, testCommit)) testCommit testResponse true
      { table := [], log := [], count := 0, used := 0 } =
      (1, testChallenge, testResponse) := by
  decide

-- Bad response `Nat.bits 4` fails verification and returns tag `0`.
example :
    schnorrGroups.schnorrForkResolve d23 testPk [testChallenge]
      (encProd encBits encBits (testPk, testCommit)) testCommit (Nat.bits 4) true
      { table := [], log := [], count := 0, used := 0 } =
      (0, testChallenge, Nat.bits 4) := by
  decide

-- Simulated/programmed entry (`tag = 0`) cannot yield a forkable positive index.
example :
    schnorrGroups.schnorrForkResolve d23 testPk [testChallenge]
      (encProd encBits encBits (testPk, testCommit)) testCommit testResponse true
      { table := [⟨encProd encBits encBits (testPk, testCommit), testChallenge, 0⟩],
        log := [], count := 0, used := 1 } =
      (0, testChallenge, testResponse) := by
  decide

/-! ### 3. Concrete adaptive, input-reading PPT prover and discrete-log clients -/

/-- An adaptive, input-reading native NIZK prover that queries the oracle on
`encProd encBits encBits (pk, pk.reverse)`, reads the first `n` challenge bits, and returns
`(pk.reverse, challenge ++ pk)`. -/
private def nativeProver (n : ℕ) (pk : List Bool) :
    FunctionOracleComp Unit (List Bool × List Bool) := do
  let commit := pk.reverse
  let ch ← List.take n <$> ProbOracleComp.query ((), encProd encBits encBits (pk, commit))
  return (commit, ch ++ pk)

private theorem isOraclePPT_nativeProver :
    IsOraclePPT (encProd encBits encBits) nativeProver := by
  unfold IsOraclePPT nativeProver
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  fun_prop

-- Check that `nativeProver` reads `pk` and grows its output with `(n, pk)`.
example (n : ℕ) (pk : List Bool) :
    ProbOracleComp.runWith (fun _ st => PMF.pure (List.replicate n true, st))
      (nativeProver n pk) () =
      PMF.pure ((pk.reverse, List.replicate n true ++ pk), ()) := by
  simp [nativeProver, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]

example (description : ℕ → schnorrGroups.Desc)
    (hdescription : PolynomiallyBounded fun n => (schnorrGroups.encDesc (description n)).length)
    (hwq : ∀ n, 2 ^ n ≤ schnorrGroups.order (description n))
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible fun n => Game.succProbability
      (schnorrGroups.wordNIZKPokGame n (description n) n (nativeProver n)) :=
  hDL.negligible_wordNIZKPokGame hdescription (by fun_prop) hwq negligible_one_div_two_pow
    nativeProver isOraclePPT_nativeProver

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private noncomputable def bertrandPrime (n : ℕ) : primeFields.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem two_pow_le_order_bertrandPrime (n : ℕ) :
    2 ^ n ≤ primeFields.order (bertrandPrime n) :=
  (exists_bertrandPrime n).choose_spec.2.1.le

private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrime n)).length := by
  refine PolynomiallyBounded.of_forall_le 2 1 fun n => ?_
  change (exists_bertrandPrime n).choose.bits.length ≤ _
  have hle := (exists_bertrandPrime n).choose_spec.2.2
  have hsize : (exists_bertrandPrime n).choose.size ≤ n + 2 := by
    apply Nat.size_le.mpr
    have hpos := Nat.two_pow_pos n
    rw [pow_succ, pow_succ]
    omega
  rw [Nat.size_eq_bits_len, pow_one]
  omega

/-- The additive family meets the size and order conditions but exposes every exponent. -/
example :
    (PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrime n)).length) ∧
    (∀ n, 2 ^ n ≤ primeFields.order (bertrandPrime n)) ∧
    ¬ primeFields.DiscreteLog (fun n => PMF.pure (bertrandPrime n)) :=
  ⟨polynomiallyBounded_bertrandPrime, two_pow_le_order_bertrandPrime,
    PrimeFieldGroups.not_discreteLog _⟩

/-- Reduction over an abstract family, independent of the insecure additive fixture. -/
example (G : PrimeOrderGroupFamily) (desc : ℕ → G.Desc)
    (hsize : PolynomiallyBounded fun n => (G.encDesc (desc n)).length)
    (horder : ∀ n, 2 ^ n ≤ G.order (desc n))
    (hDL : G.DiscreteLog fun n => PMF.pure (desc n)) :
    Negligible fun n => Game.succProbability
      (G.wordNIZKPokGame n (desc n) n (nativeProver n)) :=
  hDL.negligible_wordNIZKPokGame hsize (by fun_prop)
    horder negligible_one_div_two_pow
    nativeProver isOraclePPT_nativeProver

/-! ### 5. Concrete bounds, `< 1` regimes, finite-control transfers, and tightness -/

-- Explicit `< 1` parameter-regime threshold instantiations (`B = 2, n = 10, m = 8, dlProb = 2⁻²⁰`).
example : schnorrNIZKPokConcreteError 2 10 8 (1 / 2 ^ 20) < 1 :=
  schnorrNIZKPokConcreteError_lt_one (by norm_num) (by norm_num) (by norm_num)

example : schnorrNIZKRealExtConcreteError 2 10 8 (1 / 2 ^ 20) < 1 :=
  schnorrNIZKRealExtConcreteError_lt_one (by norm_num) (by norm_num) (by norm_num)

private def p11 : primeFields.Desc := ⟨11, by norm_num⟩

private theorem inv_pow_lt_two_sub_sq {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 ^ m : ℝ≥0) < 2 / 2 ^ m - (1 / 2 ^ m : ℝ≥0) ^ 2 := by
  rw [← NNReal.coe_lt_coe]
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    have : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by decide) hm
    exact_mod_cast this
  have hle : ((1 / 2 ^ m : ℝ≥0) ^ 2 : ℝ≥0) ≤ 2 / 2 ^ m := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [sq, div_mul_div_comm, div_le_div_iff₀ (by positivity) hpos]
    nlinarith
  push_cast [NNReal.coe_sub hle]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [lt_sub_iff_add_lt, sq, div_mul_div_comm]
  field_simp [hpos.ne']
  nlinarith

-- `1`-query guessing strictly exceeds `1 / 2 ^ m` in `wordNIZKPokGame` (on `bertrandPrime 4` at
-- `m = 4` and as an explicit PPT `1`-query refutation on `p11` at `m = 3`, where `2 ^ 3 ≤ 11`).
example :
    (1 / 2 ^ 4 : ℝ≥0) <
      Game.succProbability
        (primeFields.wordNIZKPokGame 4 (bertrandPrime 4) 4
          (primeFields.schnorrNIZKOneQueryGuessProver bertrandPrime id 4)) :=
  (inv_pow_lt_two_sub_sq (by decide)).trans_le
    (primeFields.two_sub_sq_inv_pow_le_succProbability_wordNIZKPokGame_oneQuery bertrandPrime id 4)

example :
    ¬ Game.SuccWithin
        (fun (prover : ℕ → List Bool → FunctionOracleComp Unit (List Bool × List Bool)) k =>
          primeFields.wordNIZKPokGame k p11 3 (prover k))
        (fun _ (_ : Unit) A =>
          IsOraclePPT (encProd encBits encBits) A ∧ ∀ pk, (A 4 pk).IsQueryBounded 1)
        (fun _ _ => 1 / 2 ^ 3) :=
  Game.SuccWithin.not_of_lt 4 ()
    (primeFields.schnorrNIZKOneQueryGuessProver (fun _ => p11) (fun _ => 3))
    ⟨primeFields.isOraclePPT_schnorrNIZKOneQueryGuessProver (by fun_prop) (by fun_prop),
      fun pk => primeFields.isQueryBounded_schnorrNIZKOneQueryGuessProver (fun _ => p11)
        (fun _ => 3) 4 pk⟩
    ((inv_pow_lt_two_sub_sq (by decide)).trans_le
      (primeFields.two_sub_sq_inv_pow_le_succProbability_wordNIZKPokGame_oneQuery
        (fun _ => p11) (fun _ => 3) 4))

-- Any `0`-query `Game.SuccWithin` claim strictly below `1 / 2 ^ m` is refuted (query-bounded on
-- `bertrandPrime` at `m = 4` and both PPT and `0`-query bounded on `p11` at `m = 3`).
example :
    ¬ Game.SuccWithin
        (fun (prover : ℕ → List Bool → FunctionOracleComp Unit (List Bool × List Bool)) k =>
          primeFields.wordNIZKPokGame k (bertrandPrime k) k (prover k))
        (fun _ (_ : Unit) A => ∀ pk, (A 4 pk).IsQueryBounded 0) (fun _ _ => 1 / 2 ^ 5) :=
  primeFields.not_succWithin_wordNIZKPokGame_lt_inv_pow bertrandPrime id 4 ()
    (fun pk => primeFields.isQueryBounded_schnorrNIZKZeroGuessProver bertrandPrime 4 pk)
    (by norm_num)

example :
    ¬ Game.SuccWithin
        (fun (prover : ℕ → List Bool → FunctionOracleComp Unit (List Bool × List Bool)) k =>
          primeFields.wordNIZKPokGame k p11 3 (prover k))
        (fun _ (_ : Unit) A =>
          IsOraclePPT (encProd encBits encBits) A ∧ ∀ pk, (A 4 pk).IsQueryBounded 0)
        (fun _ _ => 1 / 2 ^ 4) :=
  primeFields.not_succWithin_wordNIZKPokGame_lt_inv_pow (fun _ => p11) (fun _ => 3) 4 ()
    ⟨primeFields.isOraclePPT_schnorrNIZKZeroGuessProver (by fun_prop),
      fun pk => primeFields.isQueryBounded_schnorrNIZKZeroGuessProver (fun _ => p11) 4 pk⟩
    (by norm_num)

-- Zero-width exact probability-`1` break and adaptive `Game.SuccWithin` refutations on `d23`.
example :
    Game.succProbability
        (schnorrDecodableGroups.schnorrNativeNIZKRealExtGameOn 0 d23 0
          (schnorrDecodableGroups.schnorrNIZKZeroGuessExtOnProver (fun _ => d23) 0)) = 1 ∧
      Game.succProbability
        (schnorrDecodableGroups.schnorrNativeNIZKRealExtGame 0 d23 0
          (schnorrDecodableGroups.toPrimeOrderGroupFamily.schnorrNIZKZeroGuessProver
            (fun _ => d23) 0)) = 1 :=
  ⟨schnorrDecodableGroups.succProbability_schnorrNativeNIZKRealExtGameOn_zeroGuess_zero_width
      (fun _ => d23) 0,
    schnorrDecodableGroups.succProbability_schnorrNativeNIZKRealExtGame_zeroGuess_zero_width
      (fun _ => d23) 0⟩

example :
    ¬ Game.SuccWithin
        (fun (prover : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) k =>
          schnorrDecodableGroups.schnorrNativeNIZKRealExtGameOn k d23 3 (prover k))
        (fun _ (_ : Unit) A =>
          IsOraclePPT (encProd encBits encBits) A ∧ ∀ pk, (A 0 pk).IsQueryBounded 0)
        (fun _ _ => 1 / 2 ^ 4) ∧
      ¬ Game.SuccWithin
        (fun (prover : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) k =>
          schnorrDecodableGroups.schnorrNativeNIZKRealExtGame k d23 3 (prover k))
        (fun _ (_ : Unit) A =>
          IsOraclePPT (encProd encBits encBits) A ∧ ∀ pk, (A 0 pk).IsQueryBounded 0)
        (fun _ _ => 1 / 2 ^ 4) :=
  ⟨schnorrDecodableGroups.not_succWithin_schnorrNativeNIZKRealExtGameOn_lt_inv_pow
      (fun _ => d23) (fun _ => 3) 0 ()
      ⟨schnorrDecodableGroups.isOraclePPT_schnorrNIZKZeroGuessExtOnProver (by fun_prop),
        fun pk => schnorrDecodableGroups.isQueryBounded_schnorrNIZKZeroGuessExtOnProver
          (fun _ => d23) 0 pk⟩
      (by norm_num),
    schnorrDecodableGroups.not_succWithin_schnorrNativeNIZKRealExtGame_lt_inv_pow
      (fun _ => d23) (fun _ => 3) 0 ()
      ⟨schnorrDecodableGroups.toPrimeOrderGroupFamily.isOraclePPT_schnorrNIZKZeroGuessProver
          (by fun_prop),
        fun pk =>
          schnorrDecodableGroups.toPrimeOrderGroupFamily.isQueryBounded_schnorrNIZKZeroGuessProver
            (fun _ => d23) 0 pk⟩
      (by norm_num)⟩

private def adaptiveExtProver (n : ℕ) (pk : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let commit := pk.reverse
  let ch ← List.take n <$> ProbOracleComp.query (false, encProd encBits encBits (pk, commit))
  return (commit, ch ++ pk)

private theorem isOraclePPT_adaptiveExtProver :
    IsOraclePPT (encProd encBits encBits) adaptiveExtProver := by
  unfold IsOraclePPT adaptiveExtProver
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  fun_prop

-- Finite-control `WithinDiscreteLogControl` asymptotic recovery for PoK and witness-gated
-- real-prove extraction applied to the concrete provers `nativeProver` and `adaptiveExtProver`.
example (G : PrimeOrderGroupFamily) (desc : ℕ → G.Desc)
    (hsize : PolynomiallyBounded fun n => (G.encDesc (desc n)).length)
    (horder : ∀ n, 2 ^ n ≤ G.order (desc n))
    {ε_dl : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (G.discreteLogGame fun n => PMF.pure (desc n))
      G.WithinDiscreteLogControl ε_dl)
    (hneg : ∀ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => ε_dl n b) :
    Negligible fun n => Game.succProbability
      (G.wordNIZKPokGame n (desc n) n (nativeProver n)) :=
  G.negligible_wordNIZKPokGame_of_controlWithin hdlog hneg
    hsize (by fun_prop) horder negligible_one_div_two_pow
    nativeProver isOraclePPT_nativeProver

example (description : ℕ → schnorrDecodableGroups.Desc)
    {ε_dl : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin
      (schnorrDecodableGroups.discreteLogGame fun n => PMF.pure (description n))
      schnorrDecodableGroups.toPrimeOrderGroupFamily.WithinDiscreteLogControl ε_dl)
    (hneg : ∀ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => ε_dl n b)
    (hdescription : PolynomiallyBounded fun n =>
      (schnorrDecodableGroups.encDesc (description n)).length)
    (hwq : ∀ n, 2 ^ n ≤ schnorrDecodableGroups.order (description n)) :
    (Negligible fun n => Game.succProbability
        (schnorrDecodableGroups.schnorrNativeNIZKRealExtGameOn n (description n) n
          (adaptiveExtProver n))) ∧
      (Negligible fun n => Game.succProbability
        (schnorrDecodableGroups.schnorrNativeNIZKRealExtGame n (description n) n
          (adaptiveExtProver n))) :=
  ⟨schnorrDecodableGroups.negligible_schnorrNativeNIZKRealExtGameOn_of_controlWithin
      hdlog hneg hdescription (by fun_prop) hwq negligible_one_div_two_pow
      isOraclePPT_adaptiveExtProver,
    schnorrDecodableGroups.negligible_schnorrNativeNIZKRealExtGame_of_controlWithin
      hdlog hneg hdescription (by fun_prop) hwq negligible_one_div_two_pow
      isOraclePPT_adaptiveExtProver⟩

end CslibFrontierTests.Crypto.SchnorrNIZK
