/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.SchnorrNIZK.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.RealizePPT
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Tests for computational Schnorr NIZK proofs of knowledge under discrete log

An ordinary `module` client of `CslibFrontier.Crypto.Computational.SchnorrNIZK.PoK`:

1. **Injective word-pair hash routing (`parseHashWord`)**: exercises canonical pair decoding,
   malformed-word isolation, and non-collision between malformed and encoded queries.
2. **Verifier, resolver, and `Option` fork output (`schnorrNIZKWordSigma`, `schnorrForkResolve`,
   `schnorrForkOption`)**: confirms valid/invalid transcripts, table-hit/cache-miss/programmed
   rejection, positive discrete-log witness extraction, and `none` vs witness `0` separation over
   `d23` and `p11`.
3. **Certified `d`-aware asymptotic clients (`DiscreteLog.negligible_wordNIZKPokGame`)**: certifies
   an adaptive, `(d, pk)`-reading `IsOraclePPTOn` native prover `nativeProver` and applies the
   discrete-log reduction over Schnorr groups and an abstract family.
4. **Fixed-statement extraction, `d`-aware honest/failing provers, and non-member boundaries**:
   exercises a `d`-reading honest additive-group prover winning `wordNIZKPokGameOn` with
   probability `1`, an invalid-proof prover failing with probability `0`, unconditional
   per-statement extraction (`exists_schnorrNIZKPokExtractor`) yielding strictly positive extraction
   probability on every fixed statement without `DiscreteLog`, and a non-member statement
   `Nat.bits 24 ∉ Set.range (schnorrGroups.encode d23)` accepted with probability `1`.
5. **Concrete bounds, `< 1` regimes, finite-control transfers, and tightness**: checks `0`-query
   and `1`-query lower bounds on both `wordNIZKPokGameOn` and `wordNIZKPokGame`, including
   uniform `IsOraclePPTOn` refutations on non-computable `bertrandPrime`.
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

-- Positive fork output on `d23` (`testPk = 8 = 2^3 mod 23`, `testCommit = 9 = 2^5 mod 23`)
-- extracts `some (Nat.bits 3)` from two distinct accepting challenges, while fork failure returns
-- `none` (distinguishing failure from witness `0 = some []`).
example :
    schnorrGroups.schnorrForkOption d23 [testChallenge] [[true, true, false]]
      (1, testChallenge, testResponse) (1, [true, true, false], Nat.bits 3) =
      some (Nat.bits 3) ∧
    schnorrGroups.schnorrForkOption d23 [testChallenge] [testChallenge]
      (1, testChallenge, testResponse) (1, testChallenge, testResponse) = none ∧
    schnorrGroups.schnorrForkOption d23 [testChallenge] [[true, true, false]]
      (0, testChallenge, testResponse) (0, [true, true, false], Nat.bits 3) = none := by
  decide

/-! ### 3. Concrete adaptive, `(d, pk)`-reading PPT prover and discrete-log clients -/

/-- An adaptive, `(d, pk)`-reading native NIZK prover that reads both the group description `d`
(via its encoded generator) and `pk`, queries the oracle on `encProd encBits encBits (pk, commit)`,
reads the first `n` challenge bits, and returns `(commit, ch ++ pk)`. -/
private def nativeProver (F : PrimeOrderGroupFamily) (n : ℕ) (input : F.Desc × List Bool) :
    FunctionOracleComp Unit (List Bool × List Bool) := do
  let commit := F.encode input.1 (F.generator input.1) ++ input.2.reverse
  let ch ← List.take n <$> ProbOracleComp.query ((), encProd encBits encBits (input.2, commit))
  return (commit, ch ++ input.2)

private theorem isOraclePPTOn_nativeProver (F : PrimeOrderGroupFamily) :
    IsOraclePPTOn F.encDiscreteLogInput (encProd encBits encBits)
      (fun input => nativeProver F input.1 input.2) := by
  have _ := F.computableInPolyTime_generator
  unfold nativeProver encDiscreteLogInput
  have hq : IsOraclePPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun a : ℕ × F.Desc × List Bool =>
        List.take a.1 <$> ProbOracleComp.query ((), encProd encBits encBits
          (a.2.2, F.encode a.2.1 (F.generator a.2.1) ++ a.2.2.reverse))) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  exact hq.bind_with (by realize_ppt)

-- Check that `nativeProver` reads both `d` and `pk` and grows its output with `(n, d, pk)`.
example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (pk : List Bool) :
    ProbOracleComp.runWith (fun _ st => PMF.pure (List.replicate n true, st))
      (nativeProver F n (d, pk)) () =
      PMF.pure ((F.encode d (F.generator d) ++ pk.reverse, List.replicate n true ++ pk), ()) := by
  simp [nativeProver, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]

example (description : ℕ → schnorrGroups.Desc)
    (hdescription : PolynomiallyBounded fun n => (schnorrGroups.encDesc (description n)).length)
    (hwq : ∀ n, 2 ^ n ≤ schnorrGroups.order (description n))
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible fun n => Game.succProbability
      (schnorrGroups.wordNIZKPokGame n (PMF.pure (description n)) n
        (nativeProver schnorrGroups n)) := by
  obtain ⟨c, k, hck⟩ := polynomiallyBounded_iff_le.mp hdescription
  exact hDL.negligible_wordNIZKPokGame
    ⟨c, k, fun n d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      exact hck n⟩
    (by fun_prop)
    (fun n d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      exact hwq n)
    negligible_one_div_two_pow
    (nativeProver schnorrGroups) (isOraclePPTOn_nativeProver schnorrGroups)

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private noncomputable def bertrandPrime (n : ℕ) : primeFields.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem two_pow_le_order_bertrandPrime (n : ℕ) :
    2 ^ n ≤ primeFields.order (bertrandPrime n) :=
  (exists_bertrandPrime n).choose_spec.2.1.le

private theorem encDesc_length_bertrandPrime_le (n : ℕ) :
    (primeFields.encDesc (bertrandPrime n)).length ≤ 2 * (n + 1) ^ 1 := by
  change (exists_bertrandPrime n).choose.bits.length ≤ _
  have hle := (exists_bertrandPrime n).choose_spec.2.2
  have hsize : (exists_bertrandPrime n).choose.size ≤ n + 2 := by
    apply Nat.size_le.mpr
    have hpos := Nat.two_pow_pos n
    rw [pow_succ, pow_succ]
    omega
  rw [Nat.size_eq_bits_len, pow_one]
  omega

private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrime n)).length :=
  PolynomiallyBounded.of_forall_le 2 1 encDesc_length_bertrandPrime_le

/-- The additive family meets the size and order conditions but exposes every exponent. -/
example :
    (PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrime n)).length) ∧
    (∀ n, 2 ^ n ≤ primeFields.order (bertrandPrime n)) ∧
    ¬ primeFields.DiscreteLog (fun n => PMF.pure (bertrandPrime n)) :=
  ⟨polynomiallyBounded_bertrandPrime, two_pow_le_order_bertrandPrime,
    PrimeFieldGroups.not_discreteLog _⟩

/-- Reduction over an abstract family and general setup, independent of the additive fixture. -/
example (G : PrimeOrderGroupFamily) (setup : ℕ → PMF G.Desc)
    (hsetup : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (G.encDesc d).length ≤ c * (n + 1) ^ k)
    (horder : ∀ n, ∀ d ∈ (setup n).support, 2 ^ n ≤ G.order d)
    (hDL : G.DiscreteLog setup) :
    Negligible fun n => Game.succProbability
      (G.wordNIZKPokGame n (setup n) n (nativeProver G n)) :=
  hDL.negligible_wordNIZKPokGame hsetup (by fun_prop)
    horder negligible_one_div_two_pow
    (nativeProver G) (isOraclePPTOn_nativeProver G)

/-! ### 4. Fixed-statement extraction, `d`-aware honest/failing provers, and non-member boundary -/

private def p11 : primeFields.Desc := ⟨11, by norm_num⟩

/-- Positive `d`-reading honest additive-group prover for `primeFields`: reads `d` (`generator d`
and `order d`) and `pk`, commits to `t = encode d 1`, queries the hash oracle at `(pk, t)`, and
returns the valid Schnorr response `((1 + ofBits ch * ofBits pk) % order d).bits`. -/
private def primeFieldHonestProver (width : ℕ → ℕ) (n : ℕ)
    (input : primeFields.Desc × List Bool) : FunctionOracleComp Unit (List Bool × List Bool) :=
  (List.take (width n) <$>
    ProbOracleComp.query ((), encProd encBits encBits
      (input.2, primeFields.encode input.1 (primeFields.generator input.1)))) >>= fun ch =>
    pure (primeFields.encode input.1 (primeFields.generator input.1),
      ((1 + ofBits ch * ofBits input.2) % primeFields.order input.1).bits)

private theorem isOraclePPTOn_primeFieldHonestProver {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPTOn primeFields.encDiscreteLogInput (encProd encBits encBits)
      (fun input => primeFieldHonestProver width input.1 input.2) := by
  have _ := primeFields.computableInPolyTime_generator
  have _ := primeFields.computableInPolyTime_order
  have _ : ComputableInPolyTime ofBits encBits encNat := ComputableInPolyTime.bitsToNat
  unfold primeFieldHonestProver PrimeOrderGroupFamily.encDiscreteLogInput
  have hq : IsOraclePPTOn (encProd encUnary (encProd primeFields.encDesc encBits)) encBits
      (fun a : ℕ × primeFields.Desc × List Bool =>
        List.take (width a.1) <$> ProbOracleComp.query ((), encProd encBits encBits
          (a.2.2, primeFields.encode a.2.1 (primeFields.generator a.2.1)))) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  exact hq.bind_with (by realize_ppt)

private theorem succProbability_wordNIZKPokGameOn_primeFieldHonestProver
    (width : ℕ → ℕ) (n : ℕ) (d : primeFields.Desc) (u : primeFields.Carrier d) :
    Game.succProbability (primeFields.wordNIZKPokGameOn d (width n) (primeFields.encode d u)
      (primeFieldHonestProver width n)) = 1 := by
  let _ : NeZero d.val := ⟨d.property.ne_zero⟩
  have hver (c : BitString (width n)) :
      primeFields.encodeSchnorrVerify d (primeFields.encode d u)
        (primeFields.encode d (primeFields.generator d)) (List.ofFn c)
        (((1 + ofBits (List.take (width n) (List.ofFn c)) *
          ofBits (primeFields.encode d u)) % primeFields.order d).bits) = true := by
    rw [List.take_of_length_le (by simp), primeFields.encodeSchnorrVerify_eq_true_iff]
    refine congrArg (primeFields.encode d) ?_
    rw [ofBits_bits]
    have hu : ofBits (primeFields.encode d u) = u.val := ofBits_bits u.val
    rw [hu]
    change (1 : ZMod d.val) =
      (((1 + ofBits (List.ofFn c) * u.val) % d.val : ℕ) : ZMod d.val) * 1 -
        (ofBits (List.ofFn c) : ZMod d.val) * u
    rw [mul_one, ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have hgame : primeFields.wordNIZKPokGameOn d (width n) (primeFields.encode d u)
      (primeFieldHonestProver width n) = PMF.pure true := by
    have hnil (pt : List Bool) : ROMSignature.oracle (BitString (width n)) pt [] =
        (PMF.uniformOfFintype (BitString (width n))).bind fun c => PMF.pure (c, [(pt, c)]) :=
      ROMSignature.run_oracle_of_lookup_eq_none (by rfl)
    simp only [wordNIZKPokGameOn, primeFieldHonestProver, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      wordNIZKHashHandler, hnil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map_apply, id_eq]
    refine (congrArg (PMF.bind _) (funext fun c => ?_)).trans (PMF.bind_const _ _)
    rw [ROMSignature.run_oracle_of_lookup_eq_some (c := c) (by simp [List.lookup])]
    simpa only [PMF.pure_bind] using congrArg PMF.pure (hver c)
  rw [hgame]
  simp [Game.succProbability]

/-- Failing `d`-reading prover for `primeFields`: uses response `((2 + c * u) % p).bits` for
commitment `1 • g`, so verification fails with probability `1` on every canonical statement. -/
private def primeFieldBadProver (width : ℕ → ℕ) (n : ℕ)
    (input : primeFields.Desc × List Bool) : FunctionOracleComp Unit (List Bool × List Bool) :=
  (List.take (width n) <$>
    ProbOracleComp.query ((), encProd encBits encBits
      (input.2, primeFields.encode input.1 (primeFields.generator input.1)))) >>= fun ch =>
    pure (primeFields.encode input.1 (primeFields.generator input.1),
      ((2 + ofBits ch * ofBits input.2) % primeFields.order input.1).bits)

private theorem isOraclePPTOn_primeFieldBadProver {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPTOn primeFields.encDiscreteLogInput (encProd encBits encBits)
      (fun input => primeFieldBadProver width input.1 input.2) := by
  have _ := primeFields.computableInPolyTime_generator
  have _ := primeFields.computableInPolyTime_order
  have _ : ComputableInPolyTime ofBits encBits encNat := ComputableInPolyTime.bitsToNat
  unfold primeFieldBadProver PrimeOrderGroupFamily.encDiscreteLogInput
  have hq : IsOraclePPTOn (encProd encUnary (encProd primeFields.encDesc encBits)) encBits
      (fun a : ℕ × primeFields.Desc × List Bool =>
        List.take (width a.1) <$> ProbOracleComp.query ((), encProd encBits encBits
          (a.2.2, primeFields.encode a.2.1 (primeFields.generator a.2.1)))) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  exact hq.bind_with (by realize_ppt)

private theorem succProbability_wordNIZKPokGameOn_primeFieldBadProver
    (width : ℕ → ℕ) (n : ℕ) (d : primeFields.Desc) (u : primeFields.Carrier d) :
    Game.succProbability (primeFields.wordNIZKPokGameOn d (width n) (primeFields.encode d u)
      (primeFieldBadProver width n)) = 0 := by
  let _ : Fact d.val.Prime := ⟨d.property⟩
  have hfail (c : BitString (width n)) :
      primeFields.encodeSchnorrVerify d (primeFields.encode d u)
        (primeFields.encode d (primeFields.generator d)) (List.ofFn c)
        (((2 + ofBits (List.take (width n) (List.ofFn c)) *
          ofBits (primeFields.encode d u)) % primeFields.order d).bits) = false := by
    rw [List.take_of_length_le (by simp), Bool.eq_false_iff]
    intro heq
    rw [primeFields.encodeSchnorrVerify_eq_true_iff] at heq
    have hval := primeFields.encode_injective d heq
    rw [ofBits_bits] at hval
    have hu : ofBits (primeFields.encode d u) = u.val := ofBits_bits u.val
    rw [hu] at hval
    change (1 : ZMod d.val) =
      (((2 + ofBits (List.ofFn c) * u.val) % d.val : ℕ) : ZMod d.val) * 1 -
        (ofBits (List.ofFn c) : ZMod d.val) * u at hval
    rw [mul_one, ZMod.natCast_mod] at hval
    push_cast at hval
    rw [ZMod.natCast_zmod_val] at hval
    exact one_ne_zero (show (1 : ZMod d.val) = 0 by linear_combination -hval)
  have hgame : primeFields.wordNIZKPokGameOn d (width n) (primeFields.encode d u)
      (primeFieldBadProver width n) = PMF.pure false := by
    have hnil (pt : List Bool) : ROMSignature.oracle (BitString (width n)) pt [] =
        (PMF.uniformOfFintype (BitString (width n))).bind fun c => PMF.pure (c, [(pt, c)]) :=
      ROMSignature.run_oracle_of_lookup_eq_none (by rfl)
    simp only [wordNIZKPokGameOn, primeFieldBadProver, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      wordNIZKHashHandler, hnil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map_apply, id_eq]
    refine (congrArg (PMF.bind _) (funext fun c => ?_)).trans (PMF.bind_const _ _)
    rw [ROMSignature.run_oracle_of_lookup_eq_some (c := c) (by simp [List.lookup])]
    simpa only [PMF.pure_bind] using congrArg PMF.pure (hfail c)
  rw [hgame]
  simp [Game.succProbability]

-- Concrete positive (`= 1`) and failing (`= 0`) `d`-reading witnesses on nontrivial `(p11, 5)`.
example :
    Game.succProbability (primeFields.wordNIZKPokGameOn p11 3 (primeFields.encode p11 (5 : ZMod 11))
      (primeFieldHonestProver (fun _ => 3) 0)) = 1 ∧
    Game.succProbability (primeFields.wordNIZKPokGameOn p11 3 (primeFields.encode p11 (5 : ZMod 11))
      (primeFieldBadProver (fun _ => 3) 0)) = 0 ∧
    IsOraclePPTOn primeFields.encDiscreteLogInput (encProd encBits encBits)
      (fun input => primeFieldHonestProver (fun _ => 3) input.1 input.2) ∧
    IsOraclePPTOn primeFields.encDiscreteLogInput (encProd encBits encBits)
      (fun input => primeFieldBadProver (fun _ => 3) input.1 input.2) :=
  ⟨succProbability_wordNIZKPokGameOn_primeFieldHonestProver (fun _ => 3) 0 p11 (5 : ZMod 11),
    succProbability_wordNIZKPokGameOn_primeFieldBadProver (fun _ => 3) 0 p11 (5 : ZMod 11),
    isOraclePPTOn_primeFieldHonestProver (by fun_prop),
    isOraclePPTOn_primeFieldBadProver (by fun_prop)⟩

-- Positive unconditional fixed-statement extraction witness (no `DiscreteLog`, no key averaging):
-- from `primeFieldHonestProver id`, `exists_schnorrNIZKPokExtractor` produces a uniform strict-PPT
-- `Option` extractor achieving strictly positive extraction probability at EVERY fixed statement
-- `u : primeFields.Carrier (bertrandPrime n)` for sufficiently large `n`.
example :
    ∃ (extractor : ℕ → primeFields.Desc × List Bool → ProbComp (Option (List Bool))),
      IsPPTOn primeFields.encDiscreteLogInput (encOption encBits)
        (fun input => extractor input.1 input.2) ∧
      ∃ n, ∀ u : primeFields.Carrier (bertrandPrime n),
        0 < Game.succProbability
          (primeFields.wordNIZKExtractGame (bertrandPrime n) u
            (extractor n (bertrandPrime n, primeFields.encode (bertrandPrime n) u))) := by
  obtain ⟨extractor, Q, hExtPPT, hQpoly, hbound⟩ :=
    primeFields.exists_schnorrNIZKPokExtractor (width := id) (by fun_prop)
      (primeFieldHonestProver id) (isOraclePPTOn_primeFieldHonestProver (by fun_prop)) 2 1
  have hneg : Negligible fun n => (Q n + 1 : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      negligible_one_div_two_pow.polynomiallyBounded_mul
        (show PolynomiallyBounded fun n => Q n + 1 by fun_prop)
  have htend := negligible_iff_coe.mp hneg 0
  simp only [pow_zero, one_mul, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_one, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat] at htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨extractor, hExtPPT, N, fun u => ?_⟩
  have hlt1 : ((Q N + 1 : ℝ) / 2 ^ N) < 1 := by
    have h := hN N le_rfl
    rw [mul_one_div] at h
    linarith
  have hb := hbound N (bertrandPrime N) (encDesc_length_bertrandPrime_le N)
    (two_pow_le_order_bertrandPrime N) u
  rw [succProbability_wordNIZKPokGameOn_primeFieldHonestProver id N (bertrandPrime N) u] at hb
  by_contra hle
  have hzero : Game.succProbability
      (primeFields.wordNIZKExtractGame (bertrandPrime N) u
        (extractor N (bertrandPrime N, primeFields.encode (bertrandPrime N) u))) = 0 :=
    le_antisymm (not_lt.mp hle) zero_le
  simp only [hzero, NNReal.coe_zero, mul_zero, Real.sqrt_zero, add_zero, NNReal.coe_one,
    id_eq] at hb
  linarith

-- `wordNIZKExtractGame` distinguishes fork failure (`none`) from witness `0` (`some []`).
example :
    Game.succProbability
      (primeFields.wordNIZKExtractGame p11 (0 : primeFields.Carrier p11) (pure none)) = 0 ∧
    Game.succProbability
      (primeFields.wordNIZKExtractGame p11 (0 : primeFields.Carrier p11) (pure (some []))) = 1 := by
  simp [wordNIZKExtractGame, Game.succProbability, ofBits]

-- Negative non-member boundary witness: `Nat.bits 24` is NOT in
-- `Set.range (schnorrGroups.encode d23)` (every canonical group element has residue `< 23`), yet a
-- `0`-query prover convinces `schnorrGroups.wordNIZKPokGameOn d23 m (Nat.bits 24)` with probability
-- `1` for every `m`, demonstrating why `succProbability_wordNIZKPokGameOn_bound` is scoped to
-- canonical statements.
example :
    Nat.bits 24 ∉ Set.range (schnorrGroups.encode d23) ∧
    ∀ m : ℕ,
      Game.succProbability
        (schnorrGroups.wordNIZKPokGameOn d23 m (Nat.bits 24)
          (fun _ => pure (Nat.bits 2, Nat.bits 1))) = 1 := by
  constructor
  · rintro ⟨u, hu⟩
    have hof := congrArg ofBits hu
    rw [ofBits_bits] at hof
    have hlt : ofBits (schnorrGroups.encode d23 u) < 23 := by
      let _ : NeZero d23.modulus := ⟨by decide⟩
      change ofBits (((((Additive.toMul u : Subgroup.zpowers _).val : (ZMod d23.modulus)ˣ) :
        ZMod d23.modulus).val).bits) < 23
      rw [ofBits_bits]
      exact ZMod.val_lt _
    omega
  · intro m
    have hver (c : BitString m) :
        schnorrGroups.encodeSchnorrVerify d23 (Nat.bits 24) (Nat.bits 2) (List.ofFn c)
          (Nat.bits 1) = true := by
      have hpow : ∀ k : ℕ, 24 ^ k % 23 = 1 := fun k => by
        rw [Nat.pow_mod]
        norm_num
      simp only [encodeSchnorrVerify, schnorrRecoverCommitBits, schnorrGroups,
        SchnorrGroup.add, SchnorrGroup.smul, Nat.powMod_def, SchnorrGroup.encode_generator, d23,
        ofBits_bits, pow_one, hpow, mul_one]
      decide
    have hgame : schnorrGroups.wordNIZKPokGameOn d23 m (Nat.bits 24)
        (fun _ => pure (Nat.bits 2, Nat.bits 1)) = PMF.pure true := by
      simp only [wordNIZKPokGameOn, ProbOracleComp.runWith_pure,
        ROMSignature.run_oracle_of_lookup_eq_none (by rfl : List.lookup _ [] = none),
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, hver, PMF.bind_const]
    rw [hgame]
    simp [Game.succProbability]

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

-- Fixed-statement `0`-query and `1`-query guessing boundary witnesses on nontrivial `(p11, 5)`.
example :
    (1 / 2 ^ 3 : ℝ≥0) ≤
      Game.succProbability (primeFields.wordNIZKPokGameOn p11 3
        (primeFields.encode p11 (5 : ZMod 11)) (primeFields.schnorrNIZKDescZeroGuessProver 0)) ∧
    Game.succProbability (primeFields.wordNIZKPokGameOn p11 0
      (primeFields.encode p11 (5 : ZMod 11)) (primeFields.schnorrNIZKDescZeroGuessProver 0)) = 1 ∧
    (1 / 2 ^ 3 : ℝ≥0) <
      Game.succProbability (primeFields.wordNIZKPokGameOn p11 3
        (primeFields.encode p11 (5 : ZMod 11))
        (primeFields.schnorrNIZKOneQueryGuessProver (fun _ => 3) 0)) :=
  ⟨primeFields.inv_pow_le_succProbability_wordNIZKPokGameOn_zeroGuess p11 (5 : ZMod 11) 0 3,
    le_antisymm (Game.succProbability_le_one _) (by
      simpa only [pow_zero, div_one] using
        primeFields.inv_pow_le_succProbability_wordNIZKPokGameOn_zeroGuess p11 (5 : ZMod 11) 0 0),
    (inv_pow_lt_two_sub_sq (by decide)).trans_le
      (primeFields.two_sub_sq_inv_pow_le_succProbability_wordNIZKPokGameOn_oneQuery p11
        (5 : ZMod 11) (fun _ => 3) 0)⟩

/-! ### 5. Concrete bounds, `< 1` regimes, finite-control transfers, and tightness -/

-- Explicit `< 1` parameter-regime threshold instantiations (`B = 2, n = 10, m = 8, dlProb = 2⁻²⁰`).
example : schnorrNIZKPokConcreteError 2 10 8 (1 / 2 ^ 20) < 1 :=
  schnorrNIZKPokConcreteError_lt_one (by norm_num) (by norm_num) (by norm_num)

example : schnorrNIZKRealExtConcreteError 2 10 8 (1 / 2 ^ 20) < 1 :=
  schnorrNIZKRealExtConcreteError_lt_one (by norm_num) (by norm_num) (by norm_num)

-- `1`-query guessing strictly exceeds `1 / 2 ^ m` in `wordNIZKPokGame` (uniformly `IsOraclePPTOn`
-- even on non-computable `bertrandPrime` at `m = 4`, and on `p11` at `m = 3`).
example :
    (1 / 2 ^ 4 : ℝ≥0) <
      Game.succProbability
        (primeFields.wordNIZKPokGame 4 (PMF.pure (bertrandPrime 4)) 4
          (primeFields.schnorrNIZKOneQueryGuessProver id 4)) :=
  (inv_pow_lt_two_sub_sq (by decide)).trans_le
    (primeFields.two_sub_sq_inv_pow_le_succProbability_wordNIZKPokGame_oneQuery
      (PMF.pure (bertrandPrime 4)) id 4)

example :
    ¬ Game.SuccWithin
        (fun (prover : ℕ → primeFields.Desc × List Bool →
            FunctionOracleComp Unit (List Bool × List Bool)) k =>
          primeFields.wordNIZKPokGame k (PMF.pure p11) 3 (prover k))
        (fun _ (_ : Unit) A =>
          IsOraclePPTOn primeFields.encDiscreteLogInput (encProd encBits encBits)
              (fun input => A input.1 input.2) ∧
            ∀ input, (A 4 input).IsQueryBounded 1)
        (fun _ _ => 1 / 2 ^ 3) :=
  Game.SuccWithin.not_of_lt 4 ()
    (primeFields.schnorrNIZKOneQueryGuessProver (fun _ => 3))
    ⟨primeFields.isOraclePPTOn_schnorrNIZKOneQueryGuessProver (by fun_prop),
      fun input => primeFields.isQueryBounded_schnorrNIZKOneQueryGuessProver (fun _ => 3) 4 input⟩
    ((inv_pow_lt_two_sub_sq (by decide)).trans_le
      (primeFields.two_sub_sq_inv_pow_le_succProbability_wordNIZKPokGame_oneQuery
        (PMF.pure p11) (fun _ => 3) 4))

-- Any `0`-query `Game.SuccWithin` claim strictly below `1 / 2 ^ m` is refuted, uniformly
-- `IsOraclePPTOn` even on non-computable `bertrandPrime` at `m = 4` as well as on `p11` at `m = 3`.
example :
    ¬ Game.SuccWithin
        (fun (prover : ℕ → primeFields.Desc × List Bool →
            FunctionOracleComp Unit (List Bool × List Bool)) k =>
          primeFields.wordNIZKPokGame k (PMF.pure (bertrandPrime k)) k (prover k))
        (fun _ (_ : Unit) A =>
          IsOraclePPTOn primeFields.encDiscreteLogInput (encProd encBits encBits)
              (fun input => A input.1 input.2) ∧
            ∀ input, (A 4 input).IsQueryBounded 0)
        (fun _ _ => 1 / 2 ^ 5) :=
  primeFields.not_succWithin_wordNIZKPokGame_lt_inv_pow
    (fun k => PMF.pure (bertrandPrime k)) id 4 ()
    ⟨primeFields.isOraclePPTOn_schnorrNIZKDescZeroGuessProver,
      fun input => primeFields.isQueryBounded_schnorrNIZKDescZeroGuessProver 4 input⟩
    (by norm_num)

example :
    ¬ Game.SuccWithin
        (fun (prover : ℕ → primeFields.Desc × List Bool →
            FunctionOracleComp Unit (List Bool × List Bool)) k =>
          primeFields.wordNIZKPokGame k (PMF.pure p11) 3 (prover k))
        (fun _ (_ : Unit) A =>
          IsOraclePPTOn primeFields.encDiscreteLogInput (encProd encBits encBits)
              (fun input => A input.1 input.2) ∧
            ∀ input, (A 4 input).IsQueryBounded 0)
        (fun _ _ => 1 / 2 ^ 4) :=
  primeFields.not_succWithin_wordNIZKPokGame_lt_inv_pow (fun _ => PMF.pure p11) (fun _ => 3) 4 ()
    ⟨primeFields.isOraclePPTOn_schnorrNIZKDescZeroGuessProver,
      fun input => primeFields.isQueryBounded_schnorrNIZKDescZeroGuessProver 4 input⟩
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

-- Finite-control `WithinDiscreteLogControl` asymptotic recovery for random-key unforgeability
-- and witness-gated real-prove extraction applied to `nativeProver` and `adaptiveExtProver`.
example (G : PrimeOrderGroupFamily) (setup : ℕ → PMF G.Desc)
    (hsetup : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (G.encDesc d).length ≤ c * (n + 1) ^ k)
    (horder : ∀ n, ∀ d ∈ (setup n).support, 2 ^ n ≤ G.order d)
    {ε_dl : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (G.discreteLogGame setup)
      G.WithinDiscreteLogControl ε_dl)
    (hneg : ∀ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => ε_dl n b) :
    Negligible fun n => Game.succProbability
      (G.wordNIZKPokGame n (setup n) n (nativeProver G n)) :=
  G.negligible_wordNIZKPokGame_of_controlWithin hdlog hneg
    hsetup (by fun_prop) horder negligible_one_div_two_pow
    (nativeProver G) (isOraclePPTOn_nativeProver G)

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
