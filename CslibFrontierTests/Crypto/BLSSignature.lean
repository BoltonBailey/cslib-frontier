/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.Pairing
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture
import Mathlib.NumberTheory.Bertrand

/-!
# BLS signatures and pairing-assumption clients

An ordinary `module` client of `CslibFrontier.Crypto.Computational.Pairing.BLS`,
`CslibFrontier.Crypto.Computational.Pairing.BLSSecurity`, and
`CslibFrontier.Crypto.Computational.Pairing.Assumptions`:

1. **Decodable pairing fixture:** imports `primeDecodableFields`
   (`DecodablePrimeOrderGroupFamily`) and `primeDecodablePairing` (`DecodablePairingGroupFamily`)
   from `CslibFrontierTests.Crypto.Pairing`.
2. **Word/native BLS execution and encoding boundaries:** exercises `blsWordSign`, `blsWordVerify`,
   prefix-bounded hash reads, rejection of non-canonical bit encodings (`[true, false]`) and
   out-of-range residues (`Nat.bits 8` modulo `7`), `blsNativeROMScheme_unique_of_canonical`, and
   `wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame`.
3. **Banked reduction boundaries:** exercises `blsBankedReductionStep` and
   `blsBankedReductionFinish` both on an aborting signing-query collision (`coin = true` marks
   `aborted = true` and yields `0`) and on an unqueried `coin = true` hash forgery
   (`msig.2 - rhostar • u₀ = (α * β) • g₀`).
4. **Adaptive native forger and parameter-aware instantiation:** certifies both an adaptive
   `pk`-only `IsOraclePPT` forger (instantiating `CoCDH.eufCma_blsNativeROMScheme` and
   `CoCDH.sufCma_blsNativeROMScheme` on noncomputable Bertrand primes `2 ^ n < p ≤ 2 ^ (n + 1)`,
   noting that `CoCDH` fails on `ZMod p`) and a uniform parameter-aware `IsOraclePPTOn` forger
   invoking `blsWordVerify` directly on `(d, pk)`, instantiating `CoCDH.blsSetupEufCma` and
   `CoCDH.blsSetupSufCma` generically over an arbitrary pairing group family and setup law
   together with an unconditional `exists_blsSetupEufCmaGame_le_coCdh` reduction witness on
   `bertrandPrime` ([BonehShoup2023], Theorem 15.1, pp. 627-629), plus a
   `Qs = 0, Qro = savedCoinBudget 1 10 1 1` saved-coin witness (with a 1-coin execution audit)
   and `5.44 < 6` tightness boundary check.
5. **Nonvacuity witnesses:** proves `not_coCdh_const`, `not_decisionBDH_const`,
   `not_blsSetupEufCma_const`, and `not_blsSetupSufCma_const`, showing all four fail for every
   constant fixed-group setup law `fun _ => PMF.pure d`.
-/

set_option linter.privateModule false

noncomputable section

namespace CslibFrontierTests.Crypto.BLSSignature

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.DecodablePairingGroupFamily
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Turing Turing.MultiTapeTM Turing.MultiTapePTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
  CslibFrontierTests.Crypto.PrimeOrderGroupFixture
open scoped ENNReal NNReal

/-! ### Word/native BLS execution and non-canonical encoding boundaries -/

private def fixedReply (answer : List Bool) :
    Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) :=
  fun query log => PMF.pure (answer, query.2 :: log)

private theorem runWordSign_fixed (d : primeDecodablePairing.G₀.Desc) (limit : ℕ)
    (sk msg answer : List Bool) (log : List (List Bool)) :
    ProbOracleComp.runWith (fixedReply answer)
        (primeDecodablePairing.blsWordSign d limit sk msg) log =
      PMF.pure (primeDecodablePairing.G₀.smul (d, ofBits sk, answer.take limit), msg :: log) := by
  simp [blsWordSign, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, fixedReply,
    PMF.pure_map]

private theorem runWordVerify_fixed (d : primeDecodablePairing.G₀.Desc) (limit : ℕ)
    (pk msg sig answer : List Bool) (log : List (List Bool)) :
    ProbOracleComp.runWith (fixedReply answer)
        (primeDecodablePairing.blsWordVerify d limit pk msg sig) log =
      PMF.pure (primeDecodablePairing.isElem₀ (d, sig) &&
        decide (primeDecodablePairing.pairEncoded (d, answer.take limit, pk) =
          primeDecodablePairing.pairEncoded
            (d, sig, primeDecodablePairing.G₁.encode d (primeDecodablePairing.G₁.generator d))),
        msg :: log) := by
  simp [blsWordVerify, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, fixedReply,
    PMF.pure_map]

-- On `d7`, with secret scalar `5` (pk `Nat.bits 5`) and digest `Nat.bits 3 = [true, true]`,
-- signing produces `5 * 3 = 15 ≡ 1 (mod 7)`, whose canonical encoding is `[true]`, and verification
-- accepts it.
example :
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (primeDecodablePairing.blsWordSign d7 4 (Nat.bits 5) [true]) [] =
      PMF.pure ([true], [[true]]) := by
  rw [runWordSign_fixed]
  have htake : List.take 4 (Nat.bits 3) = primeDecodablePairing.G₀.encode d7 (3 : ZMod 7) := by
    decide
  rw [htake, ofBits_bits, primeDecodablePairing.G₀.smul_encode]
  have h15 : ((5 : ℕ) : ZMod 7) • (3 : ZMod 7) = (1 : ZMod 7) := by decide
  rw [h15]
  rfl

example :
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (primeDecodablePairing.blsWordVerify d7 4 (Nat.bits 5) [true] [true]) [] =
      PMF.pure (true, [[true]]) := by
  rw [runWordVerify_fixed]
  congr 1

-- Overlong RO replies are truncated to `limit = 3` bits: `[true, true, false, true]` has 3-bit
-- prefix `[true, true, false]` (`ofBits = 3`), so the signature `[true]` still verifies.
example :
    ProbOracleComp.runWith (fixedReply [true, true, false, true])
      (primeDecodablePairing.blsWordVerify d7 3 (Nat.bits 5) [true] [true]) [] =
      PMF.pure (true, [[true]]) := by
  rw [runWordVerify_fixed]
  congr 1

-- Non-canonical encoding boundary: `[true, false]` has `ofBits [true, false] = 1`, so its encoded
-- pairing matches the public key pairing on `Nat.bits 5` and `Nat.bits 3`, yet `blsWordVerify`
-- rejects it because `isElem₀ (d7, [true, false]) = false`.
example :
    primeDecodablePairing.pairEncoded (d7, Nat.bits 3, Nat.bits 5) =
      primeDecodablePairing.pairEncoded
        (d7, [true, false],
          primeDecodablePairing.G₁.encode d7 (primeDecodablePairing.G₁.generator d7)) ∧
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (primeDecodablePairing.blsWordVerify d7 4 (Nat.bits 5) [true] [true, false]) [] =
      PMF.pure (false, [[true]]) := by
  constructor
  · decide
  · rw [runWordVerify_fixed]
    congr 1

-- Oversized residue boundary: `Nat.bits 8` (`8 ≡ 1 mod 7`) satisfies the pairing equation modulo
-- `7` yet is rejected by `blsWordVerify` because `8 ∉ [0, 7)`.
example :
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (primeDecodablePairing.blsWordVerify d7 4 (Nat.bits 5) [true] (Nat.bits 8)) [] =
      PMF.pure (false, [[true]]) := by
  rw [runWordVerify_fixed]
  congr 1

-- Concrete uniqueness and SUF-CMA = EUF-CMA game equality for `primeDecodablePairing`.
example (n : ℕ) (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    wordSufCmaGame
        ⟨primeDecodablePairing.G₀.encode d7, primeDecodablePairing.G₀.encode_injective d7⟩
        (primeDecodablePairing.blsNativeROMScheme n d7) forger =
      wordEufCmaGame
        ⟨primeDecodablePairing.G₀.encode d7, primeDecodablePairing.G₀.encode_injective d7⟩
        (primeDecodablePairing.blsNativeROMScheme n d7) forger :=
  primeDecodablePairing.wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame n d7 forger

/-! ### Banked Coron reduction boundary checks -/

-- Forgery win case (`α = 2, β = 3` on `d7`, target `(α * β) • 1 = 6`): signing `"s"` draws
-- `(false, 4)` (replying `4 • u₀ = 1` without aborting), hashing `"f"` draws `(true, 5)` (replying
-- `v₀ + 5 • 1 = 1`), and forgiving `("f", 2 • 1 = 2)` extracts `2 - 5 • u₀ = 2 - 3 = 6`.
example :
    let u₀ : primeDecodablePairing.G₀.Carrier d7 := 2
    let v₀ : primeDecodablePairing.G₀.Carrier d7 := 3
    let samples : List (Bool × ZMod (primeDecodablePairing.G₀.order d7)) := [(false, 4), (true, 5)]
    let prog : OracleComp (ForgerSpec (List Bool) (List Bool)
        (primeDecodablePairing.G₀.Carrier d7) (primeDecodablePairing.G₀.Carrier d7))
        (List Bool × primeDecodablePairing.G₀.Carrier d7) := do
      let _ ← OracleComp.query (Sum.inl [false])
      let h ← OracleComp.query (Sum.inr [true])
      return ([true], (2 : ZMod 7) • h)
    let res :=
      (OracleComp.interpret
        (primeDecodablePairing.toPairingGroupFamily.blsBankedReductionStep d7 u₀ v₀ samples)
        prog).run ([], false, 0)
    primeDecodablePairing.toPairingGroupFamily.blsBankedReductionFinish d7 u₀ samples res.1 res.2 =
      (6 : ZMod 7) := by
  decide

-- Abort case: if a signing query hits a `coin = true` sample, `blsBankedReductionStep` sets
-- `aborted = true` and `blsBankedReductionFinish` returns `0` even if a valid signature is output.
example :
    let u₀ : primeDecodablePairing.G₀.Carrier d7 := 2
    let v₀ : primeDecodablePairing.G₀.Carrier d7 := 3
    let samples : List (Bool × ZMod (primeDecodablePairing.G₀.order d7)) := [(true, 4), (true, 5)]
    let prog : OracleComp (ForgerSpec (List Bool) (List Bool)
        (primeDecodablePairing.G₀.Carrier d7) (primeDecodablePairing.G₀.Carrier d7))
        (List Bool × primeDecodablePairing.G₀.Carrier d7) := do
      let _ ← OracleComp.query (Sum.inl [false])
      let h ← OracleComp.query (Sum.inr [true])
      return ([true], (2 : ZMod 7) • h)
    let res :=
      (OracleComp.interpret
        (primeDecodablePairing.toPairingGroupFamily.blsBankedReductionStep d7 u₀ v₀ samples)
        prog).run ([], false, 0)
    res.2.2.1 = true ∧
      primeDecodablePairing.toPairingGroupFamily.blsBankedReductionFinish
        d7 u₀ samples res.1 res.2 = (0 : ZMod 7) := by
  decide

/-! ### Native `IsOraclePPT` forger and Bertrand-prime asymptotic instantiation -/

/-- Adaptive native forger: requests one signature on `[]`, queries the random oracle on that reply,
and returns a candidate forgery pair. -/
private def nativeForger (_ : ℕ) (_ : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let sig ← List.take 1 <$> ProbOracleComp.query (false, [])
  let digest ← List.take 3 <$> ProbOracleComp.query (true, sig)
  return (digest, sig)

private theorem nativeForger_ppt : IsOraclePPT (encProd encBits encBits) nativeForger := by
  unfold IsOraclePPT nativeForger
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  fun_prop

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private def bertrandPrime (n : ℕ) : primeDecodablePairing.G₀.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n => (primeDecodablePairing.G₀.encDesc (bertrandPrime n)).length := by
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

private instance instFintypePrimeCarrier (p : PrimeDesc) :
    Fintype (primeDecodablePairing.G₀.Carrier p) :=
  @ZMod.fintype p.val ⟨p.property.ne_zero⟩

-- Discharging parameter bounds with Bertrand primes leaves only the co-CDH assumption for
-- `[BonehShoup2023]` Theorem 15.1 (which itself fails on `primeFields`, so this checks consistency
-- of the asymptotic `EUFCMA` and `SUFCMA` endpoints and their application to `nativeForger`).
example
    (hCoCDH : primeDecodablePairing.G₀.CoCDH primeDecodablePairing.G₁
      fun n => PMF.pure (bertrandPrime n)) :
    ROMSignature.EUFCMA
        (fun n => ⟨primeDecodablePairing.G₀.encode (bertrandPrime n),
          primeDecodablePairing.G₀.encode_injective _⟩)
        (fun n => primeDecodablePairing.blsNativeROMScheme n (bertrandPrime n)) ∧
      ROMSignature.SUFCMA
        (fun n => ⟨primeDecodablePairing.G₀.encode (bertrandPrime n),
          primeDecodablePairing.G₀.encode_injective _⟩)
        (fun n => primeDecodablePairing.blsNativeROMScheme n (bertrandPrime n)) :=
  ⟨CoCDH.eufCma_blsNativeROMScheme primeDecodablePairing hCoCDH polynomiallyBounded_bertrandPrime,
   CoCDH.sufCma_blsNativeROMScheme primeDecodablePairing hCoCDH polynomiallyBounded_bertrandPrime⟩

example
    (hCoCDH : primeDecodablePairing.G₀.CoCDH primeDecodablePairing.G₁
      fun n => PMF.pure (bertrandPrime n)) :
    Negligible fun n => Game.succProbability (wordSufCmaGame
      ⟨primeDecodablePairing.G₀.encode (bertrandPrime n),
        primeDecodablePairing.G₀.encode_injective _⟩
      (primeDecodablePairing.blsNativeROMScheme n (bertrandPrime n)) (nativeForger n)) :=
  (CoCDH.sufCma_blsNativeROMScheme primeDecodablePairing hCoCDH
    polynomiallyBounded_bertrandPrime).negligible nativeForger nativeForger_ppt

/-! ### `Qs = 0, Qro > 0` saved-coin tightness witness and `5.44 < 6` boundary check -/

/-- Native saved-coin machine that issues a hash query (`op = true`) on every clocked step without
ever querying the signing channel (`op = false`). -/
private def hashOnlyMachine : MultiTapePTM 0 Bool Unit Bool where
  initial := ()
  tr _ _ _ _ _ := .query true ()

private theorem isCostBounded_signingCost_hashOnlyMachine {Digest : Type}
    (digestEnc : Digest ↪ List Bool) (coins : List Bool) {input : List Bool}
    (cfg : MultiTapeMachine.Config 0 Bool Unit Bool input) :
    OracleComp.IsCostBounded signingCost
      (hashOnlyMachine.runConfigFromCoins (wordQuery digestEnc) coins cfg) 0 := by
  induction coins generalizing cfg with
  | nil =>
    simpa only [runConfigFromCoins_nil] using
      OracleComp.IsCostBounded.pure (cost := signingCost) cfg 0
  | cons bit tl ih =>
    rw [runConfigFromCoins_cons]
    have hone : OracleComp.IsCostBounded signingCost
        (hashOnlyMachine.runConfigFrom (pure bit) (wordQuery digestEnc) 1 cfg) 0 := by
      cases hs : cfg.tapes.state with
      | none =>
        simpa only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs] using
          OracleComp.IsCostBounded.pure (cost := signingCost) cfg 0
      | some state =>
        simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs, map_pure,
          pure_bind, hashOnlyMachine]
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).bind
          fun _ => .pure _ 0
    exact (hone.bind ih).mono (by omega)

private theorem callBounded_hashOnlyMachine {Digest : Type} (digestEnc : Digest ↪ List Bool)
    (c e keyC keyD n : ℕ) :
    (savedCoinForger hashOnlyMachine digestEnc c e keyC keyD n).CallBounded
      0 (savedCoinBudget c e keyC keyD n) := by
  intro pk coins
  refine ⟨?_, (ROMSignature.callBounded_savedCoinForger hashOnlyMachine digestEnc
    c e keyC keyD n pk coins).2⟩
  dsimp only [savedCoinForger, savedWordReplay, savedRawWordReplay]
  split_ifs
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isCostBounded_signingCost_hashOnlyMachine digestEnc _ _))
  · exact .pure _ 0

private def hashAudit : (q : List Bool ⊕ List Bool) →
    StateT (List (List Bool ⊕ List Bool)) Id
      (ForgerSpec (List Bool) (List Bool) (List Bool) Bool q)
  | .inl word, log => (word, log ++ [.inl word])
  | .inr word, log => (word.headD false, log ++ [.inr word])

-- Positive witness (`Qs = 0, Qro = savedCoinBudget 1 10 1 1 n >= n ^ 10 > 0`):
-- `hashOnlyMachine` genuinely logs hash queries and zero signing queries, certifies
-- `blsBankedCoCDHAdversary` PPT with `Qs = 0`, and attains the `Q_s`-only factor
-- `5.44 * (0 + 1) = 5.44` independently of `Qro n >= n ^ 10`.
example (n : ℕ) :
    ((OracleComp.interpret hashAudit
      ((savedCoinForger hashOnlyMachine encBool 1 10 1 1 2).forge [] [false])).run []).2 =
      [.inr []] ∧
    (primeDecodablePairing.blsBankedCoCDHAdversary hashOnlyMachine 1 10 1 1
      (fun _ => 0) (savedCoinBudget 1 10 1 1)).IsPPT ∧
    (Game.succProbability (eufCmaGame
      (primeDecodablePairing.blsNativeROMScheme n (bertrandPrime n))
      (savedCoinForger hashOnlyMachine
        ⟨primeDecodablePairing.G₀.encode (bertrandPrime n),
          primeDecodablePairing.G₀.encode_injective _⟩ 1 10 1 1 n)) : ℝ) ≤
      5.44 *
        ((Game.succProbability
          (primeDecodablePairing.G₀.coCdhGame primeDecodablePairing.G₁
            (fun m => PMF.pure (bertrandPrime m))
            (primeDecodablePairing.blsBankedCoCDHAdversary hashOnlyMachine 1 10 1 1
              (fun _ => 0) (savedCoinBudget 1 10 1 1)) n) : ℝ) +
          ((savedCoinBudget 1 10 1 1 n + 1 : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n := by
  refine ⟨rfl,
    primeDecodablePairing.isPPT_blsBankedCoCDHAdversary hashOnlyMachine 1 10 1 1
      (fun _ => 0) (savedCoinBudget 1 10 1 1) false (by realize_ppt)
      (by realize_ppt [savedCoinBudget]), ?_⟩
  have h := primeDecodablePairing.succProbability_eufCmaGame_blsNativeROMScheme_savedCoin_le_coCdh
    bertrandPrime hashOnlyMachine 1 10 1 1 n (fun _ => 0) (savedCoinBudget 1 10 1 1) false
    (callBounded_hashOnlyMachine _ 1 10 1 1 n)
  simpa only [blsWithDescForger_false, Nat.zero_add, Nat.cast_one, mul_one] using h

-- Boundary and negative witness: `2 * 2.72 = 5.44 < 6` (`6 / 2.72 = 75 / 34 > 2`), and
-- `savedCoinBudget 1 10 1 1 n >= n ^ 10` blows up `6 * (budget + 1)` over `5.44`.
example (n : ℕ) :
    (2 * 2.72 : ℝ) = 5.44 ∧ (5.44 : ℝ) < 6 ∧ (6 : ℝ) / 2.72 = 75 / 34 ∧ (2 : ℝ) < 75 / 34 ∧
      n ^ 10 ≤ savedCoinBudget 1 10 1 1 n ∧
      (5.44 : ℝ) < 6 * ((savedCoinBudget 1 10 1 1 n + 1 : ℕ) : ℝ) := by
  have hpow : n ^ 10 ≤ savedCoinBudget 1 10 1 1 n := by
    dsimp only [savedCoinBudget]
    rw [one_mul]
    exact Nat.pow_le_pow_left (by omega) 10
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hpow, ?_⟩
  have hpos : (1 : ℝ) ≤ ((savedCoinBudget 1 10 1 1 n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos (savedCoinBudget 1 10 1 1 n)
  linarith

/-! ### Parameter-aware `(1^n, d, pk)` forger calling `blsWordVerify` on `bertrandPrime` -/

/-- Parameter-aware uniform word forger receiving `(d, pk)`: requests a signature on `[false]`,
invokes `P.blsWordVerify d` (routed to the hash channel `true`) to self-check the reply using `d`,
and hashes `[true]` when verification succeeds. -/
private def verifyingParamForger (P : DecodablePairingGroupFamily) (_ : ℕ)
    (dp : P.G₀.Desc × List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let limit := (P.G₀.encDesc dp.1).length + 4
  let sig ← List.take limit <$> ProbOracleComp.query (false, [false])
  let ok ← ProbOracleComp.simulate
    (fun req => List.take limit <$> ProbOracleComp.query (true, req.2))
    (P.blsWordVerify dp.1 limit dp.2 [false] sig)
  let msg := if ok then [true] else []
  let digest ← List.take limit <$> ProbOracleComp.query (true, msg)
  return (msg, digest)

private theorem isOraclePPTOn_verifyingParamForger (P : DecodablePairingGroupFamily) :
    IsOraclePPTOn P.G₀.encDiscreteLogInput (encProd encBits encBits)
      (fun input => verifyingParamForger P input.1 input.2) := by
  have : IsOraclePPTOn
      (encProd P.G₀.encDiscreteLogInput encBits) encBool
      (fun p : (ℕ × P.G₀.Desc × List Bool) × List Bool =>
        ProbOracleComp.simulate
          (fun req =>
            List.take ((P.G₀.encDesc p.1.2.1).length + 4) <$> ProbOracleComp.query (true, req.2))
          (P.blsWordVerify p.1.2.1 ((P.G₀.encDesc p.1.2.1).length + 4) p.1.2.2 [false] p.2)) :=
    P.isOraclePPTOn_blsWordVerify.isOraclePPTOn_simulate (operationEncoding := encUnit)
      (prepare := fun p : (ℕ × P.G₀.Desc × List Bool) × List Bool =>
        (p.1.2.1, (P.G₀.encDesc p.1.2.1).length + 4, p.1.2.2, [false], p.2))
      (by
        dsimp only [PrimeOrderGroupFamily.encDiscreteLogInput]
        realize_ppt)
      (by
        dsimp only [encStatelessHandlerCall, PrimeOrderGroupFamily.encDiscreteLogInput]
        realize_ppt)
  dsimp only [PrimeOrderGroupFamily.encDiscreteLogInput]
  realize_ppt [verifyingParamForger]

-- Non-vacuity of the `blsWordVerify` self-check inside `verifyingParamForger`: on `d7` with key
-- `5` and hash digest `3`, the routed `blsWordVerify` call evaluates to `true`.
example :
    ProbOracleComp.runWith
      (fun (q : Bool × List Bool) (log : List (Bool × List Bool)) =>
        PMF.pure (if q.1 then Nat.bits 3 else [true], q :: log))
      (verifyingParamForger primeDecodablePairing 0 (d7, Nat.bits 5)) [] =
      PMF.pure (([true], Nat.bits 3),
        [(true, [true]), (true, [false]), (false, [false])]) := by
  simp only [verifyingParamForger, blsWordVerify, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, OracleComp.interpret_map,
    OracleComp.interpret_bind, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
    PMF.pure_bind, PMF.pure_map]
  congr 1

private theorem exists_bertrandSetupBound :
    ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (PMF.pure (bertrandPrime n)).support,
        (primeDecodablePairing.G₀.encDesc d).length ≤ upper n :=
  ⟨fun n => (primeDecodablePairing.G₀.encDesc (bertrandPrime n)).length,
    polynomiallyBounded_bertrandPrime,
    fun _ _ hd => by simp only [PMF.mem_support_pure_iff] at hd; rw [hd]⟩

-- Generic positive witness for parameter-aware `BLSSetupEUFCMA` and `BLSSetupSUFCMA` over an
-- arbitrary `DecodablePairingGroupFamily` and setup law `setup`, discharging
-- `verifyingParamForger P` (which calls `blsWordVerify` on `d`).
example (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    [∀ d, Fintype (P.G₀.Carrier d)]
    (hCoCDH : P.G₀.CoCDH P.G₁ setup)
    (hsetup : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n) :
    P.BLSSetupEUFCMA setup ∧
      P.BLSSetupSUFCMA setup ∧
      Negligible (fun n => Game.succProbability
        (P.blsSetupSufCmaGame setup (verifyingParamForger P) n)) := by
  have hEuf := CoCDH.blsSetupEufCma P hCoCDH hsetup
  have hSuf := CoCDH.blsSetupSufCma P hCoCDH hsetup
  exact ⟨hEuf, hSuf, Game.Indistinguishable.negligible_succProbability hSuf
    (verifyingParamForger P) (isOraclePPTOn_verifyingParamForger P)⟩

-- Unconditional concrete witness on noncomputable `bertrandPrime`: instantiates
-- `exists_blsSetupEufCmaGame_le_coCdh` for `verifyingParamForger` with no `hCoCDH` hypothesis
-- and certifies that the extracted `blsBankedCoCDHAdversary` is PPT.
example :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      (primeDecodablePairing.blsBankedCoCDHAdversary machine c e keyC keyD
        (withDesc := true)).IsPPT ∧
      ∀ n : ℕ,
        let budget := savedCoinBudget c e keyC keyD n
        (Game.succProbability
          (primeDecodablePairing.blsSetupEufCmaGame (fun m => PMF.pure (bertrandPrime m))
            (verifyingParamForger primeDecodablePairing) n) : ℝ) ≤
          5.44 * ((budget + 1 : ℕ) : ℝ) *
            ((Game.succProbability
              (primeDecodablePairing.G₀.coCdhGame primeDecodablePairing.G₁
                (fun m => PMF.pure (bertrandPrime m))
                (primeDecodablePairing.blsBankedCoCDHAdversary machine c e keyC keyD
                  (withDesc := true)) n) : ℝ) +
              ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n := by
  obtain ⟨k, Control, hfin, machine, c, e, keyC, keyD, hle⟩ :=
    primeDecodablePairing.exists_blsSetupEufCmaGame_le_coCdh exists_bertrandSetupBound
      (isOraclePPTOn_verifyingParamForger primeDecodablePairing)
  exact ⟨k, Control, hfin, machine, c, e, keyC, keyD,
    primeDecodablePairing.isPPT_blsBankedCoCDHAdversary machine c e keyC keyD (withDesc := true),
    hle⟩

/-! ### Nonvacuity of `PrimeOrderGroupFamily.CoCDH` and `PairingGroupFamily.DecisionBDH` -/

/-- **Parameter-aware BLS EUF-CMA fails for every fixed group**, since the uniform `0`-query
forger `blsZeroSigParamForger` succeeds with constant probability at least `(P.G₀.order d)⁻¹`. -/
public theorem not_blsSetupEufCma_const (P : DecodablePairingGroupFamily)
    [∀ d', Fintype (P.G₀.Carrier d')] (d : P.G₀.Desc) :
    ¬ P.BLSSetupEUFCMA (fun _ => PMF.pure d) := by
  intro hEuf
  have hneg := negligible_of_le
    (Game.Indistinguishable.negligible_succProbability hEuf
      (blsZeroSigParamForger P.toPairingGroupFamily)
      (isOraclePPTOn_blsZeroSigParamForger P.toPairingGroupFamily))
    (P.inv_order_le_succProbability_blsSetupEufCmaGame_zeroSig d)
  exact not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) hneg

/-- **Parameter-aware BLS SUF-CMA fails for every fixed group**, since `blsZeroSigParamForger`
succeeds with constant probability at least `(P.G₀.order d)⁻¹`. -/
public theorem not_blsSetupSufCma_const (P : DecodablePairingGroupFamily)
    [∀ d', Fintype (P.G₀.Carrier d')] (d : P.G₀.Desc) :
    ¬ P.BLSSetupSUFCMA (fun _ => PMF.pure d) := by
  intro hSuf
  have hneg := negligible_of_le
    (Game.Indistinguishable.negligible_succProbability hSuf
      (blsZeroSigParamForger P.toPairingGroupFamily)
      (isOraclePPTOn_blsZeroSigParamForger P.toPairingGroupFamily))
    (P.inv_order_le_succProbability_blsSetupSufCmaGame_zeroSig d)
  exact not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) hneg

-- Concrete numeric constant-group break on `d7` (`order d7 = 7`) for both parameter-aware games.
example (n : ℕ) :
    (1 : ℝ≥0) / 7 ≤ Game.succProbability
        (primeDecodablePairing.blsSetupEufCmaGame (fun _ => PMF.pure d7)
          (blsZeroSigParamForger primeDecodablePairing.toPairingGroupFamily) n) ∧
      (1 : ℝ≥0) / 7 ≤ Game.succProbability
        (primeDecodablePairing.blsSetupSufCmaGame (fun _ => PMF.pure d7)
          (blsZeroSigParamForger primeDecodablePairing.toPairingGroupFamily) n) := by
  have hord : (primeDecodablePairing.G₀.order d7 : ℝ≥0) = 7 := rfl
  refine ⟨?_, ?_⟩
  · simpa only [one_div, hord] using
      primeDecodablePairing.inv_order_le_succProbability_blsSetupEufCmaGame_zeroSig d7 n
  · simpa only [one_div, hord] using
      primeDecodablePairing.inv_order_le_succProbability_blsSetupSufCmaGame_zeroSig d7 n

/-- **Co-CDH fails for every fixed group and companion**, since `CoCDH` implies `DiscreteLog` and
guessing `0` succeeds with constant probability `1 / q`. -/
public theorem not_coCdh_const (F : PrimeOrderGroupFamily) (C : F.Companion) (d : F.Desc) :
    ¬ F.CoCDH C fun _ => PMF.pure d := by
  intro hCoCDH
  have hneg := hCoCDH.discreteLog (guessZero F) (guessZero_isPPT F)
  simp only [succProbability_discreteLogGame_guessZero] at hneg
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)) hneg

/-- **Decision BDH fails for every fixed pairing group**, since `DecisionBDH.negligible_inv_order`
makes `(P.G₀.order d)⁻¹` negligible whereas for a constant group it is positive. -/
public theorem not_decisionBDH_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ P.DecisionBDH fun _ => PMF.pure d :=
  fun h => not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    h.negligible_inv_order

end CslibFrontierTests.Crypto.BLSSignature
