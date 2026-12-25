/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.HessIBS
import CslibFrontier.Crypto.Protocols.LinkableRingSig
import CslibFrontier.Crypto.Protocols.DLEQVRF
import CslibFrontier.Crypto.Protocols.DLEQVRF.Concrete
import CslibFrontier.Crypto.Protocols.HMQV
import CslibFrontier.Crypto.Computational.DamgardJurik
import CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Crypto.Computational.KurosawaDesmedt.Concrete
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Support
import CslibFrontierTests.Crypto.Pairing
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Finite-Group Protocol Tests

Consolidated executable `decide` and boundary regression tests for small finite-group
signature, VRF, key-exchange, and public-key encryption protocols.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.DesignatedVerifierSig

open Cslib.Crypto.Protocols.DesignatedVerifierSig

/-- Challenge hash on `ZMod 7`. -/
def hash7 (pkS pkV R₁ R₂ : ZMod 7) (m : Fin 2) : ZMod 7 :=
  pkS + 2 * pkV + 3 * R₁ + 4 * R₂ + (m.val : ZMod 7) + 1

/-- Challenge hash on `ZMod 11`. -/
def hash11 (pkS pkV R₁ R₂ : ZMod 11) (m : Fin 2) : ZMod 11 :=
  2 * pkS + pkV + 5 * R₁ + 3 * R₂ + (m.val : ZMod 11) + 2

/-- Challenge hash on `ZMod 7 × ZMod 7` reading both coordinates via pattern matching. -/
def hashProd7 :
    (ZMod 7 × ZMod 7) → (ZMod 7 × ZMod 7) → (ZMod 7 × ZMod 7) → (ZMod 7 × ZMod 7) →
      Fin 2 → ZMod 7
  | (a₁, a₂), (b₁, b₂), (r₁, r₂), (t₁, t₂), m =>
    a₁ + a₂ + b₁ + 2 * b₂ + r₁ + 3 * r₂ + t₁ + 4 * t₂ + (m.val : ZMod 7)

/-- Sample randomness over `ZMod 7`. -/
def rand7 : Rand 7 :=
  ⟨2, 4, 5⟩

/-- Sample randomness over `ZMod 11`. -/
def rand11 : Rand 11 :=
  ⟨6, 3, 9⟩

/-- Real signature over `ZMod 7` (`g = 1, skS = 3, pkV = 5, m = 0`). -/
def realSig7 : DVSSig 7 :=
  sign (1 : ZMod 7) hash7 3 5 0 rand7

/-- Verifier-simulated signature over `ZMod 7` (`g = 1, pkS = 3, skV = 5, m = 0`). -/
def simSig7 : DVSSig 7 :=
  simSign (1 : ZMod 7) hash7 3 5 0 rand7

/-- Real signature over `ZMod 11` (`g = 2, skS = 4, pkV = 6 • 2 = 1, m = 1`). -/
def realSig11 : DVSSig 11 :=
  sign (2 : ZMod 11) hash11 4 ((6 : ZMod 11) • (2 : ZMod 11)) 1 rand11

/-- Verifier-simulated signature over `ZMod 11` (`g = 2, pkS = 4 • 2 = 8, skV = 6, m = 1`). -/
def simSig11 : DVSSig 11 :=
  simSign (2 : ZMod 11) hash11 ((4 : ZMod 11) • (2 : ZMod 11)) 6 1 rand11

/-- Fork transcript sharing `commitOfSig` with `realSig7` (`R₁ = 2, R₂ = 6`) on branch 1
(`c₁' = realSig7.c₁ + 1`, `s₁' = 2 + c₁' * 3`, branch 2 unchanged). -/
def forkBranch1Sig7 : DVSSig 7 :=
  ⟨realSig7.c₁ + 1, 2 + (realSig7.c₁ + 1) * 3, realSig7.c₂, realSig7.s₂⟩

/-- Fork transcript sharing `commitOfSig` with `simSig7` (`R₁ = 0, R₂ = 2`) on branch 2
(`c₂' = simSig7.c₂ + 2`, `s₂' = 2 + c₂' * 5`, branch 1 unchanged). -/
def forkBranch2Sig7 : DVSSig 7 :=
  ⟨simSig7.c₁, simSig7.s₁, simSig7.c₂ + 2, 2 + (simSig7.c₂ + 2) * 5⟩

/-- Real signature in `ZMod 7 × ZMod 7` with `g = (1, 0)`, `skS = 3`, and non-subgroup
`pkV = (0, 1) ∉ ⟨(1, 0)⟩`. -/
def prodSig7 : DVSSig 7 :=
  sign ((1 : ZMod 7), (0 : ZMod 7)) hashProd7 3 ((0 : ZMod 7), (1 : ZMod 7)) 0 rand7

/-- Completeness of both `sign` and `simSign` over `ZMod 7` and `ZMod 11`, plus `commitOfSig`
recovery checks. -/
theorem completeness_decide :
    verify (1 : ZMod 7) hash7 3 5 0 realSig7 ∧
    verify (1 : ZMod 7) hash7 3 5 0 simSig7 ∧
    simSign (1 : ZMod 7) hash7 3 5 0 ⟨5 - 4 * 5, realSig7.c₁, realSig7.s₁⟩ = realSig7 ∧
    commitOfSig (1 : ZMod 7) 3 5 realSig7 = ⟨2, 5 - 4 * 5⟩ ∧
    commitOfSig (1 : ZMod 7) 3 5 simSig7 = ⟨5 - 4 * 3, 2⟩ ∧
    verify (2 : ZMod 11) hash11 ((4 : ZMod 11) • (2 : ZMod 11)) ((6 : ZMod 11) • (2 : ZMod 11))
      1 realSig11 ∧
    verify (2 : ZMod 11) hash11 ((4 : ZMod 11) • (2 : ZMod 11)) ((6 : ZMod 11) • (2 : ZMod 11))
      1 simSig11 := by
  decide

/-- Two-fork extraction checks over `ZMod 7`: branch 1 recovers `skS = 3` and branch 2 recovers
`skV = 5`. -/
theorem fork_extraction_decide :
    commitOfSig (1 : ZMod 7) 3 5 realSig7 = commitOfSig (1 : ZMod 7) 3 5 forkBranch1Sig7 ∧
    realSig7.c₁ + realSig7.c₂ ≠ forkBranch1Sig7.c₁ + forkBranch1Sig7.c₂ ∧
    (realSig7.s₁ - forkBranch1Sig7.s₁) * (realSig7.c₁ - forkBranch1Sig7.c₁)⁻¹ = (3 : ZMod 7) ∧
    commitOfSig (1 : ZMod 7) 3 5 simSig7 = commitOfSig (1 : ZMod 7) 3 5 forkBranch2Sig7 ∧
    simSig7.c₁ + simSig7.c₂ ≠ forkBranch2Sig7.c₁ + forkBranch2Sig7.c₂ ∧
    (simSig7.s₂ - forkBranch2Sig7.s₂) * (simSig7.c₂ - forkBranch2Sig7.c₂)⁻¹ = (5 : ZMod 7) := by
  decide +kernel

/-- Negative boundary witnesses: tampered `s₂`, mismatched `c₁ + c₂`, degenerate `g = 0` breaking
exact secret-key extraction, and non-subgroup `pkV = (0, 1) ∉ ⟨(1, 0)⟩` in `ZMod 7 × ZMod 7`. -/
theorem negative_boundaries_decide :
    ¬ verify (1 : ZMod 7) hash7 3 5 0 ⟨realSig7.c₁, realSig7.s₁, realSig7.c₂, realSig7.s₂ + 1⟩ ∧
    ¬ verify (1 : ZMod 7) hash7 3 5 0 ⟨realSig7.c₁ + 1, realSig7.s₁, realSig7.c₂, realSig7.s₂⟩ ∧
    commitOfSig (q := 7) (0 : ZMod 7) ((3 : ZMod 7) • (0 : ZMod 7)) ((5 : ZMod 7) • (0 : ZMod 7))
        ⟨0, 0, 0, 0⟩ =
      commitOfSig (q := 7) (0 : ZMod 7) ((3 : ZMod 7) • (0 : ZMod 7)) ((5 : ZMod 7) • (0 : ZMod 7))
        ⟨1, 0, 0, 0⟩ ∧
    ((0 : ZMod 7) - 0) * ((0 : ZMod 7) - 1)⁻¹ ≠ (3 : ZMod 7) ∧
    (∀ skV : ZMod 7, skV • ((1 : ZMod 7), (0 : ZMod 7)) ≠ ((0 : ZMod 7), (1 : ZMod 7))) ∧
    verify ((1 : ZMod 7), (0 : ZMod 7)) hashProd7
      ((3 : ZMod 7) • ((1 : ZMod 7), (0 : ZMod 7))) ((0 : ZMod 7), (1 : ZMod 7)) 0 prodSig7 ∧
    (∀ k : ZMod 7,
      k • ((1 : ZMod 7), (0 : ZMod 7)) ≠
        (commitOfSig ((1 : ZMod 7), (0 : ZMod 7))
          ((3 : ZMod 7) • ((1 : ZMod 7), (0 : ZMod 7)))
          ((0 : ZMod 7), (1 : ZMod 7)) prodSig7).R₂) := by
  decide +kernel

/-- Local primality witness for `7`. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- A concrete fork over `ZMod 7` with `g = 1`: `realSig7` and `forkBranch1Sig7` recover the same
commitment pair with distinct total challenges, and `extract_eq_sk_of_fork` returns the signer's
key `3` or the verifier's key `5`. -/
theorem extract_eq_sk_of_fork_zmod7 :
    (realSig7.c₁ ≠ forkBranch1Sig7.c₁ ∧
        (realSig7.s₁ - forkBranch1Sig7.s₁) * (realSig7.c₁ - forkBranch1Sig7.c₁)⁻¹ = 3) ∨
      (realSig7.c₂ ≠ forkBranch1Sig7.c₂ ∧
        (realSig7.s₂ - forkBranch1Sig7.s₂) * (realSig7.c₂ - forkBranch1Sig7.c₂)⁻¹ = 5) :=
  extract_eq_sk_of_fork (g := (1 : ZMod 7)) (by decide) (by decide) (by decide)

section Computational

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.DecodablePrimeOrderGroupFamily
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.Protocols.DesignatedVerifierSig Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped NNReal

/-- Prime modulus `7` for concrete `primeFields` smoke tests. -/
private def d7 : primeFields.Desc := ⟨7, by decide⟩

/-- Sample secret key `(skS = 3, pkS = 3, pkV = 5)` in `ZMod 7`. -/
private noncomputable def sampleSK7 : DVSSecretKey :=
  ⟨primeFields.encScalar d7 3, primeFields.encode d7 (3 : ZMod 7),
    primeFields.encode d7 (5 : ZMod 7)⟩

/-- Sample signing randomness `(r = 2, cSim = 4, sSim = 6)` mod `7`. -/
private def sampleRand7 : Rand (primeFields.order d7) := ⟨2, 4, 6⟩

/-- Sample random-oracle answer word representing `5`. -/
private def roAnswer5 : List Bool := [true, false, true]

/-- Sample real DVS signature word for `skS = 3`, `sampleRand7`, and `roAnswer5`. -/
private noncomputable def compRealSig7 : List Bool :=
  primeFields.dvsSignWords d7 sampleSK7 sampleRand7 roAnswer5

/-- Sample simulated DVS signature word for `skV = 5`, `sampleRand7`, and `roAnswer5`. -/
private noncomputable def compSimSig7 : List Bool :=
  primeFields.dvsSimSignWords d7 (primeFields.encScalar d7 5) sampleRand7 roAnswer5

/-- Real signatures produced by `dvsSignWords` pass `dvsVerifyBits` under matching RO output. -/
private theorem realSig7_verifies :
    primeFields.dvsVerifyBits d7 compRealSig7 roAnswer5 = true := by
  dsimp only [compRealSig7, PrimeOrderGroupFamily.dvsSignWords,
    PrimeOrderGroupFamily.dvsVerifyBits, PrimeOrderGroupFamily.dvsSigWordValid]
  rw [dvsSigWordDecoder.decode_enc]
  decide

/-- Real signatures are rejected by `dvsVerifyBits` under mismatched RO output. -/
private theorem realSig7_rejects_wrong_ro :
    primeFields.dvsVerifyBits d7 compRealSig7 [false] = false := by
  dsimp only [compRealSig7, PrimeOrderGroupFamily.dvsSignWords,
    PrimeOrderGroupFamily.dvsVerifyBits, PrimeOrderGroupFamily.dvsSigWordValid]
  rw [dvsSigWordDecoder.decode_enc]
  decide

/-- Simulated signatures produced by `dvsSimSignWords` pass `dvsVerifyBits` on matching RO. -/
private theorem simSig7_verifies :
    primeFields.dvsVerifyBits d7 compSimSig7 roAnswer5 = true := by
  dsimp only [compSimSig7, PrimeOrderGroupFamily.dvsSimSignWords,
    PrimeOrderGroupFamily.dvsVerifyBits, PrimeOrderGroupFamily.dvsSigWordValid]
  rw [dvsSigWordDecoder.decode_enc]
  decide

/-- Simulated signatures are rejected by `dvsVerifyBits` under mismatched RO output. -/
private theorem simSig7_rejects_wrong_ro :
    primeFields.dvsVerifyBits d7 compSimSig7 [false] = false := by
  dsimp only [compSimSig7, PrimeOrderGroupFamily.dvsSimSignWords,
    PrimeOrderGroupFamily.dvsVerifyBits, PrimeOrderGroupFamily.dvsSigWordValid]
  rw [dvsSigWordDecoder.decode_enc]
  decide

/-- First concrete accepting signature transcript over `ZMod 7` (`c₁=2, s₁=0, c₂=1, s₂=0`). -/
private def forkSig1 : DVSSigWord := ⟨[false, true], [], [true], []⟩

/-- Second concrete accepting signature transcript over `ZMod 7` (`c₁'=4, s₁'=6, c₂'=3, s₂'=3`). -/
private def forkSig2 : DVSSigWord :=
  ⟨[false, false, true], [false, true, true], [true, true], [true, true]⟩

/-- When `side = false`, `dvsForkOutput` extracts signer secret `skS = 3` (`[true, true]`). -/
private theorem forkSig_extract_false :
    primeFields.dvsForkOutput d7 false (1, [true], encDVSSigWord forkSig1)
      (1, [false], encDVSSigWord forkSig2) = [true, true] := by
  dsimp only [PrimeOrderGroupFamily.dvsForkOutput]
  rw [dvsSigWordDecoder.decode_enc, dvsSigWordDecoder.decode_enc]
  decide

/-- When `side = true`, `dvsForkOutput` extracts verifier secret `skV = 5`
(`101` in LSB binary). -/
private theorem forkSig_extract_true :
    primeFields.dvsForkOutput d7 true (1, [true], encDVSSigWord forkSig1)
      (1, [false], encDVSSigWord forkSig2) = [true, false, true] := by
  dsimp only [PrimeOrderGroupFamily.dvsForkOutput]
  rw [dvsSigWordDecoder.decode_enc, dvsSigWordDecoder.decode_enc]
  decide

/-- Minimal adaptive word forger making one signing query and one hash query. -/
private def dvsTestForger (_ : ℕ) (_ : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let sig ← List.take 1 <$> ProbOracleComp.query (false, [])
  let digest ← List.take 3 <$> ProbOracleComp.query (true, sig)
  return (digest, sig)

/-- `dvsTestForger` satisfies `IsOraclePPT`. -/
private theorem dvsTestForger_ppt :
    IsOraclePPT (encProd encBits encBits) dvsTestForger := by
  unfold IsOraclePPT dvsTestForger
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  exact (ComputableInPolyTime.isOraclePPTOn (by fun_prop))

/-- Existence of a Bertrand prime `2 ^ n < p ≤ 2 * 2 ^ n`. -/
private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

/-- Unconditional Bertrand prime family `2 ^ n < p ≤ 2 ^ (n + 1)` over `primeFields`. -/
private noncomputable def bertrandPrime (n : ℕ) : primeFields.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

/-- The encoded Bertrand prime has linear length `O(n + 1)`. -/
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

/-- Wide challenge space of bit-width `n + 2` (`2 ^ (n + 2)` strictly exceeds
`order (bertrandPrime n)`) has negligible collision probability `2 ^ (-(n + 2))`. -/
private theorem negligible_wide_challenge :
    Negligible fun n => (1 / 2 ^ (n + 2) : ℝ≥0) := by
  have hbound : ∀ n, ((1 / 2 ^ (n + 2) : ℝ≥0) : ℝ) ≤ (1 / 2 ^ n : ℝ≥0) := fun n => by
    push_cast
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    exact_mod_cast Nat.pow_le_pow_right two_pos (by omega : n ≤ n + 2)
  negligible using hbound

/-- The descriptors are short and the challenges are wide, yet the scalar is readable. -/
example :
    (PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrime n)).length) ∧
    (∀ n, primeFields.order (bertrandPrime n) < 2 ^ (n + 2)) ∧
    ¬ primeFields.DiscreteLog (fun n => PMF.pure (bertrandPrime n)) := by
  refine ⟨polynomiallyBounded_bertrandPrime, fun n => ?_, PrimeFieldGroups.not_discreteLog _⟩
  change (exists_bertrandPrime n).choose < _
  have hle := (exists_bertrandPrime n).choose_spec.2.2
  have hpos := Nat.two_pow_pos n
  rw [Nat.pow_succ, Nat.pow_succ]
  omega

/-- No additive setup admits finite-control bounds negligible on every polynomial profile. -/
example (setup : ℕ → PMF primeFields.Desc) {εDL : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hNeg : ∀ B : ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => εDL n B) :
    ¬ Game.SuccWithin (primeFields.discreteLogGame setup)
      primeFields.WithinDiscreteLogControl εDL :=
  fun h => PrimeFieldGroups.not_discreteLog setup (primeFields.discreteLog_of_controlWithin h hNeg)

/-- Reduction over an abstract family, independent of the insecure additive fixture. -/
example (G : DecodablePrimeOrderGroupFamily) (desc : ℕ → G.Desc)
    (hsize : PolynomiallyBounded fun n => (G.encDesc (desc n)).length)
    (hDL : G.DiscreteLog fun n => PMF.pure (desc n)) :
    Negligible fun n => Game.succProbability (wordEufCmaGame (encBitString (n + 2))
      (G.dvsNativeROMScheme n (desc n) (n + 2)) (dvsTestForger n)) :=
  (DiscreteLog.eufCma_dvsNativeROMScheme hDL hsize
    (width := fun n => n + 2) (by fun_prop) negligible_wide_challenge).negligible
    dvsTestForger dvsTestForger_ppt

example : dvsConcreteError 1 7 5 67 (1 / 64) < 1 :=
  dvsConcreteError_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Test finite-control recovery without assuming hardness for the scalar encoding.
example (G : DecodablePrimeOrderGroupFamily) (desc : ℕ → G.Desc)
    (hsize : PolynomiallyBounded fun n => (G.encDesc (desc n)).length)
    {εDL : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDL : Game.SuccWithin (G.discreteLogGame fun m => PMF.pure (desc m))
      G.WithinDiscreteLogControl εDL)
    (hNeg : ∀ B : ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => εDL n B) :
    (∃ (c e keyC keyD : ℕ) (B : ControlTime.ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ n : ℕ,
        (Game.succProbability (wordEufCmaGame (encBitString (n + 2))
            (G.dvsNativeROMScheme n (desc n) (n + 2))
            (dvsTestForger n)) : ℝ) ≤
          dvsConcreteError (savedCoinBudget c e keyC keyD n) n (n + 2)
            (G.order (desc n)) (εDL n B)) ∧
    ROMSignature.EUFCMA (fun n => encBitString (n + 2))
      (fun n => G.dvsNativeROMScheme n (desc n) (n + 2)) := by
  obtain ⟨c, e, keyC, keyD, B, hB, hbound⟩ :=
    G.exists_wordEufCmaGame_dvsNative_le_of_controlWithin (description := desc)
      hsize (width := fun n => n + 2) (by fun_prop) dvsTestForger_ppt
  exact ⟨⟨c, e, keyC, keyD, B, hB, fun n => hbound hDL n⟩,
    G.eufCma_dvsNativeROMScheme_of_controlWithin (description := desc)
      hsize (width := fun n => n + 2) (by fun_prop)
      negligible_wide_challenge hDL hNeg⟩

example (n : ℕ) :
    IsOraclePPT (encProd encBits encBits) dvsZeroQueryForger ∧
    (1 / 4 : ℝ≥0) =
      Game.succProbability (wordEufCmaGame (encBitString 2)
        (primeDecodableFields.dvsNativeROMScheme n d7 2) (dvsZeroQueryForger n)) ∧
    Game.succProbability (wordEufCmaGame (encBitString 4)
        (primeDecodableFields.dvsNativeROMScheme n d7 4) (dvsZeroQueryForger n)) ≤
      (1 / 7 + 1 / 16 : ℝ≥0) ∧
    ¬ ROMSignature.EUFCMA (fun _ => encBitString 2)
        (fun m => primeDecodableFields.dvsNativeROMScheme m d7 2) := by
  have hinv4 : ((2 ^ 2 : ℝ≥0)⁻¹) = 1 / 4 := by
    apply NNReal.coe_injective
    push_cast
    norm_num
  have hwrapEq : (primeDecodableFields.order d7 : ℝ≥0)⁻¹ + (2 ^ 4 : ℝ≥0)⁻¹ = 1 / 7 + 1 / 16 := by
    rw [show primeDecodableFields.order d7 = 7 from rfl]
    apply NNReal.coe_injective
    push_cast
    norm_num
  have hlo : (1 / 4 : ℝ≥0) ≤ Game.succProbability (wordEufCmaGame (encBitString 2)
      (primeDecodableFields.dvsNativeROMScheme n d7 2) (dvsZeroQueryForger n)) :=
    hinv4 ▸
      primeDecodableFields.inv_two_pow_le_succProbability_wordEufCmaGame_dvsZeroQueryForger n d7 2
  have hhi : Game.succProbability (wordEufCmaGame (encBitString 2)
      (primeDecodableFields.dvsNativeROMScheme n d7 2) (dvsZeroQueryForger n)) ≤ (1 / 4 : ℝ≥0) :=
    hinv4 ▸ primeDecodableFields.succProbability_wordEufCmaGame_dvsNative_zeroQuery_le_of_le n d7 2
      (by decide) (dvsZeroQueryForger n) (isQueryBounded_dvsZeroQueryForger n)
  have hwrap : Game.succProbability (wordEufCmaGame (encBitString 4)
      (primeDecodableFields.dvsNativeROMScheme n d7 4) (dvsZeroQueryForger n)) ≤
        (1 / 7 + 1 / 16 : ℝ≥0) :=
    hwrapEq ▸ primeDecodableFields.succProbability_wordEufCmaGame_dvsNative_zeroQuery_le n d7 4
      (dvsZeroQueryForger n) (isQueryBounded_dvsZeroQueryForger n)
  exact ⟨isOraclePPT_dvsZeroQueryForger, le_antisymm hlo hhi, hwrap,
    primeDecodableFields.not_wordEUFCMA_dvsNative_of_not_negligible (fun _ => d7) (fun _ => 2)
      (Cslib.Crypto.not_negligible_const (c := (1 / 2 ^ 2 : ℝ≥0)) (by norm_num))⟩

example (n : ℕ) :
    IsOraclePPT (encProd encBits encBits)
      (primeFields.dvsZeroKeyForger (fun _ => d7) (fun _ => 4)) ∧
    (∀ pk, (primeFields.dvsZeroKeyForger (fun _ => d7) (fun _ => 4) n pk).IsQueryBounded 1) ∧
    (13 / 49 : ℝ≥0) ≤
      Game.succProbability (wordEufCmaGame (encBitString 4)
        (primeDecodableFields.dvsEncodedROMScheme d7 4 (primeFields.dvsIdealKeyGen d7)
          (primeFields.dvsSampledRand n d7))
        (primeFields.dvsZeroKeyForger (fun _ => d7) (fun _ => 4) n)) ∧
    (13 / 49 - 1 / 16 : ℝ≥0) ≤
      Game.succProbability (wordEufCmaGame (encBitString 4)
        (primeDecodableFields.dvsNativeROMScheme 5 d7 4)
        (primeFields.dvsZeroKeyForger (fun _ => d7) (fun _ => 4) 5)) := by
  have hdesc : ComputableInPolyTime (fun _ : List Bool => d7) encBits primeFields.encDesc :=
    ComputableInPolyTime.const _
  have hid := primeDecodableFields.succProbability_wordEufCmaGame_dvsIdeal_dvsZeroKeyForger_ge
    (fun _ => d7) (fun _ => d7) (fun _ => 4) n rfl
  have hnat := primeDecodableFields.succProbability_wordEufCmaGame_dvsNative_dvsZeroKeyForger_ge
    (fun _ => d7) (fun _ => d7) (fun _ => 4) 5 rfl
  have hq : primeDecodableFields.order d7 = 7 := rfl
  rw [hq] at hid hnat
  have h13 : (13 / 49 : ℝ≥0) = (2 * (7 : ℝ≥0) - 1) / (7 : ℝ≥0) ^ 2 := by
    apply NNReal.coe_injective
    push_cast [NNReal.coe_sub (by norm_num : (1 : ℝ≥0) ≤ 2 * 7)]
    norm_num
  have hsub : (13 / 49 - 1 / 16 : ℝ≥0) = (2 * (7 : ℝ≥0) - 1) / (7 : ℝ≥0) ^ 2 - 2 / 2 ^ 5 := by
    apply NNReal.coe_injective
    have hle1 : (1 / 16 : ℝ≥0) ≤ 13 / 49 := by
      rw [← NNReal.coe_le_coe]
      norm_num
    have hle2 : (2 / 2 ^ 5 : ℝ≥0) ≤ (2 * (7 : ℝ≥0) - 1) / (7 : ℝ≥0) ^ 2 := by
      rw [← h13, ← NNReal.coe_le_coe]
      norm_num
    rw [NNReal.coe_sub hle1, NNReal.coe_sub hle2, ← h13]
    push_cast
    norm_num
  exact ⟨primeFields.isOraclePPT_dvsZeroKeyForger hdesc (by fun_prop),
    primeFields.isQueryBounded_dvsZeroKeyForger (fun _ => d7) (fun _ => 4) n,
    h13 ▸ hid, hsub ▸ hnat⟩

example (n : ℕ) :
    IsOraclePPT (encProd encBits encBits)
      (primeFields.dvsBruteForger 7 (fun _ => d7) (fun _ => 4)) ∧
    (∀ pk, (primeFields.dvsBruteForger 7 (fun _ => d7) (fun _ => 4) n pk).IsQueryBounded 1) ∧
    wordEufCmaGame (encBitString 4)
        (primeDecodableFields.dvsEncodedROMScheme d7 4 (primeFields.dvsIdealKeyGen d7)
          (primeFields.dvsSampledRand n d7))
        (primeFields.dvsBruteForger 7 (fun _ => d7) (fun _ => 4) n) = PMF.pure true ∧
    (15 / 16 : ℝ≥0) ≤
      Game.succProbability (wordEufCmaGame (encBitString 4)
        (primeDecodableFields.dvsNativeROMScheme 5 d7 4)
        (primeFields.dvsBruteForger 7 (fun _ => d7) (fun _ => 4) 5)) := by
  have hdesc : ComputableInPolyTime (fun _ : List Bool => d7) encBits primeFields.encDesc :=
    ComputableInPolyTime.const _
  have hnat := primeDecodableFields.succProbability_wordEufCmaGame_dvsNative_dvsBruteForger_ge 7
    (fun _ => d7) (fun _ => d7) (fun _ => 4) 5 rfl (by decide)
  have h15 : (15 / 16 : ℝ≥0) = 1 - 2 / 2 ^ 5 := by
    apply NNReal.coe_injective
    have hle : (2 / 2 ^ 5 : ℝ≥0) ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      norm_num
    rw [NNReal.coe_sub hle]
    push_cast
    norm_num
  exact ⟨primeFields.isOraclePPT_dvsBruteForger 7 hdesc (by fun_prop),
    primeFields.isQueryBounded_dvsBruteForger 7 (fun _ => d7) (fun _ => 4) n,
    primeDecodableFields.wordEufCmaGame_dvsIdeal_dvsBruteForger_eq_pure_true 7 (fun _ => d7)
      (fun _ => d7) (fun _ => 4) n rfl (by decide),
    h15 ▸ hnat⟩

example :
    Game.IndistinguishableWithin
      (fun D m => primeFields.dvsNonTransferRealGame m d7 3 2 4
        (fun _ s => PMF.pure (fun _ => false, s)) () D)
      (fun D m => primeFields.dvsNonTransferSimGame m d7 3 2 4
        (fun _ s => PMF.pure (fun _ => false, s)) () D)
      (fun _ (Q : ℕ) D => OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (signingCost (M := List Bool) (Query := List Bool))) D Q)
      (fun m Q => 6 * (Q : ℝ≥0) / 2 ^ m) ∧
    Game.advantage
      (primeFields.dvsNonTransferRealGame 0 d7 3 1 1
        (fun _ s => PMF.pure (fun _ => false, s)) () (dvsOneSignZeroS1Distinguisher 3))
      (primeFields.dvsNonTransferSimGame 0 d7 3 1 1
        (fun _ s => PMF.pure (fun _ => false, s)) () (dvsOneSignZeroS1Distinguisher 3)) =
      (3 / 32 : ℝ≥0) ∧
    0 < Game.advantage
      (primeFields.dvsNonTransferRealGame 0 d7 3 1 1
        (fun _ s => PMF.pure (fun _ => false, s)) () (dvsOneSignZeroS1Distinguisher 3))
      (primeFields.dvsNonTransferSimGame 0 d7 3 1 1
        (fun _ s => PMF.pure (fun _ => false, s)) () (dvsOneSignZeroS1Distinguisher 3)) ∧
    ¬ Game.IndistinguishableWithin
      (fun D m => primeFields.dvsNonTransferRealGame m d7 3 1 1
        (fun _ s => PMF.pure (fun _ => false, s)) () D)
      (fun D m => primeFields.dvsNonTransferSimGame m d7 3 1 1
        (fun _ s => PMF.pure (fun _ => false, s)) () D)
      (fun _ (Q : ℕ) D => OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (signingCost (M := List Bool) (Query := List Bool))) D Q)
      (fun _ _ => (1 / 16 : ℝ≥0)) := by
  have hraw := primeFields.advantage_dvsNonTransfer_oneSignZeroS1_eq 0 d7 3 (by decide)
  have hpos := primeFields.advantage_dvsNonTransfer_oneSignZeroS1_pos 0 d7 3 (by decide)
  have hlen : (encNat (primeFields.order d7)).length = 3 := by decide
  have hval : (((((d7 : ℕ) - 2 ^ (0 + 3) % (d7 : ℕ)) *
      (2 ^ (0 + 3) / (d7 : ℕ)) : ℕ) : ℝ≥0) / ((2 ^ (0 + 3) : ℕ) : ℝ≥0) ^ 2) = 3 / 32 := by
    rw [show (d7 : ℕ) = 7 from rfl]
    apply NNReal.coe_injective
    push_cast
    norm_num
  dsimp only at hraw
  rw [hlen, hval] at hraw
  refine ⟨primeFields.dvsNonTransfer_indistinguishableWithin_of_signQueries d7 3 2 4
      (fun _ s => PMF.pure (fun _ => false, s)) () _ (fun _ Q => Q) (fun _ _ _ h => h),
    hraw, hpos, fun h => ?_⟩
  have hle := h 0 1 (dvsOneSignZeroS1Distinguisher 3)
    (isCostBounded_dvsOneSignZeroS1Distinguisher 3)
  rw [hraw] at hle
  rw [← NNReal.coe_le_coe] at hle
  norm_num at hle

/-- Positive witness: `dvsPKDecoder` round-trips `encDVSPublicKey` with `descWord`, both
`dvsIdealKeyGen` and `dvsNativeKeyGen` embed `F.encDesc d` into `descWord`, and
`dvsNativeROMScheme` satisfies completeness. -/
example (n : ℕ) :
    dvsPKDecoder.decode (encDVSPublicKey ⟨primeFields.encDesc d7, [true], [false, true]⟩) =
      ⟨primeFields.encDesc d7, [true], [false, true]⟩ ∧
    (∀ keys ∈ (primeFields.dvsIdealKeyGen d7).support,
      (dvsPKDecoder.decode keys.1).descWord = primeFields.encDesc d7) ∧
    (∀ keys ∈ (primeFields.dvsNativeKeyGen n d7).eval.support,
      (dvsPKDecoder.decode keys.1).descWord = primeFields.encDesc d7) ∧
    (primeDecodableFields.dvsNativeROMScheme n d7 4).Correct := by
  refine ⟨dvsPKDecoder.decode_enc _, fun keys hkeys => ?_,
    fun _ hkeys => primeFields.descWord_of_mem_support_dvsNativeKeyGen hkeys,
    primeDecodableFields.dvsNativeROMScheme_correct n d7 4⟩
  simp only [PrimeOrderGroupFamily.dvsIdealKeyGen, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at hkeys
  rcases hkeys with ⟨_, _, _, _, rfl⟩
  rw [dvsPKDecoder.decode_enc]

/-- Prime descriptor for `twoPrimeFields` (`false ↦ 5`, `true ↦ 7`). -/
private abbrev twoPrimeDesc : Bool → PrimeDesc
  | false => ⟨5, by decide⟩
  | true => ⟨7, by decide⟩

/-- Two-group decodable prime-order family (`false ↦ ZMod 5`, `true ↦ ZMod 7`, encoded by
`encBool`) whose descriptors admit the total polynomial-time decoder `Decoder.bool`. -/
private abbrev twoPrimeFields : DecodablePrimeOrderGroupFamily where
  Desc := Bool
  encDesc := encBool
  order b := (twoPrimeDesc b).val
  prime_order b := (twoPrimeDesc b).property
  Carrier b := ZMod (twoPrimeDesc b).val
  generator _ := 1
  card_carrier b := by cases b <;> exact Nat.card_zmod _
  generator_ne_zero b := by cases b <;> decide
  encode _ x := x.val.bits
  encode_injective b x y h := by
    cases b
    · exact ZMod.val_injective 5 (encNat.injective h)
    · exact ZMod.val_injective 7 (encNat.injective h)
  add p := ((ofBits p.2.1 + ofBits p.2.2) % (twoPrimeDesc p.1).val).bits
  add_encode b x y := by
    cases b <;> simp only [twoPrimeDesc, ofBits_bits, ZMod.val_add]
  smul p := (p.2.1 * ofBits p.2.2 % (twoPrimeDesc p.1).val).bits
  smul_encode b a x := by
    cases b <;> simp only [twoPrimeDesc, ofBits_bits, smul_eq_mul,
      ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := by
    have h : (fun b : Bool => (twoPrimeDesc b).val) = fun b : Bool => if b then 7 else 5 :=
      funext fun b => by cases b <;> rfl
    rw [h]
    realize_ppt
  computableInPolyTime_generator := by
    have h : (fun b : Bool => ((1 : ZMod (twoPrimeDesc b).val).val).bits) =
        fun _ => [true] := funext fun b => by cases b <;> decide
    rw [h]
    exact ComputableInPolyTime.const _
  computableInPolyTime_add := by
    have h : (fun p : Bool × List Bool × List Bool =>
        ((ofBits p.2.1 + ofBits p.2.2) % (twoPrimeDesc p.1).val).bits) =
        fun p => ((ofBits p.2.1 + ofBits p.2.2) % (if p.1 then 7 else 5)).bits :=
      funext fun p => by cases p.1 <;> rfl
    rw [h]
    realize_ppt
  computableInPolyTime_smul := by
    have h : (fun p : Bool × ℕ × List Bool =>
        (p.2.1 * ofBits p.2.2 % (twoPrimeDesc p.1).val).bits) =
        fun p => (p.2.1 * ofBits p.2.2 % (if p.1 then 7 else 5)).bits :=
      funext fun p => by cases p.1 <;> rfl
    rw [h]
    realize_ppt
  decode b := primeDecode (twoPrimeDesc b)
  decode_encode b := primeDecode_encode (twoPrimeDesc b)
  encode_eq_of_decode_eq_some h := primeEncode_eq_of_decode_eq_some h
  computableInPolyTime_isElem := by
    have hdesc : ComputableInPolyTime twoPrimeDesc encBool encPrime := by
      have hord : ComputableInPolyTime (fun b : Bool => (twoPrimeDesc b).val) encBool encNat := by
        have h : (fun b : Bool => (twoPrimeDesc b).val) = fun b : Bool => if b then 7 else 5 :=
          funext fun b => by cases b <;> rfl
        rw [h]
        realize_ppt
      exact hord.of_enc_eq fun _ => rfl
    exact computableInPolyTime_primeIsElem.comp
      ((hdesc.comp (ComputableInPolyTime.fst encBool encBits)).prod
        (ComputableInPolyTime.snd encBool encBits))

/-- Negative witness (arbitrary small-order schedule): `dvsBruteForger` recovers `schedule n`
directly from `DVSPublicKey.descWord` via `Decoder.bool` and breaks `ROMSignature.EUFCMA` on
`twoPrimeFields` with no `ComputableInPolyTime schedule` assumption. -/
example (schedule : ℕ → Bool) :
    ¬ ROMSignature.EUFCMA (fun n => encBitString (n + 2))
      (fun n => twoPrimeFields.dvsNativeROMScheme n (schedule n) (n + 2)) :=
  twoPrimeFields.not_wordEUFCMA_dvsNative_of_bounded_order 7 Decoder.bool.computableInPolyTime
    schedule (fun n => Decoder.bool.decode_enc (schedule n))
    (fun n => by cases schedule n <;> decide) (by fun_prop)

/-- Public group parameters `(p, k)` with `p` prime and `0 < k < p` (generator `k` in `ZMod p`). -/
private abbrev ScaledPrimeDesc : Type :=
  { pk : ℕ × ℕ // pk.1.Prime ∧ 0 < pk.2 ∧ pk.2 < pk.1 }

/-- Encoding of `ScaledPrimeDesc` as framed binary pair `(p, k)`. -/
private abbrev encScaledPrime : ScaledPrimeDesc ↪ List Bool :=
  (Function.Embedding.subtype _).trans (encProd encNat encNat)

private theorem computableInPolyTime_scaledVal :
    ComputableInPolyTime (Subtype.val : ScaledPrimeDesc → ℕ × ℕ)
      encScaledPrime (encProd encNat encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Additive decodable groups `(ZMod p, g = k)` parameterized by `(p, k)` with `p` prime and
`0 < k < p`: recovering `skS = pkS * k⁻¹ mod p` requires reading `(p, k)` from
`DVSPublicKey.descWord`. -/
private abbrev scaledPrimeFields : DecodablePrimeOrderGroupFamily where
  Desc := ScaledPrimeDesc
  encDesc := encScaledPrime
  order d := d.val.1
  prime_order d := d.property.1
  Carrier d := ZMod d.val.1
  generator d := (d.val.2 : ZMod d.val.1)
  card_carrier d := Nat.card_zmod d.val.1
  generator_ne_zero d := by
    have : NeZero d.val.1 := ⟨d.property.1.ne_zero⟩
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt d.property.2.2, ZMod.val_zero] at hv
    omega
  encode _ x := x.val.bits
  encode_injective d x y h := by
    have : NeZero d.val.1 := ⟨d.property.1.ne_zero⟩
    exact ZMod.val_injective _ (encNat.injective h)
  add p := ((ofBits p.2.1 + ofBits p.2.2) % p.1.val.1).bits
  add_encode d x y := by
    have : NeZero d.val.1 := ⟨d.property.1.ne_zero⟩
    simp only [ofBits_bits, ZMod.val_add]
  smul p := (p.2.1 * ofBits p.2.2 % p.1.val.1).bits
  smul_encode d a x := by
    have : NeZero d.val.1 := ⟨d.property.1.ne_zero⟩
    simp only [ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order :=
    (ComputableInPolyTime.fst encNat encNat).comp computableInPolyTime_scaledVal
  computableInPolyTime_generator := by
    have hval : (fun d : ScaledPrimeDesc => ((d.val.2 : ZMod d.val.1).val).bits) =
        fun d => d.val.2.bits := funext fun d => by
      have : NeZero d.val.1 := ⟨d.property.1.ne_zero⟩
      rw [ZMod.val_natCast_of_lt d.property.2.2]
    rw [hval]
    exact ((ComputableInPolyTime.snd encNat encNat).comp
      computableInPolyTime_scaledVal).encoding_comp
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encScaledPrime)
    have hord : ComputableInPolyTime (fun x : ScaledPrimeDesc × List Bool × List Bool => x.1.val.1)
        (encDescBitsPair encScaledPrime) encNat :=
      ((ComputableInPolyTime.fst encNat encNat).comp computableInPolyTime_scaledVal).comp hp.fst'
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      hord).encoding_comp
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id' (encIn := encProd encScaledPrime (encProd encNat encBits))
    have hord : ComputableInPolyTime (fun x : ScaledPrimeDesc × ℕ × List Bool => x.1.val.1)
        (encProd encScaledPrime (encProd encNat encBits)) encNat :=
      ((ComputableInPolyTime.fst encNat encNat).comp computableInPolyTime_scaledVal).comp hp.fst'
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hp.snd'.fst'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      hord).encoding_comp
  decode d := primeDecode ⟨d.val.1, d.property.1⟩
  decode_encode d := primeDecode_encode ⟨d.val.1, d.property.1⟩
  encode_eq_of_decode_eq_some h := primeEncode_eq_of_decode_eq_some h
  computableInPolyTime_isElem := by
    have hdesc : ComputableInPolyTime
        (fun d : ScaledPrimeDesc => (⟨d.val.1, d.property.1⟩ : PrimeDesc))
        encScaledPrime encPrime :=
      ((ComputableInPolyTime.fst encNat encNat).comp computableInPolyTime_scaledVal).of_enc_eq
        fun _ => rfl
    exact computableInPolyTime_primeIsElem.comp
      ((hdesc.comp (ComputableInPolyTime.fst encScaledPrime encBits)).prod
        (ComputableInPolyTime.snd encScaledPrime encBits))

/-- Nonzero modulus decoded from `DVSPublicKey.descWord` (falling back to `1` on `0`). -/
private def scaledSafeOrder (pkWord : List Bool) : ℕ :=
  let p := ((Decoder.nat.pair Decoder.nat).decode (dvsPKDecoder.decode pkWord).descWord).1
  if p == 0 then 1 else p

private theorem scaledSafeOrder_pos (pkWord : List Bool) : 0 < scaledSafeOrder pkWord := by
  unfold scaledSafeOrder
  dsimp only
  split_ifs with h
  · exact Nat.zero_lt_one
  · exact Nat.pos_of_ne_zero (by simpa using h)

@[local fun_prop]
private theorem computableInPolyTime_scaledSafeOrder {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => scaledSafeOrder (w a)) enc encNat := by
  have hp : ComputableInPolyTime
      (fun a => ((Decoder.nat.pair Decoder.nat).decode (dvsPKDecoder.decode (w a)).descWord).1)
      enc encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      ((Decoder.nat.pair Decoder.nat).computableInPolyTime.comp (by fun_prop))
  unfold scaledSafeOrder
  realize_ppt

/-- Recovered signer secret `skS = pkS * k⁻¹ mod p` decoded solely from `pkWord`. -/
private def scaledRecoverSk (pkWord : List Bool) : ℕ :=
  let pk := dvsPKDecoder.decode pkWord
  let k := ((Decoder.nat.pair Decoder.nat).decode pk.descWord).2
  let p := scaledSafeOrder pkWord
  ofBits pk.pkSWord * invModNat p k % p

@[local fun_prop]
private theorem computableInPolyTime_scaledRecoverSk {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => scaledRecoverSk (w a)) enc encNat := by
  have hk : ComputableInPolyTime
      (fun a => ((Decoder.nat.pair Decoder.nat).decode (dvsPKDecoder.decode (w a)).descWord).2)
      enc encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      ((Decoder.nat.pair Decoder.nat).computableInPolyTime.comp (by fun_prop))
  have hinv : ComputableInPolyTime
      (fun a => invModNat (scaledSafeOrder (w a))
        ((Decoder.nat.pair Decoder.nat).decode (dvsPKDecoder.decode (w a)).descWord).2)
      enc encNat :=
    ComputableInPolyTime.binary_powMod (by realize_ppt) (by realize_ppt) (by fun_prop)
      fun a => scaledSafeOrder_pos (w a)
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.bitsToNat.comp (by fun_prop)) hinv)
    (computableInPolyTime_scaledSafeOrder hw)

/-- Uniform strict oracle-PPT forger for `scaledPrimeFields`: reads `(p, k)` from
`DVSPublicKey.descWord`, computes `skS = pkS * k⁻¹ mod p`, and forges on `[]` without any
schedule parameter or computability hypothesis on `(p, k)`. -/
private def scaledPrimeForger (width : ℕ → ℕ) (n : ℕ) (pkWord : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let pk := dvsPKDecoder.decode pkWord
  let p := scaledSafeOrder pkWord
  let skS := scaledRecoverSk pkWord
  let c ← List.take (width n) <$>
    ProbOracleComp.query
      (true, encDVSHashQuery ⟨pk.descWord, pk.pkSWord, pk.pkVWord, [], [], []⟩)
  let cMod := ofBits c % p
  return ([], encDVSSigWord ⟨cMod.bits, (cMod * skS % p).bits, [], []⟩)

private theorem isOraclePPT_scaledPrimeForger {width : ℕ → ℕ}
    (hWidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (scaledPrimeForger width) := by
  realize_ppt [scaledPrimeForger]

private theorem wordEufCmaGame_scaledPrimeForger_ideal (d : ScaledPrimeDesc) (width : ℕ → ℕ)
    (n : ℕ) :
    wordEufCmaGame (encBitString (width n))
        (scaledPrimeFields.dvsEncodedROMScheme d (width n) (scaledPrimeFields.dvsIdealKeyGen d)
          (scaledPrimeFields.dvsSampledRand n d))
        (scaledPrimeForger width n) = PMF.pure true := by
  let p := d.val.1
  let k := d.val.2
  have : Fact p.Prime := ⟨d.property.1⟩
  have hp0 : (p == 0) = false := beq_false_of_ne d.property.1.ne_zero
  have hk0 : (k : ZMod p) ≠ 0 := scaledPrimeFields.generator_ne_zero d
  rw [wordEufCmaGame_eq_handler_bind,
    show (scaledPrimeFields.dvsEncodedROMScheme d (width n) (scaledPrimeFields.dvsIdealKeyGen d)
      (scaledPrimeFields.dvsSampledRand n d)).keyGen = scaledPrimeFields.dvsIdealKeyGen d from rfl]
  simp only [PrimeOrderGroupFamily.dvsIdealKeyGen, pmf_norm, Function.comp_def]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun skS _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun skV _ => ?_
  let pkSWord := scaledPrimeFields.encode d (skS • scaledPrimeFields.generator d)
  let pkVWord := scaledPrimeFields.encode d (skV • scaledPrimeFields.generator d)
  let pkWord := encDVSPublicKey ⟨scaledPrimeFields.encDesc d, pkSWord, pkVWord⟩
  have hord : scaledSafeOrder pkWord = p := by
    simp only [scaledSafeOrder, pkWord, dvsPKDecoder.decode_enc]
    rw [show (Decoder.nat.pair Decoder.nat).decode (scaledPrimeFields.encDesc d) = (p, k) from
      (Decoder.nat.pair Decoder.nat).decode_enc (p, k), hp0]
    rfl
  have hskRec : (scaledRecoverSk pkWord : ZMod p) = skS := by
    simp only [scaledRecoverSk, hord, pkWord, dvsPKDecoder.decode_enc]
    rw [show (Decoder.nat.pair Decoder.nat).decode (scaledPrimeFields.encDesc d) = (p, k) from
      (Decoder.nat.pair Decoder.nat).decode_enc (p, k)]
    simp [pkSWord, k, smul_eq_mul, ofBits_bits, ZMod.natCast_mod, invModNat_cast hk0,
      mul_inv_cancel_right₀ hk0]
  have htake (c : BitString (width n)) : List.take (width n) (List.ofFn c) = List.ofFn c :=
    List.take_of_length_le (by simp)
  dsimp only [scaledPrimeForger]
  rw [show dvsPKDecoder.decode pkWord = ⟨scaledPrimeFields.encDesc d, pkSWord, pkVWord⟩ from
      dvsPKDecoder.decode_enc _, hord]
  dsimp only
  rw [run_interpret_routeWordProgram, ProbOracleComp.runWith_eq_run_interpret]
  let : BEq (List Bool) := instBEqOfDecidableEq
  simp only [wordQuery, interp_norm, ROMSignature.handler]
  simp only [StateT.run, Functor.map]
  rw [show ROMSignature.oracle (BitString (width n))
      (encDVSHashQuery ⟨scaledPrimeFields.encDesc d, pkSWord, pkVWord, [], [], []⟩) [] = _ from
    ROMSignature.run_oracle_of_lookup_eq_none (cache := []) rfl]
  simp only [PMF.monad_bind_eq_bind, Function.comp_def, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind, encBitString_apply, htake]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c _ => ?_
  have hcom : scaledPrimeFields.dvsCommitWords d pkSWord pkVWord
      ⟨(ofBits (List.ofFn c) % p).bits,
        (ofBits (List.ofFn c) % p * scaledRecoverSk pkWord % p).bits, [], []⟩ = ([], []) := by
    rw [scaledPrimeFields.dvsCommitWords_encode]
    simp only [DesignatedVerifierSig.commitOfSig, dvsSigOfWords, ofBits_bits, ZMod.natCast_mod,
      Nat.cast_mul, hskRec, show ofBits [] = 0 from rfl, Nat.cast_zero,
      zero_smul, mul_smul, sub_self, ZMod.val_zero]
    rfl
  have hpPos : 0 < scaledPrimeFields.order d := d.property.1.pos
  have hsigV : scaledPrimeFields.dvsSigWordValid d
      (encDVSSigWord ⟨(ofBits (List.ofFn c) % p).bits,
        (ofBits (List.ofFn c) % p * scaledRecoverSk pkWord % p).bits, [], []⟩) = true := by
    rw [dvsSigWordValid_encDVSSigWord]
    simp [ofBits_bits, show ofBits [] = 0 from rfl, show (0 : ℕ).bits = [] from rfl,
      hpPos, Nat.mod_lt _ hpPos, p]
  dsimp only [DecodablePrimeOrderGroupFamily.dvsEncodedROMScheme]
  rw [scaledPrimeFields.dvsVerifyIdeal_encode d (width n) _ _ [] hsigV]
  dsimp only
  rw [dvsSigWordDecoder.decode_enc, hcom, OracleComp.interpret_map, OracleComp.interpret_query]
  simp only [Functor.map, StateT.map]
  rw [show ROMSignature.oracle (BitString (width n))
      (encDVSHashQuery ⟨scaledPrimeFields.encDesc d, pkSWord, pkVWord, [], [], []⟩)
      [(encDVSHashQuery ⟨scaledPrimeFields.encDesc d, pkSWord, pkVWord, [], [], []⟩, c)] = _ from
    ROMSignature.run_oracle_of_lookup_eq_some List.lookup_cons_self]
  simp only [pmf_norm, PrimeOrderGroupFamily.dvsVerifyBits, hsigV, dvsSigWordDecoder.decode_enc]
  simp [ofBits_bits, show ofBits [] = 0 from rfl, p]

/-- Negative witness (growing-order `(p_n, k_n)` counterexample): for ANY schedule `k : ℕ → ℕ`
with `0 < k n < (bertrandPrime n).val` (non-vacuous since `1 < (bertrandPrime n).val`),
`scaledPrimeForger` recovers `(p_n, k_n)` from `DVSPublicKey.descWord` and breaks
`ROMSignature.EUFCMA` on `scaledPrimeFields` with no `ComputableInPolyTime` hypothesis. -/
example (k : ℕ → ℕ) (hk : ∀ n, 0 < k n ∧ k n < (bertrandPrime n).val) :
    let desc : ℕ → ScaledPrimeDesc := fun n =>
      ⟨((bertrandPrime n).val, k n), (bertrandPrime n).property, (hk n).1, (hk n).2⟩
    (∀ n, 0 < 1 ∧ 1 < (bertrandPrime n).val) ∧
    ¬ ROMSignature.EUFCMA (fun n => encBitString (n + 2))
      (fun n => scaledPrimeFields.dvsNativeROMScheme n (desc n) (n + 2)) := by
  refine ⟨fun n => ⟨Nat.zero_lt_one, (bertrandPrime n).property.one_lt⟩, fun hsec => ?_⟩
  let desc : ℕ → ScaledPrimeDesc := fun n =>
    ⟨((bertrandPrime n).val, k n), (bertrandPrime n).property, (hk n).1, (hk n).2⟩
  refine not_negligible_of_eventually_ge (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
    (hsec.negligible (scaledPrimeForger fun n => n + 2)
      (isOraclePPT_scaledPrimeForger (by fun_prop)))
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hclose : CloseTo
      (wordEufCmaGame (encBitString (n + 2))
        (scaledPrimeFields.dvsEncodedROMScheme (desc n) (n + 2)
          (scaledPrimeFields.dvsIdealKeyGen (desc n))
          (scaledPrimeFields.dvsSampledRand n (desc n)))
        (scaledPrimeForger (fun n => n + 2) n))
      (wordEufCmaGame (encBitString (n + 2))
        (scaledPrimeFields.dvsNativeROMScheme n (desc n) (n + 2))
        (scaledPrimeForger (fun n => n + 2) n))
      (2 / 2 ^ n : ℝ≥0) := by
    rw [wordEufCmaGame_eq_handler_bind, wordEufCmaGame_eq_handler_bind,
      DecodablePrimeOrderGroupFamily.dvsNativeROMScheme]
    exact (scaledPrimeFields.closeTo_dvsNativeKeyGen n (desc n)).bind_left _
  have hprob := hclose {true}
  rw [wordEufCmaGame_scaledPrimeForger_ideal (desc n) (fun n => n + 2) n,
    PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton, PMF.pure_apply] at hprob
  ennreal_to_nnreal at hprob
  have hge : 1 - 2 / 2 ^ n ≤ Game.succProbability (wordEufCmaGame (encBitString (n + 2))
      (scaledPrimeFields.dvsNativeROMScheme n (desc n) (n + 2))
      (scaledPrimeForger (fun n => n + 2) n)) := by
    simpa [Game.succProbability] using tsub_le_iff_right.mpr hprob
  refine le_trans ?_ hge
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

/-! ### Subgroup, canonical scalar, wire-framing, and `descWord` regression tests -/

/-- Concrete valid Schnorr group parameter bundle `(p, q, g) = (23, 11, 2)`. -/
private def schnorrDesc23 : schnorrGroups.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

/-- Concrete valid Schnorr group parameter bundle `(p, q, g) = (7, 3, 2)`. -/
private def schnorrDesc7 : schnorrGroups.Desc where
  modulus := 7
  order := 3
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

/-- Shift `c1Word` by `+ F.order d` in a `DVSSigWord`, producing an unreduced scalar word with
identical residue modulo `F.order d`. -/
private def malleateDVSSigShift (F : PrimeOrderGroupFamily) (d : F.Desc) (sigWord : List Bool) :
    List Bool :=
  let sw := dvsSigWordDecoder.decode sigWord
  encDVSSigWord ⟨(ofBits sw.c1Word + F.order d).bits, sw.s1Word, sw.c2Word, sw.s2Word⟩

/-- Append a trailing `false` bit to `c1Word` in a `DVSSigWord`, preserving `ofBits` while breaking
canonical `.bits` encoding. -/
private def malleateDVSSigPad (sigWord : List Bool) : List Bool :=
  let sw := dvsSigWordDecoder.decode sigWord
  encDVSSigWord ⟨sw.c1Word ++ [false], sw.s1Word, sw.c2Word, sw.s2Word⟩

/-- Positive completeness on `schnorrDecodableGroups`: both `dvsNativeROMScheme` and
`dvsROMSimSign` pass hardened `dvsROMVerify`, and concrete `(23, 11, 2)` public keys and signatures
pass `dvsPublicKeyValid` and `dvsSigWordValid` while rejecting concrete twist `(23 - 1).bits`,
zero-residue `[]`, unframed bitstrings, and cross-group `descWord`. -/
example (n w : ℕ) (d : schnorrGroups.Desc) (pkS : schnorrGroups.Carrier d)
    (skV : ZMod (schnorrGroups.order d)) (msg : List Bool)
    (cache : List (List Bool × BitString w)) :
    (schnorrDecodableGroups.dvsNativeROMScheme n d w).Correct ∧
    (ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (oracle (BitString w) q.2 st).map (Prod.map List.ofFn id))
      (do
        let sig ← schnorrGroups.dvsROMSimSign n d w (schnorrGroups.encScalar d skV)
          (encDVSPublicKey ⟨schnorrGroups.encDesc d, schnorrGroups.encode d pkS,
            schnorrGroups.encode d (skV • schnorrGroups.generator d)⟩) msg
        schnorrDecodableGroups.dvsROMVerify d w
          (encDVSPublicKey ⟨schnorrGroups.encDesc d, schnorrGroups.encode d pkS,
            schnorrGroups.encode d (skV • schnorrGroups.generator d)⟩) msg sig)
      cache).bind (fun res => PMF.pure res.1) true = 1 ∧
    schnorrDecodableGroups.dvsPublicKeyValid schnorrDesc23
      (encDVSPublicKey ⟨schnorrGroups.encDesc schnorrDesc23, [false, true], [false, false, true]⟩) =
      true ∧
    schnorrGroups.dvsSigWordValid schnorrDesc23
      (encDVSSigWord ⟨[true], [false, true], [true, true], []⟩) = true ∧
    schnorrDecodableGroups.dvsPublicKeyValid schnorrDesc23
      (encDVSPublicKey ⟨schnorrGroups.encDesc schnorrDesc23, [false, true], []⟩) = false ∧
    schnorrDecodableGroups.dvsPublicKeyValid schnorrDesc23
      (encDVSPublicKey ⟨schnorrGroups.encDesc schnorrDesc23, [false, true], (22 : ℕ).bits⟩) =
      false ∧
    schnorrDecodableGroups.dvsPublicKeyValid schnorrDesc23
      (encDVSPublicKey
        ⟨schnorrGroups.encDesc schnorrDesc7, [false, true], [false, false, true]⟩) = false ∧
    schnorrDecodableGroups.dvsPublicKeyValid schnorrDesc23 [] = false ∧
    schnorrGroups.dvsSigWordValid schnorrDesc23 [] = false := by
  have hdescNe :
      (schnorrGroups.encDesc schnorrDesc7 == schnorrGroups.encDesc schnorrDesc23) = false :=
    beq_false_of_ne (schnorrGroups.encDesc.injective.ne fun h => by
      have := congrArg SchnorrGroup.Desc.modulus h
      simp [schnorrDesc7, schnorrDesc23] at this)
  have hpkNil : (encDVSPublicKey (dvsPKDecoder.decode []) == []) = false :=
    beq_false_of_ne fun h => by
      have := congrArg List.length h
      simp [encDVSPublicKey_apply, encProd, length_delimit] at this
  have hsigNil : (encDVSSigWord (dvsSigWordDecoder.decode []) == []) = false :=
    beq_false_of_ne fun h => by
      have := congrArg List.length h
      simp [encDVSSigWord_apply, encProd, length_delimit] at this
  have henc : schnorrDecodableGroups.encDesc schnorrDesc23 =
      schnorrGroups.encDesc schnorrDesc23 := rfl
  refine ⟨schnorrDecodableGroups.dvsNativeROMScheme_correct n d w,
    schnorrDecodableGroups.dvsROMSimSign_correct n d w pkS skV msg cache,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [schnorrDecodableGroups.dvsPublicKeyValid_encDVSPublicKey schnorrDesc23 _, henc]
    simp only [beq_self_eq_true, Bool.true_and,
      schnorrDecodableGroups_isElem, SchnorrGroup.isElem, encNat_apply]
    decide
  · rw [schnorrGroups.dvsSigWordValid_encDVSSigWord]
    have hord : schnorrGroups.order schnorrDesc23 = 11 := rfl
    rw [hord]
    decide
  · rw [schnorrDecodableGroups.dvsPublicKeyValid_encDVSPublicKey schnorrDesc23 _]
    simp only [schnorrDecodableGroups_isElem, SchnorrGroup.isElem, encNat_apply]
    decide
  · rw [schnorrDecodableGroups.dvsPublicKeyValid_encDVSPublicKey schnorrDesc23 _]
    simp only [schnorrDecodableGroups_isElem, SchnorrGroup.isElem, encNat_apply, ofBits_bits]
    decide
  · rw [schnorrDecodableGroups.dvsPublicKeyValid_encDVSPublicKey schnorrDesc23 _, henc]
    simp [hdescNe]
  · dsimp only [DecodablePrimeOrderGroupFamily.dvsPublicKeyValid]
    rw [hpkNil]
    rfl
  · dsimp only [PrimeOrderGroupFamily.dvsSigWordValid]
    rw [hsigNil]
    rfl

private theorem dvsROMVerify_eq_pure_false_of_pkInvalid {F : DecodablePrimeOrderGroupFamily}
    {d : F.Desc} {w : ℕ} {pkWord : List Bool} (msg sigWord : List Bool)
    (h : F.dvsPublicKeyValid d pkWord = false) :
    F.dvsROMVerify d w pkWord msg sigWord = pure false := by
  dsimp only [DecodablePrimeOrderGroupFamily.dvsROMVerify]
  rw [h]
  rfl

private theorem dvsROMVerify_eq_pure_false_of_sigInvalid {F : DecodablePrimeOrderGroupFamily}
    {d : F.Desc} {w : ℕ} (pkWord msg : List Bool) {sigWord : List Bool}
    (h : F.dvsSigWordValid d sigWord = false) :
    F.dvsROMVerify d w pkWord msg sigWord = pure false := by
  dsimp only [DecodablePrimeOrderGroupFamily.dvsROMVerify]
  rw [h]
  simp

/-- Negative regression (SUF-CMA scalar shifting and zero-padding malleability rejected across every
`DecodablePrimeOrderGroupFamily`): shifting any of `c1Word`, `s1Word`, `c2Word`, or `s2Word` by
`+ F.order d`, or padding `c1Word` or `s2Word` with a trailing `false` bit, is rejected
(`pure false`) by `dvsROMVerify` without querying the random oracle, including on every honest
`dvsNativeROMScheme` signature. -/
example (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (w : ℕ)
    (pkWord msg sigWord : List Bool) (sw : DVSSigWord) :
    F.dvsROMVerify d w pkWord msg (malleateDVSSigShift F.toPrimeOrderGroupFamily d sigWord) =
      pure false ∧
    F.dvsROMVerify d w pkWord msg (malleateDVSSigPad sigWord) = pure false ∧
    F.dvsSigWordValid d
      (encDVSSigWord ⟨sw.c1Word, (ofBits sw.s1Word + F.order d).bits, sw.c2Word, sw.s2Word⟩) =
      false ∧
    F.dvsSigWordValid d
      (encDVSSigWord ⟨sw.c1Word, sw.s1Word, (ofBits sw.c2Word + F.order d).bits, sw.s2Word⟩) =
      false ∧
    F.dvsSigWordValid d
      (encDVSSigWord ⟨sw.c1Word, sw.s1Word, sw.c2Word, (ofBits sw.s2Word + F.order d).bits⟩) =
      false ∧
    F.dvsSigWordValid d (encDVSSigWord sw ++ [false]) = false ∧
    (∀ {pkW skW : List Bool},
      (pkW, skW) ∈ (ProbComp.eval (F.dvsNativeKeyGen n d)).support →
      ∀ (rand : Rand (F.order d)) (cache : List (List Bool × BitString w))
        {sig₁ : List Bool} {st₁ : List (List Bool × BitString w)},
      (sig₁, st₁) ∈ ((OracleComp.interpret (oracle (BitString w))
        ((F.dvsNativeROMScheme n d w).sign skW msg rand)).run cache).support →
      ((OracleComp.interpret (oracle (BitString w))
        ((F.dvsNativeROMScheme n d w).verify pkW msg
          (malleateDVSSigShift F.toPrimeOrderGroupFamily d sig₁))).run st₁).map Prod.fst =
        PMF.pure false) := by
  have hnotLt (a : ℕ) : ¬ (a + F.order d < F.order d) := by omega
  have hpadNe (x : List Bool) : ((ofBits (x ++ [false])).bits == x ++ [false]) = false := by
    refine beq_false_of_ne fun h => ?_
    have hsub : (ofBits (x ++ [false])).bits = (ofBits x).bits := by simp [bits_ofBits]
    have hle : ((ofBits x).bits).length ≤ x.length := length_encNat_ofBits_le x
    rw [← hsub, h] at hle
    simp at hle
  have htail : F.dvsSigWordValid d (encDVSSigWord sw ++ [false]) = false := by
    have heq : encDVSSigWord sw ++ [false] =
        encDVSSigWord ⟨sw.c1Word, sw.s1Word, sw.c2Word, sw.s2Word ++ [false]⟩ := by
      simp [encDVSSigWord_apply, encProd, List.append_assoc]
    rw [heq, dvsSigWordValid_encDVSSigWord]
    simp [hpadNe]
  have hsh (s : List Bool) :
      F.dvsSigWordValid d (malleateDVSSigShift F.toPrimeOrderGroupFamily d s) = false := by
    rw [malleateDVSSigShift, dvsSigWordValid_encDVSSigWord]
    simp [ofBits_bits, hnotLt]
  have hpad (s : List Bool) : F.dvsSigWordValid d (malleateDVSSigPad s) = false := by
    rw [malleateDVSSigPad, dvsSigWordValid_encDVSSigWord]
    simp [hpadNe]
  refine ⟨dvsROMVerify_eq_pure_false_of_sigInvalid pkWord msg (hsh sigWord),
    dvsROMVerify_eq_pure_false_of_sigInvalid pkWord msg (hpad sigWord), ?_, ?_, ?_, htail, ?_⟩
  · rw [dvsSigWordValid_encDVSSigWord]
    simp [ofBits_bits, hnotLt]
  · rw [dvsSigWordValid_encDVSSigWord]
    simp [ofBits_bits, hnotLt]
  · rw [dvsSigWordValid_encDVSSigWord]
    simp [ofBits_bits, hnotLt]
  · intro pkW skW _ rand cache sig₁ st₁ _
    dsimp only [DecodablePrimeOrderGroupFamily.dvsNativeROMScheme,
      DecodablePrimeOrderGroupFamily.dvsEncodedROMScheme,
      DecodablePrimeOrderGroupFamily.dvsVerifyIdeal]
    rw [hsh]
    simp

/-- Negative regression (wire-framing rejection across every `DecodablePrimeOrderGroupFamily`):
every unframed `rawPk` outside `Set.range encDVSPublicKey` and every unframed `rawSig` outside
`Set.range encDVSSigWord` (including truncated words `[true]` and `[true, false]`) is rejected
(`pure false`) by `dvsROMVerify` before querying the random oracle. -/
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    (pkWord msg sigWord rawPk rawSig : List Bool)
    (hrawPk : ∀ pk, encDVSPublicKey pk ≠ rawPk)
    (hrawSig : ∀ s, encDVSSigWord s ≠ rawSig) :
    F.dvsROMVerify d w rawPk msg sigWord = pure false ∧
    F.dvsROMVerify d w pkWord msg rawSig = pure false ∧
    F.dvsROMVerify d w [true] msg sigWord = pure false ∧
    F.dvsROMVerify d w pkWord msg [true, false] = pure false := by
  have hpkBad : F.dvsPublicKeyValid d rawPk = false := by
    have hne := beq_false_of_ne (hrawPk (dvsPKDecoder.decode rawPk))
    dsimp only [DecodablePrimeOrderGroupFamily.dvsPublicKeyValid]
    rw [hne]
    rfl
  have hsigBad : F.dvsSigWordValid d rawSig = false := by
    have hne := beq_false_of_ne (hrawSig (dvsSigWordDecoder.decode rawSig))
    dsimp only [PrimeOrderGroupFamily.dvsSigWordValid]
    rw [hne]
    rfl
  have hpkShort : F.dvsPublicKeyValid d [true] = false := by
    have hne : (encDVSPublicKey (dvsPKDecoder.decode [true]) == [true]) = false :=
      beq_false_of_ne fun h => by
        have := congrArg List.length h
        simp [encDVSPublicKey_apply, encProd, length_delimit] at this
        omega
    dsimp only [DecodablePrimeOrderGroupFamily.dvsPublicKeyValid]
    rw [hne]
    rfl
  have hsigShort : F.dvsSigWordValid d [true, false] = false := by
    have hne : (encDVSSigWord (dvsSigWordDecoder.decode [true, false]) == [true, false]) = false :=
      beq_false_of_ne fun h => by
        have := congrArg List.length h
        simp [encDVSSigWord_apply, encProd, length_delimit] at this
        omega
    dsimp only [PrimeOrderGroupFamily.dvsSigWordValid]
    rw [hne]
    rfl
  exact ⟨dvsROMVerify_eq_pure_false_of_pkInvalid msg sigWord hpkBad,
    dvsROMVerify_eq_pure_false_of_sigInvalid pkWord msg hsigBad,
    dvsROMVerify_eq_pure_false_of_pkInvalid msg sigWord hpkShort,
    dvsROMVerify_eq_pure_false_of_sigInvalid pkWord msg hsigShort⟩

/-- Negative regression (zero-residue `pkVWord = []` and `pkSWord = []` rejected on every Schnorr
group): `schnorrDecodableGroups.isElem (d, []) = false`, so `dvsROMVerify` rejects both zero-residue
public keys with `pure false` across all messages, signatures, and oracle caches. -/
example (d : schnorrGroups.Desc) (w : ℕ) (pkU : schnorrGroups.Carrier d)
    (msg sigWord : List Bool) :
    schnorrDecodableGroups.isElem (d, []) = false ∧
    schnorrDecodableGroups.dvsROMVerify d w
      (encDVSPublicKey ⟨schnorrGroups.encDesc d, schnorrGroups.encode d pkU, []⟩) msg sigWord =
      pure false ∧
    schnorrDecodableGroups.dvsROMVerify d w
      (encDVSPublicKey ⟨schnorrGroups.encDesc d, [], schnorrGroups.encode d pkU⟩) msg sigWord =
      pure false := by
  have hnot : schnorrDecodableGroups.isElem (d, []) = false := by
    rw [schnorrDecodableGroups_isElem]
    have h0 : ofBits [] = 0 := rfl
    simp [SchnorrGroup.isElem, h0]
  have hpk1 : schnorrDecodableGroups.dvsPublicKeyValid d
      (encDVSPublicKey ⟨schnorrGroups.encDesc d, schnorrGroups.encode d pkU, []⟩) = false := by
    rw [schnorrDecodableGroups.dvsPublicKeyValid_encDVSPublicKey d _]
    simp [hnot]
  have hpk2 : schnorrDecodableGroups.dvsPublicKeyValid d
      (encDVSPublicKey ⟨schnorrGroups.encDesc d, [], schnorrGroups.encode d pkU⟩) = false := by
    rw [schnorrDecodableGroups.dvsPublicKeyValid_encDVSPublicKey d _]
    simp [hnot]
  exact ⟨hnot,
    dvsROMVerify_eq_pure_false_of_pkInvalid msg sigWord hpk1,
    dvsROMVerify_eq_pure_false_of_pkInvalid msg sigWord hpk2⟩

/-- Canonical `< d.modulus` order-2 twist `(d.modulus - 1).bits` fails `isElem` on every
odd-order Schnorr group (`2 < d.order`). -/
private theorem schnorr_twist_isElem_false (d : schnorrGroups.Desc) (hq : 2 < d.order) :
    schnorrDecodableGroups.isElem (d, (d.modulus - 1).bits) = false := by
  have hp2 : 2 < d.modulus := by
    have h1 := d.one_lt_generator
    have h2 := d.generator_lt
    omega
  have hqOdd : d.order % 2 = 1 :=
    (Nat.Prime.eq_two_or_odd d.prime_order).resolve_left (Nat.ne_of_gt hq)
  rw [schnorrDecodableGroups_isElem]
  simp only [SchnorrGroup.isElem, ofBits_bits]
  have : NeZero d.modulus := ⟨by omega⟩
  have hcast :
      (((d.modulus - 1) ^ d.order % d.modulus : ℕ) : ZMod d.modulus) =
        ((d.modulus - 1 : ℕ) : ZMod d.modulus) := by
    simp only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ d.modulus),
      ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [show d.order = 2 * (d.order / 2) + 1 by omega, pow_succ, pow_mul, neg_sq]
    simp
  have hpow := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
    ZMod.val_natCast_of_lt (by omega)] at hpow
  have hne1 : (d.modulus - 1) ^ d.order % d.modulus ≠ 1 := by omega
  simp [hne1]

/-- Negative regression (canonical `< p` order-2 twist `pkVWord = (d.modulus - 1).bits` and
`pkSWord = (d.modulus - 1).bits` rejected on every odd-order Schnorr group `2 < d.order`):
`pkTwist` is a canonical positive reduced residue `< d.modulus` failing `isElem`, and
`dvsROMVerify` rejects it with `pure false` across all messages and signatures. -/
example (d : schnorrGroups.Desc) (hq : 2 < d.order) (w : ℕ) (pkU : schnorrGroups.Carrier d)
    (msg sigWord : List Bool) :
    let pkTwist := (d.modulus - 1).bits
    0 < ofBits pkTwist ∧ ofBits pkTwist < d.modulus ∧ (ofBits pkTwist).bits = pkTwist ∧
    schnorrDecodableGroups.isElem (d, pkTwist) = false ∧
    schnorrDecodableGroups.dvsROMVerify d w
      (encDVSPublicKey ⟨schnorrGroups.encDesc d, schnorrGroups.encode d pkU, pkTwist⟩) msg sigWord =
      pure false ∧
    schnorrDecodableGroups.dvsROMVerify d w
      (encDVSPublicKey ⟨schnorrGroups.encDesc d, pkTwist, schnorrGroups.encode d pkU⟩) msg sigWord =
      pure false := by
  dsimp only
  have hp2 : 2 < d.modulus := by
    have h1 := d.one_lt_generator
    have h2 := d.generator_lt
    omega
  have hnot := schnorr_twist_isElem_false d hq
  have hpk1 : schnorrDecodableGroups.dvsPublicKeyValid d
      (encDVSPublicKey
        ⟨schnorrGroups.encDesc d, schnorrGroups.encode d pkU, (d.modulus - 1).bits⟩) = false := by
    rw [schnorrDecodableGroups.dvsPublicKeyValid_encDVSPublicKey d _]
    simp [hnot]
  have hpk2 : schnorrDecodableGroups.dvsPublicKeyValid d
      (encDVSPublicKey
        ⟨schnorrGroups.encDesc d, (d.modulus - 1).bits, schnorrGroups.encode d pkU⟩) = false := by
    rw [schnorrDecodableGroups.dvsPublicKeyValid_encDVSPublicKey d _]
    simp [hnot]
  have hpos : 0 < ofBits (d.modulus - 1).bits := by
    rw [ofBits_bits]
    omega
  have hlt : ofBits (d.modulus - 1).bits < d.modulus := by
    rw [ofBits_bits]
    omega
  exact ⟨hpos, hlt, congrArg Nat.bits (ofBits_bits _), hnot,
    dvsROMVerify_eq_pure_false_of_pkInvalid msg sigWord hpk1,
    dvsROMVerify_eq_pure_false_of_pkInvalid msg sigWord hpk2⟩

/-- Negative regression (`DVSPublicKey.descWord` binding): mutating `descWord` away from
`F.encDesc d` causes `dvsPublicKeyValid` to return `false` and `dvsROMVerify` to reject with
`pure false` across every `DecodablePrimeOrderGroupFamily`. -/
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    (badDesc pkSWord pkVWord msg sigWord : List Bool) (hbad : badDesc ≠ F.encDesc d) :
    let pkWordBad := encDVSPublicKey ⟨badDesc, pkSWord, pkVWord⟩
    F.dvsPublicKeyValid d pkWordBad = false ∧
    F.dvsROMVerify d w pkWordBad msg sigWord = pure false := by
  dsimp only
  have hbeq : (badDesc == F.encDesc d) = false := beq_false_of_ne hbad
  have hpk : F.dvsPublicKeyValid d (encDVSPublicKey ⟨badDesc, pkSWord, pkVWord⟩) = false := by
    rw [F.dvsPublicKeyValid_encDVSPublicKey]
    simp [hbeq]
  exact ⟨hpk, dvsROMVerify_eq_pure_false_of_pkInvalid msg sigWord hpk⟩

end Computational

end CslibFrontierTests.Crypto.DesignatedVerifierSig

end

section

namespace CslibFrontierTests.Crypto.HessIBS

open Cslib.Crypto.Protocols.HessIBS

/-- Sample nondegenerate `ZMod 7` parameters using multiplication as the bilinear pairing. -/
def hess7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  { p₁ := 3
    g₂ := 5
    pair := LinearMap.mul (ZMod 7) (ZMod 7) }

/-- Degenerate `ZMod 7` parameters with zero pairing breaking left-nondegeneracy. -/
def zeroPair7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  { p₁ := 3
    g₂ := 5
    pair := 0 }

/-- Toy hash function non-constant in both message and commitment. -/
def toyHash (m r : ZMod 7) : ZMod 7 := 2 * m + r + 1

/-- Honest sample signature for `s = 2, qid = 4, m = 3, k = 5`. -/
def sig7 : Signature (ZMod 7) 7 := hess7.sign toyHash 1 3 5

/-- Second-fork signature sharing the commitment of `sig7` with distinct challenge `v = 2`. -/
def sig7Fork : Signature (ZMod 7) 7 := ⟨3, 2⟩

theorem completeness_and_rejections_zmod7 :
    sig7 = ⟨6, 5⟩ ∧
      (∀ m k : ZMod 7, hess7.Verify toyHash (hess7.mpk 2) 4 m (hess7.sign toyHash (2 • 4) m k)) ∧
      ¬ hess7.Verify toyHash (hess7.mpk 2) 4 3 ⟨5, 5⟩ ∧
      ¬ hess7.Verify toyHash (hess7.mpk 2) 4 3 ⟨6, 4⟩ ∧
      ¬ hess7.Verify toyHash (hess7.mpk 2) 4 4 sig7 ∧
      ¬ hess7.Verify toyHash (hess7.mpk 2) 5 3 sig7 ∧
      ¬ hess7.Verify toyHash (hess7.mpk 3) 4 3 sig7 ∧
      ¬ hess7.Verify toyHash (hess7.mpk 2) 4 3 (hess7.sign toyHash 3 3 5) := by
  decide

theorem fork_and_nonce_reuse_recovery_zmod7 :
    (hess7.pair sig7.u hess7.g₂ - sig7.v • hess7.pair 4 (hess7.mpk 2) =
        hess7.pair sig7Fork.u hess7.g₂ - sig7Fork.v • hess7.pair 4 (hess7.mpk 2)) ∧
      sig7.v ≠ sig7Fork.v ∧
      extractKey sig7 sig7Fork = (2 : ZMod 7) • 4 ∧
      sig7.v ≠ (hess7.sign toyHash 1 4 5).v ∧
      extractKey sig7 (hess7.sign toyHash 1 4 5) = 1 := by
  decide +kernel

theorem zeroPairing_degenerate_boundary :
    (∀ x : ZMod 7, hess7.pair x hess7.g₂ = 0 → x = 0) ∧
      zeroPair7.pair 1 zeroPair7.g₂ = 0 ∧
      zeroPair7.Verify toyHash (zeroPair7.mpk 2) 4 3 ⟨0, toyHash 3 0⟩ ∧
      zeroPair7.Verify toyHash (zeroPair7.mpk 2) 4 3 ⟨6, toyHash 3 0⟩ := by
  decide

end CslibFrontierTests.Crypto.HessIBS

end

section

namespace CslibFrontierTests.Crypto.LinkableRingSig

open Cslib.Crypto.Protocols.LinkableRingSig

/-- A linear test hash `2 * L + 3 * R + I + m + 1` that ignores the ring. -/
def hash {q : ℕ} (_ring : Fin 3 → ZMod q) (I m L R : ZMod q) : ZMod q :=
  2 * L + 3 * R + I + m + 1

/-- Secret keys `2, 4, 5` over `ZMod 7`. -/
def sk7 : Fin 3 → ZMod 7
  | 0 => 2
  | 1 => 4
  | 2 => 5

/-- The ring `sk7 i • 1` over `ZMod 7`. -/
def ring7 : Fin 3 → ZMod 7
  | 0 => 2
  | 1 => 4
  | 2 => 5

/-- A second ring over `ZMod 7` containing the key `4` at position `2`. -/
def ring7' : Fin 3 → ZMod 7
  | 0 => 6
  | 1 => 1
  | 2 => 4

/-- Responses at the non-signer positions. -/
def resp7 : Fin 3 → ZMod 7
  | 0 => 3
  | 1 => 6
  | 2 => 1

/-- The honest signature of position `1` (key `4`) over `ZMod 7` with nonce `2` on message `5`. -/
def sig7 : Signature (ZMod 7) 7 3 :=
  sign (1 : ZMod 7) 3 hash ring7 5 1 4 2 resp7

/-- Completeness over `ZMod 7` for every signer position and every nonce, with the key image
`sk • h`. -/
theorem completeness_decide :
    (∀ π : Fin 3, ∀ u : ZMod 7,
      verify (1 : ZMod 7) 3 hash ring7 5 (sign (1 : ZMod 7) 3 hash ring7 5 π (sk7 π) u resp7)) ∧
    sig7.keyImage = 5 := by
  decide

/-- Linking: the key `4` signs on two rings at different positions with different nonces and
messages, and the signatures link; signatures by the keys `4` and `2` do not link. -/
theorem link_decide :
    link sig7 (sign (1 : ZMod 7) 3 hash ring7' 0 2 4 6 (fun _ => 0)) ∧
    verify (1 : ZMod 7) 3 hash ring7' 0 (sign (1 : ZMod 7) 3 hash ring7' 0 2 4 6 (fun _ => 0)) ∧
    ¬ link sig7 (sign (1 : ZMod 7) 3 hash ring7 5 0 2 2 resp7) := by
  decide

/-- Tampering with the key image or with one response makes `sig7` fail verification. -/
theorem tamper_decide :
    verify (1 : ZMod 7) 3 hash ring7 5 sig7 ∧
    ¬ verify (1 : ZMod 7) 3 hash ring7 5 ⟨sig7.keyImage + 1, sig7.c0, sig7.resp⟩ ∧
    ¬ verify (1 : ZMod 7) 3 hash ring7 5
      ⟨sig7.keyImage, sig7.c0, Function.update sig7.resp 0 (sig7.resp 0 + 1)⟩ := by
  decide

/-- Boundary: with `h = 0`, the distinct keys `4` and `2` give linked signatures. -/
theorem boundaries_decide :
    link (sign (1 : ZMod 7) 0 hash ring7 5 1 4 2 resp7)
      (sign (1 : ZMod 7) 0 hash ring7 5 0 2 3 resp7) := by
  decide

end CslibFrontierTests.Crypto.LinkableRingSig

end

section

namespace CslibFrontierTests.Crypto.Protocols.DLEQVRF

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.DLEQVRF
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open scoped ENNReal NNReal


/-- Concrete `ZMod 7` and `ZMod 11` prover-verifier completeness equations, absence of any witness
for a tampered output `γ' ≠ sk • u`, and bijectivity of `c ↦ c • 3` over `ZMod 7`. -/
theorem zmod7_and_zmod11_dleq_equations_and_soundness_decide :
    let ι7 := (Equiv.refl (ZMod 7)).toEmbedding
    let ι11 := (Equiv.refl (ZMod 11)).toEmbedding
    (chaumPedersen ι7 (3 : ZMod 7)).Accepts
        ((4 : ZMod 7), (5 : ZMod 7) • (3 : ZMod 7), (5 : ZMod 7) • (4 : ZMod 7))
        ((4 : ZMod 7) • (3 : ZMod 7), (4 : ZMod 7) • (4 : ZMod 7)) 2
        ((4 : ZMod 7) + (2 : ZMod 7) • (5 : ZMod 7)) ∧
      ¬ (∃ α : ZMod 7, α • (3 : ZMod 7) = (5 : ZMod 7) • (3 : ZMod 7) ∧ α • (4 : ZMod 7) = 2) ∧
      (chaumPedersen ι11 (2 : ZMod 11)).Accepts
        ((5 : ZMod 11), (7 : ZMod 11) • (2 : ZMod 11), (7 : ZMod 11) • (5 : ZMod 11))
        ((6 : ZMod 11) • (2 : ZMod 11), (6 : ZMod 11) • (5 : ZMod 11)) 4
        ((6 : ZMod 11) + (4 : ZMod 11) • (7 : ZMod 11)) ∧
      ¬ (∃ α : ZMod 11,
        α • (2 : ZMod 11) = (7 : ZMod 11) • (2 : ZMod 11) ∧ α • (5 : ZMod 11) = 3) ∧
      Function.Bijective (fun c : ZMod 7 => c • (3 : ZMod 7)) := by
  exact ⟨by decide, by decide, by decide, by decide,
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => by
        revert a b h
        decide, rfl⟩⟩

/-- Negative `g = 0` boundary over `ZMod 7`: at `g = 0, u = 0`, commitment unpredictability fails
(`1` mass at `(0, 0) > 7⁻¹`), and even at `u = 4 ≠ 0`, `g = 0` lets distinct outputs `0` and `2`
both allow valid Chaum–Pedersen forks. -/
theorem negative_g_zero_breaks_unpredictability_and_uniqueness :
    ((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).commit (5 : ZMod 7)
        (0, 0, 0)).map Prod.fst (0, 0) = 1 ∧
      ¬ ((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).UnpredictableCommitments
        (fun β (u, v, w) => β • (0 : ZMod 7) = v ∧ β • u = w) (7 : ℝ≥0)⁻¹) ∧
      (((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).Accepts
          (4, 0, 0) (0, 0) 0 0 ∧
        (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).Accepts
          (4, 0, 0) (0, 0) 1 0) ∧
       ((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).Accepts
          (4, 0, 2) (0, 0) 0 0 ∧
        (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).Accepts
          (4, 0, 2) (0, 0) 1 4)) := by
  have hmass :
      ((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).commit (5 : ZMod 7)
        (0, 0, 0)).map Prod.fst (0, 0) = 1 := by
    simpa [chaumPedersen, linear, PMF.map_comp, Function.comp_def,
      PMF.uniformOfFintype_apply] using ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  refine ⟨hmass, fun hunpred => ?_, by decide⟩
  have hle := hunpred (5 : ZMod 7) (0, 0, 0) ⟨rfl, rfl⟩ (0, 0)
  rw [hmass] at hle
  norm_num at hle

/-- Concrete 1-hash-query `ZMod 7` prover used to instantiate
`dleqVRF_honestKey_wrongOutput_soundness_rom_le`. -/
noncomputable def zmod7WrongOutputProver :
    NIZKProver (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) where
  Coins := Unit
  coins := PMF.pure ()
  prove y _ := do
    let c ← OracleComp.query
      (spec := NIZKHashSpec (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7)) (y, (0, 0))
    return ((0, 0), c)

/-- Concrete instantiation of `dleqVRF_honestKey_wrongOutput_soundness_rom_le` over `ZMod 7`
(`g = 3`, `sk = 5`, `u = 4`, wrong output `γ = 2 ≠ 5 • 4`, `Qro = 1`): success probability is at
most `2 / 7`. -/
theorem zmod7_honestKey_wrongOutput_soundness_bound :
    (Game.succProbability
      (fiatShamirNIZKPokGame
        (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7))
        zmod7WrongOutputProver (4, (5 : ZMod 7) • (3 : ZMod 7), 2)) : ℝ) ≤ 2 / 7 := by
  have hg : (3 : ZMod 7) ≠ 0 := by decide
  have hγ : (2 : ZMod 7) ≠ (5 : ZMod 7) • (4 : ZMod 7) := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := dleqVRF_honestKey_wrongOutput_soundness_rom_le (q := 7)
    (ι := (Equiv.refl (ZMod 7)).toEmbedding) (g := (3 : ZMod 7))
    hg (5 : ZMod 7) (4 : ZMod 7) (2 : ZMod 7) hγ
    zmod7WrongOutputProver (Qro := 1) (fun _ => .liftBind _ _ 0 fun _ => .pure _ 0)
  norm_num [ZMod.card] at h
  exact h

/-- Concrete adaptive `(Qp = 1, Qro = 1)` `ZMod 7` prover querying one honest proof on `u' = 1`
and one random-oracle hash before outputting a candidate proof for the wrong output `γ* = 2` on
`u* = 4`. -/
noncomputable def zmod7AdaptiveWrongOutputProver :
    NIZKSimProver (ZMod 7) (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) where
  Coins := Unit
  coins := PMF.pure ()
  prove _ := do
    let _ ← OracleComp.query
      (spec := NIZKDistinguisherSpec (ZMod 7) (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7)
        (ZMod 7) (ZMod 7))
      (.inl (5, (1, (5 : ZMod 7) • (3 : ZMod 7), (5 : ZMod 7) • (1 : ZMod 7))))
    let c ← OracleComp.query
      (spec := NIZKDistinguisherSpec (ZMod 7) (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7)
        (ZMod 7) (ZMod 7))
      (.inr ((4, (5 : ZMod 7) • (3 : ZMod 7), 2), (0, 0)))
    return ((4, (5 : ZMod 7) • (3 : ZMod 7), 2), ((0, 0), c))

/-- Concrete instantiation of `dleqVRF_adaptive_honestKey_wrongOutput_soundness_rom_le` over
`ZMod 7` (`g = 3`, `sk = 5`, `Qp = 1`, `Qro = 1`): success probability on wrong outputs is at most
`4 / 7`. -/
theorem zmod7_adaptive_honestKey_wrongOutput_soundness_bound :
    (Game.succProbability
      (fiatShamirNIZKRealExtGameOn
        (fun (u, v, w) => decide (v = (5 : ZMod 7) • (3 : ZMod 7) ∧ w ≠ (5 : ZMod 7) • u))
        (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7))
        (fun α (u, v, w) => decide (α • (3 : ZMod 7) = v ∧ α • u = w))
        zmod7AdaptiveWrongOutputProver) : ℝ) ≤ 4 / 7 := by
  have hg : (3 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcall : zmod7AdaptiveWrongOutputProver.CallBounded 1 1 := fun _ =>
    ⟨.liftBind _ _ 0 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0,
     .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0⟩
  have h := dleqVRF_adaptive_honestKey_wrongOutput_soundness_rom_le (q := 7)
    (ι := (Equiv.refl (ZMod 7)).toEmbedding) (g := (3 : ZMod 7))
    hg (5 : ZMod 7) hcall
  norm_num [ZMod.card] at h
  exact h

/-- Non-vacuous input-reading, oracle-querying word distinguisher: queries the random oracle on
the received challenge word, reads `n` bits, and returns whether the reply is empty. -/
def dleqWordQueryDistinguisher : OracleDistinguisher := fun n challenge => do
  let reply ← List.take n <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), challenge)
  return decide (reply = [])

/-- `dleqWordQueryDistinguisher` is uniform strict oracle-PPT, certifying non-vacuity of the
adversary class in `dleqVRFWord_singleChallenge_pseudorandom_of_ddh` and `isPPT_dleqVRFToDDH`. -/
theorem isOraclePPT_dleqWordQueryDistinguisher :
    IsOraclePPT Turing.MultiTapeTM.encBool dleqWordQueryDistinguisher := by
  realize_ppt [dleqWordQueryDistinguisher]

/-- Non-vacuous instantiation of `isPPT_dleqVRFToDDH` and
`dleqVRFWord_singleChallenge_pseudorandom_of_ddh` on `dleqWordQueryDistinguisher` with
`chalLen = id`. -/
theorem dleqVRFToDDH_queryDistinguisher_ppt_and_negligible
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (hDDH : F.DDH setup) :
    (dleqVRFToDDH F id dleqWordQueryDistinguisher).IsPPT ∧
      Negligible (fun n => Game.advantage
        (dleqVRFRealWordGame F setup id dleqWordQueryDistinguisher n)
        (dleqVRFRandomWordGame F setup id dleqWordQueryDistinguisher n)) :=
  ⟨isPPT_dleqVRFToDDH Turing.MultiTapeTM.ComputableInPolyTime.id'
      isOraclePPT_dleqWordQueryDistinguisher,
   dleqVRFWord_singleChallenge_pseudorandom_of_ddh hDDH
      Turing.MultiTapeTM.ComputableInPolyTime.id' _ isOraclePPT_dleqWordQueryDistinguisher⟩

/-- Negative boundary checks for `dleqVRFVerify`: an out-of-range response `response = F.order d`
is rejected, and tampering a valid Chaum–Pedersen response `z` to `(z + 1) % F.order d` under a
programmed challenge `cWord` (`cWord.length ≤ chalLen n`) fails because `F.generator d ≠ 0`. -/
theorem dleqVRFVerify_rejects_outOfRange_and_tampered_response
    (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (pk u γ : F.Carrier d) (cWord : List Bool) (hc : cWord.length ≤ chalLen n) (z : ℕ)
    (cache : List (List Bool × List Bool)) :
    let q := F.order d
    let c : ZMod q := Turing.MultiTapeTM.ofBits cWord
    let pkWord := F.encode d pk
    let inputWord := F.encode d u
    let outputWord := F.encode d γ
    let commitBase := F.encode d ((z : ZMod q) • F.generator d - c • pk)
    let commitInput := F.encode d ((z : ZMod q) • u - c • γ)
    let query := encDLEQHashQuery F
      { groupParameters := d, input := inputWord, publicKey := pkWord, output := outputWord,
        commitBase, commitInput }
    (ProbComp.eval (Prod.fst <$>
      ((dleqVRFVerify F chalLen n d pkWord inputWord outputWord
        { commitBase, commitInput, response := q }).runState
        (dleqWordRO (chalLen n))).run ((query, cWord) :: cache)) = PMF.pure false) ∧
    (ProbComp.eval (Prod.fst <$>
      ((dleqVRFVerify F chalLen n d pkWord inputWord outputWord
        { commitBase, commitInput, response := (z + 1) % q }).runState
        (dleqWordRO (chalLen n))).run ((query, cWord) :: cache)) = PMF.pure false) := by
  have hrun : ∀ resp : ℕ,
      let q := F.order d
      let c : ZMod q := Turing.MultiTapeTM.ofBits cWord
      let pkWord := F.encode d pk
      let inputWord := F.encode d u
      let outputWord := F.encode d γ
      let commitBase := F.encode d ((z : ZMod q) • F.generator d - c • pk)
      let commitInput := F.encode d ((z : ZMod q) • u - c • γ)
      let query := encDLEQHashQuery F
        { groupParameters := d, input := inputWord, publicKey := pkWord, output := outputWord,
          commitBase, commitInput }
      ProbComp.eval (Prod.fst <$>
        ((dleqVRFVerify F chalLen n d pkWord inputWord outputWord
          { commitBase, commitInput, response := resp }).runState
          (dleqWordRO (chalLen n))).run ((query, cWord) :: cache)) =
        PMF.pure (decide (resp < q) &&
          decide (F.encode d ((resp : ZMod q) • F.generator d) =
            F.encode d ((z : ZMod q) • F.generator d)) &&
          decide (F.encode d ((resp : ZMod q) • u) = F.encode d ((z : ZMod q) • u))) := by
    intro resp
    have hro : ∀ q, (dleqWordRO (chalLen n) ((), q)).run ((q, cWord) :: cache) =
        pure (cWord, (q, cWord) :: cache) := fun q => by
      change Cslib.memoize (fun _ => BitString.sampleList (chalLen n)) q ((q, cWord) :: cache) = _
      rw [Cslib.memoize_of_some _ _ _ cWord (by simp [List.lookup])]
    simp only [dleqVRFVerify, ProbOracleComp.runState_bind, ProbOracleComp.runState_map,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_map, StateT.run_pure, hro, map_pure, pure_bind, List.take_of_length_le hc,
      F.smul_encode, F.add_encode, sub_add_cancel, ProbComp.eval_pure]
  constructor
  · rw [hrun]
    simp only [lt_self_iff_false, decide_false, Bool.false_and]
  · rw [hrun]
    have hne : F.encode d (((z : ZMod (F.order d)) + 1) • F.generator d) ≠
        F.encode d ((z : ZMod (F.order d)) • F.generator d) := by
      intro heq
      have hg := F.encode_injective d heq
      rw [add_smul, one_smul] at hg
      exact F.generator_ne_zero d (add_eq_left.mp hg)
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, hne, decide_false,
      Bool.and_false, Bool.false_and]

example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {εDDH : ℕ → Cslib.Probability.ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hneg : ∀ B : Cslib.Probability.ControlTime.ControlProfile,
      Cslib.PolynomiallyBounded B.profile → Negligible fun n => εDDH n B) :
    (∃ B : Cslib.Probability.ControlTime.ControlProfile,
      Cslib.PolynomiallyBounded B.profile ∧ ∀ n : ℕ,
        Game.advantage (dleqVRFRealWordGame F setup id dleqWordQueryDistinguisher n)
          (dleqVRFRandomWordGame F setup id dleqWordQueryDistinguisher n) ≤
          εDDH n B + 7 / (2 : ℝ≥0) ^ n) ∧
      Game.Indistinguishable (dleqVRFRealWordGame F setup id)
        (dleqVRFRandomWordGame F setup id) (IsOraclePPT Turing.MultiTapeTM.encBool) :=
  ⟨exists_dleqVRFRealWordGame_concrete_le_ddh F setup hDDH
      Turing.MultiTapeTM.ComputableInPolyTime.id' isOraclePPT_dleqWordQueryDistinguisher,
   dleqVRFWord_singleChallenge_pseudorandom_of_ddhControlWithin hDDH hneg
      Turing.MultiTapeTM.ComputableInPolyTime.id'⟩

example :
    let F := CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
    let d : ℕ → F.Desc := fun _ => ⟨7, by decide⟩
    IsOraclePPT Turing.MultiTapeTM.encBool (dleqZeroOutputWordDistinguisher F d) ∧
      (∀ challengeWord,
        (dleqZeroOutputWordDistinguisher F d 5 challengeWord).IsQueryBounded 0) ∧
      ((7 - 1 : ℕ) : ℝ≥0) / (7 : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ 5 ≤
        Game.advantage
          (dleqVRFRealWordGame F (fun m => PMF.pure (d m)) id
            (dleqZeroOutputWordDistinguisher F d) 5)
          (dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) id
            (dleqZeroOutputWordDistinguisher F d) 5) ∧
      ¬ Game.IndistinguishableWithin
          (dleqVRFRealWordGame F (fun m => PMF.pure (d m)) id)
          (dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) id)
          (fun _ (_ : Unit) A => A = dleqZeroOutputWordDistinguisher F d)
          (fun _ _ => (1 / 64 : ℝ≥0)) ∧
      ¬ Game.Indistinguishable
          (dleqVRFRealWordGame F (fun m => PMF.pure (d m)) id)
          (dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) id)
          (IsOraclePPT Turing.MultiTapeTM.encBool) := by
  let F := CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
  let d : ℕ → F.Desc := fun _ => ⟨7, by decide⟩
  have hd : Turing.MultiTapeTM.ComputableInPolyTime d
      Turing.MultiTapeTM.encUnary F.encDesc :=
    Turing.MultiTapeTM.ComputableInPolyTime.const _
  refine ⟨isOraclePPT_dleqZeroOutputWordDistinguisher F hd,
    fun w => isQueryBounded_dleqZeroOutputWordDistinguisher F d 5 w,
    advantage_dleqZeroOutputWordDistinguisher_ge F d id 5, ?_,
    not_dleqVRFWord_pseudorandom_of_order_le F d id (M := 7)
      (Filter.Frequently.of_forall fun _ => by simp [F, d])⟩
  refine not_dleqVRFWord_indistinguishableWithin_of_zeroOutput F d id (n := 5) (r := ()) rfl ?_
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num)]
  push_cast
  norm_num

example :
    let F := CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
    let d : F.Desc := ⟨7, by decide⟩
    let pk : ZMod 7 := 3
    let u : ZMod 7 := 4
    let γ : ZMod 7 := 2
    ((1 / 8 : ℝ≥0) ≤
      Game.succProbability (ProbComp.eval (Prod.fst <$>
        ((dleqVRFVerify F id 3 d (F.encode d pk) (F.encode d u) (F.encode d γ)
          { commitBase := F.encode d 0, commitInput := F.encode d 0, response := 0 }).runState
          (dleqWordRO 3)).run []))) ∧
      (ProbComp.eval (Prod.fst <$>
        ((dleqVRFVerify F id 0 d (F.encode d pk) (F.encode d u) (F.encode d γ)
          { commitBase := F.encode d 0, commitInput := F.encode d 0, response := 0 }).runState
          (dleqWordRO 0)).run []) = PMF.pure true) := by
  let F := CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
  let d : F.Desc := ⟨7, by decide⟩
  refine ⟨?_, dleqVRFVerify_wrongOutput_chalLen_zero F id 0 rfl d (3 : ZMod 7) 4 2⟩
  rw [← show ((2 : ℝ≥0) ^ 3)⁻¹ = (1 / 8 : ℝ≥0) by norm_num]
  exact inv_two_pow_le_dleqVRFVerify_wrongOutput F id 3 d (3 : ZMod 7) 4 2

example :
    nizkAdaptiveSoundnessError 1 1 7 (7 : ℝ≥0)⁻¹ < 1 ∧
      ¬ nizkAdaptiveSoundnessError 2 2 7 (7 : ℝ≥0)⁻¹ < 1 := by
  unfold nizkAdaptiveSoundnessError nizkZKError
  norm_num

example :
    (Game.IndistinguishableWithin
      (fun (D : ℕ → OracleComp (NIZKDistinguisherSpec
        (ZMod 7) (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7)) Bool) n =>
        fiatShamirNIZKRealGame
          (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7))
          (fun α (u, v, w) => decide (α • (3 : ZMod 7) = v ∧ α • u = w)) (D n))
      (fun D n =>
        fiatShamirNIZKSimGame
          (linearSimulate
            (fun s => (LinearMap.toSpanSingleton (ZMod 7) (ZMod 7) (3 : ZMod 7)).prod
              (LinearMap.toSpanSingleton (ZMod 7) (ZMod 7) s.fst))
            Prod.snd (Equiv.refl (ZMod 7)).toEmbedding)
          (fun α (u, v, w) => decide (α • (3 : ZMod 7) = v ∧ α • u = w)) (D n))
      (WithinNIZKCalls (fun _ => ZMod 7)
        (fun _ => ZMod 7 × ZMod 7 × ZMod 7) (fun _ => ZMod 7 × ZMod 7)
        (fun _ => ZMod 7) (fun _ => ZMod 7))
      (fun _ r => nizkZKError r.1 r.2 (7 : ℝ≥0)⁻¹)) := by
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact dleqVRF_zk_withinCalls (q := fun _ => 7) (ι := fun _ => (Equiv.refl (ZMod 7)).toEmbedding)
    (g := fun _ => (3 : ZMod 7)) (fun _ => smul_left_injective (ZMod 7) h3)

example :
    Game.SuccWithin
      (fun (A : ℕ → NIZKProver (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7))
        n =>
        fiatShamirNIZKPokGame
          (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7)) (A n)
          (4, (5 : ZMod 7) • (3 : ZMod 7), 2))
      (WithinNIZKPlainQueries
        (fun _ => ZMod 7 × ZMod 7 × ZMod 7) (fun _ => ZMod 7 × ZMod 7)
        (fun _ => ZMod 7) (fun _ => ZMod 7) (fun _ => (4, (5 : ZMod 7) • (3 : ZMod 7), 2)))
      (fun _ Qro => ((Qro + 1 : ℕ) : ℝ≥0) / (Fintype.card (ZMod 7) : ℝ≥0)) ∧
    Game.SuccWithin
      (fun (A : ℕ → NIZKSimProver (ZMod 7) (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7)
        (ZMod 7) (ZMod 7)) n =>
        fiatShamirNIZKRealExtGameOn
          (fun (u, v, w) => decide (v = (5 : ZMod 7) • (3 : ZMod 7) ∧ w ≠ (5 : ZMod 7) • u))
          (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7))
          (fun α (u, v, w) => decide (α • (3 : ZMod 7) = v ∧ α • u = w)) (A n))
      (WithinNIZKSimProverCalls
        (fun _ => ZMod 7) (fun _ => ZMod 7 × ZMod 7 × ZMod 7) (fun _ => ZMod 7 × ZMod 7)
        (fun _ => ZMod 7) (fun _ => ZMod 7))
      (fun _ r => nizkAdaptiveSoundnessError
        r.1 r.2 (Fintype.card (ZMod 7)) (7 : ℝ≥0)⁻¹) := by
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have hγ : (2 : ZMod 7) ≠ (5 : ZMod 7) • (4 : ZMod 7) := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨dleqVRF_honestKey_wrongOutput_soundness_withinQueries
      (q := fun _ => 7) (ι := fun _ => (Equiv.refl (ZMod 7)).toEmbedding)
      (g := fun _ => (3 : ZMod 7)) (fun _ => h3) (fun _ => 5) (fun _ => 4) (fun _ => 2)
      (fun _ => hγ),
    dleqVRF_adaptive_honestKey_wrongOutput_soundness_withinCalls
      (q := fun _ => 7) (ι := fun _ => (Equiv.refl (ZMod 7)).toEmbedding)
      (g := fun _ => (3 : ZMod 7)) (fun _ => h3) (fun _ => 5)⟩

example :
    (∀ s : (dleqWrongOutputTrialProver (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7)
        ((5 : ZMod 7) • (3 : ZMod 7)) 4 2 0 1).Coins,
      OracleComp.IsQueryBounded
        ((dleqWrongOutputTrialProver (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7)
          ((5 : ZMod 7) • (3 : ZMod 7)) 4 2 0 1).prove
          (4, (5 : ZMod 7) • (3 : ZMod 7), 2) s) 1) ∧
      Game.succProbability
        (fiatShamirNIZKPokGame
          (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7))
          (dleqWrongOutputTrialProver (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7)
            ((5 : ZMod 7) • (3 : ZMod 7)) 4 2 0 1)
          (4, (5 : ZMod 7) • (3 : ZMod 7), 2)) = (13 / 49 : ℝ≥0) ∧
      ¬ Game.SuccWithin
        (fun (A : ℕ → NIZKProver (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7))
          m =>
          fiatShamirNIZKPokGame
            (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7)) (A m)
            (4, (5 : ZMod 7) • (3 : ZMod 7), 2))
        (WithinNIZKPlainQueries
          (fun _ => ZMod 7 × ZMod 7 × ZMod 7) (fun _ => ZMod 7 × ZMod 7)
          (fun _ => ZMod 7) (fun _ => ZMod 7) (fun _ => (4, (5 : ZMod 7) • (3 : ZMod 7), 2)))
        (fun _ _ => (12 / 49 : ℝ≥0)) := by
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have hγ : (2 : ZMod 7) ≠ (5 : ZMod 7) • (4 : ZMod 7) := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hqb : ∀ s, _ := fun s => isQueryBounded_dleqWrongOutputTrialProver
    (ι := (Equiv.refl (ZMod 7)).toEmbedding) (3 : ZMod 7) ((5 : ZMod 7) • (3 : ZMod 7)) 4 2 0 1
    (4, (5 : ZMod 7) • (3 : ZMod 7), 2) s
  have hsub17 : 1 - (1 - (7 : ℝ≥0)⁻¹) ^ (1 + 1) = (13 / 49 : ℝ≥0) := by
    rw [← NNReal.coe_inj,
      NNReal.coe_sub (pow_le_one₀ zero_le tsub_le_self), NNReal.coe_pow,
      NNReal.coe_sub (by
        rw [← NNReal.coe_le_coe]
        push_cast
        norm_num)]
    push_cast
    norm_num
  have heq : Game.succProbability
      (fiatShamirNIZKPokGame
        (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7))
        (dleqWrongOutputTrialProver (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7)
          ((5 : ZMod 7) • (3 : ZMod 7)) 4 2 0 1)
        (4, (5 : ZMod 7) • (3 : ZMod 7), 2)) = (13 / 49 : ℝ≥0) := by
    rw [succProbability_fiatShamirNIZKPokGame_dleqWrongOutputTrialProver_eq
      (ι := (Equiv.refl (ZMod 7)).toEmbedding) h3 5 4 2 hγ 0 (Qro := 1) (by omega), ZMod.card]
    exact hsub17
  have hnot : ¬ Game.SuccWithin
      (fun (A : ℕ → NIZKProver (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7))
        m =>
        fiatShamirNIZKPokGame
          (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7)) (A m)
          (4, (5 : ZMod 7) • (3 : ZMod 7), 2))
      (WithinNIZKPlainQueries
        (fun _ => ZMod 7 × ZMod 7 × ZMod 7) (fun _ => ZMod 7 × ZMod 7)
        (fun _ => ZMod 7) (fun _ => ZMod 7) (fun _ => (4, (5 : ZMod 7) • (3 : ZMod 7), 2)))
      (fun _ _ => (12 / 49 : ℝ≥0)) := by
    refine not_dleqVRF_honestKey_wrongOutput_succWithin_of_lt
      (ι := (Equiv.refl (ZMod 7)).toEmbedding) h3 5 4 2 0 (Qro := 1) (n := 0) (r := 1)
      (by omega) ?_ ?_
    · intro s'
      exact isQueryBounded_dleqWrongOutputTrialProver
        (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7) ((5 : ZMod 7) • (3 : ZMod 7)) 4 2 0 1 _ s'
    · rw [ZMod.card]
      exact (by
        rw [← NNReal.coe_lt_coe]
        push_cast
        norm_num : (12 / 49 : ℝ≥0) < 13 / 49).trans_eq hsub17.symm
  exact ⟨hqb, heq, hnot⟩

example :
    Game.succProbability
      (fiatShamirNIZKPokGame
        (chaumPedersen ⟨fun _ => (0 : ZMod 7), fun _ _ _ => rfl⟩ (3 : ZMod 7))
        (dleqWrongOutputTrialProver ⟨fun _ => (0 : ZMod 7), fun _ _ _ => rfl⟩ (3 : ZMod 7)
          ((5 : ZMod 7) • (3 : ZMod 7)) 4 2 () 0)
        (4, (5 : ZMod 7) • (3 : ZMod 7), 2)) = 1 := by
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have hγ : (2 : ZMod 7) ≠ (5 : ZMod 7) • (4 : ZMod 7) := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [succProbability_fiatShamirNIZKPokGame_dleqWrongOutputTrialProver_eq h3 5 4 2 hγ () (by omega)]
  norm_num

end CslibFrontierTests.Crypto.Protocols.DLEQVRF

end

section

namespace CslibFrontierTests.Crypto.HMQV

open Cslib.Crypto.Protocols.HMQV
open Cslib.Probability

/-- Identity-tagged algebraic dual-challenge map over `ZMod q` (`id : Fin 2`). -/
private def toyH {q : ℕ} (P : ZMod q) (pid : Fin 2) : ZMod q :=
  P + (pid.val + 1 : ZMod q)

/-- Constant challenge map returning `2` over `ZMod q`. -/
private def constTwoH {q : ℕ} (_ : ZMod q) (_ : Fin 2) : ZMod q := 2

/-- Challenge map returning `-P` over `ZMod q`, cancelling `x` when `a = 1`. -/
private def negIdH {q : ℕ} (P : ZMod q) (_ : Fin 2) : ZMod q := -P

/-- Malicious `Y` cancelling `2 • B` for `B = 5 • 3` over `ZMod 7`. -/
private def malY7 : ZMod 7 := -(2 • ((5 : ZMod 7) • (3 : ZMod 7)))

/-- Concrete `ZMod 7` `sharedKey` computation (`decide`). -/
private theorem sharedKey_concrete_zmod7 :
    sharedKey (3 : ZMod 7) toyH 0 1 2 3 5 6 = (1 : ZMod 7) := by
  decide

/-- Concrete `ZMod 7` witness for zero-point cancellation (`Y = -(e • B)`). -/
private theorem neg_cancellation_zmod7 :
    initiatorKey (3 : ZMod 7) constTwoH 0 1 2 4 ((5 : ZMod 7) • 3) malY7 = 0 := by
  decide

/-- Concrete `ZMod 7` witness that uniform ephemeral `x` collapses actual `initiatorKey` to
`PMF.pure 0` when `a = 1` and `H (x • 1) idB = -x`. -/
private theorem neg_ephemeral_collapse_zmod7 :
    (PMF.uniformOfFintype (ZMod 7)).map
        (fun x => initiatorKey (1 : ZMod 7) negIdH 0 1 1 x
          ((5 : ZMod 7) • (1 : ZMod 7)) ((6 : ZMod 7) • (1 : ZMod 7))) =
      PMF.pure (0 : ZMod 7) := by
  have hconst :
      (fun x : ZMod 7 => initiatorKey (1 : ZMod 7) negIdH 0 1 1 x
        ((5 : ZMod 7) • (1 : ZMod 7)) ((6 : ZMod 7) • (1 : ZMod 7))) =
        fun _ => (0 : ZMod 7) := by
    funext x
    revert x
    decide
  rw [hconst]
  exact PMF.map_const _ _

/-- Composite-modulus `ZMod 6` non-uniformity witnesses for actual `initiatorKey` in `a` and `x`. -/
private theorem neg_composite_zmod6_nonuniform :
    (PMF.uniformOfFintype (ZMod 6)).map
          (fun a => initiatorKey (1 : ZMod 6) constTwoH 0 1 a 1 1 1) =
        PMF.pure (3 : ZMod 6) ∧
      ((PMF.uniformOfFintype (ZMod 6)).map
          (fun x => initiatorKey (1 : ZMod 6) constTwoH 0 1 1 x 1 1)) 1 = 0 := by
  refine ⟨?_, ?_⟩
  · have hconst :
        (fun a : ZMod 6 => initiatorKey (1 : ZMod 6) constTwoH 0 1 a 1 1 1) =
          fun _ => (3 : ZMod 6) := by
      funext a
      revert a
      decide
    rw [hconst]
    exact PMF.map_const _ _
  · rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨x, -, hx⟩
    have hne : initiatorKey (1 : ZMod 6) constTwoH 0 1 1 x 1 1 ≠ (1 : ZMod 6) := by
      clear hx
      revert x
      decide
    exact hne hx

end CslibFrontierTests.Crypto.HMQV

end

section

namespace CslibFrontierTests.Crypto.DamgardJurik

open Cslib.Crypto Cslib.Crypto.DamgardJurik

/-- The unit `a` of `ZMod (15 ^ 3)`, for `a` coprime to `15`. -/
private def u (a : ℕ) (h : a.Coprime (15 ^ (2 + 1)) := by decide) : (ZMod (15 ^ (2 + 1)))ˣ :=
  ZMod.unitOfCoprime a h

/- ### Extraction beyond Paillier -/

example :
    djExtract 15 2 ((1 + 15 : ZMod (15 ^ (2 + 1))) ^ 17) = 17 ∧
      djExtract 15 2 ((1 + 15 : ZMod (15 ^ (2 + 1))) ^ 42) = 42 ∧
      djExtract 15 2 ((1 + 15 : ZMod (15 ^ (2 + 1))) ^ 224) = 224 ∧
      (1 + 15 : ZMod (15 ^ (2 + 1))) ^ 17 ≠ (1 + 15) ^ 2 := by
  decide +kernel

/- ### Encryption and decryption -/

example :
    dec 8 (enc (0 : ZMod (15 ^ 2)) (u 7)) = 0 ∧
      dec 8 (enc (17 : ZMod (15 ^ 2)) (u 2)) = 17 ∧
      dec 8 (enc (224 : ZMod (15 ^ 2)) (u 2)) = 224 ∧
      dec 8 (enc (17 : ZMod (15 ^ 2)) (u 2) * enc 42 (u 7)) = 59 ∧
      dec 8 (enc (17 : ZMod (15 ^ 2)) (u 2) ^ 3) = 51 := by
  decide +kernel

/-- For `n = 15`, `s = 2` and `d = 8`, the hypotheses of `dec_enc` hold, so decryption inverts
encryption for every plaintext and every unit. -/
theorem dec_enc_fifteen (m : ZMod (15 ^ 2)) (r : (ZMod (15 ^ (2 + 1)))ˣ) :
    dec 8 (enc m r) = m := by
  have hs : 2 < Nat.minFac 15 := by norm_num
  have htot : Nat.totient 15 ∣ 8 := by decide
  exact dec_enc (by norm_num) hs htot (by decide) m r

/- ### The case `s = 1` -/

example :
    (djExtract 15 1 ((1 + 15 : ZMod (15 ^ 2)) ^ 7)).val =
        (Paillier.logOneAdd 15 ((1 + 15 : ZMod (15 ^ 2)) ^ 7)).val ∧
      (djExtract 15 1 ((1 + 15 : ZMod (15 ^ 2)) ^ 7)).val = 7 := by
  decide +kernel

/- ### Boundaries -/

/-- For `s = 3 = minFac 15`, `3!` is not coprime to `15`, and the extraction misreads the
exponent of `(1 + 15) ^ 3`. -/
theorem djExtract_three_wrong :
    ¬ (Nat.factorial 3).Coprime 15 ∧
      djExtract 15 3 ((1 + 15 : ZMod (15 ^ (3 + 1))) ^ 3) ≠ 3 := by
  refine ⟨by decide, ?_⟩
  decide +kernel

-- A non-unit blinding factor: with `r = 3`, `gcd(3, 15) = 3`, decryption of the "encryption"
-- of `17` returns `163`.
example :
    Nat.gcd 3 15 = 3 ∧
      dec (n := 15) (s := 2) 8
        ((1 + 15 : ZMod (15 ^ (2 + 1))) ^ 17 * 3 ^ (15 ^ 2)) = 163 := by
  decide +kernel

end CslibFrontierTests.Crypto.DamgardJurik

end

namespace CslibFrontierTests.Crypto.Merged.KurosawaDesmedt

/-
# Kurosawa–Desmedt KEM: boundary checks on `ZMod 7`

Concrete `decide` and numeric boundary tests in `ZMod 7` (`PrimeFieldGroups.primeFields`, generator
`1`, secondary base `u = 3`, fixed tag function `t(a, b) = a + b`):

1. **KEM encapsulation/decapsulation boundary**: `(kdKEM primeFields d₇ tag₇).decaps` recovers
   the raw encapsulated group key for every `u, r : ZMod 7` (including degenerate `u = 0` and
   `u = 1`); distinct secret keys `sk₁ = (1, 2, 3, 4)` and `sk₂ = (4, 1, 3, 4)` sharing the same
   public key agree on the Diffie–Hellman ciphertext `(2, 6)` but disagree on the non-Diffie–Hellman
   ciphertext `(2, 4)`.
2. **Tag-collision witness and distinct-tag single-input inequality**: `(2, 5) = 2 • (1, 6)`
   collides on tag `0` with `(1, 6)` and doubles its decapsulated key, whereas `(2, 4) = 2 • (1, 2)`
   has a distinct tag (`tag₇ 2 4 = 6 ≠ 3 = tag₇ 1 2`) and satisfies the single-input inequality
   `decaps tag₇ sk₁ (ct 2 4) ≠ 2 • decaps tag₇ sk₁ (ct 1 2)`.
3. **Concrete `< 1` regime check**: instantiating `advantage_kdKEM_cpaExperiment_le` on
   `constFalseAdv` at `sampleExp` precision `n = 6` yields the explicit upper bound
   `ddhAdvantage ... (kdCPAToDDH ... 6 d₇) + ddhAdvantage ... (kdCPAToDDHRand ... 6 d₇) +
   (primeFields.order d₇ : ℝ≥0)⁻¹ + 18 / 2 ^ 6 = 1 / 7 + 18 / 64 < 1`.
-/

namespace CslibFrontierTests.Crypto.KurosawaDesmedt

open Cslib Cslib.Crypto Cslib.Crypto.KurosawaDesmedt Cslib.Crypto.PrimeOrderGroupFamily
  Probability Turing.MultiTapeTM CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal

/-- The prime `7` as group parameters. -/
private abbrev d₇ : PrimeDesc := ⟨7, by decide⟩

/-- The tag function `t(a, b) = a + b`. -/
private def tag₇ (a b : ZMod 7) : ZMod 7 := a + b

/-- The secret key `(1, 2, 3, 4)`. -/
private def sk₁ : SecretKey primeFields d₇ := ⟨1, 2, 3, 4⟩

/-- The secret key `(4, 1, 3, 4)`, with the same public key as `sk₁` for `u = 3`. -/
private def sk₂ : SecretKey primeFields d₇ := ⟨4, 1, 3, 4⟩

/-- A ciphertext in `ZMod 7`. -/
private def ct (a b : ZMod 7) : Ciphertext primeFields d₇ := ⟨a, b⟩

/-- Constant-`false` KEM distinguisher family for the concrete `< 1` regime bound. -/
private noncomputable def constFalseAdv : ChallengeAdversary primeFields :=
  fun _ _ _ => pure false

/-- Family-level additive tag function `t(a, b) = a + b` over `primeFields`. -/
private def tagAdd (d : PrimeDesc) (a b : ZMod d.val) : ZMod d.val := a + b

/- ### `kdKEM` round-trip and valid vs. invalid ciphertexts -/

example :
    (∀ u r : ZMod 7,
      (kdKEM primeFields d₇ tag₇).decaps sk₁ (encapsCt (publicKey sk₁ u) r) =
        some (encapsKey tag₇ (publicKey sk₁ u) r)) ∧
    publicKey sk₁ (3 : ZMod 7) = publicKey sk₂ (3 : ZMod 7) ∧
    (kdKEM primeFields d₇ tag₇).decaps sk₁ (ct 2 6) =
      (kdKEM primeFields d₇ tag₇).decaps sk₂ (ct 2 6) ∧
    (kdKEM primeFields d₇ tag₇).decaps sk₁ (ct 2 4) ≠
      (kdKEM primeFields d₇ tag₇).decaps sk₂ (ct 2 4) := by
  simp only [kdKEM, publicKey, PublicKey.mk.injEq]
  decide

/- ### Tag-collision witness and distinct-tag single-input inequality -/

example :
    tag₇ 2 5 = tag₇ 1 6 ∧
    decaps tag₇ sk₁ (ct 2 5) = 2 • decaps tag₇ sk₁ (ct 1 6) ∧
    tag₇ 2 4 ≠ tag₇ 1 2 ∧
    decaps tag₇ sk₁ (ct 2 4) ≠ 2 • decaps tag₇ sk₁ (ct 1 2) := by
  decide

/- ### Concrete `ZMod 7` CPA-bound `< 1` regime check -/

example :
    Experiment.advantage
        ((kdKEM primeFields d₇ tag₇).cpaExperiment
          ((fun ζ : ZMod (primeFields.order d₇) => ζ • primeFields.generator d₇) <$>
            ($ᵗ ZMod (primeFields.order d₇))) (constFalseAdv 6 d₇) false)
        ((kdKEM primeFields d₇ tag₇).cpaExperiment
          ((fun ζ : ZMod (primeFields.order d₇) => ζ • primeFields.generator d₇) <$>
            ($ᵗ ZMod (primeFields.order d₇))) (constFalseAdv 6 d₇) true) ≤
      ddhAdvantage (primeFields.order d₇) (primeFields.generator d₇)
        (kdCPAToDDH primeFields tagAdd constFalseAdv 6 d₇) +
        ddhAdvantage (primeFields.order d₇) (primeFields.generator d₇)
          (kdCPAToDDHRand primeFields constFalseAdv 6 d₇) +
        (primeFields.order d₇ : ℝ≥0)⁻¹ + 18 / 2 ^ 6 ∧
    ddhAdvantage (primeFields.order d₇) (primeFields.generator d₇)
      (kdCPAToDDH primeFields tagAdd constFalseAdv 6 d₇) +
      ddhAdvantage (primeFields.order d₇) (primeFields.generator d₇)
        (kdCPAToDDHRand primeFields constFalseAdv 6 d₇) +
      (primeFields.order d₇ : ℝ≥0)⁻¹ + 18 / 2 ^ 6 < 1 := by
  have hle := advantage_kdKEM_cpaExperiment_le tagAdd constFalseAdv 6 d₇
  have hddh1 :
      ddhAdvantage (primeFields.order d₇) (primeFields.generator d₇)
        (kdCPAToDDH primeFields tagAdd constFalseAdv 6 d₇) = 0 := by
    simp only [ddhAdvantage, ddhRealExperiment, ddhRandomExperiment, kdCPAToDDH, constFalseAdv,
      Experiment.advantage, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const,
      Game.advantage_self]
  have hddh2 :
      ddhAdvantage (primeFields.order d₇) (primeFields.generator d₇)
        (kdCPAToDDHRand primeFields constFalseAdv 6 d₇) = 0 := by
    simp only [ddhAdvantage, ddhRealExperiment, ddhRandomExperiment, kdCPAToDDHRand, constFalseAdv,
      Experiment.advantage, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const,
      Game.advantage_self]
  have hinv : (primeFields.order d₇ : ℝ≥0)⁻¹ = (7 : ℝ≥0)⁻¹ := rfl
  refine ⟨hle, ?_⟩
  rw [hddh1, hddh2, hinv]
  norm_num

/- ### Concrete finite-control slack, degenerate-KDF refutation, and order sharpness -/

example :
    kdRawSlack primeFields (fun _ => d₇) 5 < 1 ∧
    kdKemSlack primeFields (fun _ => d₇) 6 < 1 ∧
    (0 : ℝ≥0) < (primeFields.order d₇ : ℝ≥0)⁻¹ -
      (primeFields.order d₇ : ℝ≥0)⁻¹ * (primeFields.order d₇ : ℝ≥0)⁻¹ ∧
    ((primeFields.order d₇ : ℝ≥0)⁻¹ -
      (primeFields.order d₇ : ℝ≥0)⁻¹ * (primeFields.order d₇ : ℝ≥0)⁻¹ =
      Experiment.advantage
        ((kdKEM primeFields d₇ tag₇).cpaExperiment
          ((fun ζ : ZMod (primeFields.order d₇) => ζ • primeFields.generator d₇) <$>
            ($ᵗ ZMod (primeFields.order d₇)))
          (kdZeroCiphertextAdv primeFields 0 d₇) false)
        ((kdKEM primeFields d₇ tag₇).cpaExperiment
          ((fun ζ : ZMod (primeFields.order d₇) => ζ • primeFields.generator d₇) <$>
            ($ᵗ ZMod (primeFields.order d₇)))
          (kdZeroCiphertextAdv primeFields 0 d₇) true)) := by
  refine ⟨?_, ?_, ?_, (advantage_kdKEM_zeroCiphertext_eq primeFields d₇ tag₇).symm⟩
  · have hinv : (primeFields.order d₇ : ℝ≥0)⁻¹ = (7 : ℝ≥0)⁻¹ := rfl
    simp only [kdRawSlack, hinv]
    norm_num
  · have hinv : (primeFields.order d₇ : ℝ≥0)⁻¹ = (7 : ℝ≥0)⁻¹ := rfl
    simp only [kdKemSlack, hinv]
    norm_num
  · have hinv : (primeFields.order d₇ : ℝ≥0)⁻¹ = (7 : ℝ≥0)⁻¹ := rfl
    rw [hinv]
    norm_num

example (tagNat : PrimeDesc × List Bool × List Bool → ℕ) :
    IsPPT encBool (constKdfKEMDistinguisher 2) ∧
    (kdZeroCiphertextAdv primeFields).IsPPT ∧
    Game.advantage
      (ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb primeFields (fun _ => d₇))
        (kdEncapsProb primeFields tagNat (fun _ => List.replicate 2 false) (fun _ => d₇))
        (constKdfKEMDistinguisher 2) 0))
      (ProbComp.eval (Encryption.kemIdealGame (fun _ => 2) (kdKeyGenProb primeFields (fun _ => d₇))
        (kdEncapsProb primeFields tagNat (fun _ => List.replicate 2 false) (fun _ => d₇))
        (constKdfKEMDistinguisher 2) 0)) = 1 - (1 : ℝ≥0) / 2 ^ 2 ∧
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.IndistinguishableWithin
          (fun D m => ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb primeFields (fun _ => d₇))
            (kdEncapsProb primeFields tagNat (fun _ => List.replicate 2 false) (fun _ => d₇)) D m))
          (fun D m => ProbComp.eval (Encryption.kemIdealGame (fun _ => 2)
            (kdKeyGenProb primeFields (fun _ => d₇))
            (kdEncapsProb primeFields tagNat (fun _ => List.replicate 2 false) (fun _ => d₇)) D m))
          WithinDistinguisherControl
          (fun _ B' => min (B'.profile 0 / 2 ^ 10 : ℝ≥0) (1 / 2 : ℝ≥0)) := by
  refine ⟨isPPT_constKdfKEMDistinguisher 2, isPPT_kdZeroCiphertextAdv primeFields,
    advantage_kemGame_constExtract_eq primeFields 2 tagNat (fun _ => d₇) 0, ?_⟩
  obtain ⟨B, hB, hnot⟩ :=
    not_kemEncapsProb_indistinguishableWithin_of_constExtract primeFields 2 tagNat (fun _ => d₇)
  refine ⟨B, hB, hnot (ε := fun _ B' => min (B'.profile 0 / 2 ^ 10 : ℝ≥0) (1 / 2 : ℝ≥0)) 0 ?_⟩
  refine (min_le_right _ _).trans_lt ?_
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
  norm_num

/-- No deterministic additive setup over `primeFields` admits finite-control DDH bounds that are
negligible on every polynomial control profile. -/
example (d : ℕ → PrimeDesc) {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hneg : ∀ b : ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => εDDH n b) :
    ¬ Game.IndistinguishableWithin (primeFields.ddhRealGame fun m => PMF.pure (d m))
      (primeFields.ddhRandomGame fun m => PMF.pure (d m)) (WithinDDHControl primeFields) εDDH := by
  intro hDDH
  have hddh : primeFields.DDH (fun m => PMF.pure (d m)) := ddh_of_controlWithin hDDH hneg
  have hinv : Negligible fun n => (1 / (primeFields.order (d n) : ℕ) : ℝ≥0) := by
    simpa only [one_div] using DDH.negligible_inv_order hddh
  exact PrimeFieldGroups.not_discreteLog _ (hddh.discreteLog
    (m := fun n => primeFields.order (d n))
    (fun n => (d n).property.pos)
    (fun n _ hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      rw [hd])
    hinv)

/-- On `primeFields`, canonical binary encodings `Nat.bits` never equal `[false, false]`, so
`H = Prod.snd` with `keyLen = fun _ => 2` admits no polynomial-negligible `WithinKDFControl`
bound. -/
example (d : ℕ → PrimeDesc) {εKDF : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hneg : ∀ b : ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => εKDF n b) :
    ¬ Game.IndistinguishableWithin
        (primeFields.kdfRealGame (fun m => PMF.pure (d m)) Prod.snd)
        (primeFields.kdfIdealGame (fun m => PMF.pure (d m)) (fun _ => 2))
        (WithinKDFControl primeFields) εKDF := by
  intro hKDF
  let dist : primeFields.KDFDistinguisher := fun _ _ _ _ key => pure (decide (key = [false, false]))
  have hdist : dist.IsPPT := by
    realize_ppt [dist, KDFDistinguisher.IsPPT]
  have hbits : ∀ m : ℕ, m.bits ≠ [false, false] := fun m hm => by
    have hlt : m < 2 ^ 2 := Nat.size_le.mp (by rw [← Nat.size_eq_bits_len, hm]; rfl)
    match m, hlt, hm with
    | 0, _, hm | 1, _, hm | 2, _, hm | 3, _, hm => exact absurd hm (by decide)
    | _ + 4, hlt, _ => omega
  have hadv : ∀ n : ℕ,
      Game.advantage (primeFields.kdfRealGame (fun m => PMF.pure (d m)) Prod.snd dist n)
        (primeFields.kdfIdealGame (fun m => PMF.pure (d m)) (fun _ => 2) dist n) = 1 / 4 := by
    intro n
    have hreal : primeFields.kdfRealGame (fun m => PMF.pure (d m)) Prod.snd dist n =
        PMF.pure false := by
      simp only [PrimeOrderGroupFamily.kdfRealGame, dist, primeFields, ProbComp.eval_pure,
        hbits, decide_false, PMF.monad_bind_eq_bind, PMF.bind_const]
    have hideal : primeFields.kdfIdealGame (fun m => PMF.pure (d m)) (fun _ => 2) dist n =
        (BitString.uniformList 2).map (fun key => decide (key = [false, false])) := by
      simp only [PrimeOrderGroupFamily.kdfIdealGame, dist, ProbComp.eval_pure,
        PMF.monad_bind_eq_bind, PMF.bind_const]
      rfl
    have hfalse : Game.succProbability (PMF.pure false) = 0 := by
      simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toNNReal_zero]
    rw [hreal, hideal, Game.advantage, hfalse, Game.succProbability,
      Probability.PMF.map_decide_eq_apply_true, BitString.uniformList_apply]
    have hval :
        (if ([false, false] : List Bool).length = 2 then ((2 : ENNReal) ^ 2)⁻¹ else 0).toNNReal =
          (1 / 4 : ℝ≥0) := by
      simp only [List.length_cons, List.length_nil, ↓reduceIte, ENNReal.toNNReal_inv,
        ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]
      norm_num
    rw [hval, NNReal.nnDist_eq, zero_tsub, tsub_zero, max_eq_right zero_le]
  exact not_negligible_const (c := (1 / 4 : ℝ≥0)) (by norm_num)
    (negligible_of_le (kdf_of_controlWithin hKDF hneg dist hdist) fun n => (hadv n).ge)

/-- Unconditional finite-control inhabitation for `constKdfKEMDistinguisher 2` and all four
Kurosawa-Desmedt reduction lifts on `primeFields`, plus `< 1` evaluations of the concrete transfer
bound formulas at `εDDH = εKDF = 1 / 16`. -/
example :
    (∃ B BCh BDDH₁ BDDH₂ BKDF : ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      PolynomiallyBounded BCh.profile ∧
      PolynomiallyBounded BDDH₁.profile ∧
      PolynomiallyBounded BDDH₂.profile ∧
      PolynomiallyBounded BKDF.profile ∧
      (∀ n, WithinDistinguisherControl n B (constKdfKEMDistinguisher 2)) ∧
      (∀ n, WithinChallengeControl primeFields n BCh
        (wordToChallengeAdv primeFields Prod.snd (constKdfKEMDistinguisher 2))) ∧
      (∀ n, WithinDDHControl primeFields n BDDH₁
        (kdCPAToDDH primeFields (tagOfNat primeFields fun p => p.2.1.length)
          (wordToChallengeAdv primeFields Prod.snd (constKdfKEMDistinguisher 2)))) ∧
      (∀ n, WithinDDHControl primeFields n BDDH₂
        (kdCPAToDDHRand primeFields
          (wordToChallengeAdv primeFields Prod.snd (constKdfKEMDistinguisher 2)))) ∧
      (∀ n, WithinKDFControl primeFields n BKDF
        (kdRandToKDF primeFields (constKdfKEMDistinguisher 2)))) ∧
    (1 / 16 : ℝ≥0) + 1 / 16 + kdRawSlack primeFields (fun _ => d₇) 5 < 1 ∧
    (1 / 16 : ℝ≥0) + 1 / 16 + 1 / 16 + kdKemSlack primeFields (fun _ => d₇) 6 < 1 := by
  let tagLen : PrimeDesc × List Bool × List Bool → ℕ := fun p => p.2.1.length
  have htag : ComputableInPolyTime tagLen (encTagInput primeFields) encNat := by
    realize_ppt [tagLen]
  have hH : ComputableInPolyTime (Prod.snd : PrimeDesc × List Bool → List Bool)
      (encProd primeFields.encDesc encBits) encBits := ComputableInPolyTime.snd _ _
  obtain ⟨B, hB, hwB⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn
    (isPPT_constKdfKEMDistinguisher 2)
  obtain ⟨kW, sW, cW, dW, -, -, hW⟩ :=
    exists_withinControlProfile_wordToChallengeAdv primeFields hH
  obtain ⟨k₁, s₁, c₁, d₁, -, -, hddhA⟩ :=
    exists_withinControlProfile_kdCPAToDDH primeFields htag
  obtain ⟨k₂, s₂, c₂, d₂, -, -, hddhR⟩ :=
    exists_withinControlProfile_kdCPAToDDHRand primeFields
  obtain ⟨k₃, s₃, c₃, d₃, -, -, hkdfR⟩ :=
    exists_withinControlProfile_kdRandToKDF primeFields
  have hBCh : PolynomiallyBounded (ControlTime.prepareControlProfile kW sW cW dW B).profile :=
    ControlTime.polynomiallyBounded_prepareSteps hB
  have hinv : (primeFields.order d₇ : ℝ≥0)⁻¹ = (7 : ℝ≥0)⁻¹ := rfl
  refine ⟨⟨B, ControlTime.prepareControlProfile kW sW cW dW B,
      ControlTime.samplePrepareControlProfile k₁ s₁ c₁ d₁
        (ControlTime.prepareControlProfile kW sW cW dW B),
      ControlTime.samplePrepareControlProfile k₂ s₂ c₂ d₂
        (ControlTime.prepareControlProfile kW sW cW dW B),
      ControlTime.samplePrepareControlProfile k₃ s₃ c₃ d₃ B,
      hB, hBCh, ControlTime.polynomiallyBounded_samplePrepareSteps hBCh,
      ControlTime.polynomiallyBounded_samplePrepareSteps hBCh,
      ControlTime.polynomiallyBounded_samplePrepareSteps hB,
      hwB, fun n => hW n B _ (hwB n), fun n => hddhA n _ _ (hW n B _ (hwB n)),
      fun n => hddhR n _ _ (hW n B _ (hwB n)), fun n => hkdfR n B _ (hwB n)⟩, ?_, ?_⟩
  · simp only [kdRawSlack, hinv]
    norm_num
  · simp only [kdKemSlack, hinv]
    norm_num

/-- Concrete finite-control transfer and asymptotic IND-CPA recovery over an abstract prime-order
group family `F` and key extractor `H`, independent of the insecure additive fixture. -/
example (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (keyLen : ℕ → ℕ)
    (H : F.Desc × List Bool → List Bool)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {εDDH εKDF : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun m => PMF.pure (d m))
      (F.ddhRandomGame fun m => PMF.pure (d m)) (WithinDDHControl F) εDDH)
    (hnegDDH : ∀ b : ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame (fun m => PMF.pure (d m)) H)
      (F.kdfIdealGame (fun m => PMF.pure (d m)) keyLen) (WithinKDFControl F) εKDF)
    (hnegKDF : ∀ b : ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => εKDF n b) :
    (∃ kW sW cW dW k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ,
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
          (kdEncapsProb F (fun p => p.2.1.length) Prod.snd d) D n))
        (fun D n => ProbComp.eval (kdRawIdealGame F (fun p => p.2.1.length) Prod.snd d D n))
        WithinDistinguisherControl
        (fun n B =>
          εDDH n (ControlTime.samplePrepareControlProfile k₁ s₁ c₁ d₁
            (ControlTime.prepareControlProfile kW sW cW dW B)) +
          εDDH n (ControlTime.samplePrepareControlProfile k₂ s₂ c₂ d₂
            (ControlTime.prepareControlProfile kW sW cW dW B)) +
          kdRawSlack F d n)) ∧
    (∃ kW sW cW dW k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ : ℕ,
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
          (kdEncapsProb F (fun p => p.2.1.length) H d) D n))
        (fun D n => ProbComp.eval (Encryption.kemIdealGame keyLen (kdKeyGenProb F d)
          (kdEncapsProb F (fun p => p.2.1.length) H d) D n))
        WithinDistinguisherControl
        (fun n B =>
          εDDH n (ControlTime.samplePrepareControlProfile k₁ s₁ c₁ d₁
            (ControlTime.prepareControlProfile kW sW cW dW B)) +
          εDDH n (ControlTime.samplePrepareControlProfile k₂ s₂ c₂ d₂
            (ControlTime.prepareControlProfile kW sW cW dW B)) +
          εKDF n (ControlTime.samplePrepareControlProfile k₃ s₃ c₃ d₃ B) +
          kdKemSlack F d n)) ∧
    F.SecureKDF (fun m => PMF.pure (d m)) H keyLen ∧
    (∀ D : Distinguisher, IsPPT encBool D →
      Negligible fun n =>
        Game.advantage
          (ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
            (kdEncapsProb F (fun p => p.2.1.length) Prod.snd d) D n))
          (ProbComp.eval (kdRawIdealGame F (fun p => p.2.1.length) Prod.snd d D n))) ∧
    Encryption.KEMINDCPA keyLen (kdKeyGenProb F d)
      (kdEncapsProb F (fun p => p.2.1.length) H d) := by
  have htag : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => p.2.1.length)
      (encTagInput F) encNat := by
    realize_ppt
  exact ⟨kdRaw_indistinguishableWithin_of_control htag (ComputableInPolyTime.snd _ _) hDDH,
    kdEncapsProb_indistinguishableWithin_of_control htag hH hDDH hKDF,
    kdf_of_controlWithin hKDF hnegKDF,
    kdRawKEM_indcpa_of_controlWithin hDDH hnegDDH htag,
    kemINDCPA_kdEncapsProb_of_controlWithin hDDH hnegDDH hKDF hnegKDF htag hH⟩

/-! ### Word-level `encodeDecaps` and `kdDecaps` subgroup and framing regressions -/

/-- Positive regression: hardened `kdDecaps` preserves honest decapsulation completeness and
polynomial-time computability on `schnorrDecodableGroups`, accepts canonical subgroup elements
(including the canonical group identity `1 = [true]` on `(23, 11, 2)` and `0 = []` on `ZMod 7`),
and separates canonical `[false] = encCiphertextWords ⟨[], []⟩` from non-canonical `[]` and
`[true]` on `primeDecodableFields`. -/
example (tagNat : schnorrGroups.Desc × List Bool × List Bool → ℕ)
    (extract : schnorrGroups.Desc × List Bool → List Bool)
    (d : ℕ → schnorrGroups.Desc) (n : ℕ)
    (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (kdKeyGenProb schnorrGroups d n)).support)
    (encapsulated : List Bool × List Bool)
    (hencaps : encapsulated ∈
      (ProbComp.eval (kdEncapsProb schnorrGroups tagNat extract d n keys.1)).support) :
    kdDecaps schnorrDecodableGroups tagNat extract d n keys.2 encapsulated.2 =
      some encapsulated.1 ∧
    ComputableInPolyTime
      (fun ⟨m, sk, ct⟩ => kdDecaps schnorrDecodableGroups (fun p => p.2.1.length) Prod.snd
        (fun _ => DesignatedVerifierSig.schnorrDesc23) m sk ct)
      (encKeyedInput encBits) (encSilentOption encBits) ∧
    encodeDecaps schnorrDecodableGroups (fun _ => 1) DesignatedVerifierSig.schnorrDesc23
      ⟨1, 2, 1, 0⟩ [false, true] [false, false, true] = some [false, true, false, false, true] ∧
    kdDecaps schnorrDecodableGroups (fun _ => 1) Prod.snd
      (fun _ => DesignatedVerifierSig.schnorrDesc23) 0 (encSecretKeyNat ⟨1, 2, 1, 0⟩)
      (encCiphertextWords ⟨[true], [true]⟩) = some [true] ∧
    kdDecaps Pairing.primeDecodableFields (fun _ => 1) Prod.snd (fun _ => d₇) 0
      (encSecretKeyNat ⟨1, 2, 3, 4⟩) (encCiphertextWords ⟨[], []⟩) = some [] ∧
    kdDecaps Pairing.primeDecodableFields (fun _ => 1) Prod.snd (fun _ => d₇) 0
      (encSecretKeyNat ⟨1, 2, 3, 4⟩) [] = none ∧
    kdDecaps Pairing.primeDecodableFields (fun _ => 1) Prod.snd (fun _ => d₇) 0
      (encSecretKeyNat ⟨1, 2, 3, 4⟩) [true] = none := by
  have htag : ComputableInPolyTime
      (fun p : schnorrGroups.Desc × List Bool × List Bool => p.2.1.length)
      (encTagInput schnorrGroups) encNat := by
    realize_ppt
  refine ⟨kdDecaps_kdEncapsProb schnorrDecodableGroups tagNat extract d n hkeys hencaps,
    computableInPolyTime_kdDecaps schnorrDecodableGroups htag
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const _),
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [encodeDecaps, schnorrDecodableGroups_isElem, SchnorrGroup.isElem, encNat_apply]
    decide
  · simp only [kdDecaps, decCiphertextWords.decode_enc, beq_self_eq_true, ↓reduceIte,
      decSecretKeyNat.decode_enc, encodeDecaps, schnorrDecodableGroups_isElem,
      SchnorrGroup.isElem, encNat_apply]
    decide
  · rw [kdDecaps_eq_some_iff]
    refine ⟨⟨0, 0⟩, rfl, ?_⟩
    simp only [decaps, Cslib.Crypto.ProjectiveHash.projHash2, smul_zero, add_zero]
    rfl
  · have hne : (encCiphertextWords (decCiphertextWords.decode []) == []) = false := by decide
    simp only [kdDecaps, hne, Bool.false_eq_true, ↓reduceIte]
  · have hne : (encCiphertextWords (decCiphertextWords.decode [true]) == [true]) = false := by
      decide
    simp only [kdDecaps, hne, Bool.false_eq_true, ↓reduceIte]

/-- Negative regression (Schnorr order-2 twist secret-key parity oracle rejected on both halves):
for every odd-order Schnorr group schedule (`2 < (d n).order`), `uTwist = ((d n).modulus - 1).bits`
fails `isElem`, so both `encodeDecaps` and `kdDecaps` return `none` on `⟨uTwist, encode 0⟩` and
`⟨encode 0, uTwist⟩` regardless of secret-key parity (verified both universally and concretely for
even vs. odd exponents on `(23, 11, 2)`). -/
example (tagNat : schnorrGroups.Desc × List Bool × List Bool → ℕ)
    (extract : schnorrGroups.Desc × List Bool → List Bool)
    (d : ℕ → schnorrGroups.Desc) (n : ℕ) (hq : 2 < (d n).order)
    (sk : SecretKeyNat) (skWord : List Bool) :
    let desc := d n
    let uTwist := (desc.modulus - 1).bits
    let zWord := schnorrGroups.encode desc 0
    0 < ofBits uTwist ∧ ofBits uTwist < desc.modulus ∧ (ofBits uTwist).bits = uTwist ∧
    schnorrDecodableGroups.isElem (desc, uTwist) = false ∧
    encodeDecaps schnorrDecodableGroups tagNat desc sk uTwist zWord = none ∧
    encodeDecaps schnorrDecodableGroups tagNat desc sk zWord uTwist = none ∧
    kdDecaps schnorrDecodableGroups tagNat extract d n skWord
      (encCiphertextWords ⟨uTwist, zWord⟩) = none ∧
    kdDecaps schnorrDecodableGroups tagNat extract d n skWord
      (encCiphertextWords ⟨zWord, uTwist⟩) = none ∧
    kdDecaps schnorrDecodableGroups (fun _ => 0) Prod.snd
      (fun _ => DesignatedVerifierSig.schnorrDesc23) 0 (encSecretKeyNat ⟨2, 2, 0, 0⟩)
      (encCiphertextWords ⟨(22 : ℕ).bits, [true]⟩) = none ∧
    kdDecaps schnorrDecodableGroups (fun _ => 0) Prod.snd
      (fun _ => DesignatedVerifierSig.schnorrDesc23) 0 (encSecretKeyNat ⟨1, 1, 0, 0⟩)
      (encCiphertextWords ⟨(22 : ℕ).bits, [true]⟩) = none ∧
    kdDecaps schnorrDecodableGroups (fun _ => 0) Prod.snd
      (fun _ => DesignatedVerifierSig.schnorrDesc23) 0 (encSecretKeyNat ⟨2, 2, 0, 0⟩)
      (encCiphertextWords ⟨[true], (22 : ℕ).bits⟩) = none ∧
    kdDecaps schnorrDecodableGroups (fun _ => 0) Prod.snd
      (fun _ => DesignatedVerifierSig.schnorrDesc23) 0 (encSecretKeyNat ⟨1, 1, 0, 0⟩)
      (encCiphertextWords ⟨[true], (22 : ℕ).bits⟩) = none := by
  dsimp only
  have hp2 : 2 < (d n).modulus := by
    have h1 := (d n).one_lt_generator
    have h2 := (d n).generator_lt
    omega
  have hnot := DesignatedVerifierSig.schnorr_twist_isElem_false (d n) hq
  have h22 : schnorrDecodableGroups.isElem (DesignatedVerifierSig.schnorrDesc23, (22 : ℕ).bits) =
      false := by
    rw [schnorrDecodableGroups_isElem]
    simp only [SchnorrGroup.isElem, encNat_apply, ofBits_bits]
    decide
  refine ⟨by rw [ofBits_bits]; omega, by rw [ofBits_bits]; omega, congrArg Nat.bits (ofBits_bits _),
    hnot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [encodeDecaps, hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [encodeDecaps, hnot, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [kdDecaps, decCiphertextWords.decode_enc, beq_self_eq_true, ↓reduceIte,
      encodeDecaps, hnot, Bool.false_and, Bool.false_eq_true, Option.map_none]
  · simp only [kdDecaps, decCiphertextWords.decode_enc, beq_self_eq_true, ↓reduceIte,
      encodeDecaps, hnot, Bool.and_false, Bool.false_eq_true, Option.map_none]
  · simp only [kdDecaps, decCiphertextWords.decode_enc, beq_self_eq_true, ↓reduceIte,
      encodeDecaps, h22, Bool.false_and, Bool.false_eq_true, Option.map_none]
  · simp only [kdDecaps, decCiphertextWords.decode_enc, beq_self_eq_true, ↓reduceIte,
      encodeDecaps, h22, Bool.false_and, Bool.false_eq_true, Option.map_none]
  · simp only [kdDecaps, decCiphertextWords.decode_enc, beq_self_eq_true, ↓reduceIte,
      encodeDecaps, h22, Bool.and_false, Bool.false_eq_true, Option.map_none]
  · simp only [kdDecaps, decCiphertextWords.decode_enc, beq_self_eq_true, ↓reduceIte,
      encodeDecaps, h22, Bool.and_false, Bool.false_eq_true, Option.map_none]

/-- Negative regression (Schnorr zero-residue `[]` key-independent bypass rejected):
`schnorrDecodableGroups.isElem (d n, []) = false`, so `encodeDecaps` and `kdDecaps` return `none`
whenever either ciphertext coordinate is the zero-residue encoding `[]`. -/
example (tagNat : schnorrGroups.Desc × List Bool × List Bool → ℕ)
    (extract : schnorrGroups.Desc × List Bool → List Bool)
    (d : ℕ → schnorrGroups.Desc) (n : ℕ) (sk : SecretKeyNat) (skWord : List Bool)
    (u : schnorrGroups.Carrier (d n)) :
    schnorrDecodableGroups.isElem (d n, []) = false ∧
    encodeDecaps schnorrDecodableGroups tagNat (d n) sk [] [] = none ∧
    encodeDecaps schnorrDecodableGroups tagNat (d n) sk [] (schnorrGroups.encode (d n) u) = none ∧
    encodeDecaps schnorrDecodableGroups tagNat (d n) sk (schnorrGroups.encode (d n) u) [] = none ∧
    kdDecaps schnorrDecodableGroups tagNat extract d n skWord
      (encCiphertextWords ⟨[], []⟩) = none ∧
    kdDecaps schnorrDecodableGroups tagNat extract d n skWord
      (encCiphertextWords ⟨[], schnorrGroups.encode (d n) u⟩) = none ∧
    kdDecaps schnorrDecodableGroups tagNat extract d n skWord
      (encCiphertextWords ⟨schnorrGroups.encode (d n) u, []⟩) = none := by
  have hnot : schnorrDecodableGroups.isElem (d n, []) = false := by
    rw [schnorrDecodableGroups_isElem]
    have h0 : ofBits [] = 0 := rfl
    simp [SchnorrGroup.isElem, h0]
  refine ⟨hnot, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [encodeDecaps, hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [encodeDecaps, hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [encodeDecaps, hnot, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [kdDecaps, decCiphertextWords.decode_enc, beq_self_eq_true, ↓reduceIte,
      encodeDecaps, hnot, Bool.false_and, Bool.false_eq_true, Option.map_none]
  · simp only [kdDecaps, decCiphertextWords.decode_enc, beq_self_eq_true, ↓reduceIte,
      encodeDecaps, hnot, Bool.false_and, Bool.false_eq_true, Option.map_none]
  · simp only [kdDecaps, decCiphertextWords.decode_enc, beq_self_eq_true, ↓reduceIte,
      encodeDecaps, hnot, Bool.and_false, Bool.false_eq_true, Option.map_none]

/-- Negative regression (universal non-canonical ciphertext framing rejected): across every
`DecodablePrimeOrderGroupFamily`, the non-canonical bitstrings `[]` and `[true]` (both distinct from
`encCiphertextWords ⟨[], []⟩ = [false]`) return `none`, and every accepted ciphertext word has a
unique canonical `Ciphertext` preimage via `kdDecaps_eq_some_iff`. -/
example (F : DecodablePrimeOrderGroupFamily)
    (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (extract : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc) (n : ℕ) (skWord : List Bool) :
    ([] : List Bool) ≠ encCiphertextWords ⟨[], []⟩ ∧
    ([true] : List Bool) ≠ encCiphertextWords ⟨[], []⟩ ∧
    kdDecaps F tagNat extract d n skWord [] = none ∧
    kdDecaps F tagNat extract d n skWord [true] = none ∧
    ∀ ctWord key, kdDecaps F tagNat extract d n skWord ctWord = some key →
      ∃! ct : Ciphertext F.toPrimeOrderGroupFamily (d n),
        ctWord = encCiphertextWords ct.toWords := by
  have hne0 : (encCiphertextWords (decCiphertextWords.decode []) == []) = false := by decide
  have hne1 : (encCiphertextWords (decCiphertextWords.decode [true]) == [true]) = false := by
    decide
  refine ⟨by decide, by decide, ?_, ?_, fun ctWord key h => ?_⟩
  · simp only [kdDecaps, hne0, Bool.false_eq_true, ↓reduceIte]
  · simp only [kdDecaps, hne1, Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨ct, hct, _⟩ := (kdDecaps_eq_some_iff F tagNat extract d n skWord ctWord key).mp h
    exact ⟨ct, hct, fun ct' hct' =>
      encCiphertextWords_toWords_injective F.toPrimeOrderGroupFamily (d n) (hct'.symm.trans hct)⟩

end CslibFrontierTests.Crypto.KurosawaDesmedt

end CslibFrontierTests.Crypto.Merged.KurosawaDesmedt
