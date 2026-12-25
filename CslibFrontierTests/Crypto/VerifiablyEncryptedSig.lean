/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Security
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.Pairing
import Mathlib.NumberTheory.Bertrand

/-!
# Verifiably encrypted signature construction and security tests
-/

set_option linter.privateModule false

/-!
## Tests for verifiably encrypted BLS signatures (BGLS)

Executable `decide` checks and exact `PMF` instantiations for
`Cslib.Crypto.VerifiablyEncryptedSig` over `ZMod 7`, zero-pairing degeneracy `paramsZero7`, and
the non-cyclic cofactor group `Fin 2 → ZMod 7`.
-/

section

namespace CslibFrontierTests.Crypto.VerifiablyEncryptedSig

open Cslib.Crypto.VerifiablyEncryptedSig Cslib.Probability
open scoped ENNReal

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Asymmetric-generator pairing parameters over `ZMod 7` with `g₁ = 2`, `g₂ = 3`. -/
def params7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 where
  g₁ := 2
  g₂ := 3
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- Degenerate zero-pairing parameters over `ZMod 7`. -/
def paramsZero7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 where
  g₁ := 2
  g₂ := 3
  pair := 0

/-- First coordinate projection `Fin 2 → ZMod 7` lifted to a bilinear pairing, leaving the second
coordinate as an unauthenticated cofactor subgroup. -/
def paramsCofactor7 : Params (Fin 2 → ZMod 7) (ZMod 7) (ZMod 7) 7 where
  g₁ i := if i = 0 then 1 else 0
  g₂ := 1
  pair := (LinearMap.mul (ZMod 7) (ZMod 7)).comp (LinearMap.proj (R := ZMod 7) (0 : Fin 2))

/-- Signer secret keys for 3-party aggregation tests over `ZMod 7`. -/
def aggSk7 : Fin 3 → ZMod 7
  | 0 => 2
  | 1 => 5
  | 2 => 4

/-- Signer public keys matching `aggSk7` under `params7.g₂`. -/
def aggPk7 (i : Fin 3) : ZMod 7 := aggSk7 i • params7.g₂

/-- Message digests for 3-party aggregation tests over `ZMod 7`. -/
def aggMsg7 : Fin 3 → ZMod 7
  | 0 => 3
  | 1 => 6
  | 2 => 1

/-- Blinding scalars for 3-party aggregation tests over `ZMod 7`. -/
def aggRand7 : Fin 3 → ZMod 7
  | 0 => 1
  | 1 => 4
  | 2 => 6

/-- Individual VES ciphertexts for 3-party aggregation under `skA = 4` over `ZMod 7`. -/
def aggVes7 (i : Fin 3) : VES (ZMod 7) :=
  params7.createVES (aggSk7 i) ((4 : ZMod 7) • params7.g₁) (aggMsg7 i) (aggRand7 i)

/-- Sample valid VES over `ZMod 7` with `skS = 3`, `skA = 4`, `h = 5`, `r = 2`. -/
def ves7Sample : VES (ZMod 7) :=
  params7.createVES 3 ((4 : ZMod 7) • params7.g₁) 5 2

/-- Invalid VES over `ZMod 7` obtained by tampering with the blinding component `mu`. -/
def ves7BadMu : VES (ZMod 7) :=
  ⟨ves7Sample.omega, ves7Sample.mu + 1⟩

/-- Invalid VES over `ZMod 7` obtained by tampering with the masked signature `omega`. -/
def ves7BadOmega : VES (ZMod 7) :=
  ⟨ves7Sample.omega + 1, ves7Sample.mu⟩

/-- Message digest in the prime-order subgroup `⟨g₁⟩` of `paramsCofactor7`. -/
def msgCofactor7 : Fin 2 → ZMod 7 :=
  fun i => if i = 0 then 4 else 0

/-- Valid VES in `paramsCofactor7` whose blinding component `(0, 1)` lies outside `⟨(1, 0)⟩`. -/
def vesCofactorOffSubgroup : VES (Fin 2 → ZMod 7) where
  omega i := if i = 0 then 1 else 3
  mu i := if i = 0 then 0 else 1

/-- Valid VES in `paramsCofactor7` whose blinding component `(5, 0)` lies in `⟨(1, 0)⟩`. -/
def vesCofactorOnSubgroup : VES (Fin 2 → ZMod 7) :=
  paramsCofactor7.createVES 2 ((3 : ZMod 7) • paramsCofactor7.g₁) msgCofactor7 5

/-- Exhaustive executable verification, adjudication, rerandomization, aggregation, and negative
boundary checks over `ZMod 7`. -/
theorem ves_zmod7_executable :
    params7.AdjudicatorKeyValid ((4 : ZMod 7) • params7.g₁) ((4 : ZMod 7) • params7.g₂) ∧
    (∀ r : ZMod 7,
      params7.verifyVES ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5
        (params7.createVES 3 ((4 : ZMod 7) • params7.g₁) 5 r)) ∧
    (∀ r : ZMod 7,
      params7.verifyBLS ((3 : ZMod 7) • params7.g₂) 5
        (adjudicate (4 : ZMod 7) (params7.createVES 3 ((4 : ZMod 7) • params7.g₁) 5 r)) ∧
      adjudicate (4 : ZMod 7) (params7.createVES 3 ((4 : ZMod 7) • params7.g₁) 5 r) =
        (3 : ZMod 7) • (5 : ZMod 7)) ∧
    (∀ r' : ZMod 7,
      params7.verifyVES ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5
        (params7.reRand ((4 : ZMod 7) • params7.g₁) r' ves7Sample) ∧
      adjudicate (4 : ZMod 7) (params7.reRand ((4 : ZMod 7) • params7.g₁) r' ves7Sample) =
        adjudicate (4 : ZMod 7) ves7Sample) ∧
    params7.reRand ((4 : ZMod 7) • params7.g₁) 3 ves7Sample =
      params7.createVES 3 ((4 : ZMod 7) • params7.g₁) 5 5 ∧
    params7.reRand ((4 : ZMod 7) • params7.g₁) 3 ves7Sample ≠ ves7Sample ∧
    params7.verifyAggVES Finset.univ aggPk7 ((4 : ZMod 7) • params7.g₂) aggMsg7
      (aggregateVES Finset.univ aggVes7) ∧
    params7.verifyAggBLS Finset.univ aggPk7 aggMsg7
      (adjudicate (4 : ZMod 7) (aggregateVES Finset.univ aggVes7)) ∧
    adjudicate (4 : ZMod 7) (aggregateVES Finset.univ aggVes7) =
      ∑ i : Fin 3, aggSk7 i • aggMsg7 i ∧
    ¬ params7.AdjudicatorKeyValid ((4 : ZMod 7) • params7.g₁) ((5 : ZMod 7) • params7.g₂) ∧
    ¬ params7.verifyVES ((3 : ZMod 7) • params7.g₂) ((5 : ZMod 7) • params7.g₂) 5 ves7Sample ∧
    ¬ params7.verifyVES ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5 ves7BadMu ∧
    ¬ params7.verifyVES ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5 ves7BadOmega ∧
    ¬ params7.verifyBLS ((3 : ZMod 7) • params7.g₂) 5 (adjudicate (5 : ZMod 7) ves7Sample) ∧
    (params7.createVES 3 0 5 2).omega = (3 : ZMod 7) • (5 : ZMod 7) ∧
    params7.verifyVES ((3 : ZMod 7) • params7.g₂) 0 5 ⟨(3 : ZMod 7) • (5 : ZMod 7), 6⟩ := by
  decide

/-- Zero-pairing degeneracy check over `paramsZero7`: an invalid forged ciphertext passes
`verifyVES` yet adjudicates away from `skS • h`. -/
theorem ves_degeneracy_executable :
    paramsZero7.verifyVES ((3 : ZMod 7) • paramsZero7.g₂) ((4 : ZMod 7) • paramsZero7.g₂) 5
      ⟨0, 1⟩ ∧
    adjudicate (4 : ZMod 7) (⟨0, 1⟩ : VES (ZMod 7)) ≠ (3 : ZMod 7) • (5 : ZMod 7) := by
  decide

/-- Exact `PMF` uniformity, rerandomization hiding, `card_validVESFinset`, and point masses
`(7 : ℝ≥0∞)⁻¹` and `0` over `ZMod 7`. -/
theorem ves_zmod7_pmf_and_api :
    params7.reRandDist ((4 : ZMod 7) • params7.g₁) ves7Sample =
      params7.createVESDist 3 ((4 : ZMod 7) • params7.g₁) 5 ∧
    (params7.validVESFinset ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5).card = 7 ∧
    params7.createVESDist 3 ((4 : ZMod 7) • params7.g₁) 5 ves7Sample = (7 : ℝ≥0∞)⁻¹ ∧
    params7.reRandDist ((4 : ZMod 7) • params7.g₁) ves7Sample ves7Sample = (7 : ℝ≥0∞)⁻¹ ∧
    params7.createVESDist 3 ((4 : ZMod 7) • params7.g₁) 5 ves7BadMu = 0 := by
  have hnd : params7.LeftNondegenerate :=
    params7.leftNondegenerate_of_pair_ne_zero (ZMod.card 7) (by decide)
  have hkey : params7.AdjudicatorKeyValid ((4 : ZMod 7) • params7.g₁)
      ((4 : ZMod 7) • params7.g₂) := params7.adjudicatorKeyValid_of_sk 4
  have hver : params7.verifyVES ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5
      ves7Sample := params7.verifyVES_createVES hkey
  have hrerand := params7.reRandDist_eq_createVESDist (ZMod.card 7) (by decide) hnd 3 4 5 hver
  have hcard : (params7.validVESFinset ((3 : ZMod 7) • params7.g₂)
      ((4 : ZMod 7) • params7.g₂) 5).card = 7 :=
    (params7.card_validVESFinset hnd 3 4 5).trans (ZMod.card 7)
  have hunif := params7.createVESDist_eq_uniform_valid (ZMod.card 7) (by decide) hnd 3 4 5
  have hmem : ves7Sample ∈
      params7.validVESFinset ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5 := by
    simpa only [Params.validVESFinset, Finset.mem_filter, Finset.mem_univ, true_and] using hver
  have hnotmem : ves7BadMu ∉
      params7.validVESFinset ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5 := by
    simp only [Params.validVESFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have hmass : params7.createVESDist 3 ((4 : ZMod 7) • params7.g₁) 5 ves7Sample =
      (7 : ℝ≥0∞)⁻¹ := by
    simp only [hunif, PMF.uniformOfFinset_apply, hmem, ↓reduceIte, hcard, Nat.cast_ofNat]
  have hzero : params7.createVESDist 3 ((4 : ZMod 7) • params7.g₁) 5 ves7BadMu = 0 := by
    simp only [hunif, PMF.uniformOfFinset_apply, hnotmem, ↓reduceIte]
  exact ⟨hrerand, hcard, hmass, by rw [hrerand, hmass], hzero⟩

/-- Non-cyclic cofactor contrast on `Fin 2 → ZMod 7`: an off-subgroup `ves.mu = (0, 1) ∉ ⟨(1, 0)⟩`
breaks `reRandDist = createVESDist` even though it verifies and adjudicates to `skS • h`, while an
in-subgroup `ves.mu = (5, 0)` matches `createVESDist`. -/
theorem ves_cofactor_pmf :
    paramsCofactor7.verifyVES ((2 : ZMod 7) • paramsCofactor7.g₂)
      ((3 : ZMod 7) • paramsCofactor7.g₂) msgCofactor7 vesCofactorOffSubgroup ∧
    adjudicate (3 : ZMod 7) vesCofactorOffSubgroup = (2 : ZMod 7) • msgCofactor7 ∧
    paramsCofactor7.reRandDist ((3 : ZMod 7) • paramsCofactor7.g₁) vesCofactorOffSubgroup ≠
      paramsCofactor7.createVESDist 2 ((3 : ZMod 7) • paramsCofactor7.g₁) msgCofactor7 ∧
    paramsCofactor7.reRandDist ((3 : ZMod 7) • paramsCofactor7.g₁) vesCofactorOnSubgroup =
      paramsCofactor7.createVESDist 2 ((3 : ZMod 7) • paramsCofactor7.g₁) msgCofactor7 := by
  have hnot : ∀ r : ZMod 7, vesCofactorOffSubgroup.mu ≠ r • paramsCofactor7.g₁ := by
    intro r hr
    have h1 := congrFun hr 1
    simp only [vesCofactorOffSubgroup, paramsCofactor7, Pi.smul_apply, smul_eq_mul,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mul_zero] at h1
    exact absurd h1 (by decide)
  have honAdj : adjudicate (3 : ZMod 7) vesCofactorOnSubgroup = (2 : ZMod 7) • msgCofactor7 := by
    funext i
    fin_cases i <;> decide
  exact ⟨by decide,
    by funext i; fin_cases i <;> decide,
    paramsCofactor7.reRandDist_ne_createVESDist_of_not_smul 2 _ msgCofactor7 hnot,
    paramsCofactor7.reRandDist_eq_createVESDist_of_eq_smul 2 3 msgCofactor7 honAdj ⟨5, rfl⟩⟩

end CslibFrontierTests.Crypto.VerifiablyEncryptedSig

end

/-!
## Tests for word-level BGLS verifiably encrypted signatures and asymptotic security

An ordinary `module` client of `CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Scheme`
and `CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Security`:

1. **Bi-decodable pairing fixtures:** reuses `biDecodablePrimePairing` (`primeDecodablePairing`),
   `d7`, and `cofactor2PairingFamily` (`Cofactor2OddPrime`, `cofactor2TorsionWord`,
   `cofactor2ShiftedWord`) from `CslibFrontierTests.Crypto.Pairing`.
2. **Concrete word-level execution and encoding boundaries over `ZMod 7`:** exercises
   `isValidVES`, `vesVerifyWord`, and `vesAdjudicateWord` on honest, re-randomized, tampered,
   wrong-key, identity-key, non-canonical, and malformed inputs.
3. **Cofactor-2 subgroup and adjudication regression suite:** proves honest
   verification/adjudication completeness over `cofactor2PairingFamily` alongside rejection of
   torsion signer keys, non-subgroup digests, shifted non-subgroup keys, torsion adjudicator keys,
   identity keys, and non-subgroup VES words.
4. **Asymptotic endpoint ergonomics:** certifies adaptive `VESForger` and
   `VESOpacityNoAdjAdversary` witnesses and instantiates `CoCDH.vesUnforgeable` and
   `CoCDH.vesOpaqueNoAdj` on Bertrand primes.
5. **Nonvacuity witnesses:** shows `not_vesUnforgeable_const` and `not_vesOpaqueNoAdj_const`,
   establishing that both security notions fail for every fixed-group constant parameter sequence
   `fun _ => d`.
-/
noncomputable section

namespace CslibFrontierTests.Crypto.VerifiablyEncryptedSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.DecodablePairingGroupFamily
open Cslib.Crypto.VerifiablyEncryptedSig Cslib.Crypto.Protocols.ROMSignature Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped ENNReal NNReal

/-! ### Concrete word-level execution and encoding boundaries over `ZMod 7` -/

private abbrev B7 : BiDecodablePairingGroupFamily := biDecodablePrimePairing
private abbrev P7 : PairingGroupFamily := B7.toPairingGroupFamily

private def pkS7 : List Bool :=
  primeDecodablePairing.G₁.encode d7 ((3 : ZMod 7) • primeDecodablePairing.G₁.generator d7)
private def pkA₂7 : List Bool :=
  primeDecodablePairing.G₁.encode d7 ((4 : ZMod 7) • primeDecodablePairing.G₁.generator d7)
private def skA7 : List Bool := primeDecodablePairing.G₀.encScalar d7 (4 : ZMod 7)
private def h5Word7 : List Bool := primeDecodablePairing.G₀.encode d7 (5 : ZMod 7)
private def sig5Word7 : List Bool :=
  primeDecodablePairing.G₀.encode d7 ((3 : ZMod 7) • (5 : ZMod 7))

private def vesWord7 (r : ZMod 7) : List Bool :=
  encodeVES primeDecodablePairing.toPairingGroupFamily d7
    ((toParams primeDecodablePairing.toPairingGroupFamily d7).createVES (3 : ZMod 7)
      ((4 : ZMod 7) • primeDecodablePairing.G₀.generator d7) (5 : ZMod 7) r)

private def rerandWord7 (r r' : ZMod 7) : List Bool :=
  encodeVES primeDecodablePairing.toPairingGroupFamily d7
    ((toParams primeDecodablePairing.toPairingGroupFamily d7).reRand
      ((4 : ZMod 7) • primeDecodablePairing.G₀.generator d7) r'
      ((toParams primeDecodablePairing.toPairingGroupFamily d7).createVES (3 : ZMod 7)
        ((4 : ZMod 7) • primeDecodablePairing.G₀.generator d7) (5 : ZMod 7) r))

private theorem vesWord_zmod7_encoding_boundaries :
    isValidVES primeDecodablePairing d7 (vesWord7 2) = true ∧
    isValidVES primeDecodablePairing d7 [] = false ∧
    isValidVES primeDecodablePairing d7 [true] = false ∧
    isValidVES primeDecodablePairing d7 (encWordPair ([true, false], P7.G₀.encode d7 0)) = false ∧
    isValidVES primeDecodablePairing d7 (encWordPair (Nat.bits 8, P7.G₀.encode d7 0)) = false ∧
    vesVerifyWord B7 d7 pkS7 pkA₂7 h5Word7 [true] = false ∧
    vesVerifyWord B7 d7 (P7.G₁.encode d7 0) pkA₂7 h5Word7 (encodeVES P7 d7 ⟨0, 0⟩) = false ∧
    vesVerifyWord B7 d7 pkS7 (P7.G₁.encode d7 0) h5Word7
      (encodeVES P7 d7 ⟨(3 : ZMod 7) • (5 : ZMod 7), 1⟩) = false ∧
    vesVerifyWord B7 d7 (Nat.bits 8) pkA₂7 h5Word7 (vesWord7 2) = false ∧
    vesVerifyWord B7 d7 pkS7 (Nat.bits 8) h5Word7 (vesWord7 2) = false ∧
    vesVerifyWord B7 d7 pkS7 pkA₂7 (Nat.bits 8) (vesWord7 2) = false := by
  decide

private def ves7BadOmegaWord : List Bool :=
  let v := (toParams P7 d7).createVES 3 ((4 : ZMod 7) • P7.G₀.generator d7) 5 2
  encodeVES P7 d7 ⟨v.omega + 1, v.mu⟩

private def ves7BadMuWord : List Bool :=
  let v := (toParams P7 d7).createVES 3 ((4 : ZMod 7) • P7.G₀.generator d7) 5 2
  encodeVES P7 d7 ⟨v.omega, v.mu + 1⟩

private theorem vesWord_zmod7_verify_and_adjudicate :
    vesVerifyWord B7 d7 pkS7 pkA₂7 h5Word7 (vesWord7 2) = true ∧
    vesVerifyWord B7 d7 pkS7 pkA₂7 h5Word7 (rerandWord7 2 3) = true ∧
    vesAdjudicateWord P7 d7 skA7 (vesWord7 2) = sig5Word7 ∧
    vesAdjudicateWord P7 d7 skA7 (rerandWord7 2 3) = sig5Word7 ∧
    vesVerifyWord B7 d7 pkS7 pkA₂7 h5Word7 ves7BadOmegaWord = false ∧
    vesVerifyWord B7 d7 pkS7 pkA₂7 h5Word7 ves7BadMuWord = false ∧
    vesVerifyWord B7 d7 (B7.G₁.encode d7 ((2 : ZMod 7) • B7.G₁.generator d7))
      pkA₂7 h5Word7 (vesWord7 2) = false ∧
    vesVerifyWord B7 d7 pkS7 (B7.G₁.encode d7 ((5 : ZMod 7) • B7.G₁.generator d7))
      h5Word7 (vesWord7 2) = false := by
  have h1 : vesVerifyWord B7 d7 pkS7 pkA₂7 h5Word7 (vesWord7 2) = true := by
    rw [pkS7, pkA₂7, h5Word7, vesWord7, vesVerifyWord_iff_verifyVES]
    decide
  have h2 : vesVerifyWord B7 d7 pkS7 pkA₂7 h5Word7 (rerandWord7 2 3) = true := by
    rw [pkS7, pkA₂7, h5Word7, rerandWord7, vesVerifyWord_iff_verifyVES]
    decide
  have h3 : vesAdjudicateWord P7 d7 skA7 (vesWord7 2) = sig5Word7 := by
    rw [skA7, vesWord7, sig5Word7, vesAdjudicateWord_encodeVES,
      (primeDecodablePairing.G₀.encode_injective d7).eq_iff]
    decide
  have h4 : vesAdjudicateWord P7 d7 skA7 (rerandWord7 2 3) = sig5Word7 := by
    rw [skA7, rerandWord7, sig5Word7, vesAdjudicateWord_encodeVES,
      (primeDecodablePairing.G₀.encode_injective d7).eq_iff]
    decide
  have h5 : vesVerifyWord B7 d7 pkS7 pkA₂7 h5Word7 ves7BadOmegaWord = false := by
    rw [Bool.eq_false_iff, ne_eq, pkS7, pkA₂7, h5Word7, ves7BadOmegaWord,
      vesVerifyWord_iff_verifyVES]
    decide
  have h6 : vesVerifyWord B7 d7 pkS7 pkA₂7 h5Word7 ves7BadMuWord = false := by
    rw [Bool.eq_false_iff, ne_eq, pkS7, pkA₂7, h5Word7, ves7BadMuWord,
      vesVerifyWord_iff_verifyVES]
    decide
  have h7 : vesVerifyWord B7 d7 (B7.G₁.encode d7 ((2 : ZMod 7) • B7.G₁.generator d7))
      pkA₂7 h5Word7 (vesWord7 2) = false := by
    rw [Bool.eq_false_iff, ne_eq, pkA₂7, h5Word7, vesWord7, vesVerifyWord_iff_verifyVES]
    decide
  have h8 : vesVerifyWord B7 d7 pkS7 (B7.G₁.encode d7 ((5 : ZMod 7) • B7.G₁.generator d7))
      h5Word7 (vesWord7 2) = false := by
    rw [Bool.eq_false_iff, ne_eq, pkS7, h5Word7, vesWord7, vesVerifyWord_iff_verifyVES]
    decide
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ### Cofactor-2 `BiDecodablePairingGroupFamily` subgroup and adjudication regression suite -/

-- Positive regression on `cofactor2PairingFamily`: honest nonzero keys verify and adjudicate to
-- `skS • h` for every odd prime `d`, digest `h`, and blinding scalar `r`.
private theorem cofactor2_honest_verify_and_adjudicate
    (d : Cofactor2OddPrime) (skS skA h r : ZMod d.val) (hskS : skS ≠ 0) (hskA : skA ≠ 0) :
    let P := cofactor2PairingFamily
    let skS' : ZMod (P.G₀.order d) := skS
    let skA' : ZMod (P.G₀.order d) := skA
    let h' : P.G₀.Carrier d := h
    let r' : ZMod (P.G₀.order d) := r
    let pkS := P.G₁.encode d (skS' • P.G₁.generator d)
    let pkA₂ := P.G₁.encode d (skA' • P.G₁.generator d)
    let hWord := P.G₀.encode d h'
    let ves := encodeVES P.toPairingGroupFamily d
      ((toParams P.toPairingGroupFamily d).createVES skS' (skA' • P.G₀.generator d) h' r')
    vesVerifyWord P d pkS pkA₂ hWord ves = true ∧
      vesAdjudicateWord P.toPairingGroupFamily d (P.G₀.encScalar d skA') ves =
        P.G₀.encode d (skS' • h') := by
  dsimp only
  have hkey : (toParams cofactor2PairingFamily.toPairingGroupFamily d).AdjudicatorKeyValid
      ((skA : ZMod (cofactor2PairingFamily.G₀.order d)) • cofactor2PairingFamily.G₀.generator d)
      ((skA : ZMod (cofactor2PairingFamily.G₀.order d)) • cofactor2PairingFamily.G₁.generator d) :=
    (toParams cofactor2PairingFamily.toPairingGroupFamily d).adjudicatorKeyValid_of_sk skA
  have hpkS : (skS : ZMod (cofactor2PairingFamily.G₀.order d)) •
      cofactor2PairingFamily.G₁.generator d ≠ 0 := by
    intro h0
    exact hskS (cofactor2PairingFamily.G₁.toFamily.smul_generator_injective d (by simpa using h0))
  have hpkA₂ : (skA : ZMod (cofactor2PairingFamily.G₀.order d)) •
      cofactor2PairingFamily.G₁.generator d ≠ 0 := by
    intro h0
    exact hskA (cofactor2PairingFamily.G₁.toFamily.smul_generator_injective d (by simpa using h0))
  refine ⟨?_, ?_⟩
  · rw [vesVerifyWord_iff_verifyVES]
    exact ⟨hpkS, hpkA₂, _, rfl,
      (toParams cofactor2PairingFamily.toPairingGroupFamily d).verifyVES_createVES hkey⟩
  · rw [vesAdjudicateWord_encodeVES]
    exact congrArg (cofactor2PairingFamily.G₀.encode d)
      (by simp [adjudicate, Params.createVES, toParams, mul_comm])

-- Negative regression: torsion signer key, non-subgroup digest against honest keys, shifted
-- non-subgroup keys, torsion adjudicator key, identity keys, and non-subgroup VES words are all
-- rejected by `vesVerifyWord` on `cofactor2PairingFamily`.
private theorem cofactor2_subgroup_and_adjudication_attacks_rejected
    (d : Cofactor2OddPrime) (uS uA h μ : ZMod d.val)
    (pkSWord pkA₂Word hWord vesWord w : List Bool) :
    let P := cofactor2PairingFamily
    let pkS := P.G₁.encode d uS
    let pkA₂ := P.G₁.encode d uA
    let hEnc := P.G₀.encode d h
    (cofactor2TorsionWord d ≠ P.G₁.encode d (0 : ZMod d.val) ∧
      P.isElem₁ (d, cofactor2TorsionWord d) = false ∧
      vesVerifyWord P d (cofactor2TorsionWord d) pkA₂Word hWord vesWord = false) ∧
    (P.isElem₀ (d, cofactor2TorsionWord d) = false ∧
      vesVerifyWord P d pkS pkA₂ (cofactor2TorsionWord d) vesWord = false) ∧
    (cofactor2ShiftedWord d uS ≠ pkS ∧ cofactor2ShiftedWord d uA ≠ pkA₂ ∧
      vesVerifyWord P d (cofactor2ShiftedWord d uS) pkA₂ hWord vesWord = false ∧
      vesVerifyWord P d pkS (cofactor2ShiftedWord d uA) hWord vesWord = false ∧
      vesVerifyWord P d (cofactor2ShiftedWord d uS) (cofactor2ShiftedWord d uA)
        hWord vesWord = false) ∧
    (vesVerifyWord P d (P.G₁.encode d (uS • (1 : ZMod d.val))) (cofactor2TorsionWord d) hEnc
      (encodeVES P.toPairingGroupFamily d ⟨uS • h, μ⟩) = false) ∧
    (vesVerifyWord P d (P.G₁.encode d (0 : ZMod d.val)) pkA₂Word hWord vesWord = false ∧
      vesVerifyWord P d pkSWord (P.G₁.encode d (0 : ZMod d.val)) hWord vesWord = false) ∧
    (vesVerifyWord P d pkSWord pkA₂Word hWord
        (encWordPair (cofactor2TorsionWord d, w)) = false ∧
      vesVerifyWord P d pkSWord pkA₂Word hWord
        (encWordPair (w, cofactor2TorsionWord d)) = false) := by
  dsimp only
  have htor := cofactor2TorsionWord_spec d
  have htor₀ : cofactor2PairingFamily.isElem₀ (d, cofactor2TorsionWord d) = false := htor.2
  have hshS := cofactor2ShiftedWord_spec d uS
  have hshA := cofactor2ShiftedWord_spec d uA
  refine ⟨⟨htor.1, htor.2, ?_⟩, ⟨htor₀, ?_⟩, ⟨hshS.1, hshA.1, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩
  · simp only [vesVerifyWord, htor.2, Bool.false_and]
  · simp only [vesVerifyWord, htor₀, Bool.and_false, Bool.false_and]
  · simp only [vesVerifyWord, hshS.2, Bool.false_and]
  · simp only [vesVerifyWord, hshA.2, Bool.and_false, Bool.false_and]
  · simp only [vesVerifyWord, hshS.2, Bool.false_and]
  · simp only [vesVerifyWord, htor.2, Bool.and_false, Bool.false_and]
  · simp only [vesVerifyWord]
    have hne : (cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val) !=
        cofactor2PairingFamily.G₁.encode d 0) = false := bne_self_eq_false _
    simp only [hne, Bool.and_false, Bool.false_and]
  · simp only [vesVerifyWord]
    have hne : (cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val) !=
        cofactor2PairingFamily.G₁.encode d 0) = false := bne_self_eq_false _
    simp only [hne, Bool.and_false, Bool.false_and]
  · simp only [vesVerifyWord, isValidVES, vesPairDecoder, Decoder.decode_enc, htor₀,
      Bool.and_false, Bool.false_and]
  · simp only [vesVerifyWord, isValidVES, vesPairDecoder, Decoder.decode_enc, htor₀,
      Bool.and_false, Bool.false_and]

/-- Concrete separation on `cofactor2PairingFamily` at `q = 5`: honest nonzero VES verifies
(`true`) and adjudicates, while shifted keys reject (`false`), breaking key substitution. -/
private theorem cofactor2_q5_positive_and_negative :
    let d5 : Cofactor2OddPrime := ⟨5, by decide, by decide⟩
    let P := cofactor2PairingFamily
    let pkS := P.G₁.encode d5 ((2 : ZMod (P.G₀.order d5)) • P.G₁.generator d5)
    let pkA₂ := P.G₁.encode d5 ((3 : ZMod (P.G₀.order d5)) • P.G₁.generator d5)
    let hEnc := P.G₀.encode d5 (4 : ZMod 5)
    let ves := encodeVES P.toPairingGroupFamily d5
      ((toParams P.toPairingGroupFamily d5).createVES (2 : ZMod (P.G₀.order d5))
        ((3 : ZMod (P.G₀.order d5)) • P.G₀.generator d5) (4 : ZMod 5) (1 : ZMod (P.G₀.order d5)))
    vesVerifyWord P d5 pkS pkA₂ hEnc ves = true ∧
      vesVerifyWord P d5 (cofactor2ShiftedWord d5 (2 : ZMod 5))
        (cofactor2ShiftedWord d5 (3 : ZMod 5)) hEnc ves = false ∧
      vesAdjudicateWord P.toPairingGroupFamily d5 (P.G₀.encScalar d5 (3 : ZMod 5)) ves =
        P.G₀.encode d5 ((2 : ZMod 5) • (4 : ZMod 5)) := by
  let d5 : Cofactor2OddPrime := ⟨5, by decide, by decide⟩
  have hpos := cofactor2_honest_verify_and_adjudicate d5 2 3 4 1 (by decide) (by decide)
  have hneg := cofactor2_subgroup_and_adjudication_attacks_rejected d5 2 3 4 1 [] []
    (cofactor2PairingFamily.G₀.encode d5 (4 : ZMod 5))
    (encodeVES cofactor2PairingFamily.toPairingGroupFamily d5
      ((toParams cofactor2PairingFamily.toPairingGroupFamily d5).createVES
        (2 : ZMod (cofactor2PairingFamily.G₀.order d5))
        ((3 : ZMod (cofactor2PairingFamily.G₀.order d5)) •
          cofactor2PairingFamily.G₀.generator d5)
        (4 : ZMod 5) (1 : ZMod (cofactor2PairingFamily.G₀.order d5)))) []
  exact ⟨hpos.1, hneg.2.2.1.2.2.2.2, hpos.2⟩

-- Concrete `q = 5` Bool separation derived from `cofactor2_q5_positive_and_negative`:
-- honest and shifted-key `vesVerifyWord` calls evaluate to distinct Booleans.
example :
    let d5 : Cofactor2OddPrime := ⟨5, by decide, by decide⟩
    let P := cofactor2PairingFamily
    let hEnc := P.G₀.encode d5 (4 : ZMod 5)
    let ves := encodeVES P.toPairingGroupFamily d5
      ((toParams P.toPairingGroupFamily d5).createVES (2 : ZMod (P.G₀.order d5))
        ((3 : ZMod (P.G₀.order d5)) • P.G₀.generator d5) (4 : ZMod 5) (1 : ZMod (P.G₀.order d5)))
    vesVerifyWord P d5
      (P.G₁.encode d5 ((2 : ZMod (P.G₀.order d5)) • P.G₁.generator d5))
      (P.G₁.encode d5 ((3 : ZMod (P.G₀.order d5)) • P.G₁.generator d5)) hEnc ves ≠
    vesVerifyWord P d5 (cofactor2ShiftedWord d5 (2 : ZMod 5))
      (cofactor2ShiftedWord d5 (3 : ZMod 5)) hEnc ves := by
  dsimp only
  obtain ⟨hpos, hneg, -⟩ := cofactor2_q5_positive_and_negative
  rw [hpos, hneg]
  decide

/-! ### Asymptotic API instantiation with adaptive strict-PPT adversaries -/

private def demoVESForger (P : PairingGroupFamily) : VESForger P :=
  fun _ d _ _ _ => do
    let ves ← List.take 4 <$> ProbOracleComp.query (.createVES, [false])
    let _ ← List.take 4 <$> ProbOracleComp.query (.adjudicate, encWordPair ([false], ves))
    let _ ← List.take 4 <$> ProbOracleComp.query (.hash, [true])
    return ([true], encWordPair (P.G₀.encode d 0, P.G₀.encode d 0))

private theorem demoVESForger_isOraclePPT (P : PairingGroupFamily) :
    (demoVESForger P).IsOraclePPT := by
  ppt [VESForger.IsOraclePPT, demoVESForger, encVESPublicInput]

private def demoVESOpacityNoAdjAdversary (P : PairingGroupFamily) :
    VESOpacityNoAdjAdversary P :=
  fun _ d _ _ _ => do
    let _ ← List.take 4 <$> ProbOracleComp.query (false, [true])
    let _ ← List.take 4 <$> ProbOracleComp.query (true, [true])
    return ([true], P.G₀.encode d 0)

private theorem demoVESOpacityNoAdjAdversary_isOraclePPT (P : PairingGroupFamily) :
    (demoVESOpacityNoAdjAdversary P).IsOraclePPT := by
  ppt [VESOpacityNoAdjAdversary.IsOraclePPT, demoVESOpacityNoAdjAdversary, encVESPublicInput]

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

-- Typechecking composition of `CoCDH.vesUnforgeable` and `CoCDH.vesOpaqueNoAdj` on adaptive
-- strict-PPT adversaries. Note that `hCoCDH` is false on the additive `ZMod p` group family
-- `primeDecodablePairing`, and `hdesc` is assumed on `Classical.choose`-defined `bertrandPrime`.
example
    (hCoCDH : biDecodablePrimePairing.G₀.CoCDH biDecodablePrimePairing.G₁
      fun n => PMF.pure (bertrandPrime n))
    (hdesc : ComputableInPolyTime bertrandPrime encUnary biDecodablePrimePairing.G₀.encDesc) :
    Negligible (fun n => Game.succProbability
      (vesUnforgeGame biDecodablePrimePairing bertrandPrime (demoVESForger P7) n)) ∧
    Negligible (fun n => Game.succProbability
      (vesOpacityNoAdjGame primeDecodablePairing (fun n => PMF.pure (bertrandPrime n))
        (demoVESOpacityNoAdjAdversary P7) n)) := by
  have hunf := CoCDH.vesUnforgeable biDecodablePrimePairing hCoCDH hdesc
  have hopa := CoCDH.vesOpaqueNoAdj primeDecodablePairing hCoCDH (by
    obtain ⟨c, k, hc⟩ := polynomiallyBounded_iff_le.mp polynomiallyBounded_bertrandPrime
    refine ⟨c, k, fun n d hd => ?_⟩
    rw [PMF.mem_support_pure_iff] at hd
    subst hd
    exact hc n)
  exact ⟨hunf (demoVESForger P7) (demoVESForger_isOraclePPT P7),
    hopa (demoVESOpacityNoAdjAdversary P7) (demoVESOpacityNoAdjAdversary_isOraclePPT P7)⟩

/-! ### Nonvacuity of `VESUnforgeable` and `VESOpaqueNoAdj` -/

private def zeroVESForger (P : PairingGroupFamily) : VESForger P :=
  fun _ d _ _ _ => pure ([], encWordPair (P.G₀.encode d 0, P.G₀.encode d 0))

private theorem zeroVESForger_isOraclePPT (P : PairingGroupFamily) :
    (zeroVESForger P).IsOraclePPT := by
  ppt [VESForger.IsOraclePPT, zeroVESForger, encVESPublicInput]

private theorem inv_order_cube_le_vesUnforgeGame_zero (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (n : ℕ) (hn : 4 * (P.G₀.order d) ^ 3 ≤ n) :
    ((2 * (P.G₀.order d) ^ 3 : ℕ) : ℝ≥0)⁻¹ ≤
      Game.succProbability (vesUnforgeGame P (fun _ => d)
        (zeroVESForger P.toPairingGroupFamily) n) := by
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    rw [← Nat.card_eq_fintype_card]; exact P.G₀.card_carrier d
  have hqNe : (P.G₀.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let cont (ks : List Bool × List Bool) (adj : (List Bool × List Bool) × List Bool) : Game := do
    let (hStar, _) ← oracle (P.G₀.Carrier d) ([] : List Bool) []
    return vesVerifyWord P d ks.1 adj.1.2 (P.G₀.encode d hStar)
      (encodeVES P.toPairingGroupFamily d (⟨0, 0⟩ : VES (P.G₀.Carrier d)))
  let idealGame : Game :=
    (P.G₁.toFamily.schnorrIdealKeyGen d).bind fun ks =>
      (vesAdjIdealKeyGen P.toPairingGroupFamily d).bind (cont ks)
  have hclose : CloseTo idealGame (vesUnforgeGame P (fun _ => d)
      (zeroVESForger P.toPairingGroupFamily) n) ((2 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    rw [show vesUnforgeGame P (fun _ => d) (zeroVESForger P.toPairingGroupFamily) n =
        (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)).bind fun ks =>
          (ProbComp.eval (vesAdjKeyGenWord P.toPairingGroupFamily n d)).bind (cont ks) from by
      simp only [vesUnforgeGame, zeroVESForger, cont, encodeVES, ProbOracleComp.runWith_pure,
        List.contains_nil, Bool.not_false, Bool.and_true, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.pure_bind]]
    refine ((P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).bind fun ks _ =>
      (closeTo_vesAdjKeyGenWord P.toPairingGroupFamily n d).bind_left (cont ks)).mono ?_
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← add_div, one_add_one_eq_two]
  have h0 : vesVerifyWord P d (P.G₁.encode d (P.G₁.generator d))
      (P.G₁.encode d (P.G₁.generator d)) (P.G₀.encode d 0)
      (encodeVES P.toPairingGroupFamily d (⟨0, 0⟩ : VES (P.G₀.Carrier d))) = true :=
    (vesVerifyWord_iff_verifyVES ..).mpr ⟨P.G₁.generator_ne_zero d,
      P.G₁.generator_ne_zero d, ⟨0, 0⟩, rfl, by simp [Params.verifyVES, toParams]⟩
  have hideal : ((((P.G₀.order d ^ 3 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ idealGame true := by
    simp only [idealGame, cont, PrimeOrderGroupFamily.schnorrIdealKeyGen,
      PrimeOrderGroupFamily.Companion.toFamily, vesAdjIdealKeyGen, oracle, Cslib.memoize,
      List.lookup_nil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, Function.comp_apply]
    refine le_trans ?_ (le_tsum _ (1 : ZMod (P.G₀.order d)))
    have hq3 : (((P.G₀.order d ^ 3 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) =
        (P.G₀.order d : ℝ≥0)⁻¹ * ((P.G₀.order d : ℝ≥0)⁻¹ * (P.G₀.order d : ℝ≥0)⁻¹) := by
      push_cast; rw [pow_three, mul_inv, mul_inv]
    rw [hq3, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_inv hqNe, ENNReal.coe_natCast,
      PMF.uniformOfFintype_apply, ZMod.card]
    refine mul_le_mul_right (le_trans ?_ (le_tsum _ (1 : ZMod (P.G₀.order d)))) _
    rw [PMF.uniformOfFintype_apply, ZMod.card]
    refine mul_le_mul_right (le_trans ?_ (le_tsum _ (0 : P.G₀.Carrier d))) _
    simp [h0, PMF.uniformOfFintype_apply, hcard]
  have hidealSucc : (((P.G₀.order d ^ 3 : ℕ) : ℝ≥0)⁻¹) ≤ Game.succProbability idealGame :=
    ENNReal.coe_le_coe.mp (hideal.trans (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).ge)
  have hle := NNReal.coe_le_coe.mpr (Game.succProbability_le_add_of_advantage_le
    (Game.closeTo_iff_advantage_le.mp hclose))
  have hqPos : (0 : ℝ) < (P.G₀.order d : ℝ) := Nat.cast_pos.mpr (P.G₀.prime_order d).pos
  have hdiv : (2 : ℝ) / (2 : ℝ) ^ n ≤ 1 / (2 * (P.G₀.order d : ℝ) ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (4 : ℝ) * (P.G₀.order d : ℝ) ^ 3 ≤ (2 : ℝ) ^ n := by
      exact_mod_cast hn.trans (Nat.lt_two_pow_self).le
    linarith
  have hidealR : 1 / (P.G₀.order d : ℝ) ^ 3 ≤ (Game.succProbability idealGame : ℝ) := by
    simpa [one_div] using NNReal.coe_le_coe.mpr hidealSucc
  have hhalf : 1 / (2 * (P.G₀.order d : ℝ) ^ 3) + 1 / (2 * (P.G₀.order d : ℝ) ^ 3) =
      1 / (P.G₀.order d : ℝ) ^ 3 := by ring
  rw [← NNReal.coe_le_coe]
  push_cast at hle hidealR ⊢
  rw [inv_eq_one_div]
  linarith

/-- **Nonvacuity of `VESUnforgeable`**: adaptive VES unforgeability fails for every fixed group
description `d`, because outputting `(m* = [], ves* = encodeVES ⟨0, 0⟩)` wins whenever `α = 1`,
`skA = 1`, and `H([]) = 0` (probability at least `1 / (2 * q ^ 3)` for `n ≥ 4 * q ^ 3`). -/
private theorem not_vesUnforgeable_const (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    ¬ VESUnforgeable P (fun _ => d) := by
  intro hunf
  have hneg := hunf (zeroVESForger P.toPairingGroupFamily)
    (zeroVESForger_isOraclePPT P.toPairingGroupFamily)
  exact not_negligible_of_eventually_ge
    (inv_ne_zero (Nat.cast_ne_zero.mpr (mul_ne_zero (by decide)
      (pow_ne_zero 3 (P.G₀.prime_order d).ne_zero))))
    (Filter.eventually_atTop.mpr ⟨4 * (P.G₀.order d) ^ 3,
      fun n hn => inv_order_cube_le_vesUnforgeGame_zero P d n hn⟩) hneg

-- Concrete nonvacuity instantiation on `biDecodablePrimePairing` at `d7`.
example : ¬ VESUnforgeable biDecodablePrimePairing (fun _ => d7) :=
  not_vesUnforgeable_const biDecodablePrimePairing d7

private def zeroVESOpacityNoAdjAdversary (P : PairingGroupFamily) :
    VESOpacityNoAdjAdversary P :=
  fun _ d _ _ _ => pure ([], P.G₀.encode d 0)

private theorem zeroVESOpacityNoAdjAdversary_isOraclePPT (P : PairingGroupFamily) :
    (zeroVESOpacityNoAdjAdversary P).IsOraclePPT := by
  ppt [VESOpacityNoAdjAdversary.IsOraclePPT, zeroVESOpacityNoAdjAdversary, encVESPublicInput]

private theorem inv_order_le_vesOpacityNoAdjGame_zero (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) [∀ d', Fintype (P.G₀.Carrier d')] (n : ℕ) :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (vesOpacityNoAdjGame P (fun _ => PMF.pure d)
        (zeroVESOpacityNoAdjAdversary P.toPairingGroupFamily) n) := by
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    rw [← Nat.card_eq_fintype_card]; exact P.G₀.card_carrier d
  have hne : ((P.G₀.order d : ℝ≥0)) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
  have hge : (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      (vesOpacityNoAdjGame P (fun _ => PMF.pure d)
        (zeroVESOpacityNoAdjAdversary P.toPairingGroupFamily) n) true := by
    simp only [vesOpacityNoAdjGame, vesOpacityNoAdjExperiment, zeroVESOpacityNoAdjAdversary,
      DecodablePairingGroupFamily.blsNativeROMScheme, ProbOracleComp.runWith_pure,
      OracleComp.runWith_map, OracleComp.runWith_query, PMF.monad_bind_eq_bind,
      PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
    refine PMF.le_bind_apply_on_support _ fun k hkMem => ?_
    rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
      PMF.mem_support_map_iff] at hkMem
    obtain ⟨α, -, rfl⟩ := hkMem
    change ZMod (P.G₀.order d) at α
    rw [PMF.bind_const]
    have h0 : P.isElem₀ (d, P.G₀.encode d 0) = true :=
      P.toDecodableG₀.isElem_encode d (0 : P.G₀.Carrier d)
    have hp0 : P.pairEncoded (d, P.G₀.encode d 0, P.G₁.encode d (α • P.G₁.generator d)) =
        P.pairEncoded (d, P.G₀.encode d 0, P.G₁.encode d (P.G₁.generator d)) := by
      simp [P.pairEncoded_encode]
    simp only [oracle, Cslib.memoize, List.lookup_nil, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (0 : P.G₀.Carrier d))
    simp only [Prod.map_fst, h0, hp0, decide_true, Bool.and_true, PMF.uniformOfFintype_apply,
      PMF.pure_apply, ↓reduceIte, mul_one, hcard, ENNReal.coe_inv hne, ENNReal.coe_natCast, le_rfl]
  rw [Game.succProbability]
  exact ENNReal.coe_le_coe.mp (hge.trans (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).ge)

/-- **Nonvacuity of `VESOpaqueNoAdj`**: no-adjudication chosen-VES opacity fails for every
constant fixed-group setup law `fun _ => PMF.pure d`, because outputting `(m* = [], σ* = encode 0)`
wins whenever `H([]) = 0` (probability at least `1 / q`). -/
private theorem not_vesOpaqueNoAdj_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [∀ d', Fintype (P.G₀.Carrier d')] :
    ¬ VESOpaqueNoAdj P (fun _ => PMF.pure d) := by
  intro hopa
  have hneg := hopa (zeroVESOpacityNoAdjAdversary P.toPairingGroupFamily)
    (zeroVESOpacityNoAdjAdversary_isOraclePPT P.toPairingGroupFamily)
  exact not_negligible_of_eventually_ge
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    (Filter.Eventually.of_forall fun n => inv_order_le_vesOpacityNoAdjGame_zero P d n) hneg

end CslibFrontierTests.Crypto.VerifiablyEncryptedSigSecurity

end
