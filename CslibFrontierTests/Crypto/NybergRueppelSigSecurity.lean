/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.NybergRueppelSig.Concrete
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Nyberg–Rueppel security clients

An ordinary `module` client of Nyberg–Rueppel EUF-CMA security with message recovery under
discrete logarithms (`DiscreteLog.eufCma_nrNativeROMScheme`).

Exercises:
1. Bit-level signing, commitment reconstruction, message recovery, and verification in the
   order-`11` Schnorr group modulo `23` (`width = 3`, `msgWidth = 2`), including negative checks.
2. Two-pass extraction `nrForkOutput` for both Case 1 (programmed signing-entry collision) and
   Case 2 (fork at a shared own hash query with `r₁ ≢ r₂ (mod q)`), plus negative guards.
3. Native-to-encoded realization (`runWith_nrROMSign_encoded`, `runWith_nrROMRecover_encoded`,
   `runWith_nrROMVerify_encoded`), applying `DiscreteLog.eufCma_nrNativeROMScheme` to an adaptive
   `IsOraclePPT` word forger, and discharging all parameter hypotheses via Bertrand primes
   (`width n = 2n + 2`, `msgWidth n = n`).
4. Concrete `(t, q, ε)` reductions and sharpness witnesses (`NybergRueppelSig/Concrete`):
   `< 1` concrete error surface, finite-control transfer over an abstract family,
   exact `1 / 8` `0`-query floor on `d23`, exact `3 / 4 ≥ 1 / 2` `1`-query zero-redundancy break
   over `𝔽₅`, and bounded-order discrete-logarithm guessing via `dlogZeroGuesser`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.NybergRueppelSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal

/-! ### Concrete arithmetic, recovery, and fork extraction on `d23` -/

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def schnorrCM : CanonicalElemMembership schnorrGroups :=
  schnorrDecodableGroups.toCanonicalElemMembership

private def primeFieldsCM : CanonicalElemMembership primeFields where
  isElem d w := primeFields.isScalarWord d w
  isElem_iff d w := primeFields.isScalarWord_eq_true_iff d w
  computableInPolyTime_isElem :=
    primeFields.computableInPolyTime_isScalarWord (by fun_prop) (by fun_prop)

example : 2 ^ 3 ≤ schnorrGroups.order d23 := by decide

-- `sk = 3` (`pk = 2 ^ 3 = 8`), `msg = [true, false]` (`1`), `k = 5`, `roOut = [true, false, true]`
-- (`5`): `r = (1 + 5) % 11 = 6`, `s = (5 - 6 * 3) % 11 = 9`.
example :
    schnorrGroups.nrSignCoins
        (d23, Nat.bits 3, [true, false], Nat.bits 5, [true, false, true]) =
      (Nat.bits 6, Nat.bits 9) := by
  decide

-- Commitment reconstruction: `2 ^ 9 * 8 ^ 6 ≡ 2 ^ 5 ≡ 9 (mod 23)`.
example :
    schnorrGroups.nrRecoverCommitBits (d23, Nat.bits 8, Nat.bits 6, Nat.bits 9) = Nat.bits 9 := by
  decide

-- Message recovery and verification accept `(Nat.bits 6, [true, false, true])`.
example :
    schnorrGroups.nrRecoverMsg (d23, 2, Nat.bits 6, [true, false, true]) = some [true, false] := by
  decide

example :
    schnorrGroups.nrSigVerifyBits (d23, 2, [true, false], Nat.bits 6, [true, false, true]) =
      true := by
  decide

-- Negative verification and recovery checks.
example :
    schnorrGroups.nrRecoverCommitBits (d23, Nat.bits 8, Nat.bits 6, Nat.bits 4) ≠ Nat.bits 9 := by
  decide

example :
    schnorrGroups.nrSigVerifyBits (d23, 2, [true, false], Nat.bits 7, [true, false, true]) =
      false := by
  decide

example :
    schnorrGroups.nrSigVerifyBits (d23, 2, [false, true], Nat.bits 6, [true, false, true]) =
      false := by
  decide

example :
    schnorrGroups.nrSigVerifyBits
        (d23, 2, [true, false, false], Nat.bits 6, [true, false, true]) =
      false := by
  decide

-- Out-of-range recovered message (`(1 - 6) % 11 = 6 ≥ 2 ^ 2`) returns `none`.
example :
    schnorrGroups.nrRecoverMsg (d23, 2, Nat.bits 1, Nat.bits 6) = none := by
  decide

-- Subgroup-membership, reduced-exponent, and canonical-signature regression witnesses on `d23`.
-- Order-2 twist `pk = 22 = p - 1` (`isElem = false`), zero residue `pk = []` (`isElem = false`),
-- parity-lifted `r' = 6 + 11 = 17` reduced in `nrRecoverCommitBits`, shifted `r + q` / `s + q`,
-- trailing-`false` padded scalars, and malformed pair framing `[]` are all rejected.
example (msg sig : List Bool) :
    schnorrCM.isElem d23 (Nat.bits 8) = true ∧
      schnorrCM.isElem d23 (Nat.bits 22) = false ∧
      schnorrCM.isElem d23 [] = false ∧
      schnorrGroups.nrRecoverCommitBits (d23, Nat.bits 22, Nat.bits 17, Nat.bits 9) =
        schnorrGroups.nrRecoverCommitBits (d23, Nat.bits 22, Nat.bits 6, Nat.bits 9) ∧
      schnorrGroups.nrROMRecover schnorrCM d23 3 2 (Nat.bits 22) sig = pure none ∧
      schnorrGroups.nrROMVerify schnorrCM d23 3 2 (Nat.bits 22) msg sig = pure false ∧
      schnorrGroups.nrROMRecover schnorrCM d23 3 2 [] sig = pure none ∧
      schnorrGroups.nrROMVerify schnorrCM d23 3 2 [] msg sig = pure false := by
  have h8 : schnorrCM.isElem d23 (Nat.bits 8) = true := by
    simp only [schnorrCM, DecodablePrimeOrderGroupFamily.toCanonicalElemMembership,
      schnorrDecodableGroups_isElem]
    decide
  have h22 : schnorrCM.isElem d23 (Nat.bits 22) = false := by
    simp only [schnorrCM, DecodablePrimeOrderGroupFamily.toCanonicalElemMembership,
      schnorrDecodableGroups_isElem]
    decide
  have h0 : schnorrCM.isElem d23 [] = false := by
    simp only [schnorrCM, DecodablePrimeOrderGroupFamily.toCanonicalElemMembership,
      schnorrDecodableGroups_isElem]
    decide
  exact ⟨h8, h22, h0, by decide,
    schnorrGroups.nrROMRecover_of_isElem_eq_false schnorrCM d23 3 2 h22 sig,
    schnorrGroups.nrROMVerify_of_isElem_eq_false schnorrCM d23 3 2 h22 msg sig,
    schnorrGroups.nrROMRecover_of_isElem_eq_false schnorrCM d23 3 2 h0 sig,
    schnorrGroups.nrROMVerify_of_isElem_eq_false schnorrCM d23 3 2 h0 msg sig⟩

-- Positive end-to-end witness: on canonical `pk = Nat.bits 8` and canonical signature `(6, 9)`,
-- `nrROMRecover` recovers `some [true, false]` and `nrROMVerify` accepts with probability `1`
-- under a stateless oracle replying `[true, false, true]` (`5`) at commitment `Nat.bits 9`.
example :
    let validSig := encProd encBits encBits (Nat.bits 6, Nat.bits 9)
    let reply : Unit × List Bool → StateT Unit PMF (List Bool) :=
      fun _ st => PMF.pure ([true, false, true], st)
    ProbOracleComp.runWith reply
        (schnorrGroups.nrROMRecover schnorrCM d23 3 2 (Nat.bits 8) validSig) () =
      PMF.pure (some [true, false], ()) ∧
    ProbOracleComp.runWith reply
        (schnorrGroups.nrROMVerify schnorrCM d23 3 2 (Nat.bits 8) [true, false] validSig) () =
      PMF.pure (true, ()) := by
  have h8 : schnorrCM.isElem d23 (Nat.bits 8) = true := by
    simp only [schnorrCM, DecodablePrimeOrderGroupFamily.toCanonicalElemMembership,
      schnorrDecodableGroups_isElem]
    decide
  have hvalid : schnorrGroups.nrIsValidSigWord d23
      (encProd encBits encBits (Nat.bits 6, Nat.bits 9)) = true := by decide
  have hdec : (Decoder.bits.pair Decoder.bits).decode
      (encProd encBits encBits (Nat.bits 6, Nat.bits 9)) = (Nat.bits 6, Nat.bits 9) := by decide
  have hrec : schnorrGroups.nrRecoverMsg (d23, 2, Nat.bits 6, [true, false, true]) =
      some [true, false] := by decide
  refine ⟨?_, ?_⟩
  · simp only [PrimeOrderGroupFamily.nrROMRecover, h8, hvalid, Bool.and_self, ↓reduceIte, hdec,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq, List.take, hrec]
  · simp only [PrimeOrderGroupFamily.nrROMVerify, PrimeOrderGroupFamily.nrROMRecover, h8, hvalid,
      Bool.and_self, ↓reduceIte, hdec, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind,
      Prod.map, id_eq, List.take, hrec, beq_self_eq_true]

example (msg : List Bool) :
    let validSig := encProd encBits encBits (Nat.bits 6, Nat.bits 9)
    let shiftR := encProd encBits encBits (Nat.bits 17, Nat.bits 9)
    let shiftS := encProd encBits encBits (Nat.bits 6, Nat.bits 20)
    let padR := encProd encBits encBits (Nat.bits 6 ++ [false], Nat.bits 9)
    let padS := encProd encBits encBits (Nat.bits 6, Nat.bits 9 ++ [false])
    schnorrGroups.nrIsValidSigWord d23 validSig = true ∧
      shiftR ≠ validSig ∧ padR ≠ validSig ∧
      schnorrGroups.nrRecoverMsg (d23, 2, Nat.bits 17, [true, false, true]) = none ∧
      schnorrGroups.nrRecoverMsg (d23, 2, Nat.bits 6 ++ [false], [true, false, true]) = none ∧
      schnorrGroups.nrROMVerify schnorrCM d23 3 2 (Nat.bits 8) msg shiftR = pure false ∧
      schnorrGroups.nrROMVerify schnorrCM d23 3 2 (Nat.bits 8) msg shiftS = pure false ∧
      schnorrGroups.nrROMVerify schnorrCM d23 3 2 (Nat.bits 8) msg padR = pure false ∧
      schnorrGroups.nrROMVerify schnorrCM d23 3 2 (Nat.bits 8) msg padS = pure false ∧
      schnorrGroups.nrROMVerify schnorrCM d23 3 2 (Nat.bits 8) msg [] = pure false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    schnorrGroups.nrROMVerify_of_isValidSigWord_eq_false schnorrCM d23 3 2 _ msg (by decide),
    schnorrGroups.nrROMVerify_of_isValidSigWord_eq_false schnorrCM d23 3 2 _ msg (by decide),
    schnorrGroups.nrROMVerify_of_isValidSigWord_eq_false schnorrCM d23 3 2 _ msg (by decide),
    schnorrGroups.nrROMVerify_of_isValidSigWord_eq_false schnorrCM d23 3 2 _ msg (by decide),
    schnorrGroups.nrROMVerify_of_isValidSigWord_eq_false schnorrCM d23 3 2 _ msg (by decide)⟩

-- Case 2 fork extraction: `(6 - 2)⁻¹ * (10 - 9) ≡ 4⁻¹ * 1 ≡ 3 (mod 11)`.
private def answers₁ : List (List Bool) := [[true, false, true], [false]]
private def answers₂ : List (List Bool) := [[false, false, true], [false]]

example :
    schnorrGroups.nrForkOutput d23 answers₁ answers₂
        ⟨1, [true, false, true], Nat.bits 6, Nat.bits 9, false, [], []⟩
        ⟨1, [false, false, true], Nat.bits 2, Nat.bits 10, false, [], []⟩ =
      Nat.bits 3 := by
  decide

-- Negative Case 2 guards: `index = 0`, mismatched index, equal answers, `r₁ ≡ r₂ (mod 11)`.
example :
    schnorrGroups.nrForkOutput d23 answers₁ answers₂
        ⟨0, [true, false, true], Nat.bits 6, Nat.bits 9, false, [], []⟩
        ⟨1, [false, false, true], Nat.bits 2, Nat.bits 10, false, [], []⟩ =
      [] := by
  decide

example :
    schnorrGroups.nrForkOutput d23 answers₁ answers₂
        ⟨1, [true, false, true], Nat.bits 6, Nat.bits 9, false, [], []⟩
        ⟨2, [false, false, true], Nat.bits 2, Nat.bits 10, false, [], []⟩ =
      [] := by
  decide

example :
    schnorrGroups.nrForkOutput d23 answers₁ answers₂
        ⟨2, [false], Nat.bits 6, Nat.bits 9, false, [], []⟩
        ⟨2, [false], Nat.bits 2, Nat.bits 10, false, [], []⟩ =
      [] := by
  decide

example :
    schnorrGroups.nrForkOutput d23 answers₁ answers₂
        ⟨1, [true, false, true], Nat.bits 6, Nat.bits 9, false, [], []⟩
        ⟨1, [false, false, true], Nat.bits 17, Nat.bits 10, false, [], []⟩ =
      [] := by
  decide

-- Case 1 extraction from a colliding programmed signing entry `(progR = 2, progS = 10)`.
example :
    schnorrGroups.nrForkOutput d23 answers₁ answers₂
        ⟨0, [], Nat.bits 6, Nat.bits 9, true, Nat.bits 2, Nat.bits 10⟩
        ⟨0, [], [], [], false, [], []⟩ =
      Nat.bits 3 := by
  decide

/-! ### Native algorithm realization, adaptive PPT forger, and security instantiation -/

example (n : ℕ) (sk msg : List Bool) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString 3)) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (schnorrGroups.nrROMSign n d23 3 2 sk msg) state =
      ((schnorrGroups.nrNativeROMScheme schnorrCM n d23 3 2).signCoins sk msg).bind fun k =>
        OracleComp.runWith reply
          ((schnorrGroups.nrNativeROMScheme schnorrCM n d23 3 2).sign sk msg k)
          state :=
  schnorrGroups.runWith_nrROMSign_encoded schnorrCM d23 2
    (ProbComp.eval (schnorrGroups.schnorrSigKeyGen n d23)) n sk msg reply state

example (n : ℕ) (pk msg sig : List Bool) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString 3)) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (schnorrGroups.nrROMVerify schnorrCM d23 3 2 pk msg sig) state =
      OracleComp.runWith reply
        ((schnorrGroups.nrNativeROMScheme schnorrCM n d23 3 2).verify pk msg sig)
        state :=
  schnorrGroups.runWith_nrROMVerify_encoded schnorrCM d23 2
    (ProbComp.eval (schnorrGroups.schnorrSigKeyGen n d23))
    ((ProbComp.eval (schnorrGroups.sampleExp n d23)).map Nat.cast) pk msg sig reply state

/-- An adaptive native word forger that requests two signatures on `[]`, hashes the first bit of
the first signature, and outputs `(digest, [firstBit])`. -/
private def nativeForger (_ : ℕ) (_ : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let sig ← List.take 1 <$> ProbOracleComp.query (false, [])
  let _ ← List.take 1 <$> ProbOracleComp.query (false, [])
  let digest ← List.take 3 <$> ProbOracleComp.query (true, sig)
  return (digest, sig)

private theorem nativeForger_ppt : IsOraclePPT (encProd encBits encBits) nativeForger := by
  ppt [nativeForger]

private theorem negligible_two_pow_div :
    Negligible fun n => ((2 ^ n : ℝ≥0) / 2 ^ (2 * n + 2) : ℝ≥0) := by
  have hle : ∀ n : ℕ, (((2 ^ n : ℝ≥0) / 2 ^ (2 * n + 2) : ℝ≥0) : ℝ) ≤ 1 / 2 ^ n := by
    intro n
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ n * 2 ^ n ≤ 2 ^ (2 * n + 2) := by
      rw [← pow_add, show n + n = 2 * n by omega]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h1 := negligible_one_div_two_pow
  negligible using hle

/-- Over Schnorr groups with polynomial description length, order at least `2 ^ (2n + 2)`, and
hard discrete logarithms, `nrNativeROMScheme` with `width n = 2n + 2` and `msgWidth n = n` is
EUF-CMA secure in the ROM. -/
private theorem eufCma_schnorrGroups_nr (description : ℕ → schnorrGroups.Desc)
    (hdescription : PolynomiallyBounded fun n => (schnorrGroups.encDesc (description n)).length)
    (hwq : ∀ n, 2 ^ (2 * n + 2) ≤ schnorrGroups.order (description n))
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    ROMSignature.EUFCMA (fun n => encBitString (2 * n + 2))
      (fun n => schnorrGroups.nrNativeROMScheme schnorrCM n (description n) (2 * n + 2) n) := by
  have hwidth : ComputableInPolyTime (fun n : ℕ => 2 * n + 2) encUnary encUnary := by fun_prop
  have hmsgWidth : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := by fun_prop
  exact hDL.eufCma_nrNativeROMScheme schnorrCM hdescription hwidth hmsgWidth hwq
    negligible_two_pow_div

example (description : ℕ → schnorrGroups.Desc)
    (hdescription : PolynomiallyBounded fun n => (schnorrGroups.encDesc (description n)).length)
    (hwq : ∀ n, 2 ^ (2 * n + 2) ≤ schnorrGroups.order (description n))
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible fun n => Game.succProbability (wordEufCmaGame (encBitString (2 * n + 2))
      (schnorrGroups.nrNativeROMScheme schnorrCM n (description n) (2 * n + 2) n)
      (nativeForger n)) :=
  (eufCma_schnorrGroups_nr description hdescription hwq hDL).negligible nativeForger
    nativeForger_ppt

/-! ### Unconditional parameter satisfiability via Bertrand primes -/

private theorem exists_bertrandPrime_nr (n : ℕ) :
    ∃ p, p.Prime ∧ 2 ^ (2 * n + 2) < p ∧ p ≤ 2 * 2 ^ (2 * n + 2) :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ (2 * n + 2)) (pow_ne_zero _ two_ne_zero)

private noncomputable def bertrandPrimeNR (n : ℕ) : primeFields.Desc :=
  ⟨(exists_bertrandPrime_nr n).choose, (exists_bertrandPrime_nr n).choose_spec.1⟩

private theorem two_pow_le_order_bertrandPrimeNR (n : ℕ) :
    2 ^ (2 * n + 2) ≤ primeFields.order (bertrandPrimeNR n) :=
  (exists_bertrandPrime_nr n).choose_spec.2.1.le

private theorem polynomiallyBounded_bertrandPrimeNR :
    PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrimeNR n)).length := by
  refine PolynomiallyBounded.of_forall_le 4 1 fun n => ?_
  change (exists_bertrandPrime_nr n).choose.bits.length ≤ _
  have hle := (exists_bertrandPrime_nr n).choose_spec.2.2
  have hsize : (exists_bertrandPrime_nr n).choose.size ≤ 2 * n + 4 := by
    apply Nat.size_le.mpr
    calc (exists_bertrandPrime_nr n).choose ≤ 2 * 2 ^ (2 * n + 2) := hle
      _ < 2 ^ (2 * n + 2) * 2 * 2 := by linarith [Nat.two_pow_pos (2 * n + 2)]
      _ = 2 ^ (2 * n + 4) := by
        rw [show 2 * n + 4 = (2 * n + 2) + 2 by omega, pow_add]
        ring
  rw [Nat.size_eq_bits_len, pow_one]
  omega

/-- The additive family meets the size and order conditions but exposes every exponent. -/
example :
    (PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrimeNR n)).length) ∧
    (∀ n, 2 ^ (2 * n + 2) ≤ primeFields.order (bertrandPrimeNR n)) ∧
    ¬ primeFields.DiscreteLog (fun n => PMF.pure (bertrandPrimeNR n)) :=
  ⟨polynomiallyBounded_bertrandPrimeNR, two_pow_le_order_bertrandPrimeNR,
    PrimeFieldGroups.not_discreteLog _⟩

/-- Reduction over an abstract family, independent of the insecure additive fixture. -/
example (G : PrimeOrderGroupFamily) (cm : CanonicalElemMembership G) (desc : ℕ → G.Desc)
    (hsize : PolynomiallyBounded fun n => (G.encDesc (desc n)).length)
    (horder : ∀ n, 2 ^ (2 * n + 2) ≤ G.order (desc n))
    (hDL : G.DiscreteLog fun n => PMF.pure (desc n)) :
    ROMSignature.EUFCMA (fun n => encBitString (2 * n + 2))
      (fun n => G.nrNativeROMScheme cm n (desc n) (2 * n + 2) n) :=
  hDL.eufCma_nrNativeROMScheme cm hsize
    (by fun_prop : ComputableInPolyTime (fun n : ℕ => 2 * n + 2) encUnary encUnary)
    (by fun_prop : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary)
    horder negligible_two_pow_div

/-! ### Concrete bounds, finite-control transfers, and sharpness witnesses -/

private def d5 : primeFields.Desc := ⟨5, by norm_num⟩

-- Concrete `< 1` regime check: `q = 2, n = 10, w = 12, m = 4, ε_DL = 1 / 256`.
example : nrConcreteError 2 10 12 4 (1 / 256) < 1 := by
  refine nrConcreteError_lt_one 2 10 12 4 (1 / 256) ?_ ?_ ?_ <;> norm_num

-- Finite-control EUF-CMA transfer via `ControlProfile` bounds on an abstract family.
example (G : PrimeOrderGroupFamily) (cm : CanonicalElemMembership G) (desc : ℕ → G.Desc)
    (hsize : PolynomiallyBounded fun n => (G.encDesc (desc n)).length)
    (horder : ∀ n, 2 ^ (2 * n + 2) ≤ G.order (desc n))
    {ε_DL : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (G.discreteLogGame fun n => PMF.pure (desc n))
      G.WithinDiscreteLogControl ε_DL)
    (hneg : ∀ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => ε_DL n b) :
    ROMSignature.EUFCMA (fun n => encBitString (2 * n + 2))
      (fun n => G.nrNativeROMScheme cm n (desc n) (2 * n + 2) n) :=
  G.eufCma_nrNativeROMScheme_of_controlWithin cm hdlog hneg
    hsize
    (by fun_prop : ComputableInPolyTime (fun n : ℕ => 2 * n + 2) encUnary encUnary)
    (by fun_prop : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary)
    horder negligible_two_pow_div

-- Concrete `0`-query `2 ^ -width` floor on `d23` (`width = 3`, `msgWidth = 2`, exact `1 / 8`).
example (n : ℕ) (pk : List Bool) :
    (nrZeroQueryForger 2 pk).IsQueryBounded 0 ∧
      IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
        (fun p : ℕ × List Bool => nrZeroQueryForger 2 p.2) ∧
      Game.succProbability (wordEufCmaGame (encBitString 3)
        (schnorrGroups.nrNativeROMScheme schnorrCM n d23 3 2) (nrZeroQueryForger 2)) =
      (1 : ℝ≥0) / 8 := by
  refine ⟨isQueryBounded_nrZeroQueryForger 2 pk,
    isOraclePPTOn_nrZeroQueryForger (msgWidth := fun _ => 2) (ComputableInPolyTime.const 2), ?_⟩
  rw [schnorrGroups.succProbability_wordEufCmaGame_nrNativeROMScheme_nrZeroQueryForger schnorrCM
    n 3 2 d23 (by decide)]
  norm_num

-- Concrete `1`-query zero-redundancy break on `𝔽₅` (`width = 2`, `msgWidth = 2`, exact `3 / 4`).
example (n : ℕ) (pk : List Bool) :
    (primeFields.nrZeroPointRecoveryForger 2 2 d5 pk).IsQueryBounded 1 ∧
      IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
        (fun p : ℕ × List Bool => primeFields.nrZeroPointRecoveryForger 2 2 d5 p.2) ∧
      Game.succProbability (wordEufCmaGame (encBitString 2)
        (primeFields.nrNativeROMScheme primeFieldsCM n d5 2 2)
        (primeFields.nrZeroPointRecoveryForger 2 2 d5)) =
        (3 : ℝ≥0) / 4 ∧
      (1 / 2 : ℝ≥0) ≤ Game.succProbability (wordEufCmaGame (encBitString 2)
        (primeFields.nrNativeROMScheme primeFieldsCM n d5 2 2)
        (primeFields.nrZeroPointRecoveryForger 2 2 d5)) := by
  refine ⟨primeFields.isQueryBounded_nrZeroPointRecoveryForger 2 2 d5 pk,
    primeFields.isOraclePPTOn_nrZeroPointRecoveryForger
      (description := fun _ => d5) (width := fun _ => 2) (msgWidth := fun _ => 2)
      (ComputableInPolyTime.const d5) (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.const 2), ?_, ?_⟩
  · rw [primeFields.succProbability_wordEufCmaGame_nrNativeROMScheme_nrZeroPointRecoveryForger
      primeFieldsCM n 2 2 d5 (by decide) (by decide) (by decide)]
    norm_num [d5, primeFields]
  · exact primeFields.half_le_succProbability_wordEufCmaGame_nrNativeROMScheme_of_zeroRedundancy
      primeFieldsCM n 2 d5 (by decide) (by decide)

-- Also holds when `F.order d5 < 2 ^ 3` (no `2 ^ width ≤ F.order d` required).
example (n : ℕ) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability (wordEufCmaGame (encBitString 3)
      (primeFields.nrNativeROMScheme primeFieldsCM n d5 3 3)
      (primeFields.nrZeroPointRecoveryForger 3 3 d5)) :=
  primeFields.half_le_succProbability_wordEufCmaGame_nrNativeROMScheme_of_zeroRedundancy
    primeFieldsCM n 3 d5 (by decide) (by decide)

-- Concrete bounded-order discrete-logarithm lower bound on `d23` (`1 / 11`).
example (n : ℕ) :
    (11 : ℝ≥0)⁻¹ ≤
      Game.succProbability (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23)
        schnorrGroups.dlogZeroGuesser n) :=
  schnorrGroups.inv_le_succProbability_discreteLogGame_zeroGuesser _ fun d hd => by
    simp only [PMF.mem_support_pure_iff] at hd
    subst hd
    decide

end CslibFrontierTests.Crypto.NybergRueppelSigSecurity
