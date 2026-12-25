/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Tactic.NormNum.Prime

/-!
# Camenisch-Lysyanskaya Scheme A word-level and security client tests

Concrete tests for `CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig.Scheme` and
`CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig.Security`:

1. **Concrete `ZMod 7` tests on `biDecodablePrimePairing`:** `decide`-verified canonical message
   acceptance/rejection, word-level `clVerifyWord` acceptance on honest and re-randomized
   signatures, rejection of zero base, zero public-key components, non-canonical `G₁` public-key
   encodings, tampered signatures, malformed frames, and wrong messages, plus exhaustive
   positive/negative verification over `ZMod 7`.
2. **Cofactor-2 `BiDecodablePairingGroupFamily` regression suite:** reuses the shared
   polytime-certified cofactor-2 pairing family (`cofactor2PairingFamily`) over odd primes `q > 2`
   and verifies honest acceptance, full `clKeyGenWord`-support completeness, arbitrary-public-key
   re-randomization invariance and unlinkability, alongside rejection of non-identity torsion
   universal forgery, partial-torsion message-binding attacks, and shifted non-subgroup cross-key
   substitution.
3. **Nonvacuity witnesses:** `not_lrswHard_const` proves that `LRSWHard P (fun _ => PMF.pure d)`
   fails for every `DecodablePairingGroupFamily` `P` and fixed descriptor `d` via
   `LRSWHard.discreteLog`; `not_lrswHard_primeDecodablePairing` proves that `LRSWHard` fails on the
   symmetric pairing family `primeDecodablePairing` for every setup law via a zero-query forgery on
   message `0`.
4. **Admitted-class witnesses, freshness, and layout checks:** constructs a query-making 1-query
   replay forger (`replayForger`), proves `replayForger.IsOraclePPT` and verifies that the
   `clEufCmaGame` freshness check forces success probability `0`, exercises
   `isOraclePPT_clToLrswAdversary` and `isOraclePPT_dlogToLrswAdversary` on concrete adversaries,
   and checks encoded-word layout compatibility of the `enc_structure` definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.CamenischLysyanskayaSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.CamenischLysyanskayaSig Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped NNReal ENNReal

/-! ### Concrete `ZMod 7` word-level verification and boundary tests -/

-- Canonical message acceptance and rejection on `ZMod 7`.
example : isValidMsg biDecodablePrimePairing.G₀ d7 (encNat 0) = true := by decide
example : isValidMsg biDecodablePrimePairing.G₀ d7 (encNat 3) = true := by decide
example : isValidMsg biDecodablePrimePairing.G₀ d7 (encNat 6) = true := by decide
example : isValidMsg biDecodablePrimePairing.G₀ d7 [true, false] = false := by decide
example : isValidMsg biDecodablePrimePairing.G₀ d7 (encNat 7) = false := by decide
example : isValidMsg biDecodablePrimePairing.G₀ d7 (encNat 9) = false := by decide

private def pk23 : WordPublicKey biDecodablePrimePairing.toPairingGroupFamily :=
  encodePK biDecodablePrimePairing.toPairingGroupFamily d7
    ((toParams biDecodablePrimePairing.toPairingGroupFamily d7).publicKey
      ⟨(2 : ZMod 7), (3 : ZMod 7)⟩)

private def sig23_4_5 : List Bool :=
  encodeSig biDecodablePrimePairing.toPairingGroupFamily d7
    (sign ⟨(2 : ZMod 7), (3 : ZMod 7)⟩ (4 : ZMod 7) (5 : ZMod 7))

private theorem clVerifyWord_prime_iff (p : PrimeDesc) (pk : PublicKey (ZMod p.val))
    (m : ZMod p.val) (σ : Sig (ZMod p.val)) :
    clVerifyWord biDecodablePrimePairing
      (encodePK biDecodablePrimePairing.toPairingGroupFamily p pk)
      (encNat m.val) (encodeSig biDecodablePrimePairing.toPairingGroupFamily p σ) = true ↔
      pk.X ≠ 0 ∧ pk.Y ≠ 0 ∧
        (toParams biDecodablePrimePairing.toPairingGroupFamily p).Verify pk m σ := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  rw [clVerifyWord_iff_verify]
  have hm : decodeMsg biDecodablePrimePairing.G₀ p (encNat m.val) = some m := by
    simpa [ZMod.natCast_zmod_val] using
      decodeMsg_encNat biDecodablePrimePairing.G₀ p (ZMod.val_lt m)
  rw [hm, decodeSig_encodeSig]
  simp

-- Honest signature on `m = 4` with `sk = (2, 3)` and base `a = 5` verifies.
example : clVerifyWord biDecodablePrimePairing pk23 (encNat 4) sig23_4_5 = true := by
  change clVerifyWord biDecodablePrimePairing
    (encodePK biDecodablePrimePairing.toPairingGroupFamily d7
      ((toParams biDecodablePrimePairing.toPairingGroupFamily d7).publicKey ⟨(2 : ZMod 7), 3⟩))
    (encNat (4 : ZMod 7).val)
    (encodeSig biDecodablePrimePairing.toPairingGroupFamily d7 (sign ⟨(2 : ZMod 7), 3⟩ 4 5)) = true
  rw [clVerifyWord_prime_iff]
  decide

-- Re-randomized signature by `t = 3` also verifies.
example :
    clVerifyWord biDecodablePrimePairing pk23 (encNat 4)
      (encodeSig biDecodablePrimePairing.toPairingGroupFamily d7
        (rerand (3 : ZMod 7) (sign ⟨(2 : ZMod 7), (3 : ZMod 7)⟩ (4 : ZMod 7) (5 : ZMod 7)))) =
      true := by
  change clVerifyWord biDecodablePrimePairing
    (encodePK biDecodablePrimePairing.toPairingGroupFamily d7
      ((toParams biDecodablePrimePairing.toPairingGroupFamily d7).publicKey ⟨(2 : ZMod 7), 3⟩))
    (encNat (4 : ZMod 7).val) _ = true
  rw [clVerifyWord_prime_iff]
  decide

-- Message binding: wrong message `m' = 5` is rejected.
example : clVerifyWord biDecodablePrimePairing pk23 (encNat 5) sig23_4_5 = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hv := (clVerifyWord_prime_iff d7
    ((toParams biDecodablePrimePairing.toPairingGroupFamily d7).publicKey ⟨(2 : ZMod 7), 3⟩)
    (5 : ZMod 7) (sign ⟨(2 : ZMod 7), 3⟩ 4 5)).mp h
  revert hv; decide

-- Zero base `a = 0` is rejected even when pairing equations trivially hold.
example :
    clVerifyWord biDecodablePrimePairing pk23 (encNat 4)
      (encodeSig biDecodablePrimePairing.toPairingGroupFamily d7 ⟨0, 0, 0⟩) = false := by
  decide

-- Zero public key `(0, 0)` universal forgery attempt is rejected.
example :
    clVerifyWord biDecodablePrimePairing
      ⟨d7, biDecodablePrimePairing.G₁.encode d7 (0 : ZMod 7),
        biDecodablePrimePairing.G₁.encode d7 (0 : ZMod 7)⟩
      (encNat 4)
      (encodeSig biDecodablePrimePairing.toPairingGroupFamily d7 ⟨1, 0, 0⟩) = false := by
  decide

-- Non-canonical `G₁` public-key encodings (unreduced or trailing-zero bits) are rejected.
example :
    clVerifyWord biDecodablePrimePairing
      ⟨d7, (9 : ℕ).bits, biDecodablePrimePairing.G₁.encode d7 (3 : ZMod 7)⟩
      (encNat 4) sig23_4_5 = false ∧
    clVerifyWord biDecodablePrimePairing
      ⟨d7, biDecodablePrimePairing.G₁.encode d7 (2 : ZMod 7), [true, true, false]⟩
      (encNat 4) sig23_4_5 = false := by
  decide

-- Tampered third component `c` is rejected.
example :
    clVerifyWord biDecodablePrimePairing pk23 (encNat 4)
      (encodeSig biDecodablePrimePairing.toPairingGroupFamily d7
        ⟨5, (3 : ZMod 7) * 5, (2 : ZMod 7)⟩) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hv := (clVerifyWord_prime_iff d7
    ((toParams biDecodablePrimePairing.toPairingGroupFamily d7).publicKey ⟨(2 : ZMod 7), 3⟩)
    (4 : ZMod 7) ⟨5, (3 : ZMod 7) * 5, (2 : ZMod 7)⟩).mp h
  revert hv; decide

-- Malformed signature frame is rejected.
example : clVerifyWord biDecodablePrimePairing pk23 (encNat 4) [] = false := by decide

-- Exhaustive verification completeness (nonzero keys) and zero-key rejection over `ZMod 7`.
example :
    ∀ x y m r : ZMod 7,
      clVerifyWord biDecodablePrimePairing
        (encodePK biDecodablePrimePairing.toPairingGroupFamily d7
          ((toParams biDecodablePrimePairing.toPairingGroupFamily d7).publicKey ⟨x, y⟩))
        (encNat m.val)
        (encodeSig biDecodablePrimePairing.toPairingGroupFamily d7 (sign ⟨x, y⟩ m r)) =
        decide (x ≠ 0 ∧ y ≠ 0 ∧ r ≠ 0) := by
  intro x y m r
  rw [Bool.eq_iff_iff, clVerifyWord_prime_iff, decide_eq_true_eq]
  revert x y m r
  decide

/-! ### Cofactor-2 `BiDecodablePairingGroupFamily` regression suite -/

-- Positive honest verification on `cofactor2PairingFamily` for every odd prime `q > 2`.
private theorem cofactor2_honest_verifies (d : Cofactor2OddPrime) {x y a : ZMod d.val}
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0) {m : ℕ} (hm : m < d.val) :
    clVerifyWord cofactor2PairingFamily
      (encodePK cofactor2PairingFamily.toPairingGroupFamily d
        ((toParams cofactor2PairingFamily.toPairingGroupFamily d).publicKey ⟨x, y⟩))
      (encNat m)
      (encodeSig cofactor2PairingFamily.toPairingGroupFamily d (sign ⟨x, y⟩ m a)) = true := by
  have : Fact d.val.Prime := ⟨d.property.1⟩
  rw [clVerifyWord_iff_verify]
  exact ⟨smul_ne_zero hx (cofactor2PairingFamily.G₁.generator_ne_zero d),
    smul_ne_zero hy (cofactor2PairingFamily.G₁.generator_ne_zero d),
    (m : ZMod d.val), sign ⟨x, y⟩ m a, decodeMsg_encNat cofactor2PairingFamily.G₀ d hm,
    decodeSig_encodeSig cofactor2PairingFamily.toDecodablePairingGroupFamily d _,
    (toParams cofactor2PairingFamily.toPairingGroupFamily d).verify_sign ⟨x, y⟩ m ha⟩

-- Regression 1 (blocks torsion universal zero-key forgery): non-identity torsion
-- `⟨d, q.bits, q.bits⟩` is rejected for every message and signature, including the canonical
-- `(g₀, 0, 0)` forgery tuple.
example (d : Cofactor2OddPrime) (m : ℕ) :
    let pkTwist : WordPublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2TorsionWord d, cofactor2TorsionWord d⟩
    let sig := encWordSig ⟨cofactor2PairingFamily.G₀.encode d (1 : ZMod d.val),
      cofactor2PairingFamily.G₀.encode d (0 : ZMod d.val),
      cofactor2PairingFamily.G₀.encode d (0 : ZMod d.val)⟩
    cofactor2TorsionWord d ≠ cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val) ∧
      cofactor2PairingFamily.isElem₁ (d, cofactor2TorsionWord d) = false ∧
      clVerifyWord cofactor2PairingFamily pkTwist (encNat m) sig = false := by
  have hspec := cofactor2TorsionWord_spec d
  refine ⟨hspec.1, hspec.2, ?_⟩
  simp [clVerifyWord, hspec.2]

-- Regression 2 (blocks partial-torsion message-binding break): pairing honest `pubX` with
-- torsion `pubY` (or vice versa) is rejected on every `(msg, sig)` including `encNat 0` and
-- `encNat 1`, and `clVerifyWord_message_binding` holds unconditionally for all `WordPublicKey`s.
example (d : Cofactor2OddPrime) (x : ZMod d.val) (msg sig : List Bool) :
    let pkPartialY : WordPublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2PairingFamily.G₁.encode d x, cofactor2TorsionWord d⟩
    let pkPartialX : WordPublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2TorsionWord d, cofactor2PairingFamily.G₁.encode d x⟩
    let forgeSig := encWordSig ⟨cofactor2PairingFamily.G₀.encode d (1 : ZMod d.val),
      cofactor2PairingFamily.G₀.encode d (0 : ZMod d.val),
      cofactor2PairingFamily.G₀.encode d x⟩
    clVerifyWord cofactor2PairingFamily pkPartialY (encNat 0) forgeSig = false ∧
      clVerifyWord cofactor2PairingFamily pkPartialY (encNat 1) forgeSig = false ∧
      clVerifyWord cofactor2PairingFamily pkPartialY msg sig = false ∧
      clVerifyWord cofactor2PairingFamily pkPartialX msg sig = false := by
  have hspec := cofactor2TorsionWord_spec d
  simp [clVerifyWord, hspec.2]

example (pk : WordPublicKey cofactor2PairingFamily.toPairingGroupFamily)
    {msg₁ msg₂ sig : List Bool}
    (h₁ : clVerifyWord cofactor2PairingFamily pk msg₁ sig = true)
    (h₂ : clVerifyWord cofactor2PairingFamily pk msg₂ sig = true) :
    msg₁ = msg₂ :=
  clVerifyWord_message_binding cofactor2PairingFamily pk h₁ h₂

-- Regression 3 (blocks shifted non-subgroup cross-key substitution): replacing either or both
-- components of any honest nonzero `(encode₁ d X, encode₁ d Y)` by `cofactor2ShiftedWord` is
-- rejected, separating shifted keys from honest keys on valid signatures.
example (d : Cofactor2OddPrime) {x y a : ZMod d.val} (hx : x ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0)
    {m : ℕ} (hm : m < d.val) :
    let pkHonest := encodePK cofactor2PairingFamily.toPairingGroupFamily d
      ((toParams cofactor2PairingFamily.toPairingGroupFamily d).publicKey ⟨x, y⟩)
    let pkShiftBoth : WordPublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2ShiftedWord d x, cofactor2ShiftedWord d y⟩
    let pkShiftX : WordPublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2ShiftedWord d x, cofactor2PairingFamily.G₁.encode d y⟩
    let pkShiftY : WordPublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2PairingFamily.G₁.encode d x, cofactor2ShiftedWord d y⟩
    let sig := encodeSig cofactor2PairingFamily.toPairingGroupFamily d (sign ⟨x, y⟩ m a)
    cofactor2ShiftedWord d x ≠ cofactor2PairingFamily.G₁.encode d x ∧
      cofactor2ShiftedWord d y ≠ cofactor2PairingFamily.G₁.encode d y ∧
      clVerifyWord cofactor2PairingFamily pkHonest (encNat m) sig = true ∧
      clVerifyWord cofactor2PairingFamily pkShiftBoth (encNat m) sig = false ∧
      clVerifyWord cofactor2PairingFamily pkShiftX (encNat m) sig = false ∧
      clVerifyWord cofactor2PairingFamily pkShiftY (encNat m) sig = false ∧
      clVerifyWord cofactor2PairingFamily pkShiftBoth (encNat m) sig ≠
        clVerifyWord cofactor2PairingFamily pkHonest (encNat m) sig := by
  have hX := cofactor2ShiftedWord_spec d x
  have hY := cofactor2ShiftedWord_spec d y
  have hHon := cofactor2_honest_verifies d hx hy ha hm
  have hSB : clVerifyWord cofactor2PairingFamily
      ⟨d, cofactor2ShiftedWord d x, cofactor2ShiftedWord d y⟩
      (encNat m) (encodeSig cofactor2PairingFamily.toPairingGroupFamily d (sign ⟨x, y⟩ m a)) =
      false := by simp [clVerifyWord, hX.2]
  have hSX : clVerifyWord cofactor2PairingFamily
      ⟨d, cofactor2ShiftedWord d x, cofactor2PairingFamily.G₁.encode d y⟩
      (encNat m) (encodeSig cofactor2PairingFamily.toPairingGroupFamily d (sign ⟨x, y⟩ m a)) =
      false := by simp [clVerifyWord, hX.2]
  have hSY : clVerifyWord cofactor2PairingFamily
      ⟨d, cofactor2PairingFamily.G₁.encode d x, cofactor2ShiftedWord d y⟩
      (encNat m) (encodeSig cofactor2PairingFamily.toPairingGroupFamily d (sign ⟨x, y⟩ m a)) =
      false := by simp [clVerifyWord, hY.2]
  refine ⟨hX.1, hY.1, hHon, hSB, hSX, hSY, ?_⟩
  rw [hSB, hHon]
  decide

-- Positive completeness over the full `clKeyGenWord` support, re-randomization invariance, and
-- unlinkability on `cofactor2PairingFamily` for every odd prime `q > 2` and canonical message.
example (nKey nSign nRerand : ℕ) (d : Cofactor2OddPrime)
    {kp : WordKeyPair cofactor2PairingFamily.toPairingGroupFamily}
    (hkp : kp ∈ (ProbComp.eval
      (clKeyGenWord cofactor2PairingFamily.toPairingGroupFamily nKey d)).support)
    {m : ℕ} (hm : m < d.val) {sig sig' : List Bool}
    (hsig : sig ∈ (ProbComp.eval
      (clSignWord cofactor2PairingFamily.toPairingGroupFamily nSign kp.secretKey
        (encNat m))).support)
    (hsig' : sig' ∈ (ProbComp.eval
      (clRerandWord cofactor2PairingFamily.toPairingGroupFamily nRerand
        kp.publicKey.groupParameters sig)).support) :
    clVerifyWord cofactor2PairingFamily kp.publicKey (encNat m) sig = true ∧
      clVerifyWord cofactor2PairingFamily kp.publicKey (encNat m) sig' = true ∧
      CloseTo
        (ProbComp.eval (clRerandWord cofactor2PairingFamily.toPairingGroupFamily nRerand
          kp.publicKey.groupParameters sig))
        (ProbComp.eval (clRerandWord cofactor2PairingFamily.toPairingGroupFamily nRerand
          kp.publicKey.groupParameters sig'))
        (2 / 2 ^ nRerand : ℝ≥0) := by
  have hmsg : isValidMsg cofactor2PairingFamily.G₀ d (encNat m) = true := by
    simp [isValidMsg, hm]
  have h1 := clVerifyWord_clSignWord_of_clKeyGenWord cofactor2PairingFamily nKey nSign d hkp
    (encNat m) hmsg hsig
  have h2 := clVerifyWord_clRerandWord cofactor2PairingFamily nRerand kp.publicKey (encNat m)
    sig h1 hsig'
  exact ⟨h1, h2, closeTo_clRerandWord_unlinkable cofactor2PairingFamily nRerand kp.publicKey
    (encNat m) sig sig' h1 h2⟩

-- Full `clKeyGenWord`-support completeness on `biDecodablePrimePairing` for every prime `d`.
example (nKey nSign : ℕ) (d : PrimeDesc)
    {kp : WordKeyPair biDecodablePrimePairing.toPairingGroupFamily}
    (hkp : kp ∈ (ProbComp.eval
      (clKeyGenWord biDecodablePrimePairing.toPairingGroupFamily nKey d)).support)
    {m : ℕ} (hm : m < d.val) {sig : List Bool}
    (hsig : sig ∈ (ProbComp.eval
      (clSignWord biDecodablePrimePairing.toPairingGroupFamily nSign kp.secretKey
        (encNat m))).support) :
    clVerifyWord biDecodablePrimePairing kp.publicKey (encNat m) sig = true :=
  clVerifyWord_clSignWord_of_clKeyGenWord biDecodablePrimePairing nKey nSign d hkp
    (encNat m) (by simp [isValidMsg, hm]) hsig

-- Arbitrary-`WordPublicKey` re-randomization invariance and statistical unlinkability on
-- `cofactor2PairingFamily` without honest-key or secret-key hypotheses.
example (n : ℕ) (pk : WordPublicKey cofactor2PairingFamily.toPairingGroupFamily)
    (msg sig₁ sig₂ sig' : List Bool)
    (h₁ : clVerifyWord cofactor2PairingFamily pk msg sig₁ = true)
    (h₂ : clVerifyWord cofactor2PairingFamily pk msg sig₂ = true)
    (hsig' : sig' ∈ (ProbComp.eval
      (clRerandWord cofactor2PairingFamily.toPairingGroupFamily n
        pk.groupParameters sig₁)).support) :
    clVerifyWord cofactor2PairingFamily pk msg sig' = true ∧
      CloseTo
        (ProbComp.eval (clRerandWord cofactor2PairingFamily.toPairingGroupFamily n
          pk.groupParameters sig₁))
        (ProbComp.eval (clRerandWord cofactor2PairingFamily.toPairingGroupFamily n
          pk.groupParameters sig₂))
        (2 / 2 ^ n : ℝ≥0) :=
  ⟨clVerifyWord_clRerandWord cofactor2PairingFamily n pk msg sig₁ h₁ hsig',
    closeTo_clRerandWord_unlinkable cofactor2PairingFamily n pk msg sig₁ sig₂ h₁ h₂⟩

/-! ### Nonvacuity of `LRSWHard` (constant setup and symmetric pairing) -/

/-- `LRSWHard` is nonvacuous: it fails for every `DecodablePairingGroupFamily` `P` and every
constant fixed-group setup `fun _ => PMF.pure d`, because `LRSWHard.negligible_expected_inv_order`
forces the positive constant `1 / P.G₀.order d` to be negligible. -/
theorem not_lrswHard_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) :
    ¬ LRSWHard P (fun _ => PMF.pure d) := by
  intro hLRSW
  have hconst : Negligible fun _ => (1 : ℝ≥0) / P.G₀.order d :=
    hLRSW.negligible_expected_inv_order.congr fun _ => by simp [PMF.pure_apply, one_div]
  have hpos : ((1 : ℝ≥0) / P.G₀.order d) ≠ 0 :=
    div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)
  exact not_negligible_const hpos hconst

/-- `LRSWHard` fails on the symmetric pairing family `primeDecodablePairing` for every setup law
`setup : ℕ → PMF PrimeDesc`: since `sign ⟨x, y⟩ 0 g = ⟨g, y • g, x • g⟩` and `G₀ = G₁` share
carrier, generator, and encoding, a zero-query adversary extracts `(pubY, pubX)` directly from its
input `LRSWInput` and forges on message `0` with probability `1`. -/
theorem not_lrswHard_primeDecodablePairing (setup : ℕ → PMF PrimeDesc) :
    ¬ LRSWHard primeDecodablePairing setup := by
  intro hLRSW
  let adv : LRSWAdversary primeDecodablePairing.toPairingGroupFamily := fun inp =>
    let d := inp.publicKey.groupParameters
    let g := primeDecodablePairing.G₀.encode d (primeDecodablePairing.G₀.generator d)
    pure ⟨encNat 0, encWordSig ⟨g, inp.publicKey.pubY, inp.publicKey.pubX⟩⟩
  have hpk := encLRSWInput_publicKey_polyTime primeDecodablePairing.toPairingGroupFamily
    ComputableInPolyTime.id'
  have hd := encWordPublicKey_groupParameters_polyTime
    primeDecodablePairing.toPairingGroupFamily hpk
  have hx := encWordPublicKey_pubX_polyTime primeDecodablePairing.toPairingGroupFamily hpk
  have hy := encWordPublicKey_pubY_polyTime primeDecodablePairing.toPairingGroupFamily hpk
  have hg := primeDecodablePairing.G₀.computableInPolyTime_encode_generator hd
  have hout : ComputableInPolyTime (fun inp :
        LRSWInput primeDecodablePairing.toPairingGroupFamily =>
      WordForgery.mk (encNat 0)
        (encWordSig ⟨primeDecodablePairing.G₀.encode inp.publicKey.groupParameters
          (primeDecodablePairing.G₀.generator inp.publicKey.groupParameters),
          inp.publicKey.pubY, inp.publicKey.pubX⟩))
      (encLRSWInput primeDecodablePairing.toPairingGroupFamily) encWordForgery :=
    encWordForgery_mk_polyTime
      (ComputableInPolyTime.const (encIn := encLRSWInput primeDecodablePairing.toPairingGroupFamily)
        (encOut := encBits) (encNat 0))
      (encWordSig_mk_polyTime hg hy hx).encoding_comp
  have hPPT : adv.IsOraclePPT := hout.isOraclePPTOn
  have hneg := hLRSW adv hPPT
  have hprob : ∀ n, Game.succProbability (lrswGame primeDecodablePairing setup adv n) = 1 := by
    intro n
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal]
    suffices hfixed : ∀ d (x y : ZMod (primeDecodablePairing.G₀.order d)),
        lrswKeyedGame primeDecodablePairing n d adv x y = PMF.pure true by
      simp [lrswGame, lrswFixedGame, pmf_norm, hfixed, PMF.bind_const]
    intro d x y
    have hq : 0 < primeDecodablePairing.G₀.order d :=
      (primeDecodablePairing.G₀.prime_order d).pos
    have hm0 : decodeMsg primeDecodablePairing.G₀ d (encNat 0) =
        some (0 : ZMod (primeDecodablePairing.G₀.order d)) := by
      simpa using decodeMsg_encNat primeDecodablePairing.G₀ d hq
    have hsig : encWordSig
          ⟨primeDecodablePairing.G₀.encode d (primeDecodablePairing.G₀.generator d),
            (encodePK primeDecodablePairing.toPairingGroupFamily d
              ((toParams primeDecodablePairing.toPairingGroupFamily d).publicKey ⟨x, y⟩)).pubY,
            (encodePK primeDecodablePairing.toPairingGroupFamily d
              ((toParams primeDecodablePairing.toPairingGroupFamily d).publicKey ⟨x, y⟩)).pubX⟩ =
        encodeSig primeDecodablePairing.toPairingGroupFamily d
          (sign ⟨x, y⟩ 0 (primeDecodablePairing.G₀.generator d)) := by
      simp [encodeSig, encodePK, toParams, Params.publicKey, sign, primeDecodablePairing,
        primeDecodableFields, primeFields, PrimeOrderGroupFamily.self,
        DecodablePairingGroupFamily.ofDecodable]
    rw [lrswKeyedGame]
    dsimp only [adv]
    rw [show (encodePK primeDecodablePairing.toPairingGroupFamily d
      ((toParams primeDecodablePairing.toPairingGroupFamily d).publicKey
        ⟨x, y⟩)).groupParameters = d from rfl]
    rw [ProbOracleComp.runWith_pure]
    simp only [pmf_norm, PMF.pure_bind]
    rw [hsig, hm0, decodeSig_encodeSig]
    have : Fact d.val.Prime := ⟨d.property⟩
    simp [sign, one_ne_zero]
  exact not_negligible_const one_ne_zero (hneg.congr' (Filter.Eventually.of_forall hprob))

/-! ### Admitted-class witnesses, freshness check, and layout checks -/

/-- A 1-query replay forger asking `clSigningOracle` on `encNat 1` and replaying the reply. -/
private def replayForger : CLForger primeDecodablePairing.toPairingGroupFamily :=
  fun _ pk => do
    let sig ← List.take (encPrime pk.groupParameters).length <$>
      ProbOracleComp.query ((), encNat 1)
    return ⟨encNat 1, sig⟩

private theorem isOraclePPT_replayForger : replayForger.IsOraclePPT := by
  let E0 := encProd encUnary (encWordPublicKey primeDecodablePairing.toPairingGroupFamily)
  have hpk := ComputableInPolyTime.snd encUnary
    (encWordPublicKey primeDecodablePairing.toPairingGroupFamily)
  have hd := encWordPublicKey_groupParameters_polyTime
    primeDecodablePairing.toPairingGroupFamily hpk
  have hq : IsOraclePPTOn (Operation := Unit) E0 encBits
      (fun p => List.take (encPrime p.2.groupParameters).length <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), encNat 1)) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const (encIn := E0) (encOut := encBits)
      (encNat 1)) ((ComputableInPolyTime.encoding_length encPrime).comp hd)
  have hmap := hq.map (encWordForgery_mk_polyTime
    (ComputableInPolyTime.const (encIn := encBits) (encOut := encBits) (encNat 1))
    ComputableInPolyTime.id')
  exact hmap.congr fun p _ _ _ => by simp [replayForger, bind_pure_comp]

-- Concrete query-making witness and freshness check: replaying a queried message always fails.
example (setupGen : ℕ → ProbComp PrimeDesc) (n : ℕ) :
    Game.succProbability (clEufCmaGame biDecodablePrimePairing setupGen replayForger n) = 0 := by
  suffices hfalse :
      clEufCmaGame biDecodablePrimePairing setupGen replayForger n = PMF.pure false by
    simp [Game.succProbability, hfalse]
  suffices hfixed : ∀ d,
      clEufCmaFixedGame biDecodablePrimePairing n d replayForger = PMF.pure false by
    simp [clEufCmaGame, hfixed, PMF.bind_const]
  intro d
  have h1 : isValidMsg biDecodablePrimePairing.G₀ d (encNat 1) = true := by
    simp only [isValidMsg, ofBits_encNat, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    exact d.property.one_lt
  dsimp only [clEufCmaFixedGame, replayForger]
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_map,
    ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_map, StateT.run_pure,
    clKeyGenWord, pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  simp only [StateT.run, clSigningOracle, h1, ↓reduceIte, clSignWord,
    pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  simp only [List.contains_eq_mem, List.mem_singleton, decide_true, Bool.not_true,
    Bool.false_and, PMF.bind_const]

-- Reduction efficiency witnesses on concrete inputs.
example : (clToLrswAdversary primeDecodablePairing.toPairingGroupFamily replayForger).IsOraclePPT :=
  isOraclePPT_clToLrswAdversary _ isOraclePPT_replayForger

example :
    (dlogToLrswAdversary primeDecodablePairing.toPairingGroupFamily
      (fun _ _ => pure ([] : List Bool))).IsOraclePPT :=
  isOraclePPT_dlogToLrswAdversary _ (ComputableInPolyTime.const (encIn := _)
    (encOut := encBits) ([] : List Bool)).isPPTOn

-- Encoded-word layout compatibility checks for `enc_structure` definitions.
example (P : PairingGroupFamily) (pk : WordPublicKey P) :
    encWordPublicKey P pk =
      encProd P.G₀.encDesc (encProd encBits encBits) (pk.groupParameters, pk.pubX, pk.pubY) := rfl

example (P : PairingGroupFamily) (inp : LRSWInput P) :
    encLRSWInput P inp =
      encProd encUnary (encWordPublicKey P) (inp.secParam, inp.publicKey) := rfl

example (f : WordForgery) :
    encWordForgery f = encProd encBits encBits (f.message, f.signature) := rfl

example (s : WordSig) :
    encWordSig s = encProd encBits (encProd encBits encBits) (s.a, s.b, s.c) := rfl

end CslibFrontierTests.Crypto.CamenischLysyanskayaSigSecurity
