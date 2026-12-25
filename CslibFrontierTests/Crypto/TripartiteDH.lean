/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.Static
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.Pairing.SOK.Concrete
import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE.Security
import CslibFrontier.Crypto.Computational.Signcryption.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.Signcryption.Security
import CslibFrontier.Crypto.Protocols.TripartiteDH
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.BLSSignature
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Tactic.NormNum.Prime

/-!
# Pairing, Diffie-Hellman, IBE, and signcryption tests
-/

set_option linter.privateModule false

/-!
## Tests for Joux One-Round Tripartite Diffie–Hellman Key Exchange

Tests for `CslibFrontier.Crypto.Protocols.TripartiteDH` over the shared `ZMod p` pairing fixture
(`CslibFrontierTests.Crypto.PrimeFieldGroups`):

* Non-vacuity and uniform strict PPT execution (`isPPTOn_jouxExecutionProb`) and three-party
  agreement (`jouxKeyExchangeProb_correct` and concrete `ZMod 7` calculations).
* Active man-in-the-middle support witness: a concrete `ZMod 7` execution in
  `jouxMitmExecution` where Alice and Carol derive `3`, Bob derives `2 ≠ 3`, and the attacker
  recovers both keys.
-/
namespace CslibFrontierTests.Crypto.TripartiteDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.TripartiteDH Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups

/-- Symmetric modular-multiplication pairing function on encoded bitstrings for `testPairing`. -/
private def testPairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Symmetric `ZMod p` pairing family over `primeFields` for testing non-vacuity and concrete
executions. -/
private noncomputable abbrev testPairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, PrimeOrderGroupFamily.self])
    testPairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [testPairEncoded, primeFields, PrimeOrderGroupFamily.self, ofBits_bits,
        ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

/-- Prime order `7` parameters in `testPairing`. -/
private noncomputable abbrev d7 : primeFields.Desc := ⟨7, by decide⟩

/-- Constant setup selecting `ZMod 7`. -/
private noncomputable def setup7 (_n : ℕ) : PMF primeFields.Desc := PMF.pure d7

/-- Concrete `ZMod 7` three-party agreement matching `testPairing`, together with PPT and
correctness witnesses for `jouxKeyExchangeProb`. -/
private theorem joux_zmod7_agreement_and_ppt :
    ((3 : ZMod 7) • testPairing.pair d7 ((4 : ZMod 7) • testPairing.G₀.generator d7)
        ((5 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7)) ∧
      ((4 : ZMod 7) • testPairing.pair d7 ((3 : ZMod 7) • testPairing.G₀.generator d7)
        ((5 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7)) ∧
      ((5 : ZMod 7) • testPairing.pair d7 ((4 : ZMod 7) • testPairing.G₀.generator d7)
        ((3 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7)) ∧
      (jouxKeyExchangeProb testPairing setup7).Correct ∧
      IsPPTOn encUnary (encJouxOutcome testPairing)
        (fun n => jouxExecutionProb testPairing n d7) := by
  have hA : (3 : ZMod 7) • testPairing.pair d7 ((4 : ZMod 7) • testPairing.G₀.generator d7)
      ((5 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7) := by
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
    decide
  have hB : (4 : ZMod 7) • testPairing.pair d7 ((3 : ZMod 7) • testPairing.G₀.generator d7)
      ((5 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7) := by
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
    decide
  have hC : (5 : ZMod 7) • testPairing.pair d7 ((4 : ZMod 7) • testPairing.G₀.generator d7)
      ((3 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7) := by
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
    decide
  have hppt : IsPPTOn encUnary (encJouxOutcome testPairing)
      (fun n => jouxExecutionProb testPairing n d7) :=
    isPPTOn_jouxExecutionProb testPairing (ComputableInPolyTime.id' (encIn := encUnary))
      (ComputableInPolyTime.const d7)
  exact ⟨hA, hB, hC, jouxKeyExchangeProb_correct testPairing setup7, hppt⟩

/-- Concrete `ZMod 7` active MitM execution witness in `jouxMitmExecution testPairing d7`:
at exponents `(α, β, γ, α', β') = (2, 5, 3, 2, 4)`, Alice and Carol share transcript `acT` and
key `3`, honest Bob sees transcript `bobT` and key `2 ≠ 3`, and the attacker recovers both
keys. -/
private theorem joux_mitm_support_witness :
    let acT : JouxTranscript testPairing :=
      ⟨d7, (2 : ZMod 7) • testPairing.G₀.generator d7,
        (2 : ZMod 7) • testPairing.G₁.generator d7,
        (4 : ZMod 7) • testPairing.G₀.generator d7,
        (3 : ZMod 7) • testPairing.G₁.generator d7⟩
    let bobT : JouxTranscript testPairing :=
      ⟨d7, (2 : ZMod 7) • testPairing.G₀.generator d7,
        (2 : ZMod 7) • testPairing.G₁.generator d7,
        (5 : ZMod 7) • testPairing.G₀.generator d7,
        (3 : ZMod 7) • testPairing.G₁.generator d7⟩
    let outcome : JouxMitmOutcome testPairing :=
      { aliceView := ⟨acT, (3 : ZMod 7)⟩
        bobView := ⟨bobT, (2 : ZMod 7)⟩
        carolView := ⟨acT, (3 : ZMod 7)⟩
        adversaryACKey := (3 : ZMod 7)
        adversaryBobKey := (2 : ZMod 7) }
    outcome ∈ (jouxMitmExecution testPairing d7).support ∧
      outcome.aliceView.key = (3 : ZMod 7) ∧
      outcome.bobView.key = (2 : ZMod 7) ∧
      outcome.carolView.key = (3 : ZMod 7) ∧
      outcome.adversaryACKey = outcome.aliceView.key ∧
      outcome.adversaryBobKey = outcome.bobView.key ∧
      outcome.aliceView.key ≠ outcome.bobView.key := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, by decide⟩
  simp only [jouxMitmExecution, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    _root_.PMF.mem_support_bind_iff, _root_.PMF.mem_support_pure_iff,
    PMF.mem_support_uniformOfFintype, true_and]
  refine ⟨2, 5, 3, 2, 4, ?_⟩
  have hKey (a b c r : ZMod 7) (hr : a * b * c = r) :
      a • testPairing.pair d7 (b • testPairing.G₀.generator d7)
          (c • testPairing.G₁.generator d7) = r := by
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
    change (a * (b * c)) • (1 : ZMod 7) = r
    rw [smul_eq_mul, mul_one, ← mul_assoc]
    exact hr
  rw [hKey 2 4 3 3 (by decide), hKey 5 2 3 2 (by decide), hKey 3 4 2 3 (by decide),
    hKey 4 2 3 3 (by decide), hKey 2 5 3 2 (by decide)]

end CslibFrontierTests.Crypto.TripartiteDH

/-!
## Sakai–Kasahara identity-based encryption: checked instances

Non-vacuous concrete evaluations for
`Cslib.Crypto.SakaiKasaharaIBE` over prime order `ZMod 7` with multiplication as the bilinear
pairing:

1. **Positive prime-order regime (`ZMod 7`):** `DecidableEq` on `Ciphertext`, concrete `encrypt`
   output (`ct7 = ⟨5, 0⟩`), extracted key `extractKey 2 4 = 6`, exhaustive `decrypt`/`encrypt`
   completeness across all `(r, m)` at `(s = 2, id = 4)`, and exhaustive identity key uniqueness
   on `(s = 2, id = 4)`.
2. **Negative and degenerate boundaries:** forbidden identity `id = -2 = 5` (`u = 0` for all `r`,
   no key `sk : ZMod 7` decrypts or matches the pairing equation), wrong-identity failure,
   tampered `u`/`v` rejection, and `zeroPairing7` losing nondegeneracy and identity binding.
-/

section

namespace CslibFrontierTests.Crypto.SakaiKasaharaIBE

open Cslib.Crypto.SakaiKasaharaIBE

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Positive Prime-Order Regime (`ZMod 7`) -/

/-- Pairing parameters over `ZMod 7` with `g₁ = 1`, `g₂ = 3`, and multiplication as pairing. -/
def skParams7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₁ := 1
  g₂ := 3
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- Concrete ciphertext encrypting `m = 5` under master secret `2` to `id = 4` with `r = 3`. -/
def ct7 : Ciphertext (ZMod 7) (ZMod 7) :=
  skParams7.encrypt (skParams7.mpk 2) 4 3 5

private theorem extractKey7_eq (s id k : ZMod 7) (hk : (s + id) * k = 1) :
    skParams7.extractKey s id = k := by
  have hne : s + id ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hk
    exact absurd hk (by decide)
  have hinv : (s + id)⁻¹ = k :=
    mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hk])
  dsimp only [Params.extractKey, skParams7]
  rw [hinv, smul_eq_mul, mul_one]

/-- Concrete `encrypt` output (`DecidableEq` on `Ciphertext`), extracted key `6`, and decryption
across all `(r, m)` at `(s = 2, id = 4)`. -/
example :
    ct7 = ⟨5, 0⟩ ∧ ct7 ≠ ⟨5, 1⟩ ∧ skParams7.extractKey 2 4 = 6 ∧
      ∀ r m : ZMod 7,
        skParams7.decrypt (skParams7.extractKey 2 4)
          (skParams7.encrypt (skParams7.mpk 2) 4 r m) = m := by
  refine ⟨by decide, by decide, extractKey7_eq 2 4 6 (by decide), ?_⟩
  rw [extractKey7_eq 2 4 6 (by decide)]
  decide

/-- Exhaustive pairing characterization of `extractKey 2 4` on `ZMod 7`. -/
example :
    ∀ sk : ZMod 7,
      skParams7.pair sk (skParams7.mpk 2 + 4 • skParams7.g₂) =
          skParams7.pair skParams7.g₁ skParams7.g₂ ↔
        sk = skParams7.extractKey 2 4 := by
  rw [extractKey7_eq 2 4 6 (by decide)]
  decide

/-! ### 2. Negative and Degenerate Boundaries -/

/-- Forbidden identity `id = -2 = 5`: `ct.u` collapses to `0` for every `r`, no key `sk`
decrypts `r = 3` back to `5`, and no `sk` satisfies the identity pairing equation. -/
example :
    (∀ r : ZMod 7, (skParams7.encrypt (skParams7.mpk 2) 5 r 5).u = 0) ∧
      (∀ sk : ZMod 7, skParams7.decrypt sk (skParams7.encrypt (skParams7.mpk 2) 5 3 5) ≠ 5) ∧
      ¬ ∃ sk : ZMod 7,
          skParams7.pair sk (skParams7.mpk 2 + 5 • skParams7.g₂) =
            skParams7.pair skParams7.g₁ skParams7.g₂ := by
  decide

/-- Wrong-identity key failure for every valid key `id' ≠ 4` (`2 + id' ≠ 0`) and tampered
`u` / `v` rejection. -/
example :
    (∀ id' k' : ZMod 7, id' ≠ 4 → (2 + id') * k' = 1 →
        k' = skParams7.extractKey 2 id' ∧ skParams7.decrypt k' ct7 ≠ 5) ∧
      skParams7.decrypt (skParams7.extractKey 2 4) ⟨6, ct7.v⟩ ≠ 5 ∧
      skParams7.decrypt (skParams7.extractKey 2 4) ⟨ct7.u, 6⟩ ≠ 5 := by
  rw [extractKey7_eq 2 4 6 (by decide)]
  refine ⟨fun id' k' hne hk => ⟨(extractKey7_eq 2 id' k' hk).symm, ?_⟩,
    by decide, by decide⟩
  revert id' k' hne hk
  decide

/-- `skParams7` with the zero pairing. -/
private def zeroPairing7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  { skParams7 with pair := 0 }

/-- With the zero pairing, nondegeneracy at `g₂` fails and wrong identity `1 ≠ 4` still decrypts
the ciphertext for `id = 4` back to `5`. -/
example :
    ¬ (∀ u : ZMod 7, zeroPairing7.pair u zeroPairing7.g₂ = 0 → u = 0) ∧
      zeroPairing7.decrypt (zeroPairing7.extractKey 2 1)
        (zeroPairing7.encrypt (zeroPairing7.mpk 2) 4 3 5) = 5 := by
  decide

/-! ### 3. Word-level `Scheme` / `Security` Checks -/

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.Pairing

/-- Concrete word-level `skExtract`, `skEncryptWord`, and `skDecrypt` checks on
`biDecodablePrimePairing` at `d7`: honest extraction `(2 + 3)⁻¹ * 3 = 2` and decryption round-trip
(`m = 5`), plus rejection of forbidden identity `4 + 3 ≡ 0`, zero master key `s = 0` at `id = 0`,
non-canonical `idTag = 10`, zero randomness `rNat = 0`, and identity `pk.g₁Word = 0`. -/
example :
    skExtract biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 2⟩ 3 = some (2 : ℕ).bits ∧
      skExtract biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 4⟩ 3 = none ∧
      skExtract biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 0⟩ 0 = none ∧
      skExtract biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 2⟩ 10 = none ∧
      let pk := (skKeyGenPair biDecodablePrimePairing.toPairingGroupFamily d7 3 2).1
      let pkForb := (skKeyGenPair biDecodablePrimePairing.toPairingGroupFamily d7 3 4).1
      let pkZeroG1 : PublicKey biDecodablePrimePairing.toPairingGroupFamily :=
        ⟨d7, biDecodablePrimePairing.G₀.encode d7 (0 : ZMod 7), pk.pkWord⟩
      let mWord := biDecodablePrimePairing.GT.encode d7 (5 : ZMod 7)
      skEncryptWord biDecodablePrimePairing pkForb 3 4 mWord = none ∧
      skEncryptWord biDecodablePrimePairing pk 10 4 mWord = none ∧
      skEncryptWord biDecodablePrimePairing pk 3 0 mWord = none ∧
      skEncryptWord biDecodablePrimePairing pkZeroG1 3 4 mWord = none ∧
      (skExtract biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 2⟩ 3).bind
        (fun skWord => (skEncryptWord biDecodablePrimePairing pk 3 4 mWord).bind
          (skDecrypt biDecodablePrimePairing pk skWord)) = some mWord := by
  have hex := skExtract_eq_encode biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 2⟩ 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : (3 : ZMod 7) * ((2 : ZMod 7) + 3) = 1 := by decide
  have hc : ((2 : ZMod 7) + 3) ≠ 0 := by decide
  have hinv : ((2 : ZMod 7) + 3)⁻¹ = 3 := by
    rw [← one_mul ((2 : ZMod 7) + 3)⁻¹, ← h1, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  have hexVal : skExtract biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 2⟩ 3 =
      some (2 : ℕ).bits := by
    rw [hex]
    congr 1
    change PrimeFieldGroups.primeFields.encode d7
      (((2 : ZMod 7) + 3)⁻¹ * 3 • (1 : ZMod 7)) = (2 : ℕ).bits
    rw [smul_eq_mul, mul_one, mul_comm, hinv]
    decide
  refine ⟨hexVal, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [skEncryptWord_eq_none_iff]
    intro h
    apply h.2.2.2.2.2.2
    change PrimeFieldGroups.primeFields.add (d7,
        PrimeFieldGroups.primeFields.smul (d7, 4,
          PrimeFieldGroups.primeFields.encode d7 (1 : ZMod 7)),
        PrimeFieldGroups.primeFields.smul (d7, 3,
          PrimeFieldGroups.primeFields.encode d7 (1 : ZMod 7))) =
      PrimeFieldGroups.primeFields.encode d7 (0 : ZMod 7)
    rw [PrimeFieldGroups.primeFields.smul_encode, PrimeFieldGroups.primeFields.smul_encode,
      PrimeFieldGroups.primeFields.add_encode]
    exact congrArg (PrimeFieldGroups.primeFields.encode d7) (by decide)
  · rw [skEncryptWord_eq_none_iff]
    intro h
    exact absurd h.2.2.2.1 (by decide)
  · rw [skEncryptWord_eq_none_iff]
    intro h
    exact absurd h.2.2.2.2.1 (by decide)
  · rw [skEncryptWord_eq_none_iff]
    intro h
    exact h.2.1 rfl
  · have hpk : (skKeyGenPair biDecodablePrimePairing.toPairingGroupFamily d7 3 2).1 =
        { desc := d7,
          g₁Word := biDecodablePrimePairing.G₀.encode d7
            ((3 : ZMod d7.val) • biDecodablePrimePairing.G₀.generator d7),
          pkWord := biDecodablePrimePairing.G₁.encode d7
            ((2 : ZMod d7.val) • biDecodablePrimePairing.G₁.generator d7) } := by
      unfold skKeyGenPair
      rw [biDecodablePrimePairing.G₀.smul_encode, biDecodablePrimePairing.G₁.smul_encode]
      simp only [Nat.cast_ofNat]
    have hdec := skDecrypt_skEncryptWord biDecodablePrimePairing d7 (β := (3 : ZMod 7))
      (by decide) (2 : ZMod 7) (idTag := 3) (rNat := 4)
      (by decide) (by decide) (by decide) (5 : ZMod 7) hc
    simp only [Nat.cast_ofNat] at hdec hex
    dsimp only
    rw [hex, Option.bind_some, hpk]
    exact hdec

/-- Cofactor-2 regression (decrypt): on the shared `cofactor2PairingFamily`, `skDecrypt` rejects
order-2 torsion ciphertexts (`cofactor2TorsionWord`), zero-header ciphertexts, shifted non-subgroup
ciphertexts (`cofactor2ShiftedWord`), and torsion or zero secret keys, while recovering the
plaintext on honest keys and ciphertexts. -/
example (d : Cofactor2OddPrime)
    (pk : PublicKey cofactor2PairingFamily.toPairingGroupFamily)
    (skWord vWord : List Bool) (u m : ZMod d.val) (mPk : ZMod pk.desc.val) :
    let ctTorsion : CiphertextWord :=
      ⟨cofactor2TorsionWord pk.desc, cofactor2PairingFamily.GT.encode pk.desc mPk⟩
    let ctZero : CiphertextWord :=
      ⟨cofactor2PairingFamily.G₁.encode pk.desc (0 : ZMod pk.desc.val), vWord⟩
    let ctShifted : CiphertextWord := ⟨cofactor2ShiftedWord d u, vWord⟩
    let pkHonest := (skKeyGenPair cofactor2PairingFamily.toPairingGroupFamily d 1 1).1
    let ctHonest : CiphertextWord := ⟨cofactor2PairingFamily.G₁.encode d u, vWord⟩
    skDecrypt cofactor2PairingFamily pk skWord ctTorsion = none ∧
      skDecrypt cofactor2PairingFamily pk skWord ctZero = none ∧
      skDecrypt cofactor2PairingFamily pkHonest skWord ctShifted = none ∧
      ctShifted ≠ ctHonest ∧
      skDecrypt cofactor2PairingFamily pkHonest (cofactor2TorsionWord d) ctHonest = none ∧
      skDecrypt cofactor2PairingFamily pkHonest
        (cofactor2PairingFamily.G₀.encode d (0 : ZMod d.val)) ctHonest = none ∧
      (skExtract cofactor2PairingFamily.toPairingGroupFamily ⟨d, 1, 1⟩ 1).bind
        (fun skH => (skEncryptWord cofactor2PairingFamily pkHonest 1 1
          (cofactor2PairingFamily.GT.encode d m)).bind
          (skDecrypt cofactor2PairingFamily pkHonest skH)) =
        some (cofactor2PairingFamily.GT.encode d m) := by
  have hgt2 := d.property.2
  have htor := cofactor2TorsionWord_spec pk.desc
  have htor0 : cofactor2PairingFamily.isElem₀ (d, cofactor2TorsionWord d) = false :=
    (cofactor2TorsionWord_spec d).2
  have hsh := cofactor2ShiftedWord_spec d u
  have h1lt : 1 < cofactor2PairingFamily.G₀.order d := by
    change 1 < d.val
    omega
  have h1ne : (1 : ZMod d.val) ≠ 0 := by
    have : Fact d.val.Prime := ⟨d.property.1⟩
    exact one_ne_zero
  have h2ne : ((2 : ℕ) : ZMod d.val) ≠ 0 := by
    intro h2
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 d.val).mp h2)
    omega
  have h11ne : (1 : ZMod d.val) + (1 : ZMod d.val) ≠ 0 := by
    simpa [one_add_one_eq_two] using h2ne
  refine ⟨?_, ?_, ?_, fun h => hsh.1 (congrArg CiphertextWord.uWord h), ?_, ?_, ?_⟩
  · rw [skDecrypt_eq_none_iff]
    intro h
    exact Bool.noConfusion (h.2.2.1.symm.trans htor.2)
  · rw [skDecrypt_eq_none_iff]
    intro h
    exact h.2.2.2 rfl
  · rw [skDecrypt_eq_none_iff]
    intro h
    exact Bool.noConfusion (h.2.2.1.symm.trans hsh.2)
  · rw [skDecrypt_eq_none_iff]
    intro h
    exact Bool.noConfusion (h.1.symm.trans htor0)
  · rw [skDecrypt_eq_none_iff]
    intro h
    exact h.2.1 rfl
  · have hex := skExtract_eq_encode cofactor2PairingFamily.toPairingGroupFamily ⟨d, 1, 1⟩ 1
      Nat.zero_lt_one h1lt h1lt h1lt h2ne
    have hpk : (skKeyGenPair cofactor2PairingFamily.toPairingGroupFamily d 1 1).1 =
        { desc := d,
          g₁Word := cofactor2PairingFamily.G₀.encode d
            ((1 : ZMod d.val) • cofactor2PairingFamily.G₀.generator d),
          pkWord := cofactor2PairingFamily.G₁.encode d
            ((1 : ZMod d.val) • cofactor2PairingFamily.G₁.generator d) } := by
      unfold skKeyGenPair
      rw [cofactor2PairingFamily.G₀.smul_encode, cofactor2PairingFamily.G₁.smul_encode]
      simp only [Nat.cast_one]
    have hdec := skDecrypt_skEncryptWord cofactor2PairingFamily d h1ne (1 : ZMod d.val)
      (idTag := 1) (rNat := 1) h1lt Nat.zero_lt_one h1lt m (by simpa using h11ne)
    simp only [Nat.cast_one] at hex hdec
    dsimp only
    rw [hex, Option.bind_some, hpk]
    exact hdec

/-- Cofactor-2 regression (encrypt): on `cofactor2PairingFamily`, `skEncryptWord` rejects torsion
`pk.g₁Word = cofactor2TorsionWord d`, identity `pk.g₁Word = 0`, torsion `pk.pkWord`, and shifted
non-subgroup `pk.pkWord = cofactor2ShiftedWord d s`. -/
example (d : Cofactor2OddPrime)
    (pkWord mWord : List Bool) (s : ZMod d.val) (idTag rNat : ℕ) :
    let pkTorsionG1 : PublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2TorsionWord d, pkWord⟩
    let pkZeroG1 : PublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2PairingFamily.G₀.encode d (0 : ZMod d.val), pkWord⟩
    let pkTorsionPK : PublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2PairingFamily.G₀.encode d (1 : ZMod d.val), cofactor2TorsionWord d⟩
    let pkShiftedPK : PublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2PairingFamily.G₀.encode d (1 : ZMod d.val), cofactor2ShiftedWord d s⟩
    skEncryptWord cofactor2PairingFamily pkTorsionG1 idTag rNat mWord = none ∧
      skEncryptWord cofactor2PairingFamily pkZeroG1 idTag rNat mWord = none ∧
      skEncryptWord cofactor2PairingFamily pkTorsionPK idTag rNat mWord = none ∧
      skEncryptWord cofactor2PairingFamily pkShiftedPK idTag rNat mWord = none := by
  have htor := cofactor2TorsionWord_spec d
  have htor0 : cofactor2PairingFamily.isElem₀ (d, cofactor2TorsionWord d) = false := htor.2
  have hsh := cofactor2ShiftedWord_spec d s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [skEncryptWord_eq_none_iff]
    intro h
    exact Bool.noConfusion (h.1.symm.trans htor0)
  · rw [skEncryptWord_eq_none_iff]
    intro h
    exact h.2.1 rfl
  · rw [skEncryptWord_eq_none_iff]
    intro h
    exact Bool.noConfusion (h.2.2.1.symm.trans htor.2)
  · rw [skEncryptWord_eq_none_iff]
    intro h
    exact Bool.noConfusion (h.2.2.1.symm.trans hsh.2)

/-- Universal non-canonical `idTag` and degenerate-key regression across every
`BiDecodablePairingGroupFamily`: `idTag + k * q` (`k ≥ 1`) is rejected by both `skExtract` and
`skEncryptWord`, zero-key extraction at `(sNat = 0, idTag = 0)` and `βNat = 0` is rejected, and
`rNat = 0` encryption is rejected. -/
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (βNat sNat idTag k rNat : ℕ)
    (hk : 1 ≤ k) (mWord : List Bool) :
    let q := P.G₀.order d
    let pair := skKeyGenPair P.toPairingGroupFamily d βNat sNat
    idTag + k * q ≠ idTag ∧
      skExtract P.toPairingGroupFamily pair.2 (idTag + k * q) = none ∧
      skEncryptWord P pair.1 (idTag + k * q) rNat mWord = none ∧
      skExtract P.toPairingGroupFamily ⟨d, βNat, 0⟩ 0 = none ∧
      skEncryptWord P (skKeyGenPair P.toPairingGroupFamily d βNat 0).1 0 rNat mWord = none ∧
      skExtract P.toPairingGroupFamily ⟨d, 0, sNat⟩ idTag = none ∧
      skEncryptWord P pair.1 idTag 0 mWord = none := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hge : P.G₀.order d ≤ idTag + k * P.G₀.order d := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [skExtract_eq_none_iff]
    intro h
    exact Nat.not_lt_of_ge hge h.2.2.2.1
  · rw [skEncryptWord_eq_none_iff]
    intro h
    exact Nat.not_lt_of_ge hge h.2.2.2.1
  · rw [skExtract_eq_none_iff]
    intro h
    exact h.2.2.2.2 (by simp)
  · rw [skEncryptWord_eq_none_iff]
    intro h
    apply h.2.2.2.2.2.2
    simp only [skKeyGenPair, P.G₁.smul_encode, P.G₁.add_encode, Nat.cast_zero, zero_smul,
      add_zero]
    rfl
  · rw [skExtract_eq_none_iff]
    intro h
    exact Nat.lt_irrefl 0 h.1
  · rw [skEncryptWord_eq_none_iff]
    intro h
    exact Nat.lt_irrefl 0 h.2.2.2.2.1

/-- Non-trivial input-reading `SelectiveIBEAdversaryOf ℕ Bool` witness querying channel `false`
in both `choose` and `guess`. -/
private def inputReadingSelectiveAdv : SelectiveIBEAdversaryOf ℕ Bool where
  target n := pure (true :: encUnary n, false :: encUnary n)
  choose _ st₀ mpk := do
    let reply ← List.take 16 <$> ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, st₀)
    return { msg₀ := mpk.length, msg₁ := mpk.length + reply.length + 1, state := reply }
  guess _ st₁ ct := do
    let reply ← List.take 16 <$> ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, ct)
    return decide (reply = st₁)

/-- `inputReadingSelectiveAdv` satisfies `SelectiveIBEAdversaryOf.IsPPT encNat`, and its
`QDBDHI` reduction `qdbdhiAdversary` is uniform strict-PPT. -/
example : inputReadingSelectiveAdv.IsPPT encNat ∧
    ∀ (P : PairingGroupFamily) (bit : Bool),
      (qdbdhiAdversary P (fun n => n + 1) bit inputReadingSelectiveAdv).IsPPT := by
  have hA : inputReadingSelectiveAdv.IsPPT encNat := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [inputReadingSelectiveAdv]
      have _ : ComputableInPolyTime (fun n : ℕ => encUnary n) encUnary encBits :=
        ComputableInPolyTime.of_eq fun _ => rfl
      realize_ppt
    · dsimp only [inputReadingSelectiveAdv]
      realize_ppt
    · dsimp only [inputReadingSelectiveAdv, Encryption.encGuessInput]
      realize_ppt
  exact ⟨hA, fun P bit =>
    isPPT_qdbdhiAdversary P (fun n => n + 1) (by realize_ppt) bit inputReadingSelectiveAdv hA⟩

end CslibFrontierTests.Crypto.SakaiKasaharaIBE

end

/-!
## Passive SOK key-exchange step: nonvacuity check

Concrete nonvacuity check for `CslibFrontier.Crypto.Computational.Pairing.SOK`:

* **Fixed-group `EavSecureForTarget` nonvacuity:** derives
  `not_sokKeyExchange_eavSecure_const` by reusing
  `CslibFrontierTests.Crypto.BLSSignature.not_decisionBDH_const` through the PPT inverse of
  `sokEavToDBDH`.
-/

namespace CslibFrontierTests.Crypto.SakaiOhgishiKasahara

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PairingGroupFamily
open Cslib.Crypto.KeyExchange
open Turing.MultiTapeTM

/-! ### Fixed-group passive eavesdropper nonvacuity via `BLSSignature.not_decisionBDH_const` -/

open scoped KeyExchange in
/-- On a constant group `d`, passive security of `sokKeyExchange` fails by reduction from
`BLSSignature.not_decisionBDH_const` through the PPT inverse of `sokEavToDBDH`. -/
theorem not_sokKeyExchange_eavSecure_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ (P.sokKeyExchange fun _ => PMF.pure d).EavSecureForTarget
        P.encSOKTranscript P.encSOKKey fun _ => P.sokIdealKey := by
  intro hsec
  refine BLSSignature.not_decisionBDH_const P d fun D hD => ?_
  have hEq : P.sokEavToDBDH (P.dbdhToSOKEav D) = D := rfl
  simpa only [realGame_sokKeyExchange, idealGame_sokKeyExchange, hEq] using
    hsec (P.dbdhToSOKEav D) (P.isPPT_dbdhToSOKEav hD)

end CslibFrontierTests.Crypto.SakaiOhgishiKasahara

section SakaiOhgishiKasaharaConcrete

open Cslib Cslib.Crypto Cslib.Crypto.PairingGroupFamily Cslib.Probability
  Cslib.Probability.ControlTime CslibFrontierTests.Crypto
open scoped NNReal ENNReal

example (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {εDBDH : ℕ → ControlProfile → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin (P.dbdhRealGame setup) (P.dbdhRandomGame setup)
      (WithinDBDHControl P) εDBDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εDBDH n B) :
    (P.sokKeyExchangeProb setup).EavSecureForTarget P.encSOKTranscript P.encSOKKey
      fun _ => P.sokIdealKey := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htr⟩ := P.sokKeyExchangeProb_controlWithin_of_dbdh
  refine eavSecure_of_withinSOKEavControl (htr hDBDH) fun B hB => ?_
  exact (hneg _ (polynomiallyBounded_prepareSteps hB)).add (negligible_const_div_two_pow 6)

example :
    ∃ B₀ : ControlProfile, PolynomiallyBounded B₀.profile ∧
      (∀ n, Pairing.primePairing.WithinSOKEavControl n B₀ Pairing.primePairing.sokZeroKeyTester) ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0}, ε 6 B₀ ≤ 1 / 30 →
        ¬ Game.IndistinguishableWithin
          (Pairing.primePairing.sokKeyExchangeProb (fun _ => PMF.pure Pairing.d7)).realGame
          ((Pairing.primePairing.sokKeyExchangeProb (fun _ => PMF.pure Pairing.d7)).idealGame
            fun _ => Pairing.primePairing.sokIdealKey)
          (WithinSOKEavControl Pairing.primePairing) ε := by
  obtain ⟨B₀, hB₀, hw⟩ := Pairing.primePairing.exists_withinSOKEavControl_sokZeroKeyTester
  refine ⟨B₀, hB₀, hw, fun {ε} hε => ?_⟩
  refine Pairing.primePairing.not_sokKeyExchangeProb_controlWithin_lt
    (fun _ => PMF.pure Pairing.d7) (hw 6) ?_
  have hsum :
      (∑' d', (PMF.pure Pairing.d7) d' * (Pairing.primePairing.G₀.order d' : ℝ≥0∞)⁻¹).toNNReal =
        (7 : ℝ≥0)⁻¹ := by
    rw [tsum_eq_single Pairing.d7 fun _ hx => by
      simp only [PMF.pure_apply, hx, ↓reduceIte, zero_mul]]
    simp only [PMF.pure_apply, ↓reduceIte, one_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
    rfl
  rw [hsum]
  have hnum : 2 * (1 / 30 : ℝ≥0) + 4 / 2 ^ 6 < (7 : ℝ≥0)⁻¹ := by norm_num
  exact lt_of_le_of_lt
    (add_le_add (mul_le_mul_of_nonneg_left hε zero_le_two) le_rfl) hnum

end SakaiOhgishiKasaharaConcrete

/-!
## Static Diffie–Hellman and ElGamal key recovery: checked instances and probes

Concrete checks for `CslibFrontier/Crypto/Computational/DiffieHellman/Static.lean` under module
encapsulation:

* In any `ZMod q`-module `G`, every 0-query static-DH adversary wins `sdhExperiment` with
  probability `1 / q` (`sdhAdvantage_of_isQueryBounded_zero`).
* In `ZMod 5` with generator `1`, the 1-query SDH adversary `queryOneSDH 5` wins with probability
  `1`, and `sdhToElGamalKeyRecovery` turns it into a 1-query ElGamal key-recovery adversary with
  advantage `1` whose queries all have second component `0`; `dlToSDH` and
  `elGamalKeyRecoveryToSDH` preserve advantages and query budgets on concrete instances.
* Probe 1 shows that negating the first ciphertext component (`(-v, 0)` for `(1 / v, 1)`) is
  essential: querying `(v, 0)` instead returns a different reply from `sdhOracle` at `α = 1, v = 1`
  and drops the advantage of `queryOneSDH 5` from `1` to `1 / 5`.
* Probe 2 shows that the `+ 1` query in `isQueryBounded_elGamalKeyRecoveryToSDH` (`Q + 1`) is
  needed because `ElGamalKeyRecoveryAdversary` receives the public key `α • g` whereas
  `SDHAdversary` receives no initial group element: `zeroQueryKeyRecovery` makes `0` decryption
  queries and wins with probability `1` (and `elGamalKeyRecoveryToSDH 1` turns it into a 1-query
  SDH adversary with advantage `1`), whereas every 0-query SDH adversary in `ZMod 5` wins with
  probability `1 / 5 ≠ 1`.
-/
namespace CslibFrontierTests.Crypto.StaticDH

open Cslib Cslib.Probability Cslib.Crypto
open scoped NNReal ENNReal

section General

variable {G : Type} [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G]

/-- Every 0-query SDH adversary in a `ZMod q`-module wins with probability `1 / q`. -/
private theorem sdhAdvantage_of_isQueryBounded_zero (A : SDHAdversary G q)
    (h : A.IsQueryBounded 0) :
    sdhAdvantage q A = (q : ℝ≥0)⁻¹ := by
  classical
  have hno : A.QueriesSatisfy fun _ => False :=
    OracleComp.IsCostBounded.of_le h fun r => by cases r <;> simp
  have hrun (α : ZMod q) : ProbComp.eval (A.run (sdhOracle q α)) =
      ProbComp.eval (A.run (sdhOracle q 0)) :=
    hno.eval_run_congr fun _ hq => hq.elim
  simp only [sdhAdvantage, Experiment.succProbability, sdhExperiment, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, hrun]
  rw [Game.succProbability, PMF.bind_comm, PMF.bind_apply]
  simp only [PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast]

end General

/-! ### Concrete checks in `ZMod 5` with generator `1` -/

/-- The 1-query SDH adversary in `ZMod q` that queries `1` and returns the reply `α • 1 = α`. -/
private def queryOneSDH (q : ℕ) : SDHAdversary (ZMod q) q :=
  ProbOracleComp.query (spec := SDHSpec (ZMod q)) 1

private theorem isQueryBounded_queryOneSDH (q : ℕ) : (queryOneSDH q).IsQueryBounded 1 :=
  ProbOracleComp.IsQueryBounded.query 1

private theorem sdhAdvantage_queryOneSDH (q : ℕ) [NeZero q] :
    sdhAdvantage q (queryOneSDH q) = 1 := by
  simp only [sdhAdvantage, Experiment.succProbability, sdhExperiment, queryOneSDH,
    ProbOracleComp.run_query, sdhOracle, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    smul_eq_mul, mul_one, decide_true, PMF.bind_const]
  simp [Game.succProbability]

-- In `ZMod 5` with generator `1`, `sdhToElGamalKeyRecovery (queryOneSDH 5)` recovers the secret
-- key with probability `1` using `1` decryption query, and its converse `elGamalKeyRecoveryToSDH`
-- has SDH advantage `1` with budget `2 = 1 + 1`.
example :
    elGamalKeyRecoveryAdvantage 5 (1 : ZMod 5) (sdhToElGamalKeyRecovery (queryOneSDH 5)) = 1 ∧
      sdhAdvantage 5
        (elGamalKeyRecoveryToSDH (1 : ZMod 5) (sdhToElGamalKeyRecovery (queryOneSDH 5))) = 1 ∧
      (elGamalKeyRecoveryToSDH (1 : ZMod 5)
        (sdhToElGamalKeyRecovery (queryOneSDH 5))).IsQueryBounded 2 ∧
      ∀ u : ZMod 5, (sdhToElGamalKeyRecovery (queryOneSDH 5) u).IsQueryBounded 1 ∧
        (sdhToElGamalKeyRecovery (queryOneSDH 5) u).QueriesSatisfy (fun ct => ct.2 = 0) :=
  ⟨by rw [elGamalKeyRecoveryAdvantage_sdhToElGamalKeyRecovery, sdhAdvantage_queryOneSDH],
    by rw [sdhAdvantage_elGamalKeyRecoveryToSDH,
        elGamalKeyRecoveryAdvantage_sdhToElGamalKeyRecovery, sdhAdvantage_queryOneSDH],
    isQueryBounded_elGamalKeyRecoveryToSDH (1 : ZMod 5)
      (isQueryBounded_sdhToElGamalKeyRecovery (isQueryBounded_queryOneSDH 5)),
    fun u => ⟨isQueryBounded_sdhToElGamalKeyRecovery (isQueryBounded_queryOneSDH 5) u,
      queriesSatisfy_sdhToElGamalKeyRecovery (queryOneSDH 5) u⟩⟩

-- In `ZMod 5`, `dlToSDH 1 pure` wins `sdhExperiment` with probability `1` and makes `1` query.
example :
    sdhAdvantage 5 (dlToSDH (1 : ZMod 5) pure) = 1 ∧
      (dlToSDH (1 : ZMod 5) pure).IsQueryBounded 1 ∧
      (dlToSDH (1 : ZMod 5) pure).QueriesSatisfy (· = (1 : ZMod 5)) := by
  refine ⟨?_, isQueryBounded_dlToSDH 1 pure, queriesSatisfy_dlToSDH 1 pure⟩
  simp only [sdhAdvantage_dlToSDH, dlAdvantage, Experiment.succProbability, dlExperiment,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, smul_eq_mul, mul_one, decide_true,
    PMF.bind_const]
  simp [Game.succProbability]

/-! ### Probes for algebraic choice and query budget -/

-- Probe 1: negating the first ciphertext component (`(-v, 0)` for `(1 / v, 1)`) is essential.
-- Without negation, querying `(v, 0)` returns `-(α • v)` instead of `α • v` (`α = 1, v = 1`),
-- and a reduction querying `(v, 0)` on `queryOneSDH 5` wins only when `-α = α` (`α = 0`), with
-- probability `1 / 5` instead of `1`.
example :
    ProbComp.eval (elGamalDecryptOracle 5 (1 : ZMod 5) ((1 : ZMod 5), (0 : ZMod 5))) ≠
      ProbComp.eval (sdhOracle 5 (1 : ZMod 5) (1 : ZMod 5)) := by
  intro h
  have h1 := congrArg (fun p => p (1 : ZMod 5)) h
  have hne : (1 : ZMod 5) ≠ -1 := by decide
  simp [elGamalDecryptOracle, sdhOracle, hne] at h1

/-- A faulty key-recovery reduction that queries `(v, 0)` without negating `v`. -/
private def unnegatedReduction {q : ℕ} {G : Type} [AddCommGroup G] (A : SDHAdversary G q) :
    ElGamalKeyRecoveryAdversary G q :=
  fun _ => ProbOracleComp.simulate (fun v => ProbOracleComp.query (v, 0)) A

example :
    elGamalKeyRecoveryAdvantage 5 (1 : ZMod 5) (unnegatedReduction (queryOneSDH 5)) = 1 / 5 := by
  have hiff (α : ZMod 5) : (-α = α) ↔ (0 : ZMod 5) = α := by decide +revert
  simp only [elGamalKeyRecoveryAdvantage, Experiment.succProbability, elGamalKeyRecoveryExperiment,
    unnegatedReduction, queryOneSDH, ProbOracleComp.run_simulate, ProbOracleComp.run_query,
    elGamalDecryptOracle, zero_sub, smul_eq_mul, mul_one,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind, hiff]
  rw [Game.succProbability, PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div, Nat.cast_ofNat]

-- Probe 2: the extra query in `isQueryBounded_elGamalKeyRecoveryToSDH` (`Q + 1`) is needed
-- because `ElGamalKeyRecoveryAdversary` receives the public key `u = α • g` as input whereas
-- `SDHAdversary` receives no input: in `ZMod 5`, `zeroQueryKeyRecovery` makes `0` decryption
-- queries and wins with probability `1` (and `elGamalKeyRecoveryToSDH 1` turns it into a 1-query
-- SDH adversary with advantage `1`), whereas every 0-query SDH adversary in `ZMod 5` has
-- advantage `1 / 5 ≠ 1`.
private def zeroQueryKeyRecovery : ElGamalKeyRecoveryAdversary (ZMod 5) 5 :=
  fun u => pure u

example :
    (∀ u : ZMod 5, (zeroQueryKeyRecovery u).IsQueryBounded 0) ∧
      elGamalKeyRecoveryAdvantage 5 (1 : ZMod 5) zeroQueryKeyRecovery = 1 ∧
      (elGamalKeyRecoveryToSDH (1 : ZMod 5) zeroQueryKeyRecovery).IsQueryBounded 1 ∧
      sdhAdvantage 5 (elGamalKeyRecoveryToSDH (1 : ZMod 5) zeroQueryKeyRecovery) = 1 ∧
      ∀ A : SDHAdversary (ZMod 5) 5, A.IsQueryBounded 0 →
        sdhAdvantage 5 A = 1 / 5 ∧ sdhAdvantage 5 A ≠ 1 := by
  have hwin : elGamalKeyRecoveryAdvantage 5 (1 : ZMod 5) zeroQueryKeyRecovery = 1 := by
    simp only [elGamalKeyRecoveryAdvantage, Experiment.succProbability,
      elGamalKeyRecoveryExperiment, zeroQueryKeyRecovery, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, smul_eq_mul, mul_one, decide_true,
      PMF.bind_const]
    simp [Game.succProbability]
  refine ⟨fun u => OracleComp.IsCostBounded.pure u 0, hwin,
    isQueryBounded_elGamalKeyRecoveryToSDH (1 : ZMod 5)
      (fun u => OracleComp.IsCostBounded.pure u 0),
    by rw [sdhAdvantage_elGamalKeyRecoveryToSDH, hwin],
    fun A hA => ?_⟩
  have hAeq : sdhAdvantage 5 A = 1 / 5 := by
    rw [sdhAdvantage_of_isQueryBounded_zero 5 A hA, one_div, Nat.cast_ofNat]
  refine ⟨hAeq, ?_⟩
  rw [hAeq]
  norm_num

/-- External `module` clients can unfold all three explicit static-DH / ElGamal key-recovery
reductions in `DiffieHellman/Static.lean` by definitional equality. -/
example {G : Type} [AddCommGroup G] {q : ℕ} (g : G) (A : G → ProbComp (ZMod q))
    (S : SDHAdversary G q) (B : ElGamalKeyRecoveryAdversary G q) (u : G) :
    (dlToSDH g A =
        (do
          let v ← ProbOracleComp.query (spec := SDHSpec G) g
          ProbOracleComp.sample (A v))) ∧
      (sdhToElGamalKeyRecovery S u =
        ProbOracleComp.simulate (fun v => ProbOracleComp.query (-v, 0)) S) ∧
      (elGamalKeyRecoveryToSDH g B =
        (do
          let v ← ProbOracleComp.query (spec := SDHSpec G) g
          ProbOracleComp.simulate
            (fun ct : G × G => do
              let w ← ProbOracleComp.query (spec := SDHSpec G) ct.1
              return ct.2 - w)
            (B v))) :=
  ⟨rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.StaticDH

/-!
## Tests for Fixed-Group Algebraic Core of Zheng Signcryption (SDSS1 and SDSS2)

Executable `decide` checks, two-fork key extraction, and negative/forgery boundary witnesses for
`Cslib.Crypto.Protocols.Signcryption`:

1. **Completeness and `DecidableEq (Ciphertext _ _)` over `ZMod 7`:** `signcrypt1`/`unsigncrypt1`
   (`ct1Sample = ⟨0, 0, 4⟩`, `m = 4`) and `signcrypt2`/`unsigncrypt2` (`ct2Sample = ⟨1, 1, 3⟩`
   with `r = 1 ≠ 0`, `m = 5`) roundtrip concretely while distinguishing distinct ciphertexts.
2. **Two-fork sender extraction over `ZMod 7`:** equal recovered keys on distinct transcripts
   extract `xA = 3` (`3 • 2 = 6`) via `extractSK1` (`(0, 4)`, `(1, 3)`) and `extractSK2`
   (`(1, 3)`, `(3, 4)`).
3. **Negative and forgery boundaries:** zero-denominator collapses (`m = 1` for `SDSS1`, `m = 6` for
   `SDSS2`), keyless `c.s = 0` forgery `⟨4 + kdf7 0, hash7 0 4, 0⟩` rejection on both
   `unsigncrypt1` and `unsigncrypt2`, `yA`-independent `c.r = 0` rejection on `unsigncrypt2`,
   wrong-sender (`yA' = 2 • 2 ≠ 3 • 2`) and wrong-recipient (`xB' = 2 ≠ 5`) rejection, tampered
   `ct`/`r`/`s` rejection, and `g = 0` key degeneracy.
-/

namespace CslibFrontierTests.Crypto.Signcryption

open Cslib.Crypto.Protocols.Signcryption

section

/-- Toy hash function `H7 K m = 2 * K + m + 1` over `ZMod 7`. -/
def hash7 (K m : ZMod 7) : ZMod 7 :=
  2 * K + m + 1

/-- Toy KDF `kdf7 K = 3 * K` over `ZMod 7`. -/
def kdf7 (K : ZMod 7) : ZMod 7 :=
  3 * K

/-- Sample `SDSS1` ciphertext over `ZMod 7` (`g = 2`, `xA = 3`, `xB = 5`, `k = 5`, `m = 4`). -/
def ct1Sample : Ciphertext (ZMod 7) 7 :=
  signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 4

/-- Sample `SDSS2` ciphertext over `ZMod 7` (`g = 2`, `xA = 3`, `xB = 5`, `k = 5`, `m = 5`,
with nonzero commitment `r = 1`). -/
def ct2Sample : Ciphertext (ZMod 7) 7 :=
  signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 5

/-- `SDSS1` and `SDSS2` concrete completeness, recovered key checks, and `Ciphertext`
`DecidableEq` checks over `ZMod 7`. -/
theorem sdss_completeness_and_decidable_eq :
    recoverKey1 (2 : ZMod 7) (3 • 2) 5 ct1Sample.r ct1Sample.s = (1 : ZMod 7) ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ct1Sample = some 4 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5 ct2Sample.r ct2Sample.s = (1 : ZMod 7) ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ct2Sample = some 5 ∧
      (ct1Sample = ⟨0, 0, 4⟩) ∧
      (ct2Sample = ⟨1, 1, 3⟩) ∧
      (ct1Sample ≠ ⟨0, 0, 5⟩) := by
  decide +kernel

/-- Two-fork extraction recovers `xA = 3` (`3 • 2 = 6`) for both `SDSS1` and `SDSS2` over
`ZMod 7`. -/
theorem two_fork_sender_extraction :
    recoverKey1 (q := 7) (2 : ZMod 7) (3 • 2) 5 0 4 =
        recoverKey1 (q := 7) (2 : ZMod 7) (3 • 2) 5 1 3 ∧
      extractSK1 (q := 7) 0 4 1 3 = 3 ∧
      extractSK1 (q := 7) 0 4 1 3 • (2 : ZMod 7) = 3 • 2 ∧
      recoverKey2 (q := 7) (2 : ZMod 7) (3 • 2) 5 1 3 =
        recoverKey2 (q := 7) (2 : ZMod 7) (3 • 2) 5 3 4 ∧
      extractSK2 (q := 7) 1 3 3 4 = 3 ∧
      extractSK2 (q := 7) 1 3 3 4 • (2 : ZMod 7) = 3 • 2 := by
  decide +kernel

/-- Sharp negative boundaries: zero-denominator collapses (`m = 1` for `SDSS1`, `m = 6` for
`SDSS2`), `c.s = 0` keyless forgery rejection on both schemes, `c.r = 0` rejection on `SDSS2`,
wrong-sender (`yA' = 2 • 2`) and wrong-recipient (`xB' = 2`) rejection, tampered `ct`/`r`/`s`,
and `g = 0` degeneracy. -/
theorem negative_boundaries :
    (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).s = 0 ∧
      recoverKey1 (2 : ZMod 7) (3 • 2) 5
          (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).r
          (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).s = 0 ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1) = none ∧
      (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).s = 0 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5
          (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).r
          (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).s = 0 ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6) = none ∧
      recoverKey1 (2 : ZMod 7) (3 • 2) 5 (hash7 0 4) 0 = 0 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5 (hash7 0 4) 0 = 0 ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨4 + kdf7 0, hash7 0 4, 0⟩ = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ⟨4 + kdf7 0, hash7 0 4, 0⟩ = none ∧
      recoverKey2 (q := 7) (2 : ZMod 7) (3 • 2) 5 0 1 = 5 • 2 ∧
      hash7 (5 • (2 : ZMod 7)) 0 = 0 ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ⟨0 + kdf7 (5 • (2 : ZMod 7)), 0, 1⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (2 • 2) 5 ct1Sample = none ∧
      unsigncrypt2 hash7 kdf7 2 (2 • 2) 5 ct2Sample = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 2 ct1Sample = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 2 ct2Sample = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct + 1, ct1Sample.r, ct1Sample.s⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct, ct1Sample.r + 1, ct1Sample.s⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct, ct1Sample.r, ct1Sample.s + 1⟩ = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ⟨ct2Sample.ct + 1, ct2Sample.r, ct2Sample.s⟩ = none ∧
      recoverKey1 (0 : ZMod 7) (3 • 0) 5 ct1Sample.r ct1Sample.s = 0 ∧
      recoverKey2 (0 : ZMod 7) (3 • 0) 5 ct2Sample.r ct2Sample.s = 0 := by
  decide +kernel

/-- Concrete word-level two-fork extractor evaluations over `primeFields`: `ZMod 7` recovers
`encNat 3` on both `SDSS1` (`⟨0, 4, 1, 3⟩`) and `SDSS2` (`⟨1, 3, 3, 4⟩`), while at `q = 2`
degenerate equal-denominator transcripts return `encNat 0` (matching `ZMod.inv_zero`). -/
example :
    let d7 : CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields.Desc := ⟨7, by decide⟩
    let d2 : CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields.Desc := ⟨2, by decide⟩
    sdss1ExtractDLAdversaryWord CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
        (fun _ _ => pure ⟨0, 4, 1, 3⟩) 0 (d7, []) = pure (Turing.MultiTapeTM.encNat 3) ∧
      sdss2ExtractDLAdversaryWord CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
        (fun _ _ => pure ⟨1, 3, 3, 4⟩) 0 (d7, []) = pure (Turing.MultiTapeTM.encNat 3) ∧
      sdss1ExtractDLAdversaryWord CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
        (fun _ _ => pure ⟨0, 1, 1, 1⟩) 0 (d2, []) = pure (Turing.MultiTapeTM.encNat 0) ∧
      sdss2ExtractDLAdversaryWord CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
        (fun _ _ => pure ⟨1, 1, 1, 1⟩) 0 (d2, []) = pure (Turing.MultiTapeTM.encNat 0) := by
  simp only [sdss1ExtractDLAdversaryWord, sdss2ExtractDLAdversaryWord, sdss1ExtractDLAdversary,
    sdss2ExtractDLAdversary, ForkTranscriptWord.toForkTranscript, extractSK1, extractSK2,
    map_pure, pure_bind]
  refine ⟨congrArg (fun k => pure (Turing.MultiTapeTM.encNat k)) (by decide +kernel),
    congrArg (fun k => pure (Turing.MultiTapeTM.encNat k)) (by decide +kernel),
    congrArg (fun k => pure (Turing.MultiTapeTM.encNat k)) (by decide +kernel),
    congrArg (fun k => pure (Turing.MultiTapeTM.encNat k)) (by decide +kernel)⟩

end

end CslibFrontierTests.Crypto.Signcryption

/-!
## Tests for Word-Level Zheng Signcryption (`SDSS1` / `SDSS2`) and One-Time ROM IND-CPA

Exercises `CslibFrontier.Crypto.Computational.Signcryption.Scheme` and
`CslibFrontier.Crypto.Computational.Signcryption.Security` through ordinary `import`:

1. **Concrete `d23` word-level `SDSS1`/`SDSS2` completeness and rejection boundaries:** positive
   round-trips via `run_unsigncryptOracle_eq` and `run_unsigncryptOracle_signcryptOracleProb`, plus
   negative rejection checks via `run_unsigncryptOracle_reject`, `run_signcryptOracleProb_reject`,
   and `signcryptWithCoinsDet_eq_none_iff` (identity keys `F.encode d 0`, zero/multiple-of-`q`
   secret keys and nonces, vanishing `signcryptDen`, `c.s = 0`, `SDSS2` `c.r = 0`, out-of-subgroup
   `yAWord`, mismatched ciphertext length, and non-canonical malleated scalars `r + 11` / `s + 11`
   congruent modulo `q = 11`), together with universal regression checks across every
   `DecodablePrimeOrderGroupFamily` and both variants.
2. **Certified one-time ROM adversary (`toySigncryptAdversary`):** bounded `.kdf`/`.hash` queries
   with uniform strict-PPT certificate `isPPT_toySigncryptAdversary`.
3. **Zero-key neutralization and universal constant-setup refutation:** `signcryptZeroKeyAdversary`
   has exact advantage `0` (`advantage_signcryptROMGame_zeroKey_eq_zero`), while
   `signcryptUnitNonceAdversary` refutes `SigncryptROMOneTimeINDCPA` on `fun _ => PMF.pure d23`
   with `msgLen _ := 1` (`not_signcryptROMOneTimeINDCPA_constSetup`).
-/
namespace CslibFrontierTests.Crypto.SigncryptionSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Signcryption Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- The Schnorr subgroup of order `11` in `(ZMod 23)ˣ`, generated by `2`. -/
private def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Toy `4`-bit KDF on `d23`: takes the first 4 bits of the canonical element encoding. -/
private def toyKDF4 (x : schnorrDecodableGroups.Carrier d23) : BitString 4 :=
  BitString.ofList 4 (schnorrDecodableGroups.encode d23 x)

/-- Toy hash function on `d23` returning `1 : ZMod (order d23)`. -/
private def toyH1 (_p : schnorrDecodableGroups.Carrier d23 × List Bool) :
    ZMod (schnorrDecodableGroups.order d23) :=
  1

private theorem d23_word_boundaries (m4 : BitString 4) :
    let g := schnorrDecodableGroups.generator d23
    let yA := ((3 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) • g
    let yB := ((5 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) • g
    let oracle : SigncryptOp × List Bool → ProbComp (List Bool) :=
      fun req => (pure (signcryptROAnswer schnorrDecodableGroups d23 toyKDF4 toyH1 req) :
        ProbComp (List Bool))
    let H := fun K (u : BitString 4) => toyH1 (K, List.ofFn u)
    let raw1 := Protocols.Signcryption.signcrypt1 H toyKDF4 yB
      ((3 : ℕ) : ZMod (schnorrDecodableGroups.order d23))
      ((4 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) m4
    let raw2 := Protocols.Signcryption.signcrypt2 H toyKDF4 yB
      ((3 : ℕ) : ZMod (schnorrDecodableGroups.order d23))
      ((4 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) m4
    let ct1 : SigncryptCiphertext := { ct := List.ofFn raw1.ct, r := raw1.r.val, s := raw1.s.val }
    let ct2 : SigncryptCiphertext := { ct := List.ofFn raw2.ct, r := raw2.r.val, s := raw2.s.val }
    let ct1BadR : SigncryptCiphertext := { ct1 with r := ct1.r + 11 }
    let ct1BadS : SigncryptCiphertext := { ct1 with s := ct1.s + 11 }
    (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
        (schnorrDecodableGroups.encode d23 yA) 5 ct1).run oracle = pure (some (List.ofFn m4)) ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
        (schnorrDecodableGroups.encode d23 yA) 5 { ct1 with s := 0 }).run oracle = pure none ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss2 (fun _ => 4) 8 d23
        (schnorrDecodableGroups.encode d23 yA) 5 { ct2 with r := 0 }).run oracle = pure none ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
        (5 : ℕ).bits 5 ct1).run oracle = pure none ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
        (schnorrDecodableGroups.encode d23 yA) 5 { ct1 with ct := [true] }).run oracle =
        pure none ∧
      (ct1BadR ≠ ct1 ∧
        ct1BadR.r % schnorrDecodableGroups.order d23 = ct1.r % schnorrDecodableGroups.order d23 ∧
        (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
          (schnorrDecodableGroups.encode d23 yA) 5 ct1BadR).run oracle = pure none) ∧
      (ct1BadS ≠ ct1 ∧
        ct1BadS.s % schnorrDecodableGroups.order d23 = ct1.s % schnorrDecodableGroups.order d23 ∧
        (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
          (schnorrDecodableGroups.encode d23 yA) 5 ct1BadS).run oracle = pure none) := by
  intro g yA yB oracle H raw1 raw2 ct1 ct2 ct1BadR ct1BadS
  have hord : schnorrDecodableGroups.order d23 = 11 := rfl
  have h4ne : ((4 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by rw [hord]; omega), ZMod.val_zero] at hv
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : NeZero (schnorrDecodableGroups.order d23) :=
      ⟨(schnorrDecodableGroups.prime_order d23).ne_zero⟩
    have hyAne : yA ≠ 0 := by
      intro h0
      have h3 : ((3 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) = 0 :=
        schnorrDecodableGroups.smul_generator_injective d23 (by simpa [yA] using h0)
      have hv := congrArg ZMod.val h3
      rw [ZMod.val_natCast_of_lt (by rw [hord]; omega), ZMod.val_zero] at hv
      omega
    rw [run_unsigncryptOracle_eq schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 toyKDF4 toyH1
      yA hyAne 5 (by rw [hord]; omega) ct1 (by simp [ct1]) (ZMod.val_lt raw1.r)
      (ZMod.val_lt raw1.s)]
    have hprotEq :
        (⟨BitString.ofList 4 ct1.ct,
          ((ct1.r : ℕ) : ZMod (schnorrDecodableGroups.order d23)),
          ((ct1.s : ℕ) : ZMod (schnorrDecodableGroups.order d23))⟩ :
          Protocols.Signcryption.Ciphertext (BitString 4) (schnorrDecodableGroups.order d23)) =
          raw1 := by
      ext1
      · simpa [ct1] using BitString.ofList_ofFn raw1.ct
      · simp [ct1]
      · simp [ct1]
    have hden : H (((4 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) • yB) m4 +
        ((3 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) ≠ 0 := by
      change (1 : ZMod (schnorrDecodableGroups.order d23)) + (3 : ℕ) ≠ 0
      have hsum : (1 : ZMod (schnorrDecodableGroups.order d23)) + (3 : ℕ) = (4 : ℕ) := by
        norm_cast
      rw [hsum]
      exact h4ne
    have hcomp := Protocols.Signcryption.unsigncrypt1_signcrypt1 H toyKDF4
      (schnorrDecodableGroups.generator d23) ((3 : ℕ) : ZMod (schnorrDecodableGroups.order d23))
      ((5 : ℕ) : ZMod (schnorrDecodableGroups.order d23))
      ((4 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) m4 h4ne hden
    rw [hprotEq]
    change (pure (Option.map List.ofFn _) : ProbComp (Option (List Bool))) =
      pure (some (List.ofFn m4))
    rw [hcomp]
    rfl
  · exact run_unsigncryptOracle_reject schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 oracle _
      5 { ct1 with s := 0 } (by simp)
  · exact run_unsigncryptOracle_reject schnorrDecodableGroups .sdss2 (fun _ => 4) 8 d23 oracle _
      5 { ct2 with r := 0 } (by simp)
  · have his : schnorrDecodableGroups.isElem (d23, (5 : ℕ).bits) = false :=
      (schnorrDecodableGroups_isElem _).trans (by decide)
    exact run_unsigncryptOracle_reject schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 oracle _
      5 ct1 (Or.inl his)
  · exact run_unsigncryptOracle_reject schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 oracle _
      5 { ct1 with ct := [true] } (by simp)
  · refine ⟨fun h => ?_, by simp [ct1BadR, hord], ?_⟩
    · have hr := congrArg SigncryptCiphertext.r h
      dsimp only [ct1BadR] at hr
      omega
    · exact run_unsigncryptOracle_reject schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 oracle _
        5 ct1BadR (by simp [ct1BadR, hord])
  · refine ⟨fun h => ?_, by simp [ct1BadS, hord], ?_⟩
    · have hs := congrArg SigncryptCiphertext.s h
      dsimp only [ct1BadS] at hs
      omega
    · exact run_unsigncryptOracle_reject schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 oracle _
        5 ct1BadS (by simp [ct1BadS, hord])

/-- Concrete `d23` zero-key, zero-nonce, zero-denominator rejection checks and positive `SDSS1` /
`SDSS2` round-trip witnesses. -/
theorem d23_zero_key_nonce_and_roundtrip (m4 : BitString 4) :
    let F := schnorrDecodableGroups.toPrimeOrderGroupFamily
    let g := schnorrDecodableGroups.generator d23
    let yA := ((3 : ℕ) : ZMod (F.order d23)) • g
    let yB := ((5 : ℕ) : ZMod (F.order d23)) • g
    let oracle : SigncryptOp × List Bool → ProbComp (List Bool) :=
      fun req => (pure (signcryptROAnswer schnorrDecodableGroups d23 toyKDF4 toyH1 req) :
        ProbComp (List Bool))
    let ctDummy : SigncryptCiphertext := ⟨List.ofFn m4, 1, 1⟩
    (⟨F.encode d23 0, 0⟩ ∉ (ProbComp.eval (signcryptKeyGenProb F 8 d23)).support) ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
        (F.encode d23 0) 5 ctDummy).run oracle = pure none ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss2 (fun _ => 4) 8 d23
        (F.encode d23 0) 5 ctDummy).run oracle = pure none ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
        (F.encode d23 yA) 0 ctDummy).run oracle = pure none ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss2 (fun _ => 4) 8 d23
        (F.encode d23 yA) 11 ctDummy).run oracle = pure none ∧
      (signcryptOracleProb F .sdss1 (fun _ => 4) 8 d23 (F.encode d23 0) 3
        (List.ofFn m4)).run oracle = pure none ∧
      (signcryptOracleProb F .sdss2 (fun _ => 4) 8 d23 (F.encode d23 yB) 0
        (List.ofFn m4)).run oracle = pure none ∧
      signcryptWithCoinsDet F .sdss1 4 d23 3 4 [false, false, false, false] 8 (List.ofFn m4) =
        none ∧
      signcryptWithCoinsDet F .sdss2 4 d23 3 4 [false, false, false, false] 7 (List.ofFn m4) =
        none ∧
      (∀ v c, some c ∈ (ProbComp.eval ((signcryptOracleProb F v (fun _ => 4) 8 d23
          (F.encode d23 yB) 3 (List.ofFn m4)).run oracle)).support →
        0 < c.s ∧ c.s < F.order d23 ∧
          (unsigncryptOracle schnorrDecodableGroups v (fun _ => 4) 8 d23
            (F.encode d23 yA) 5 c).run oracle = pure (some (List.ofFn m4))) := by
  intro F g yA yB oracle ctDummy
  have hord : schnorrDecodableGroups.order d23 = 11 := rfl
  have hdenZero (v : Variant) (r : ℕ)
      (hz : ((signcryptDen F v d23 r 3 : ℕ) : ZMod (F.order d23)) = 0) :
      signcryptDen F v d23 r 3 = 0 := by
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (signcryptDen_lt F v d23 r 3), ZMod.val_zero] at hv
    exact hv
  have hden1 : signcryptDen F .sdss1 d23 8 3 = 0 := hdenZero .sdss1 8 (by
    rw [natCast_signcryptDen]
    change (8 : ZMod 11) + 3 = 0
    decide)
  have hden2 : signcryptDen F .sdss2 d23 7 3 = 0 := hdenZero .sdss2 7 (by
    rw [natCast_signcryptDen]
    change (1 : ZMod 11) + 3 * 7 = 0
    decide)
  refine ⟨fun h0 => (mem_support_signcryptKeyGenProb h0).2.2.2 rfl,
    run_unsigncryptOracle_reject _ .sdss1 _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)),
    run_unsigncryptOracle_reject _ .sdss2 _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)),
    run_unsigncryptOracle_reject _ .sdss1 _ _ _ _ _ _ _ (by simp),
    run_unsigncryptOracle_reject _ .sdss2 _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl (by
      rw [hord])))),
    run_signcryptOracleProb_reject _ .sdss1 _ _ _ _ _ _ _ (Or.inl rfl),
    run_signcryptOracleProb_reject _ .sdss2 _ _ _ _ _ _ _ (Or.inr (by simp)),
    (signcryptWithCoinsDet_eq_none_iff F .sdss1 4 d23 3 4 _ 8 _).mpr (Or.inr (Or.inr hden1)),
    (signcryptWithCoinsDet_eq_none_iff F .sdss2 4 d23 3 4 _ 7 _).mpr (Or.inr (Or.inr hden2)),
    fun v c hc => ?_⟩
  have hs := run_signcryptOracleProb_s_pos F v (fun _ => 4) 8 d23 oracle
    (F.encode d23 yB) (List.ofFn m4) 3 hc
  have hyBne : yB ≠ 0 := fun h0 => by
    have h5 : ((5 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) = 0 :=
      schnorrDecodableGroups.smul_generator_injective d23 (by simpa [yB] using h0)
    have hv := congrArg ZMod.val h5
    rw [ZMod.val_natCast_of_lt (by rw [hord]; omega), ZMod.val_zero] at hv
    omega
  have hc' : some c ∈ (ProbComp.eval ((signcryptOracleProb
      schnorrDecodableGroups.toPrimeOrderGroupFamily v (fun _ => 4) 8 d23
      (schnorrDecodableGroups.encode d23 yB) 3 (List.ofFn m4)).run
      (fun req => (pure (signcryptROAnswer schnorrDecodableGroups d23 toyKDF4 toyH1 req) :
        ProbComp (List Bool))))).support := hc
  have hrNe : c.r ≠ 0 := by
    have heq := run_signcryptOracleProb_eq schnorrDecodableGroups v (fun _ => 4) 8 d23 toyKDF4
      toyH1 yB hyBne 3 (by rw [hord]; omega) (List.ofFn m4) (by simp)
    rw [heq, ProbComp.eval_map, PMF.mem_support_map_iff] at hc'
    rcases hc' with ⟨k, _, hdet⟩
    dsimp only [toyH1] at hdet
    split_ifs at hdet
    cases hdet
    cases v <;> simp [Protocols.Signcryption.signcrypt1, Protocols.Signcryption.signcrypt2]
  have hrt := run_unsigncryptOracle_signcryptOracleProb schnorrDecodableGroups v (fun _ => 4) 8 d23
    toyKDF4 toyH1 3 5 (List.ofFn m4) (by simp) (by simpa only [yB, g, F] using hc') (Or.inr hrNe)
  exact ⟨hs.1, hs.2, hrt⟩

/-- Universal regression check across every `DecodablePrimeOrderGroupFamily` and both variants
(`SDSS1` / `SDSS2`): zero keys, identity public keys, zero nonces, and vanishing denominators are
unconditionally rejected, and every accepted `signcryptOracleProb` output has `0 < c.s < q`. -/
theorem universal_signcryption_zero_key_nonce_rejected
    (F : DecodablePrimeOrderGroupFamily) (v : Variant) (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (oracle : SigncryptOp × List Bool → ProbComp (List Bool))
    (yAWord yBWord m pad : List Bool) (xA xB k r : ℕ) (c : SigncryptCiphertext) :
    (⟨F.encode d 0, 0⟩ ∉
        (ProbComp.eval (signcryptKeyGenProb F.toPrimeOrderGroupFamily n d)).support) ∧
      (unsigncryptOracle F v msgLen n d (F.encode d 0) xB c).run oracle = pure none ∧
      (unsigncryptOracle F v msgLen n d yAWord 0 c).run oracle = pure none ∧
      (signcryptOracleProb F.toPrimeOrderGroupFamily v msgLen n d (F.encode d 0) xA m).run oracle =
        pure none ∧
      (signcryptOracleProb F.toPrimeOrderGroupFamily v msgLen n d yBWord 0 m).run oracle =
        pure none ∧
      (some c ∈ (ProbComp.eval ((signcryptOracleProb F.toPrimeOrderGroupFamily v msgLen n d
          yBWord xA m).run oracle)).support → 0 < c.s ∧ c.s < F.order d) ∧
      (signcryptDen F.toPrimeOrderGroupFamily v d (r % F.order d) xA = 0 →
        signcryptWithCoinsDet F.toPrimeOrderGroupFamily v (msgLen n) d xA k pad r m = none) :=
  ⟨fun h0 => (mem_support_signcryptKeyGenProb h0).2.2.2 rfl,
    run_unsigncryptOracle_reject F v msgLen n d oracle (F.encode d 0) xB c (by simp),
    run_unsigncryptOracle_reject F v msgLen n d oracle yAWord 0 c (by simp),
    run_signcryptOracleProb_reject F.toPrimeOrderGroupFamily v msgLen n d oracle
      (F.encode d 0) m xA (Or.inl rfl),
    run_signcryptOracleProb_reject F.toPrimeOrderGroupFamily v msgLen n d oracle
      yBWord m 0 (Or.inr (by simp)),
    fun hc => run_signcryptOracleProb_s_pos F.toPrimeOrderGroupFamily v msgLen n d oracle
      yBWord m xA hc,
    fun hden => (signcryptWithCoinsDet_eq_none_iff F.toPrimeOrderGroupFamily v (msgLen n) d
      xA k pad r m).mpr (Or.inr (Or.inr hden))⟩

/-- Toy word-level outsider one-time ROM IND-CPA adversary making bounded `.kdf`/`.hash` queries
in `choose` and one bounded `.kdf` query in `guess`. -/
private def toySigncryptAdversary :
    WordSigncryptAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily where
  choose n pks := do
    let k ← List.take 4 <$> ProbOracleComp.query (.kdf, List.take n pks.senderPublicKey)
    let h ← List.take n <$> ProbOracleComp.query (.hash, List.take n pks.receiverPublicKey)
    return ⟨[false, false, false, false], [true, true, true, true], k ++ h⟩
  guess input := do
    let probe ← List.take 4 <$> ProbOracleComp.query (.kdf, List.take 4 input.ciphertext.ct)
    return input.state == probe

private theorem isPPT_toySigncryptChoose :
    IsOraclePPTOn
      (encProd encUnary (encSigncryptPublicKeys schnorrDecodableGroups.toPrimeOrderGroupFamily))
      encSigncryptChoice (fun x => toySigncryptAdversary.choose x.1 x.2) := by
  have hkdf : IsOraclePPTOn (Operation := SigncryptOp)
      (encProd encUnary (encSigncryptPublicKeys schnorrDecodableGroups.toPrimeOrderGroupFamily))
      encBits (fun x => List.take 4 <$>
        ProbOracleComp.query (spec := fun _ : SigncryptOp × List Bool => List Bool)
          (.kdf, List.take x.1 x.2.senderPublicKey)) :=
    IsOraclePPTOn.query_take SigncryptOp.kdf (by polytime) (by polytime)
  have hhash : IsOraclePPTOn (Operation := SigncryptOp)
      (encProd (encProd encUnary
        (encSigncryptPublicKeys schnorrDecodableGroups.toPrimeOrderGroupFamily)) encBits)
      encBits (fun p => List.take p.1.1 <$>
        ProbOracleComp.query (spec := fun _ : SigncryptOp × List Bool => List Bool)
          (.hash, List.take p.1.1 p.1.2.receiverPublicKey)) :=
    IsOraclePPTOn.query_take SigncryptOp.hash (by polytime) (by polytime)
  have hmk : ComputableInPolyTime
      (fun q : ((ℕ × SigncryptPublicKeys schnorrDecodableGroups.toPrimeOrderGroupFamily) ×
        List Bool) × List Bool =>
          (⟨[false, false, false, false], [true, true, true, true],
            q.1.2 ++ q.2⟩ : SigncryptChoice))
      (encProd (encProd (encProd encUnary
        (encSigncryptPublicKeys schnorrDecodableGroups.toPrimeOrderGroupFamily)) encBits) encBits)
      encSigncryptChoice := by
    realize_ppt
  have htail := hhash.map_with
    (f := fun p h => (⟨[false, false, false, false], [true, true, true, true],
      p.2 ++ h⟩ : SigncryptChoice))
    hmk
  exact (hkdf.bind_with
    (second := fun x k =>
      (fun h => (⟨[false, false, false, false], [true, true, true, true],
        k ++ h⟩ : SigncryptChoice)) <$>
        (List.take x.1 <$> ProbOracleComp.query (.hash, List.take x.1 x.2.receiverPublicKey)))
    htail).congr fun _ _ _ _ => by simp [toySigncryptAdversary, bind_pure_comp]

private theorem isPPT_toySigncryptGuess :
    IsOraclePPTOn
      (encSigncryptGuessInput schnorrDecodableGroups.toPrimeOrderGroupFamily)
      encBool toySigncryptAdversary.guess := by
  have hq : IsOraclePPTOn (Operation := SigncryptOp)
      (encSigncryptGuessInput schnorrDecodableGroups.toPrimeOrderGroupFamily) encBits
      (fun input => List.take 4 <$>
        ProbOracleComp.query (spec := fun _ : SigncryptOp × List Bool => List Bool)
          (.kdf, List.take 4 input.ciphertext.ct)) :=
    IsOraclePPTOn.query_take SigncryptOp.kdf (by polytime) (by polytime)
  exact (hq.map_with (f := fun input probe => input.state == probe) (by polytime)).congr
    fun _ _ _ _ => by simp [toySigncryptAdversary, bind_pure_comp]

private theorem isPPT_toySigncryptAdversary : toySigncryptAdversary.IsPPT :=
  ⟨isPPT_toySigncryptChoose, isPPT_toySigncryptGuess⟩

example : WordSigncryptAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily :=
  toySigncryptAdversary

example : toySigncryptAdversary.IsPPT := isPPT_toySigncryptAdversary

example : ¬ SigncryptROMOneTimeINDCPA schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
    (fun _ => PMF.pure d23) (fun _ => 1) :=
  not_signcryptROMOneTimeINDCPA_constSetup schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1 d23
    (ComputableInPolyTime.const 1) (Filter.Eventually.of_forall fun _ => le_rfl).frequently

/-! ### Concrete and finite-control signcryption security checks -/

section ConcreteTests

open Cslib.Probability Cslib.Encoding Turing.MultiTapeTM
open scoped NNReal ENNReal

private def d47 : schnorrDecodableGroups.Desc :=
  ({ modulus := 47
     order := 23
     generatorResidue := 2
     prime_modulus := by decide
     prime_order := by decide
     one_lt_generator := by decide
     generator_lt := by decide
     generator_pow := by decide } : SchnorrGroup.Desc)

-- Non-vacuous concrete `< 1` regimes on `d47` (`q = 23`, `n = 10`) at the exact trivial-solver
-- values `45 / 529` (`wordZeroCDHSolver` at `(1, 2)`) and `990 / 12167` (zero-element DDH at
-- `(0, 1)`), plus positive `unitNonce` gap, ciphertext-reading `0`-query, and accepted `[] = []`
-- `msgLen = 0` checks.
example :
    signcryptConcreteError 1 2 10 (23 : ℝ≥0)⁻¹ (45 / 529) < 1 ∧
      signcryptConcreteError 0 1 10 (23 : ℝ≥0)⁻¹ (990 / 12167 + (23 : ℝ≥0)⁻¹) < 1 ∧
      0 < (23 : ℝ≥0)⁻¹ - 1 / (2 : ℝ≥0) ^ 10 ∧
      Game.advantage
        (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
          (fun _ => PMF.pure d47) (fun _ => 1)
          { choose := fun _ _ => pure ⟨[false], [true], []⟩
            guess := fun inp => pure (inp.ciphertext.ct.headD false) }
          false 10)
        (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
          (fun _ => PMF.pure d47) (fun _ => 1)
          { choose := fun _ _ => pure ⟨[false], [true], []⟩
            guess := fun inp => pure (inp.ciphertext.ct.headD false) }
          true 10) = 0 ∧
      Game.advantage
        (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss2
          (fun _ => PMF.pure d47) (fun _ => 0)
          { choose := fun _ _ => pure ⟨[], [], []⟩
            guess := fun inp => pure (decide (inp.ciphertext.r == 0)) }
          false 10)
        (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss2
          (fun _ => PMF.pure d47) (fun _ => 0)
          { choose := fun _ _ => pure ⟨[], [], []⟩
            guess := fun inp => pure (decide (inp.ciphertext.r == 0)) }
          true 10) = 0 := by
  have hQ₁ : ∀ d ∈ (PMF.pure d47).support, ∀ yA yB : schnorrDecodableGroups.Carrier d,
      (({ choose := fun _ _ => pure ⟨[false], [true], []⟩,
          guess := fun inp => pure (inp.ciphertext.ct.headD false) } :
          WordSigncryptAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily).choose 10
        ⟨d, schnorrDecodableGroups.encode d yA,
          schnorrDecodableGroups.encode d yB⟩).IsQueryBounded 0 :=
    fun _ _ _ _ => .pure _ 0
  have hQ₂ : ∀ d ∈ (PMF.pure d47).support,
      ∀ (yA yB : schnorrDecodableGroups.Carrier d) (sStar rStar : ℕ) (ctStar : List Bool)
        (oracle : SigncryptOp × List Bool →
          StateT (RandomOracle.Cache fun (_ : SigncryptOp × List Bool) => List Bool) PMF
            (List Bool))
        (choice : SigncryptChoice)
        (cache₁ : RandomOracle.Cache fun (_ : SigncryptOp × List Bool) => List Bool),
        sStar < schnorrDecodableGroups.order d →
        rStar < schnorrDecodableGroups.order d →
        ctStar.length = 1 →
        (choice, cache₁) ∈
          (ProbOracleComp.runWith oracle (pure ⟨[false], [true], []⟩)
            (fun (_ : SigncryptOp × List Bool) => none)).support →
        (pure (ctStar.headD false) : FunctionOracleComp SigncryptOp Bool).IsQueryBounded 0 :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .pure _ 0
  refine ⟨by simp only [signcryptConcreteError]; norm_num,
    by simp only [signcryptConcreteError]; norm_num,
    by norm_num,
    advantage_signcryptROMGame_zeroQuery schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
      (fun _ => PMF.pure d47) (fun _ => 1) _ 10 hQ₁ hQ₂,
    advantage_signcryptROMGame_msgLen_zero schnorrDecodableGroups.toPrimeOrderGroupFamily
      .sdss2 (fun _ => PMF.pure d47)
      { choose := fun _ _ => pure ⟨[], [], []⟩
        guess := fun inp => pure (decide (inp.ciphertext.r == 0)) } rfl⟩

-- Non-trivial `(0, 1)`-query CDH and DDH bounds on `signcryptUnitNonceAdversary` at `d47`.
example :
    (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
        (fun _ => PMF.pure d47) (fun _ => 1)
        (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
        false 10).advantage
        (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
          (fun _ => PMF.pure d47) (fun _ => 1)
          (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
          true 10) ≤
      signcryptConcreteError 0 1 10 (23 : ℝ≥0)⁻¹
        (Game.succProbability (schnorrDecodableGroups.cdhWordGame (fun _ => PMF.pure d47)
          (signcryptToWordCDHAdversary schnorrDecodableGroups .sdss1 (fun _ => 1)
            (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
              (fun _ => 1))) 10)) ∧
      (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
          (fun _ => PMF.pure d47) (fun _ => 1)
          (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
          false 10).advantage
          (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
            (fun _ => PMF.pure d47) (fun _ => 1)
            (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
              (fun _ => 1))
            true 10) ≤
        signcryptConcreteError 0 1 10 (23 : ℝ≥0)⁻¹
          (Game.advantage
            (schnorrDecodableGroups.ddhRealGame (fun _ => PMF.pure d47)
              (schnorrDecodableGroups.cdhToDDHDistinguisher
                (signcryptToCDHAdversary schnorrDecodableGroups .sdss1 (fun _ => 1)
                  (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
                    (fun _ => 1)))) 10)
            (schnorrDecodableGroups.ddhRandomGame (fun _ => PMF.pure d47)
              (schnorrDecodableGroups.cdhToDDHDistinguisher
                (signcryptToCDHAdversary schnorrDecodableGroups .sdss1 (fun _ => 1)
                  (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
                    (fun _ => 1)))) 10) + (23 : ℝ≥0)⁻¹) := by
  let F := schnorrDecodableGroups.toPrimeOrderGroupFamily
  let adv := signcryptUnitNonceAdversary F (fun _ => 1)
  have hQ₁ : ∀ d ∈ (PMF.pure d47).support, ∀ yA yB : schnorrDecodableGroups.Carrier d,
      (adv.choose 10 ⟨d, schnorrDecodableGroups.encode d yA,
        schnorrDecodableGroups.encode d yB⟩).IsQueryBounded 0 := fun d _ yA yB =>
    (isQueryBounded_signcryptUnitNonceAdversary F (fun _ => 1) 10
      ⟨d, schnorrDecodableGroups.encode d yA, schnorrDecodableGroups.encode d yB⟩
      ⟨10, ⟨d47, [], []⟩, ⟨[], 0, 0⟩, []⟩).1
  have hQ₂ : ∀ d ∈ (PMF.pure d47).support,
      ∀ (yA yB : schnorrDecodableGroups.Carrier d) (sStar rStar : ℕ) (ctStar : List Bool)
        (oracle : SigncryptOp × List Bool →
          StateT (RandomOracle.Cache fun (_ : SigncryptOp × List Bool) => List Bool) PMF
            (List Bool))
        (choice : SigncryptChoice)
        (cache₁ : RandomOracle.Cache fun (_ : SigncryptOp × List Bool) => List Bool),
        sStar < schnorrDecodableGroups.order d → rStar < schnorrDecodableGroups.order d →
        ctStar.length = 1 →
        (choice, cache₁) ∈ (ProbOracleComp.runWith oracle (adv.choose 10 ⟨d,
          schnorrDecodableGroups.encode d yA, schnorrDecodableGroups.encode d yB⟩)
          (fun (_ : SigncryptOp × List Bool) => none)).support →
        (adv.guess ⟨10, ⟨d, schnorrDecodableGroups.encode d yA,
          schnorrDecodableGroups.encode d yB⟩, ⟨ctStar, rStar, sStar⟩,
          choice.state⟩).IsQueryBounded 1 :=
    fun d _ yA yB sStar rStar ctStar _ choice _ _ _ _ _ =>
      (isQueryBounded_signcryptUnitNonceAdversary F (fun _ => 1) 10 ⟨d47, [], []⟩
        ⟨10, ⟨d, schnorrDecodableGroups.encode d yA, schnorrDecodableGroups.encode d yB⟩,
          ⟨ctStar, rStar, sStar⟩, choice.state⟩).2
  have havg : (∑' d, PMF.pure d47 d * (schnorrDecodableGroups.order d : ℝ≥0∞)⁻¹).toNNReal =
      (23 : ℝ≥0)⁻¹ := by
    rw [tsum_eq_single d47 (fun d hd => by simp [PMF.pure_apply, hd])]
    simp [PMF.pure_apply, show schnorrDecodableGroups.order d47 = 23 from rfl,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  have hcdh := advantage_signcryptROMGame_cdhWord_le_nnreal schnorrDecodableGroups .sdss1
    (fun _ => PMF.pure d47) (fun _ => 1) adv 10 0 1 hQ₁ hQ₂
  have hddh := advantage_signcryptROMGame_ddh_le_nnreal schnorrDecodableGroups .sdss1
    (fun _ => PMF.pure d47) (fun _ => 1) adv 10 0 1 hQ₁ hQ₂
  rw [havg] at hcdh hddh
  exact ⟨hcdh, hddh⟩

-- Zero-key neutralization, unit-nonce exact/lower bounds, and unconditional insider
-- `1 - invAvg ≥ 1 / 2` breaks on both `d47` and `d23`.
example :
    (signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1)).IsPPT ∧
      (((signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
          (fun _ => 1)).choose 10 ⟨d23, [], []⟩).IsQueryBounded 0 ∧
        ((signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
          (fun _ => 1)).guess ⟨10, ⟨d23, [], []⟩, ⟨[], 0, 0⟩, []⟩).IsQueryBounded 1) ∧
      Game.advantage
        (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
          (fun _ => PMF.pure d23) (fun _ => 1)
          (signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
          false 10)
        (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
          (fun _ => PMF.pure d23) (fun _ => 1)
          (signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
          true 10) = 0 ∧
      (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
          (fun _ => 1)).IsPPT ∧
      Game.advantage
        (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
          (fun _ => PMF.pure d23) (fun _ => 1)
          (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
          false 10)
        (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
          (fun _ => PMF.pure d23) (fun _ => 1)
          (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
          true 10) =
        (((10 : ℕ) : ℝ≥0) / 11) *
          ((schnorrDecodableGroups.sampleNonzeroExp 10 d23).eval 1).toNNReal ∧
      (23 : ℝ≥0)⁻¹ - 1 / 2 ^ 10 ≤
        Game.advantage
          (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss2
            (fun _ => PMF.pure d47) (fun _ => 1)
            (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
              (fun _ => 1))
            false 10)
          (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss2
            (fun _ => PMF.pure d47) (fun _ => 1)
            (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
              (fun _ => 1))
            true 10) ∧
      (1 - (23 : ℝ≥0)⁻¹) ≤
        Game.advantage
          (signcryptInsiderROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
            (fun _ => PMF.pure d47) (fun _ => 1)
            (signcryptInsiderAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
              (fun _ => 1)) false 10)
          (signcryptInsiderROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
            (fun _ => PMF.pure d47) (fun _ => 1)
            (signcryptInsiderAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
              (fun _ => 1)) true 10) ∧
      ¬ SigncryptInsiderROMOneTimeINDCPA schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
          (fun _ => PMF.pure d23) (fun _ => 1) ∧
      ¬ SigncryptInsiderROMOneTimeINDCPA schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss2
          (fun _ => PMF.pure d47) (fun _ => 1) := by
  have hm10 : (1 : ℕ) ≤ (fun _ : ℕ => 1) 10 := le_rfl
  have hmFreq : ∃ᶠ n in Filter.atTop, 1 ≤ (fun _ : ℕ => 1) n :=
    (Filter.Eventually.of_forall fun _ => le_rfl).frequently
  have hun := @inv_order_sub_le_advantage_signcryptROMGame_unitNonce
    schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss2 (fun _ => PMF.pure d47)
    (fun _ => 1) 10 hm10
  rw [tsum_eq_single d47 (fun d hd => by simp [PMF.pure_apply, hd])] at hun
  simp only [PMF.pure_apply, ↓reduceIte, one_mul, ENNReal.toNNReal_inv,
    show schnorrDecodableGroups.toPrimeOrderGroupFamily.order d47 = 23 from rfl] at hun
  have hins := @advantage_signcryptInsiderROMGame_ge
    schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1 (fun _ => PMF.pure d47)
    (fun _ => 1) 10 hm10
  rw [tsum_eq_single d47 (fun d hd => by simp [PMF.pure_apply, hd])] at hins
  simp only [PMF.pure_apply, ↓reduceIte, one_mul, ENNReal.toNNReal_inv,
    show schnorrDecodableGroups.toPrimeOrderGroupFamily.order d47 = 23 from rfl] at hins
  exact ⟨isPPT_signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
      (ComputableInPolyTime.const 1),
    isQueryBounded_signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
      (fun _ => 1) 10 ⟨d23, [], []⟩ ⟨10, ⟨d23, [], []⟩, ⟨[], 0, 0⟩, []⟩,
    advantage_signcryptROMGame_zeroKey_eq_zero schnorrDecodableGroups.toPrimeOrderGroupFamily
      .sdss1 (fun _ => PMF.pure d23) (fun _ => 1) 10,
    isPPT_signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
      (ComputableInPolyTime.const 1),
    @advantage_signcryptROMGame_unitNonce_eq schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
      d23 (fun _ => 1) 10 hm10,
    hun,
    hins,
    not_signcryptInsiderROMOneTimeINDCPA schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
      (fun _ => PMF.pure d23) (ComputableInPolyTime.const 1) hmFreq,
    not_signcryptInsiderROMOneTimeINDCPA schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss2
      (fun _ => PMF.pure d47) (ComputableInPolyTime.const 1) hmFreq⟩

-- Concrete `(2, 1)`-query `(t, q)` CDH compilation on multi-query `toySigncryptAdversary` at `d47`.
example :
    Game.advantage
        (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
          (fun _ => PMF.pure d47) (fun _ => 4) toySigncryptAdversary false 10)
        (signcryptROMGame schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
          (fun _ => PMF.pure d47) (fun _ => 4) toySigncryptAdversary true 10) ≤
      signcryptConcreteError 2 1 10 (23 : ℝ≥0)⁻¹
        (Game.succProbability (schnorrDecodableGroups.cdhWordGame (fun _ => PMF.pure d47)
          (signcryptToWordCDHAdversary schnorrDecodableGroups .sdss1 (fun _ => 4)
            toySigncryptAdversary) 10)) := by
  obtain ⟨_, ht₁, hc₁⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp isPPT_toySigncryptChoose
  obtain ⟨c₁, d₁, hle₁⟩ := ht₁.exists_le
  have hbE : ∀ d ∈ (PMF.pure d47).support, ∀ x : schnorrDecodableGroups.Carrier d,
      (schnorrDecodableGroups.encode d x).length ≤ (encNat 47).length := by
    intro d hd x
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    have his : SchnorrGroup.isElem (d47, schnorrDecodableGroups.encode d47 x) = true :=
      (SchnorrGroup.isElem_eq_true_iff d47 _).mpr ⟨x, rfl⟩
    simp only [SchnorrGroup.isElem, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at his
    rw [← his.1]
    exact length_encNat_mono his.2.2.1.le
  have hq₁ : ∀ x : ℕ × SigncryptPublicKeys schnorrDecodableGroups.toPrimeOrderGroupFamily,
      (toySigncryptAdversary.choose x.1 x.2).IsQueryBounded 2 := fun x => by
    have hqK := ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : SigncryptOp × List Bool => List Bool)
      (.kdf, List.take x.1 x.2.senderPublicKey)
    have hqH := ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : SigncryptOp × List Bool => List Bool)
      (.hash, List.take x.1 x.2.receiverPublicKey)
    dsimp only [toySigncryptAdversary]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    exact (hqK.bind fun _ => hqH.bind fun _ => .pure _ 0).mono (by omega)
  have hq₂ : ∀ p : SigncryptGuessInput schnorrDecodableGroups.toPrimeOrderGroupFamily,
      (toySigncryptAdversary.guess p).IsQueryBounded 1 := fun p => by
    have hqK := ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : SigncryptOp × List Bool => List Bool)
      (.kdf, List.take 4 p.ciphertext.ct)
    dsimp only [toySigncryptAdversary]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    exact (hqK.bind fun _ => .pure _ 0).mono (by omega)
  have hcomp := advantage_signcryptROMGame_le_of_computesOracleInTimeAndQueriesOn
    schnorrDecodableGroups .sdss1 (fun _ => PMF.pure d47) (fun _ => 4) toySigncryptAdversary
    (n := 10) (descLen := (schnorrDecodableGroups.encDesc d47).length)
    (elemLen := (encNat 47).length) (ordLen := (encNat 23).length)
    (t₁ := fun m => c₁ * (m + 1) ^ d₁) (q₁ := fun _ => 2) (q₂ := fun _ => 1)
    (fun d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      exact le_rfl)
    hbE
    (fun d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      simp [show schnorrDecodableGroups.order d47 = 23 from rfl])
    ⟨hc₁.mono hle₁, hq₁⟩ hq₂
  dsimp only at hcomp
  rw [ControlTime.stepEnvelope_const, ControlTime.stepEnvelope_const] at hcomp
  rw [tsum_eq_single d47 (fun d hd => by simp [PMF.pure_apply, hd])] at hcomp
  simpa only [PMF.pure_apply, ↓reduceIte, one_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat,
    Nat.cast_ofNat, show schnorrDecodableGroups.order d47 = 23 from rfl] using hcomp

end ConcreteTests

end CslibFrontierTests.Crypto.SigncryptionSecurity
