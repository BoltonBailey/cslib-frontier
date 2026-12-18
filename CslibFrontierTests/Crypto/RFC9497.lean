/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec
import CslibFrontier.Init
import Mathlib.Tactic.NormNum.Prime

/-!
# RFC 9497 OPRF, VOPRF, POPRF, and batched DLEQ boundary tests

Concrete witnesses and boundary checks on the prime-order group `ZMod 7` (`g = 1`) and
byte-level wire framing (`Cslib.Crypto.Protocols.OPRF.RFC9497.Wire`) for
`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.BatchedDLEQ`,
`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WireFormat`, and
`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec`:

1. **Honest agreement across all three modes (`OPRF`, `VOPRF`, `POPRF`):** concrete non-aborting
   executions agreeing with `evaluate` and `poprfEvaluate`.
2. **Forged-proof rejection (`VOPRF`, `POPRF`, and 2-element batched DLEQ):** tampered challenges
   and tampered evaluated elements fail `verifyProof`, `voprfFinalize`, and `poprfFinalize`.
3. **2-special soundness extraction and non-trivial batching error regime (`1 / 7 < 1`):** concrete
   extraction of `sk = 3` from two accepting transcripts with distinct challenges, and evaluation
   of `computeComposites_falseBatch_prob_eq` on a corrupted 2-element batch.
4. **Zero-tweak, identity-element, zero-key, and degenerate-generator boundaries:** `H1 0 = 0`,
   `blinded = 0`, `evaluated = 0`, and `pk = 0` rejection across `finalize` and `voprfFinalize`,
   `sk + H3 info = 0` POPRF abort on both server and client sides, counterexample at `sk = 0`
   showing `hsk : sk ≠ 0` is essential in `finalize_blindEvaluate_eq_evaluate` and
   `voprfFinalize_voprfBlindEvaluate_eq_evaluate`, and counterexamples at `g = 0` showing
   `hg : g ≠ 0` is essential in `voprfFinalize_voprfBlindEvaluate_eq_evaluate` and
   `poprfFinalize_poprfBlindEvaluate_eq_poprfEvaluate`.
5. **Unified `WireFormat` domain separation, `framedInfo`, and `deriveKeyPairInput`:** concrete
   checks on `Mode.toByte`, `Wire.createContextString`, `Wire.dst`, `Wire.framedInfo`,
   `Wire.deriveKeyPairInput` (including a variable-seed-length collision demonstrating the
   necessity of equal seed lengths), and ciphersuite cross-transcript separation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.RFC9497

open Cslib.Crypto.Protocols.OPRF.RFC9497
open Cslib.Probability
open scoped ENNReal

private local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private abbrev g7 : ZMod 7 := 1

private abbrev sk7 : ZMod 7 := 3

private abbrev pk7 : ZMod 7 := sk7 • g7

private abbrev blind7 : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩

private def H1_7 (x : ℕ) : ZMod 7 := (x : ZMod 7)

private def H2_oprf7 (x : ℕ) (u : ZMod 7) : ℕ × ZMod 7 := (x, u)

private def H2_poprf7 (x info : ℕ) (u : ZMod 7) : ℕ × ℕ × ZMod 7 := (x, info, u)

private def H3_7 (info : ℕ) : ZMod 7 := (info : ZMod 7)

private def testHashes7 : DLEQHashes 7 (ZMod 7) where
  batchWeight pk i c d := pk + (i + 1 : ZMod 7) * c + 2 * d
  challenge pk m z t2 t3 := pk * pk + m + 2 * z + 3 * t2 * t2 + t3 + 1

private theorem inv_five_zmod7 : (5 : ZMod 7)⁻¹ = 3 :=
  inv_eq_of_mul_eq_one_right (by decide)

private theorem inv_three_zmod7 : (3 : ZMod 7)⁻¹ = 5 :=
  inv_eq_of_mul_eq_one_right (by decide)

/-! ### 1. Honest OPRF, VOPRF, and POPRF executions on `ZMod 7` -/

/-- Honest `OPRF` (`mode = 0x00`) agrees with `evaluate` on input `x = 2` (`H1 2 = 2 ≠ 0`). -/
private example :
    (do
      let blinded ← blind H1_7 2 blind7
      let evaluated ← blindEvaluate sk7 blinded
      finalize H2_oprf7 2 blind7 evaluated) = some (2, (6 : ZMod 7)) ∧
    evaluate H1_7 H2_oprf7 sk7 2 = some (2, (6 : ZMod 7)) := by
  decide

/-- Honest `VOPRF` (`mode = 0x01`) produces an accepted DLEQ proof and agrees with `evaluate`. -/
private example :
    (do
      let blinded ← blind H1_7 2 blind7
      let resp ← voprfBlindEvaluate g7 testHashes7 sk7 blinded (4 : ZMod 7)
      voprfFinalize g7 testHashes7 H2_oprf7 pk7 2 blind7 blinded resp) =
      some (2, (6 : ZMod 7)) := by
  decide

/-- Honest `POPRF` (`mode = 0x02`) with `info = 2` (`tweakedKey = 3 + 2 = 5 ≠ 0`, `5⁻¹ = 3` in
`ZMod 7`) produces an accepted swapped-role DLEQ proof and matches `poprfEvaluate`. -/
private example :
    (do
      let blinded ← blind H1_7 2 blind7
      let resp ← poprfBlindEvaluate g7 testHashes7 H3_7 sk7 2 blinded (6 : ZMod 7)
      poprfFinalize g7 testHashes7 H2_poprf7 H3_7 pk7 2 2 blind7 blinded resp) =
      some (2, 2, (6 : ZMod 7)) ∧
    poprfEvaluate H1_7 H2_poprf7 H3_7 sk7 2 2 = some (2, 2, (6 : ZMod 7)) := by
  simp only [blind, poprfBlindEvaluate, poprfFinalize, poprfEvaluate,
    show tweakedKey H3_7 sk7 2 = (5 : ZMod 7) by decide, inv_five_zmod7,
    H1_7, H2_poprf7, H3_7, testHashes7, DLEQHashes.weights, BatchedStatement.singleton,
    computeComposites, reconstructCommitment, generateProof, verifyProof, tweakedPublicKey]
  decide

/-! ### 2. Forged DLEQ proof rejection (`VOPRF`, `POPRF`, and 2-element batch) -/

/-- Tampering with either the DLEQ proof challenge or the evaluated element causes `voprfFinalize`
to reject with `none`. -/
private example :
    (do
      let blinded ← blind H1_7 2 blind7
      let resp ← voprfBlindEvaluate g7 testHashes7 sk7 blinded (2 : ZMod 7)
      let forgedProof : VerifiableEvaluation 7 (ZMod 7) :=
        ⟨resp.evaluatedElement, ⟨resp.proof.c + 1, resp.proof.s⟩⟩
      voprfFinalize g7 testHashes7 H2_oprf7 pk7 2 blind7 blinded forgedProof) = none ∧
    (do
      let blinded ← blind H1_7 2 blind7
      let resp ← voprfBlindEvaluate g7 testHashes7 sk7 blinded (2 : ZMod 7)
      let forgedElem : VerifiableEvaluation 7 (ZMod 7) :=
        ⟨resp.evaluatedElement + 1, resp.proof⟩
      voprfFinalize g7 testHashes7 H2_oprf7 pk7 2 blind7 blinded forgedElem) = none := by
  decide

/-- Tampering with the swapped-role DLEQ proof or evaluated element causes `poprfFinalize` to
reject with `none`. -/
private example :
    (do
      let blinded ← blind H1_7 2 blind7
      let resp ← poprfBlindEvaluate g7 testHashes7 H3_7 sk7 2 blinded (6 : ZMod 7)
      let forgedProof : VerifiableEvaluation 7 (ZMod 7) :=
        ⟨resp.evaluatedElement, ⟨resp.proof.c + 1, resp.proof.s⟩⟩
      poprfFinalize g7 testHashes7 H2_poprf7 H3_7 pk7 2 2 blind7 blinded forgedProof) = none ∧
    (do
      let blinded ← blind H1_7 2 blind7
      let resp ← poprfBlindEvaluate g7 testHashes7 H3_7 sk7 2 blinded (6 : ZMod 7)
      let forgedElem : VerifiableEvaluation 7 (ZMod 7) :=
        ⟨resp.evaluatedElement + 1, resp.proof⟩
      poprfFinalize g7 testHashes7 H2_poprf7 H3_7 pk7 2 2 blind7 blinded forgedElem) = none := by
  simp only [blind, poprfBlindEvaluate, poprfFinalize,
    show tweakedKey H3_7 sk7 2 = (5 : ZMod 7) by decide, inv_five_zmod7,
    H1_7, H2_poprf7, H3_7, testHashes7, DLEQHashes.weights, BatchedStatement.singleton,
    computeComposites, reconstructCommitment, generateProof, verifyProof, tweakedPublicKey]
  decide

/-- Multi-element (`m = 2`) batched DLEQ accepts a valid batch and rejects a corrupted batch. -/
private example :
    let validStmt : BatchedStatement (ZMod 7) := ⟨pk7, [2, 4], [6, 5], rfl⟩
    let badStmt : BatchedStatement (ZMod 7) := ⟨pk7, [2, 4], [6, 4], rfl⟩
    let dValid := testHashes7.weights validStmt
    let dBad := testHashes7.weights badStmt
    let prfValid := generateProof g7 testHashes7.challenge validStmt dValid sk7 (5 : ZMod 7)
    let prfBad := generateProof g7 testHashes7.challenge badStmt dBad sk7 (5 : ZMod 7)
    verifyProof g7 testHashes7.challenge validStmt dValid prfValid = true ∧
      verifyProof g7 testHashes7.challenge badStmt dBad prfBad = false := by
  decide

/-! ### 3. 2-special soundness extraction and non-trivial batching probability regime -/

/-- Two accepting transcripts with the same commitment (`r = 5`) and distinct challenges
(`c₁ = 1 ≠ 4 = c₂`) extract the exact discrete logarithm `sk7 = 3`. -/
private example :
    let comp : CompositePair (ZMod 7) := ⟨2, 6⟩
    let p₁ : BatchedProof 7 := ⟨1, (5 : ZMod 7) - 1 * sk7⟩
    let p₂ : BatchedProof 7 := ⟨4, (5 : ZMod 7) - 4 * sk7⟩
    let comm : BatchedCommitment (ZMod 7) := ⟨(5 : ZMod 7) • g7, (5 : ZMod 7) • comp.M⟩
    reconstructCommitment g7 pk7 comp p₁ = comm ∧
      reconstructCommitment g7 pk7 comp p₂ = comm ∧
      extractWitness p₁ p₂ = sk7 := by
  simp only [BatchedCommitment.ext_iff, reconstructCommitment, extractWitness,
    show ((4 : ZMod 7) - 1) = 3 by decide, inv_three_zmod7]
  decide

/-- Concrete instantiation of `computeComposites_falseBatch_prob_eq` on the corrupted 2-element
batch over `ZMod 7`: exact false-batch probability `1 / 7 < 1`. -/
private example :
    let badStmt : BatchedStatement (ZMod 7) := ⟨pk7, [2, 4], [6, 4], rfl⟩
    ((PMF.uniformOfFintype (Fin badStmt.Cs.length → ZMod 7)).map fun d =>
      let comp := computeComposites badStmt d
      decide (comp.Z = sk7 • comp.M)) true = (7 : ℝ≥0∞)⁻¹ ∧ (7 : ℝ≥0∞)⁻¹ < 1 := by
  refine ⟨computeComposites_falseBatch_prob_eq (ZMod.card 7) ⟨pk7, [2, 4], [6, 4], rfl⟩ sk7
    ⟨⟨1, by decide⟩, by decide⟩, ?_⟩
  norm_num

/-! ### 4. Zero-tweak, identity-element, zero-key, and degenerate-generator boundaries -/

/-- Identity-element rejection across `blind`, `blindEvaluate`, `finalize`, `evaluate`,
`voprfBlindEvaluate`, `voprfFinalize` (`pk = 0`, `blinded = 0`, `evaluated = 0`),
`poprfBlindEvaluate`, and `poprfEvaluate`. -/
private example :
    blind H1_7 0 blind7 = none ∧
      blindEvaluate sk7 (0 : ZMod 7) = none ∧
      finalize H2_oprf7 2 blind7 (0 : ZMod 7) = none ∧
      evaluate H1_7 H2_oprf7 sk7 0 = none ∧
      voprfBlindEvaluate g7 testHashes7 sk7 (0 : ZMod 7) (1 : ZMod 7) = none ∧
      voprfFinalize g7 testHashes7 H2_oprf7 pk7 2 blind7 (0 : ZMod 7) ⟨2, ⟨0, 0⟩⟩ = none ∧
      voprfFinalize g7 testHashes7 H2_oprf7 (0 : ZMod 7) 2 blind7 (2 : ZMod 7)
        ⟨2, ⟨0, 0⟩⟩ = none ∧
      voprfFinalize g7 testHashes7 H2_oprf7 pk7 2 blind7 (2 : ZMod 7) ⟨0, ⟨0, 0⟩⟩ = none ∧
      poprfBlindEvaluate g7 testHashes7 H3_7 sk7 2 (0 : ZMod 7) (1 : ZMod 7) = none ∧
      poprfEvaluate H1_7 H2_poprf7 H3_7 sk7 0 2 = none := by
  decide

/-- Counterexample at `sk = 0` showing `hsk : sk ≠ 0` is essential in
`finalize_blindEvaluate_eq_evaluate` and `voprfFinalize_voprfBlindEvaluate_eq_evaluate`:
`finalize` and `voprfFinalize` reject the identity evaluation `0` while `evaluate` succeeds. -/
private example :
    (do
      let blinded ← blind H1_7 2 blind7
      let evaluated ← blindEvaluate (0 : ZMod 7) blinded
      finalize H2_oprf7 2 blind7 evaluated) = none ∧
    (do
      let blinded ← blind H1_7 2 blind7
      let resp ← voprfBlindEvaluate g7 testHashes7 (0 : ZMod 7) blinded (4 : ZMod 7)
      voprfFinalize g7 testHashes7 H2_oprf7 ((0 : ZMod 7) • g7) 2 blind7 blinded resp) = none ∧
    evaluate H1_7 H2_oprf7 (0 : ZMod 7) 2 = some (2, (0 : ZMod 7)) := by
  decide

/-- Zero-tweak `POPRF` abort when `info = 4` (`sk7 + H3_7 4 = 3 + 4 = 0` in `ZMod 7`):
`poprfBlindEvaluate`, `poprfEvaluate`, and `poprfFinalize` all abort with `none`. -/
private example :
    tweakedKey H3_7 sk7 4 = 0 ∧
      tweakedPublicKey g7 H3_7 pk7 4 = 0 ∧
      poprfBlindEvaluate g7 testHashes7 H3_7 sk7 4 (2 : ZMod 7) (1 : ZMod 7) = none ∧
      poprfEvaluate H1_7 H2_poprf7 H3_7 sk7 2 4 = none ∧
      poprfFinalize g7 testHashes7 H2_poprf7 H3_7 pk7 2 4 blind7 (2 : ZMod 7)
        ⟨2, ⟨0, 0⟩⟩ = none := by
  decide

/-- Counterexample at degenerate generator `g = 0` showing `hg : g ≠ 0` is essential in
`voprfFinalize_voprfBlindEvaluate_eq_evaluate` and
`poprfFinalize_poprfBlindEvaluate_eq_poprfEvaluate`: finalization aborts (`pk = 0` /
`tweakedPK = 0`) while direct evaluation succeeds. -/
private example :
    (do
      let blinded ← blind H1_7 2 blind7
      let resp ← voprfBlindEvaluate (0 : ZMod 7) testHashes7 sk7 blinded (4 : ZMod 7)
      voprfFinalize (0 : ZMod 7) testHashes7 H2_oprf7 (sk7 • (0 : ZMod 7)) 2 blind7
        blinded resp) = none ∧
    evaluate H1_7 H2_oprf7 sk7 2 = some (2, (6 : ZMod 7)) ∧
    (do
      let blinded ← blind H1_7 2 blind7
      let resp ← poprfBlindEvaluate (0 : ZMod 7) testHashes7 H3_7 sk7 2 blinded (6 : ZMod 7)
      poprfFinalize (0 : ZMod 7) testHashes7 H2_poprf7 H3_7 (sk7 • (0 : ZMod 7)) 2 2 blind7
        blinded resp) = none ∧
    poprfEvaluate H1_7 H2_poprf7 H3_7 sk7 2 2 = some (2, 2, (6 : ZMod 7)) := by
  simp only [blind, voprfBlindEvaluate, voprfFinalize, evaluate, poprfBlindEvaluate,
    poprfFinalize, poprfEvaluate, show tweakedKey H3_7 sk7 2 = (5 : ZMod 7) by decide,
    inv_five_zmod7, H1_7, H2_oprf7, H2_poprf7, H3_7, testHashes7, DLEQHashes.weights,
    BatchedStatement.singleton, computeComposites, reconstructCommitment, generateProof,
    verifyProof, tweakedPublicKey]
  decide

/-! ### 5. Unified `WireFormat` domain separation, `framedInfo`, and `deriveKeyPairInput` -/

/-- Distinct RFC 9497 modes (`0x00`, `0x01`, `0x02`) and standalone `Wire.DomainTag` prefixes
produce distinct `Wire.createContextString` and `Wire.dst` byte lists on the same ciphersuite. -/
private example :
    let suite := Wire.Ciphersuite.ristretto255Sha512.params.suiteIDBytes
    Mode.oprf.toByte = Wire.modeOPRF ∧
      Mode.voprf.toByte = Wire.modeVOPRF ∧
      Mode.poprf.toByte = Wire.modePOPRF ∧
      Wire.createContextString Mode.oprf.toByte suite ≠
        Wire.createContextString Mode.voprf.toByte suite ∧
      Wire.createContextString Mode.voprf.toByte suite ≠
        Wire.createContextString Mode.poprf.toByte suite ∧
      Wire.createContextString Mode.oprf.toByte suite ≠
        Wire.createContextString Mode.poprf.toByte suite ∧
      Wire.dst .hashToGroup Mode.oprf.toByte suite ≠
        Wire.dst .hashToGroup Mode.voprf.toByte suite ∧
      Wire.dst .hashToGroup Mode.voprf.toByte suite ≠
        Wire.dst .hashToGroup Mode.poprf.toByte suite ∧
      Wire.dst .hashToGroup Mode.oprf.toByte suite ≠
        Wire.dst .hashToScalar Mode.oprf.toByte suite ∧
      Wire.dst .deriveKeyPair Mode.poprf.toByte suite ≠
        Wire.dst .seed Mode.poprf.toByte suite := by
  decide

/-- Concrete `Wire.framedInfo` and `Wire.deriveKeyPairInput` round-trips, plus a variable-seed
collision demonstrating that equal seed lengths are essential in
`Wire.deriveKeyPairInput_injective`. -/
private example :
    (Wire.framedInfo [0x01, 0x02]).bind (fun t => Wire.parseLenPrefixed (t.drop 4)) =
        some ([0x01, 0x02], []) ∧
      (Wire.deriveKeyPairInput [0xaa, 0xbb] [0x01] 0x05).bind
          (fun t => Wire.parseLenPrefixed (t.drop 2)) = some ([0x01], [0x05]) ∧
      Wire.deriveKeyPairInput [] [0x00, 0x00, 0x00] 0x02 =
        Wire.deriveKeyPairInput [0x00, 0x03, 0x00] [] 0x02 := by
  decide

/-- Concrete instantiation of `Wire.ciphersuite_framedInfo_ne_compositeInput` and
`Wire.ciphersuite_framedInfo_ne_challengeInput` on `OPRF(P-256, SHA-256)` (`Nh = 32`, `Ne = 33`). -/
private example :
    let seed := List.replicate 32 (0x49 : Cslib.Crypto.Byte)
    let bm := List.replicate 33 (0x49 : Cslib.Crypto.Byte)
    ∀ t, Wire.framedInfo [0x01, 0x02] = some t →
      Wire.compositeInput seed 0 [] [] ≠ some t ∧
        Wire.challengeInput bm [] [] [] [] ≠ some t := by
  intro seed bm t ht
  exact ⟨Wire.ciphersuite_framedInfo_ne_compositeInput .p256Sha256 (by decide) ht,
    Wire.ciphersuite_framedInfo_ne_challengeInput .p256Sha256 (by decide) ht⟩

end CslibFrontierTests.Crypto.RFC9497
