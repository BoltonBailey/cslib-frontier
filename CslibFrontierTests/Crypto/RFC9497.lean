/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec
import CslibFrontier.Tactic.UniformRelabel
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
3. **2-special soundness extraction, exact HVZK with nonzero `RandomScalar()`, and non-trivial
   batching error regime (`1 / 7 < 1`):** concrete extraction of `sk = 3` from two accepting
   transcripts with distinct challenges, exact HVZK equality (`batchedDLEQ_honestVerifierZK`) with
   `Pr[t2 = 0] = 0` vs `1 / 7` for an unconditioned `(c, s)` simulator, and evaluation of
   `computeComposites_falseBatch_prob_eq` on a corrupted 2-element batch.
4. **Zero-tweak, identity-element, zero-key, and degenerate-generator boundaries:** `H1 0 = 0`,
   `blinded = 0`, `evaluated = 0` (including forged DLEQ proofs where `verifyProof = true` on
   nonzero `blinded`, `pk`, and `tweakedPK`), and `pk = 0` rejection across `finalize`,
   `voprfFinalize`, and `poprfFinalize`, `sk + H3 info = 0` POPRF abort on both server and client
   sides, counterexamples
   at `sk = 0` showing `hsk : sk ≠ 0` is essential in `finalize_blindEvaluate_eq_evaluate`,
   `voprfFinalize_voprfBlindEvaluate_eq_evaluate`, and
   `poprfFinalize_poprfBlindEvaluate_eq_poprfEvaluate`, and counterexamples at `g = 0` showing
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
open scoped Cslib.Crypto.Protocols.OPRF.RFC9497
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

private theorem inv_two_zmod7 : (2 : ZMod 7)⁻¹ = 4 :=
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
`ZMod 7`) produces an accepted swapped-role DLEQ proof and matches `poprfEvaluate` (instantiating
`poprfFinalize_poprfBlindEvaluate_eq_poprfEvaluate`). -/
private example :
    (do
      let blinded ← blind H1_7 2 blind7
      let resp ← poprfBlindEvaluate g7 testHashes7 H3_7 sk7 2 blinded (6 : ZMod 7)
      poprfFinalize g7 testHashes7 H2_poprf7 H3_7 pk7 2 2 blind7 blinded resp) =
      poprfEvaluate H1_7 H2_poprf7 H3_7 sk7 2 2 ∧
    poprfEvaluate H1_7 H2_poprf7 H3_7 sk7 2 2 = some (2, 2, (6 : ZMod 7)) := by
  refine ⟨poprfFinalize_poprfBlindEvaluate_eq_poprfEvaluate (by decide) testHashes7 H1_7
    H2_poprf7 H3_7 (by decide) 2 2 blind7 (6 : ZMod 7), ?_⟩
  simp only [poprfEvaluate, show tweakedKey H3_7 sk7 2 = (5 : ZMod 7) by decide, inv_five_zmod7,
    H1_7, H2_poprf7]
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

/-- Concrete `ZMod 7` witness for `batchedDLEQ_honestVerifierZK`: positive exact HVZK equality with
`simulateTranscript`, nonzero-nonce commitment boundary `Pr[t2 = 0] = 0` on `honestTranscript`,
and negative separation `Pr[t2 = 0] = 1 / 7` against an unconditioned uniform `(c, s)` simulator. -/
private example :
    let validStmt : BatchedStatement (ZMod 7) := ⟨pk7, [2, 4], [6, 5], rfl⟩
    let dValid := testHashes7.weights validStmt
    let comp := computeComposites validStmt dValid
    let unconditionedSim : PMF (BatchedTranscript 7 (ZMod 7)) := do
      let c ← PMF.uniformOfFintype (ZMod 7)
      let s ← PMF.uniformOfFintype (ZMod 7)
      return ⟨reconstructCommitment g7 pk7 comp ⟨c, s⟩, ⟨c, s⟩⟩
    honestTranscript g7 comp.M sk7 = simulateTranscript (by decide : g7 ≠ 0) validStmt.pk comp ∧
      ((honestTranscript g7 comp.M sk7).map fun tr => decide (tr.commitment.t2 = 0)) true = 0 ∧
      (unconditionedSim.map fun tr => decide (tr.commitment.t2 = 0)) true = (7 : ℝ≥0∞)⁻¹ ∧
      honestTranscript g7 comp.M sk7 ≠ unconditionedSim := by
  intro validStmt dValid comp unconditionedSim
  have hvzk : honestTranscript g7 comp.M sk7 =
      simulateTranscript (by decide : g7 ≠ 0) validStmt.pk comp :=
    batchedDLEQ_honestVerifierZK (by decide)
      ⟨rfl, fun i => by fin_cases i <;> decide⟩ dValid
  have hzero :
      ((honestTranscript g7 comp.M sk7).map fun tr => decide (tr.commitment.t2 = 0)) true = 0 := by
    simp only [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff, honestTranscript,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    rintro ⟨_, ⟨r, -, c, -, rfl⟩, h⟩
    exact absurd (decide_eq_true_iff.mp h) (smul_ne_zero r.ne_zero (by decide))
  have huncond :
      (unconditionedSim.map fun tr => decide (tr.commitment.t2 = 0)) true = (7 : ℝ≥0∞)⁻¹ := by
    have hinner (c : ZMod 7) :
        ((PMF.uniformOfFintype (ZMod 7)).bind fun s : ZMod 7 =>
          PMF.pure (decide (s • g7 + c • pk7 = 0))) =
        ((PMF.uniformOfFintype (ZMod 7)).bind fun u : ZMod 7 =>
          PMF.pure (decide (u = 0))) := by
      relabel_uniform ← (· - c * sk7) with u
      refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
      rw [pk7, sub_smul, mul_smul, sub_add_cancel]
      simp [g7]
    have hmap : (unconditionedSim.map fun tr => decide (tr.commitment.t2 = 0)) =
        ((PMF.uniformOfFintype (ZMod 7)).bind fun u : ZMod 7 => PMF.pure (decide (u = 0))) := by
      simp only [unconditionedSim, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
        PMF.pure_map, reconstructCommitment, hinner, PMF.bind_const]
    rw [hmap, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, ZMod.card, Nat.cast_ofNat, mul_ite,
      mul_one, mul_zero, ← Finset.sum_filter, eq_comm (a := true), decide_eq_true_eq,
      Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
  refine ⟨hvzk, hzero, huncond, fun heq => ?_⟩
  have h01 : (0 : ℝ≥0∞) = (7 : ℝ≥0∞)⁻¹ := by
    rw [← hzero, heq, huncond]
  exact ENNReal.natCast_ne_top 7 (ENNReal.inv_eq_zero.mp h01.symm)

/-! ### 4. Zero-tweak, identity-element, zero-key, and degenerate-generator boundaries -/

/-- Identity-element rejection across `blind`, `blindEvaluate`, `finalize`, `evaluate`,
`voprfBlindEvaluate`, `voprfFinalize` (`pk = 0`, `blinded = 0`, `evaluated = 0`),
`poprfBlindEvaluate`, `poprfFinalize` (`pk = 0`, `blinded = 0`, `evaluated = 0`), and
`poprfEvaluate`. -/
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
      poprfFinalize g7 testHashes7 H2_poprf7 H3_7 pk7 2 2 blind7 (0 : ZMod 7) ⟨2, ⟨0, 0⟩⟩ = none ∧
      poprfFinalize g7 testHashes7 H2_poprf7 H3_7 (0 : ZMod 7) 2 2 blind7 (2 : ZMod 7)
        ⟨2, ⟨0, 0⟩⟩ = none ∧
      poprfFinalize g7 testHashes7 H2_poprf7 H3_7 pk7 2 2 blind7 (2 : ZMod 7) ⟨0, ⟨0, 0⟩⟩ = none ∧
      poprfEvaluate H1_7 H2_poprf7 H3_7 sk7 0 2 = none := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by simp, by simp, by decide,
    by decide, by simp, by grind, by decide, by decide⟩

/-- Explicit `evaluatedElement = 0` rejection even when `blinded ≠ 0`, `pk ≠ 0`,
`tweakedPublicKey ≠ 0`, and the DLEQ proof itself satisfies `verifyProof = true`: both
`voprfFinalize` (proof `⟨1, 1⟩`) and `poprfFinalize` (proof `⟨4, 2⟩`) still abort with `none`,
matching `voprfFinalize_of_evaluated_zero` and `poprfFinalize_of_evaluated_zero` for all proofs. -/
private example :
    let tpk := tweakedPublicKey g7 H3_7 pk7 2
    let stmtV := BatchedStatement.singleton pk7 (2 : ZMod 7) (0 : ZMod 7)
    let stmtP := BatchedStatement.singleton tpk (0 : ZMod 7) (2 : ZMod 7)
    let prfV : BatchedProof 7 := ⟨1, 1⟩
    let prfP : BatchedProof 7 := ⟨4, 2⟩
    (2 : ZMod 7) ≠ 0 ∧ pk7 ≠ 0 ∧ tpk ≠ 0 ∧
      verifyProof g7 testHashes7.challenge stmtV (testHashes7.weights stmtV) prfV = true ∧
      verifyProof g7 testHashes7.challenge stmtP (testHashes7.weights stmtP) prfP = true ∧
      voprfFinalize g7 testHashes7 H2_oprf7 pk7 2 blind7 (2 : ZMod 7) ⟨0, prfV⟩ = none ∧
      poprfFinalize g7 testHashes7 H2_poprf7 H3_7 pk7 2 2 blind7 (2 : ZMod 7) ⟨0, prfP⟩ = none ∧
      (∀ prf : BatchedProof 7,
        voprfFinalize g7 testHashes7 H2_oprf7 pk7 2 blind7 (2 : ZMod 7) ⟨0, prf⟩ = none) ∧
      (∀ prf : BatchedProof 7,
        poprfFinalize g7 testHashes7 H2_poprf7 H3_7 pk7 2 2 blind7 (2 : ZMod 7) ⟨0, prf⟩ =
          none) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun prf => voprfFinalize_of_evaluated_zero g7 testHashes7 H2_oprf7 pk7 2 blind7 (2 : ZMod 7)
      (resp := ⟨0, prf⟩) rfl,
    fun prf => poprfFinalize_of_evaluated_zero g7 testHashes7 H2_poprf7 H3_7 pk7 2 2 blind7
      (2 : ZMod 7) (resp := ⟨0, prf⟩) rfl⟩

/-- Counterexample at `sk = 0` showing `hsk : sk ≠ 0` is essential in
`finalize_blindEvaluate_eq_evaluate`, `voprfFinalize_voprfBlindEvaluate_eq_evaluate`, and
`poprfFinalize_poprfBlindEvaluate_eq_poprfEvaluate`: `finalize`, `voprfFinalize`, and
`poprfFinalize` reject `sk = 0` (even when `tweakedPublicKey g7 H3_7 0 2 = 2 ≠ 0`), while
`evaluate` and `poprfEvaluate` succeed. -/
private example :
    (do
      let blinded ← blind H1_7 2 blind7
      let evaluated ← blindEvaluate (0 : ZMod 7) blinded
      finalize H2_oprf7 2 blind7 evaluated) = none ∧
    (do
      let blinded ← blind H1_7 2 blind7
      let resp ← voprfBlindEvaluate g7 testHashes7 (0 : ZMod 7) blinded (4 : ZMod 7)
      voprfFinalize g7 testHashes7 H2_oprf7 ((0 : ZMod 7) • g7) 2 blind7 blinded resp) = none ∧
    evaluate H1_7 H2_oprf7 (0 : ZMod 7) 2 = some (2, (0 : ZMod 7)) ∧
    tweakedPublicKey g7 H3_7 ((0 : ZMod 7) • g7) 2 = (2 : ZMod 7) ∧
    (do
      let blinded ← blind H1_7 2 blind7
      let resp ← poprfBlindEvaluate g7 testHashes7 H3_7 (0 : ZMod 7) 2 blinded (6 : ZMod 7)
      poprfFinalize g7 testHashes7 H2_poprf7 H3_7 ((0 : ZMod 7) • g7) 2 2 blind7 blinded resp) =
      none ∧
    poprfEvaluate H1_7 H2_poprf7 H3_7 (0 : ZMod 7) 2 2 = some (2, 2, (1 : ZMod 7)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [zero_smul]
    cases blind H1_7 2 blind7 with
    | none => simp
    | some b =>
      cases poprfBlindEvaluate g7 testHashes7 H3_7 (0 : ZMod 7) 2 b (6 : ZMod 7) with
      | none => simp
      | some resp => simp
  · simp only [poprfEvaluate, show tweakedKey H3_7 (0 : ZMod 7) 2 = (2 : ZMod 7) by decide,
      inv_two_zmod7, H1_7, H2_poprf7]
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
