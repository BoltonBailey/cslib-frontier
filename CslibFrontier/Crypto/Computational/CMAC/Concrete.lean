/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CMAC
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete reductions for CMAC with independent masks

This module packages concrete finite-resource reduction witnesses for independent-mask CMAC, a
step toward the analysis of CMAC in [BonehShoup2023], Section 6.10, tracked in #5801 (using
independent keys for CBC-MAC and the two masks, and the full CBC output). It reuses
`CslibFrontier/Crypto/Computational/CMAC.lean`'s `nonemptyBlockWordValid_cmacRpfWord` and
`isRandPrefixFreeEncoding_cmacRpfWord` and
`CslibFrontier/Crypto/Computational/CBCMAC.lean`'s `cbcMacToPrfDistinguisher`:

* `Cslib.Crypto.exists_prfReductions_cmacIndependentMasks`: unified reduction theorem extracting a
  single pair `B, C : OracleDistinguisher` carrying **both** uniform strict `IsOraclePPT encBool`
  witnesses and explicit `q * (ℓ n + 1)` query bounds alongside the finite birthday + mask-collision
  bound `q ^ 2 * (ℓ n + 1) ^ 2 / 2 ^ n + choose q 2 / 2 ^ n`.

For uniform `IsOraclePPT` asymptotic security of `cmacRpfWord` composed with `cbcMacFamily`, see
`Cslib.Crypto.PseudorandomFunction.cmacIndependentMasks_word_indistinguishable` in
`CslibFrontier/Crypto/Computational/CMAC.lean`.

## Main results

* `Cslib.Crypto.exists_prfReductions_cmacIndependentMasks`: unified concrete PRF reduction step for
  independent-mask CMAC (#5801), giving `IsOraclePPT encBool` witnesses, explicit `q * (ℓ n + 1)`
  query bounds, and finite error `q ^ 2 * (ℓ n + 1) ^ 2 / 2 ^ n + choose q 2 / 2 ^ n`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Version 0.6,
  Section 6.7 (Definition 6.6 and Theorem 6.9, pp. 236–238) and Section 6.10 (pp. 241–243).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open Cslib.Crypto.PRF
open scoped NNReal

private theorem two_mul_cbcCollision_eq (n q l : ℕ) :
    (q : ℝ≥0) ^ 2 * ((l : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) +
      (q : ℝ≥0) ^ 2 * ((l : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) =
      (q : ℝ≥0) ^ 2 * ((l : ℝ≥0) + 1) ^ 2 / 2 ^ n := by
  apply NNReal.eq
  push_cast
  field_simp
  ring

/-! ### Concrete CMAC prefix-free and unified PRF reductions -/

/-- Concrete prefix-free CBC-MAC reduction pair for independent-mask CMAC, a step toward the
analysis of CMAC in [BonehShoup2023], Section 6.10, tracked in #5801 (using independent keys and
the full CBC output). Every strict oracle-PPT distinguisher `A` on `boundedBitWordValid id ℓ`
reduces to two query-preserving prefix-free distinguishers `B, C` on
`nonemptyBlockWordValid id (fun i => ℓ i + 1)` with explicit mask-collision error
`(q.choose 2 : ℝ≥0) / 2 ^ n`.
-/
private theorem exists_prefixFreeReductions_cmacIndependentMasks
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT (Operation := Unit) encBool A) :
    ∃ B C : OracleDistinguisher,
      IsPrefixFreeOraclePPT (nonemptyBlockWordValid id (fun i => ℓ i + 1)) id B ∧
      IsPrefixFreeOraclePPT (nonemptyBlockWordValid id (fun i => ℓ i + 1)) id C ∧
      ∀ n q, (A n []).IsQueryBounded q →
        (B n []).IsQueryBounded q ∧ (C n []).IsQueryBounded q ∧
        Game.advantage
            (ProbComp.eval (randomizedPrecompositionRealGame
              (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord
              (cbcMacFamily family) A n))
            (ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n)) ≤
          Game.advantage
              (ProbComp.eval
                (prfRealGameOn (nonemptyBlockWordValid id (fun i => ℓ i + 1)) (cbcMacFamily family)
                  B n))
              (ProbComp.eval (prfIdealGameOn (nonemptyBlockWordValid id (fun i => ℓ i + 1))
                id B n)) +
            Game.advantage
              (ProbComp.eval
                (prfRealGameOn (nonemptyBlockWordValid id (fun i => ℓ i + 1)) (cbcMacFamily family)
                  C n))
              (ProbComp.eval (prfIdealGameOn (nonemptyBlockWordValid id (fun i => ℓ i + 1))
                id C n)) +
            (q.choose 2 : ℝ≥0) / 2 ^ n := by
  obtain ⟨B, C, hB, hC, hbound⟩ := exists_prefixFreeReductions_randomizedPrecomposition
    (seed := fun n => BitString.sampleList (n + n))
    (valid := boundedBitWordValid id ℓ)
    (targetValid := nonemptyBlockWordValid id (fun i => ℓ i + 1))
    (encode := cmacRpfWord) (outLen := id) (F := cbcMacFamily family)
    (ε := fun n => ((2 : ℝ≥0) ^ n)⁻¹)
    (by realize_ppt) (by realize_ppt [boundedBitWordValid]) computableInPolyTime_cmacRpfWord
    (by realize_ppt) (isRandPrefixFreeEncoding_cmacRpfWord ℓ)
    (fun _ key _ msg hmsg => nonemptyBlockWordValid_cmacRpfWord key msg hmsg)
    (fun k q hv => length_cbcMacFamily hlen k q (nonemptyBlockWordValid_spec.mp hv).2.1) hA
  refine ⟨B, C, hB, hC, fun n q hq => ?_⟩
  simpa only [div_eq_mul_inv] using hbound n q hq

/-- Unified concrete PRF reduction pair for independent-mask CMAC, a step toward the analysis of
CMAC in [BonehShoup2023], Section 6.10, tracked in #5801. Composes the prefix-free
independent-mask reductions from `exists_prefixFreeReductions_randomizedPrecomposition` with
`cbcMacToPrfDistinguisher` so a single pair of PRF distinguishers `B, C` carries **both** uniform
strict `IsOraclePPT encBool` witnesses and explicit `q * (ℓ n + 1)` query bounds, alongside the
finite birthday + mask-collision loss `q ^ 2 * (ℓ n + 1) ^ 2 / 2 ^ n + choose q 2 / 2 ^ n`. -/
theorem exists_prfReductions_cmacIndependentMasks
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT (Operation := Unit) encBool A) :
    ∃ B C : OracleDistinguisher,
      IsOraclePPT encBool B ∧ IsOraclePPT encBool C ∧
      ∀ n q, (A n []).IsQueryBounded q →
        (B n []).IsQueryBounded (q * (ℓ n + 1)) ∧
        (C n []).IsQueryBounded (q * (ℓ n + 1)) ∧
        Game.advantage
            (ProbComp.eval (randomizedPrecompositionRealGame
              (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord
              (cbcMacFamily family) A n))
            (ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n)) ≤
          Game.advantage (ProbComp.eval (prfRealGame id family B n))
              (ProbComp.eval (prfIdealGame id id B n)) +
            Game.advantage (ProbComp.eval (prfRealGame id family C n))
              (ProbComp.eval (prfIdealGame id id C n)) +
            (q : ℝ≥0) ^ 2 * ((ℓ n : ℝ≥0) + 1) ^ 2 / 2 ^ n + (q.choose 2 : ℝ≥0) / 2 ^ n := by
  obtain ⟨B₀, C₀, hB₀, hC₀, hbound⟩ := exists_prefixFreeReductions_cmacIndependentMasks hlen hℓ hA
  refine ⟨cbcMacToPrfDistinguisher (fun i => ℓ i + 1) B₀,
    cbcMacToPrfDistinguisher (fun i => ℓ i + 1) C₀,
    isOraclePPT_cbcMacToPrfDistinguisher (by realize_ppt) hB₀.1,
    isOraclePPT_cbcMacToPrfDistinguisher (by realize_ppt) hC₀.1, fun n q hq => ?_⟩
  obtain ⟨hBq, hCq, hadv⟩ := hbound n q hq
  refine ⟨isQueryBounded_cbcMacToPrfDistinguisher _ B₀ hBq,
    isQueryBounded_cbcMacToPrfDistinguisher _ C₀ hCq, ?_⟩
  have hB := advantage_cbcMac_le hlen (fun i => ℓ i + 1) B₀ hBq (hB₀.2 n)
  have hC := advantage_cbcMac_le hlen (fun i => ℓ i + 1) C₀ hCq (hC₀.2 n)
  simp only [Nat.cast_add, Nat.cast_one] at hB hC
  refine hadv.trans ((add_le_add (add_le_add hB hC) le_rfl).trans_eq ?_)
  rw [add_add_add_comm, two_mul_cbcCollision_eq, add_assoc]

end Cslib.Crypto
