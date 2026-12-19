/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.TwinDH
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.TwinDH.PKE
import CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Twin Diffie–Hellman and Trapdoor Test: Concrete Executable and Boundary Tests

Executable `decide` and adaptive `ProbOracleComp` tests exercising `Cslib.Crypto.TwinDH`:

* **`ZMod 11` with non-identity generator `g = 2` (`x₁ = 3, x₂ = 7`, `X₁ = 6, X₂ = 3`):**
  - Honest triple `⟨8, 2, 1⟩` (`y = 4`) passes for all `11` scalars `r : ZMod 11`.
  - False-accept case 1 (`⟨8, 2, 9⟩`) passes for `0` scalars `r`.
  - False-accept case 2 (`⟨8, 5, 0⟩`) passes for the exact singleton `{4}` (`card = 1`).
  - Tight `Q = 3` batch (`⟨8, 5, 0⟩`, `⟨8, 5, 4⟩`, `⟨8, 5, 8⟩`): exact mismatch set `{4, 5, 10}`
    has cardinality `3 = Q` (showing the `Q / q` union bound is sharp).
* **Adaptive 3-query `ProbOracleComp` adversary over `ZMod 7`:** concrete `advZMod7` satisfying
  `IsQueryBounded 3`; evaluates against the all-`false` oracle `fun _ => false` (`PMF.pure false`)
  and disagrees with the trapdoor oracle on the exact scalar set `{0, 1, 6}` (`card = 3 ≤ 3`).
* **Negative boundary witnesses (`g = 0` over `ZMod 7` and composite modulus `ZMod 6`):**
  - For `g = 0` over `ZMod 7`, `trapdoorSecond 0 0 r s = 0` for all `r, s`, while
    `¬ isTwinDH 7 0 0 0 ⟨1, 0, 0⟩`.
  - Over composite `ZMod 6` (`g = 1, x₁ = 1, x₂ = 2`), zero divisors violate the `≤ 1` prime-order
    bound: false query `⟨1, 4, 2⟩` (`Z₁ - y * X₁ = 3`) passes for `{0, 2, 4}` (`card = 3 > 1`),
    and false query `⟨1, 3, 2⟩` (`Z₁ - y * X₁ = 2`) passes for `{0, 3}` (`card = 2 > 1`).
* **Word-level Strong Twin-DH (`CslibFrontier.Crypto.Computational.TwinDH.Strong`) client checks:**
  - Framing/decoding and `twinDHFunctionOracle` on `schnorrDecodableGroups` (`d23`, order `11` mod
    `23`) for honest, cheating, out-of-group, and malformed queries.
  - Concrete `1`-query `IsOraclePPTOn` adversary, direct `IsPPTOn`/`CDHAdversary.IsPPT`
    certificates, and `Q = 1` CDH reduction bounds (`1 / 11 + 2 / 2 ^ n`).
  - Exact `0`-query guesser probability (`131 / 1331`) on `d23`, `(11 : ℝ≥0)⁻¹` lower bound, and
    non-vacuity refutations for `StrongTwinDH` on fixed group descriptions.
* **Word-level Twin-DH KEM / Hashed ElGamal**
  (`CslibFrontier.Crypto.Computational.TwinDH.HashedElGamal`):
  - Correctness (`twinDHKEMDecapsWord_encapsWord`), out-of-group/malformed rejection, and
    challenge-ciphertext decapsulation refusal on `d23`.
  - Strict-(oracle-)PPT certificates (`isPPTOn_twinDHKEMKeyGenWordProb`,
    `isOraclePPTOn_twinDHKEMToStrongTwinDHWord`), concrete `Q = 1` `WordCDH`/`CDH` bounds,
    asymptotic `WordCDH.twinDHKEMROMINDCCA`/`CDH.twinDHKEMROMINDCCA` instantiations on `d23`, and
    non-vacuity refutations for fixed-group `TwinDHKEMROMINDCCA`.
* **Word-level Twin-DH PKE ROM IND-CCA integration**
  (`CslibFrontier.Crypto.Computational.TwinDH.PKE`):
  - Decryption correctness (`run_twinDHPKEDecryptFunctionOracle_of_mem_support`) and non-canonical /
    out-of-group rejection on `d23` paired with `Encryption.xorSymmetricCipher`.
  - Strict-(oracle-)PPT certificates (`isOraclePPTOn_twinDHPKEEncryptWordProb`,
    `isOraclePPTOn_twinDHPKEDecryptFunctionOracle`, `isOraclePPT_twinDHPKEToKEMHiddenBit`,
    `isOraclePPT_twinDHPKEToDEM`).
  - Concrete `Q = 1` (`q₁ = 0, q₂ = 1`) `WordCDH` + DEM and typed `CDH` + DEM bounds on `d23`,
    asymptotic `WordCDH.twinDHPKEROMINDCCA`/`CDH.twinDHPKEROMINDCCA`/
    `CDH.twinDHPKEROMINDCCA_of_oneTimeAE` instantiations on `d23`, and exact `= 1` malleable-DEM
    (`Encryption.xorSymmetricCipher`) non-vacuity refutations for every group family and setup.
-/

public section

namespace CslibFrontierTests.Crypto.TwinDH

open Cslib Cslib.Crypto.TwinDH

/-- Concrete 3-query batch over `ZMod 11` hitting three distinct trapdoor scalars `{4, 5, 10}`. -/
@[expose] def batchZMod11 : Fin 3 → TwinQuery (ZMod 11)
  | 0 => ⟨8, 5, 0⟩
  | 1 => ⟨8, 5, 4⟩
  | 2 => ⟨8, 5, 8⟩

/-- Exact Trapdoor Test and tight `Q = 3` batch over `ZMod 11` with non-`1` generator `g = 2`
(`x₁ = 3, x₂ = 7`, so `X₁ = 6, X₂ = 3`): honest `⟨8, 2, 1⟩` passes for all `11` scalars, case 1
`⟨8, 2, 9⟩` passes for `0`, case 2 `⟨8, 5, 0⟩` passes for `{4}`, and `batchZMod11` hits
`{4, 5, 10}` (`card = 3 = Q`). -/
theorem twindh_zmod11_exact_and_tight_batch :
    trapdoorSecond (2 : ZMod 11) (3 • (2 : ZMod 11)) (4 : ZMod 11) (trapdoorShift 3 7 4) =
      7 • (2 : ZMod 11) ∧
    (Finset.univ.filter fun r : ZMod 11 =>
      trapdoorTestBool r (trapdoorShift (3 : ZMod 11) 7 r)
        (⟨8, 2, 1⟩ : TwinQuery (ZMod 11)) = true).card = 11 ∧
    (Finset.univ.filter fun r : ZMod 11 =>
      trapdoorTestBool r (trapdoorShift (3 : ZMod 11) 7 r)
        (⟨8, 2, 9⟩ : TwinQuery (ZMod 11)) = true).card = 0 ∧
    (Finset.univ.filter fun r : ZMod 11 =>
      trapdoorTestBool r (trapdoorShift (3 : ZMod 11) 7 r)
        (⟨8, 5, 0⟩ : TwinQuery (ZMod 11)) = true) = {4} ∧
    (Finset.univ.filter fun r : ZMod 11 =>
      ∃ i : Fin 3, trapdoorTestBool r (trapdoorShift (3 : ZMod 11) 7 r) (batchZMod11 i) = true) =
        {4, 5, 10} ∧
    (Finset.univ.filter fun r : ZMod 11 =>
      ∃ i : Fin 3,
        trapdoorTestBool r (trapdoorShift (3 : ZMod 11) 7 r) (batchZMod11 i) = true).card =
        3 := by
  decide

/-- Concrete adaptive 3-query `ProbOracleComp` adversary over `ZMod 7` that halts with `true` on
the first false-accepting query and otherwise continues through `⟨3, 2, 4⟩`, `⟨3, 2, 1⟩`, and
`⟨3, 2, 5⟩`. -/
def advZMod7 : ProbOracleComp (fun _ : TwinQuery (ZMod 7) => Bool) Bool := do
  if ← ProbOracleComp.query ⟨3, 2, 4⟩ then
    return true
  else if ← ProbOracleComp.query ⟨3, 2, 1⟩ then
    return true
  else
    ProbOracleComp.query ⟨3, 2, 5⟩

private theorem evalRun_advZMod7 (O : TwinQuery (ZMod 7) → Bool) :
    ProbComp.eval (advZMod7.run fun qry => pure (O qry)) =
      PMF.pure (O ⟨3, 2, 4⟩ || O ⟨3, 2, 1⟩ || O ⟨3, 2, 5⟩) := by
  unfold advZMod7
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, pure_bind]
  cases O ⟨3, 2, 4⟩ with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, pure_bind]
    cases O ⟨3, 2, 1⟩ with
    | true => simp
    | false => simp

/-- Executable verification of `advZMod7` over `ZMod 7` (`x₁ = 2, x₂ = 5`): each of the three
queried triples fails `isTwinDH 7 1 2 5`, `advZMod7.IsQueryBounded 3` holds, evaluating `advZMod7`
under the all-`false` oracle returns `PMF.pure false`, and the trapdoor oracle flips the output on
the exact scalar set `{0, 1, 6}` (`card = 3`). -/
theorem twindh_zmod7_adaptive_tree_decide :
    ¬ isTwinDH 7 (1 : ZMod 7) 2 5 ⟨3, 2, 4⟩ ∧
    ¬ isTwinDH 7 (1 : ZMod 7) 2 5 ⟨3, 2, 1⟩ ∧
    ¬ isTwinDH 7 (1 : ZMod 7) 2 5 ⟨3, 2, 5⟩ ∧
    advZMod7.IsQueryBounded 3 ∧
    ProbComp.eval (advZMod7.run fun _ => pure false) = PMF.pure false ∧
    (Finset.univ.filter fun r : ZMod 7 =>
      trapdoorTestBool r (trapdoorShift (2 : ZMod 7) 5 r) (⟨3, 2, 4⟩ : TwinQuery (ZMod 7)) ||
        trapdoorTestBool r (trapdoorShift (2 : ZMod 7) 5 r) (⟨3, 2, 1⟩ : TwinQuery (ZMod 7)) ||
        trapdoorTestBool r (trapdoorShift (2 : ZMod 7) 5 r) (⟨3, 2, 5⟩ : TwinQuery (ZMod 7))) =
      {0, 1, 6} ∧
    (Finset.univ.filter fun r : ZMod 7 =>
      trapdoorTestBool r (trapdoorShift (2 : ZMod 7) 5 r) (⟨3, 2, 4⟩ : TwinQuery (ZMod 7)) ||
        trapdoorTestBool r (trapdoorShift (2 : ZMod 7) 5 r) (⟨3, 2, 1⟩ : TwinQuery (ZMod 7)) ||
        trapdoorTestBool r (trapdoorShift (2 : ZMod 7) 5 r) (⟨3, 2, 5⟩ : TwinQuery (ZMod 7))).card =
      3 := by
  have hnot : ∀ z₂ : ZMod 7, ¬ isTwinDH 7 (1 : ZMod 7) 2 5 ⟨3, 2, z₂⟩ := by
    rintro z₂ ⟨y, hY, hZ₁, _⟩
    have hy : y = 3 := by simpa only [smul_eq_mul, mul_one] using hY.symm
    subst hy
    dsimp only at hZ₁
    exact absurd hZ₁ (by decide)
  have hqb : advZMod7.IsQueryBounded 3 := by
    refine OracleComp.IsCostBounded.liftBind (Sum.inr (⟨3, 2, 4⟩ : TwinQuery (ZMod 7)))
      _ 2 fun b₁ => ?_
    cases b₁ with
    | true => exact .pure true 2
    | false =>
      refine OracleComp.IsCostBounded.liftBind (Sum.inr (⟨3, 2, 1⟩ : TwinQuery (ZMod 7)))
        _ 1 fun b₂ => ?_
      cases b₂ with
      | true => exact .pure true 1
      | false =>
        simpa using ProbOracleComp.IsQueryBounded.query
          (spec := fun _ : TwinQuery (ZMod 7) => Bool) (⟨3, 2, 5⟩ : TwinQuery (ZMod 7))
  have hf : ProbComp.eval (advZMod7.run fun _ => pure false) = PMF.pure false := by
    rw [evalRun_advZMod7 (fun _ => false)]
    rfl
  exact ⟨hnot 4, hnot 1, hnot 5, hqb, hf, by decide, by decide⟩

/-- Negative boundary witnesses:
* Degenerate `g = 0` over `ZMod 7`: `trapdoorSecond 0 0 r s = 0` for all `r, s`, while
  `⟨1, 0, 0⟩` is not a Twin-DH triple.
* Composite modulus `ZMod 6` (`g = 1, x₁ = 1, x₂ = 2`): zero divisors break the prime-order `≤ 1`
  false-accept bound (`⟨1, 4, 2⟩` passes for `{0, 2, 4}`, `card = 3 > 1`; `⟨1, 3, 2⟩` passes for
  `{0, 3}`, `card = 2 > 1`), while neither query satisfies `isTwinDH`. -/
theorem twindh_negative_g_zero_and_zmod6 :
    (∀ r s : ZMod 7, trapdoorSecond (0 : ZMod 7) 0 r s = 0) ∧
    ¬ isTwinDH 7 (0 : ZMod 7) 0 0 ⟨1, 0, 0⟩ ∧
    ¬ isTwinDH 6 (1 : ZMod 6) 1 2 ⟨1, 4, 2⟩ ∧
    (Finset.univ.filter fun r : ZMod 6 =>
      trapdoorTestBool r (trapdoorShift (1 : ZMod 6) 2 r)
        (⟨1, 4, 2⟩ : TwinQuery (ZMod 6)) = true) = {0, 2, 4} ∧
    (Finset.univ.filter fun r : ZMod 6 =>
      trapdoorTestBool r (trapdoorShift (1 : ZMod 6) 2 r)
        (⟨1, 4, 2⟩ : TwinQuery (ZMod 6)) = true).card = 3 ∧
    ¬ isTwinDH 6 (1 : ZMod 6) 1 2 ⟨1, 3, 2⟩ ∧
    (Finset.univ.filter fun r : ZMod 6 =>
      trapdoorTestBool r (trapdoorShift (1 : ZMod 6) 2 r)
        (⟨1, 3, 2⟩ : TwinQuery (ZMod 6)) = true) = {0, 3} ∧
    (Finset.univ.filter fun r : ZMod 6 =>
      trapdoorTestBool r (trapdoorShift (1 : ZMod 6) 2 r)
        (⟨1, 3, 2⟩ : TwinQuery (ZMod 6)) = true).card = 2 := by
  refine ⟨by decide, ?_, ?_, by decide, by decide, ?_, by decide, by decide⟩
  · rintro ⟨y, hY, _, _⟩
    simp only [smul_zero] at hY
    exact absurd hY (by decide)
  · rintro ⟨y, hY, hZ₁, _⟩
    have hy : y = 1 := by simpa only [smul_eq_mul, mul_one] using hY.symm
    subst hy
    exact absurd hZ₁ (by decide)
  · rintro ⟨y, hY, hZ₁, _⟩
    have hy : y = 1 := by simpa only [smul_eq_mul, mul_one] using hY.symm
    subst hy
    exact absurd hZ₁ (by decide)

/-! ### Word-level Strong Twin-DH client checks (`TwinDH.Strong`) -/

section StrongTwinDHChecks

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def oneQueryStrongAdv (F : DecodablePrimeOrderGroupFamily) :
    F.StrongTwinDHAdversary := fun x => do
  let _ ← queryTwinDHWord x.challengePublic x.leftPublic x.rightPublic
  return encTwinDHResponse ⟨x.leftPublic, x.rightPublic⟩

-- Wire codecs and `twinDHFunctionOracle` on `d23` (`x₁ = 3, x₂ = 7, y = 4`).
example :
    (queryTwinDHWord
        (schnorrDecodableGroups.encode d23
          ((4 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23))
        (schnorrDecodableGroups.encode d23
          (((3 * 4 : ZMod (schnorrDecodableGroups.order d23))) •
            schnorrDecodableGroups.generator d23))
        (schnorrDecodableGroups.encode d23
          (((7 * 4 : ZMod (schnorrDecodableGroups.order d23))) •
            schnorrDecodableGroups.generator d23))).run
      (fun req => pure (schnorrDecodableGroups.twinDHFunctionOracle d23
        ((3 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23)
        ((7 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23)
        req.2)) = pure true ∧
    (queryTwinDHWord (5 : ℕ).bits
        (schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23))
        (schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23))).run
      (fun req => pure (schnorrDecodableGroups.twinDHFunctionOracle d23
        ((3 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23)
        ((7 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23)
        req.2)) = pure false ∧
    schnorrDecodableGroups.twinDHFunctionOracle d23
      (schnorrDecodableGroups.generator d23) (schnorrDecodableGroups.generator d23) [] =
      encBool false ∧
    (queryTwinDHWord
        (schnorrDecodableGroups.encode d23
          ((4 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23))
        (schnorrDecodableGroups.encode d23
          (((3 * 4 : ZMod (schnorrDecodableGroups.order d23))) •
            schnorrDecodableGroups.generator d23))
        (schnorrDecodableGroups.encode d23 0)).run
      (fun req => pure (schnorrDecodableGroups.twinDHFunctionOracle d23
        ((3 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23)
        ((7 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23)
        req.2)) = pure false := by
  let g := schnorrDecodableGroups.generator d23
  let q := schnorrDecodableGroups.order d23
  have h5 : schnorrDecodableGroups.isElem (d23, (5 : ℕ).bits) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have h5dec : schnorrDecodableGroups.decode d23 (5 : ℕ).bits = none :=
    schnorrDecodableGroups.decode_eq_none_iff.mpr
      ((schnorrDecodableGroups.isElem_eq_false_iff _ _).mp h5)
  have hhon : isTwinDH q g ((3 : ZMod q) • g) ((7 : ZMod q) • g)
      ⟨(4 : ZMod q) • g, ((3 * 4 : ZMod q)) • g, ((7 * 4 : ZMod q)) • g⟩ := by
    refine ⟨4, rfl, ?_, ?_⟩
    · dsimp only
      rw [mul_comm, mul_smul]
    · dsimp only
      rw [mul_comm, mul_smul]
  have hcheat : ¬ isTwinDH q g ((3 : ZMod q) • g) ((7 : ZMod q) • g)
      ⟨(4 : ZMod q) • g, ((3 * 4 : ZMod q)) • g, 0⟩ := by
    rintro ⟨y, hY, _, hZ₂⟩
    have hy : y = 4 := smul_left_injective (ZMod q) (schnorrDecodableGroups.generator_ne_zero d23)
      hY.symm
    subst hy
    have hz : ((7 * 4 : ZMod q)) = 0 := by
      have h0 : (0 : schnorrDecodableGroups.Carrier d23) = (0 : ZMod q) • g := (zero_smul _ _).symm
      rw [h0] at hZ₂
      exact smul_left_injective (ZMod q) (schnorrDecodableGroups.generator_ne_zero d23)
        (by simpa only [mul_comm, mul_smul] using hZ₂.symm)
    revert hz
    change ((7 * 4 : ZMod 11) ≠ 0)
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [DecodablePrimeOrderGroupFamily.run_queryTwinDHWord_real,
      DecodablePrimeOrderGroupFamily.twinDHOraclePred_encode, PFunctor.FreeM.pure_inj,
      realTwinDHOracle_eq_true_iff]
    exact hhon
  · simp only [DecodablePrimeOrderGroupFamily.run_queryTwinDHWord_real,
      schnorrDecodableGroups.twinDHOraclePred_of_decode_eq_none _ _ _ (Or.inl h5dec)]
  · exact schnorrDecodableGroups.twinDHFunctionOracle_of_ne _ _ _ (by decide)
  · simp only [DecodablePrimeOrderGroupFamily.run_queryTwinDHWord_real,
      DecodablePrimeOrderGroupFamily.twinDHOraclePred_encode, PFunctor.FreeM.pure_inj]
    rw [Bool.eq_false_iff, ne_eq, realTwinDHOracle_eq_true_iff]
    exact hcheat

-- Certified `1`-query `IsOraclePPTOn` adversary, `IsPPTOn`/`CDHAdversary.IsPPT` witnesses, and
-- concrete `Q = 1` Strong Twin-DH → WordCDH/CDH bounds on `d23` (`order d23 = 11`, nontrivial
-- for `n = 2` since `1 / 11 + 2 / 2 ^ 2 = 13 / 22 < 1`).
example (n : ℕ) :
    IsOraclePPTOn (encStrongTwinDHInput schnorrDecodableGroups.toPrimeOrderGroupFamily) encBits
      (oneQueryStrongAdv schnorrDecodableGroups) ∧
    IsPPTOn schnorrDecodableGroups.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => schnorrDecodableGroups.strongTwinDHToCDHWord
        (oneQueryStrongAdv schnorrDecodableGroups) x.1 x.2) ∧
    (schnorrDecodableGroups.strongTwinDHToTypedCDH
      (oneQueryStrongAdv schnorrDecodableGroups)).IsPPT ∧
    (1 : ℝ≥0) / 11 + 2 / 2 ^ 2 < 1 ∧
    Game.succProbability (schnorrDecodableGroups.strongTwinDHWordGame (fun _ => PMF.pure d23)
      (oneQueryStrongAdv schnorrDecodableGroups) n) ≤
      Game.succProbability (schnorrDecodableGroups.toPrimeOrderGroupFamily.cdhWordGame
        (fun _ => PMF.pure d23) (schnorrDecodableGroups.strongTwinDHToCDHWord
          (oneQueryStrongAdv schnorrDecodableGroups)) n) + (1 : ℝ≥0) / 11 + 2 / 2 ^ n ∧
    Game.succProbability (schnorrDecodableGroups.strongTwinDHWordGame (fun _ => PMF.pure d23)
      (oneQueryStrongAdv schnorrDecodableGroups) n) ≤
      Game.succProbability (schnorrDecodableGroups.toPrimeOrderGroupFamily.cdhGame
        (fun _ => PMF.pure d23) (schnorrDecodableGroups.strongTwinDHToTypedCDH
          (oneQueryStrongAdv schnorrDecodableGroups)) n) + (1 : ℝ≥0) / 11 + 2 / 2 ^ n := by
  have hppt : IsOraclePPTOn
      (encStrongTwinDHInput schnorrDecodableGroups.toPrimeOrderGroupFamily) encBits
      (oneQueryStrongAdv schnorrDecodableGroups) := by
    realize_ppt [oneQueryStrongAdv]
  have hm : ∀ d ∈ (PMF.pure d23).support, 11 ≤ schnorrDecodableGroups.order d := fun d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    rfl
  have hQ : ∀ d ∈ (PMF.pure d23).support,
      ∀ x₁ x₂ y : ZMod (schnorrDecodableGroups.order d),
        (oneQueryStrongAdv schnorrDecodableGroups
          ⟨n, d, schnorrDecodableGroups.encode d (x₁ • schnorrDecodableGroups.generator d),
            schnorrDecodableGroups.encode d (x₂ • schnorrDecodableGroups.generator d),
            schnorrDecodableGroups.encode d
              (y • schnorrDecodableGroups.generator d)⟩).IsQueryBounded 1 := by
    rintro d hd x₁ x₂ y
    rw [oneQueryStrongAdv]
    refine (OracleComp.IsCostBounded.bind ?_ fun _ => .pure _ 0)
    rw [queryTwinDHWord, OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  refine ⟨hppt, schnorrDecodableGroups.isPPTOn_strongTwinDHToCDHWord hppt,
    schnorrDecodableGroups.isPPT_strongTwinDHToTypedCDH hppt, by norm_num, ?_, ?_⟩
  · simpa using schnorrDecodableGroups.succProbability_strongTwinDHWordGame_le
      (fun _ => PMF.pure d23) (oneQueryStrongAdv schnorrDecodableGroups) (n := n) (m := 11)
      (Q := 1) (by decide) (by simpa using hm) (by simpa [PMF.support_pure] using hQ)
  · simpa using schnorrDecodableGroups.succProbability_strongTwinDHWordGame_le_cdhGame
      (fun _ => PMF.pure d23) (oneQueryStrongAdv schnorrDecodableGroups) (n := n) (m := 11)
      (Q := 1) (by decide) (by simpa using hm) (by simpa [PMF.support_pure] using hQ)

-- Exact `0`-query guesser probability (`131 / 1331`) on `d23` and non-vacuity refutations.
example (n : ℕ) (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    Game.succProbability (schnorrDecodableGroups.strongTwinDHWordExperiment n d23
      schnorrDecodableGroups.strongTwinDHZeroGuesser) = 131 / 1331 ∧
    (1 : ℝ≥0) / 11 ≤
      Game.succProbability (schnorrDecodableGroups.strongTwinDHWordGame (fun _ => PMF.pure d23)
        schnorrDecodableGroups.strongTwinDHZeroGuesser n) ∧
    ¬ schnorrDecodableGroups.StrongTwinDH (fun _ => PMF.pure d23) ∧
    ¬ F.StrongTwinDH (fun _ => PMF.pure d) := by
  have hexact : Game.succProbability (schnorrDecodableGroups.strongTwinDHWordExperiment n d23
      schnorrDecodableGroups.strongTwinDHZeroGuesser) = 131 / 1331 := by
    rw [schnorrDecodableGroups.succProbability_strongTwinDHWordExp_zeroGuesser]
    apply NNReal.eq
    change ((((11 : ℝ≥0) ^ 2 + 11 - 1 : ℝ≥0) / (11 : ℝ≥0) ^ 3 : ℝ≥0) : ℝ) = (131 : ℝ) / 1331
    rw [NNReal.coe_div, NNReal.coe_sub (by norm_num)]
    norm_num
  have hlow : (1 : ℝ≥0) / 11 ≤
      Game.succProbability (schnorrDecodableGroups.strongTwinDHWordGame (fun _ => PMF.pure d23)
        schnorrDecodableGroups.strongTwinDHZeroGuesser n) := by
    simpa [one_div] using
      schnorrDecodableGroups.inv_le_succProbability_strongTwinDHWordGame_zeroGuesser
        (fun _ => PMF.pure d23) (n := n) (M := 11)
        fun d hd => by
          simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
          subst hd
          rfl
  have hnot (F' : DecodablePrimeOrderGroupFamily) (d' : F'.Desc) :
      ¬ F'.StrongTwinDH (fun _ => PMF.pure d') := by
    intro hstrong
    have hneg := hstrong F'.strongTwinDHZeroGuesser F'.isOraclePPTOn_strongTwinDHZeroGuesser
    have hconst : Negligible (fun _ => (F'.order d' : ℝ≥0)⁻¹) :=
      negligible_of_le hneg fun k =>
        F'.inv_le_succProbability_strongTwinDHWordGame_zeroGuesser (fun _ => PMF.pure d')
          (n := k) (M := F'.order d') fun d'' hd'' => by
            simp only [PMF.support_pure, Set.mem_singleton_iff] at hd''
            subst hd''
            exact le_rfl
    exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (F'.prime_order d').ne_zero))
      hconst
  exact ⟨hexact, hlow, hnot schnorrDecodableGroups d23, hnot F d⟩

end StrongTwinDHChecks

/-! ### Word-level Twin-DH KEM / Hashed ElGamal checks (`TwinDH.HashedElGamal`) -/

section TwinDHKEMChecks

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private def kemChallengeFieldsDecoder :
    Decoder (encProd encBits (encProd encBits (encProd encBits encBits))) :=
  Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))

private theorem kemChallengeFieldsDecoder_dropDelimited (F : PrimeOrderGroupFamily)
    (d : F.Desc) (X₁ X₂ cStar key : List Bool) :
    kemChallengeFieldsDecoder.decode (dropDelimited (encTwinDHKEMChallenge F
      ⟨d, X₁, X₂, cStar, key⟩)) = (X₁, X₂, cStar, key) := by
  rw [encTwinDHKEMChallenge_apply, encProd_apply, dropDelimited_delimit_append,
    kemChallengeFieldsDecoder, Decoder.decode_enc]

private theorem computableInPolyTime_kemChallengeDecoder :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => kemChallengeFieldsDecoder.decode (dropDelimited p.2))
      (encProd encUnary encBits)
      (encProd encBits (encProd encBits (encProd encBits encBits))) :=
  kemChallengeFieldsDecoder.computableInPolyTime.comp
    (Internal.DecoderWords.dropDelimited_degree.computableInPolyTime.comp
      (by polytime : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
        (encProd encUnary encBits) encBits))

private def oneQueryDHKEMAdv : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool :=
  fun _ w => do
    let rest := kemChallengeFieldsDecoder.decode (dropDelimited w)
    let _ ← List.take 1 <$> ProbOracleComp.query
      (.hash, encTwinOracleQuery ⟨rest.2.2.1, rest.1, rest.2.1⟩)
    return !rest.2.2.2.isEmpty

private theorem isOraclePPT_oneQueryDHKEMAdv : IsOraclePPT encBool oneQueryDHKEMAdv := by
  have _ := computableInPolyTime_kemChallengeDecoder
  have henc := encTwinOracleQuery_mk_polyTime
    (by polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool => (kemChallengeFieldsDecoder.decode (dropDelimited p.2)).2.2.1)
      (encProd encUnary encBits) encBits)
    (by polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool => (kemChallengeFieldsDecoder.decode (dropDelimited p.2)).1)
      (encProd encUnary encBits) encBits)
    (by polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool => (kemChallengeFieldsDecoder.decode (dropDelimited p.2)).2.1)
      (encProd encUnary encBits) encBits)
  have _ : IsOraclePPTOn (encProd encUnary encBits) encBits (fun p =>
      List.take 1 <$> ProbOracleComp.query
        (spec := fun _ : TwinDHKEMOp × List Bool => List Bool)
        (.hash, encTwinOracleQuery
          ⟨(kemChallengeFieldsDecoder.decode (dropDelimited p.2)).2.2.1,
            (kemChallengeFieldsDecoder.decode (dropDelimited p.2)).1,
            (kemChallengeFieldsDecoder.decode (dropDelimited p.2)).2.1⟩)) :=
    IsOraclePPTOn.query_take TwinDHKEMOp.hash henc.encoding_comp (ComputableInPolyTime.const 1)
  realize_ppt [oneQueryDHKEMAdv]

private def twinDHKEMZeroChallengeAdv (c0 : List Bool) :
    ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool := fun _ w => do
  let rest := kemChallengeFieldsDecoder.decode (dropDelimited w)
  if rest.2.2.1 == c0 then
    let h ← List.take 1 <$> ProbOracleComp.query (.hash, encTwinOracleQuery ⟨c0, c0, c0⟩)
    return (h == rest.2.2.2)
  else
    return false

private theorem isOraclePPT_twinDHKEMZeroChallengeAdv (c0 : List Bool) :
    IsOraclePPT encBool (twinDHKEMZeroChallengeAdv c0) := by
  have _ := computableInPolyTime_kemChallengeDecoder
  have _ : IsOraclePPTOn (encProd encUnary encBits) encBits (fun _ =>
      List.take 1 <$> ProbOracleComp.query
        (spec := fun _ : TwinDHKEMOp × List Bool => List Bool)
        (.hash, encTwinOracleQuery ⟨c0, c0, c0⟩)) :=
    IsOraclePPTOn.query_take TwinDHKEMOp.hash (ComputableInPolyTime.const _)
      (ComputableInPolyTime.const 1)
  realize_ppt [twinDHKEMZeroChallengeAdv]

-- Correctness, subgroup validation, out-of-group/malformed rejection, and challenge-ciphertext
-- refusal on `d23` (`x₁ = 3, x₂ = 7, y = 4`).
example {m : ℕ} (H : TwinQuery (schnorrDecodableGroups.Carrier d23) → BitString m) :
    let q := schnorrDecodableGroups.order d23
    let g := schnorrDecodableGroups.generator d23
    let x₁ : ZMod q := 3
    let x₂ : ZMod q := 7
    let y : ZMod q := 4
    let out := schnorrDecodableGroups.twinDHKEMEncapsWord d23 H (x₁ • g) (x₂ • g) y
    schnorrDecodableGroups.twinDHKEMDecapsWord d23 H x₁ x₂ out.ciphertext = some out.key ∧
    schnorrDecodableGroups.twinDHKEMDecapsWord d23 H x₁ x₂ (5 : ℕ).bits = none ∧
    schnorrDecodableGroups.twinDHKEMROAnswer d23 H [] = [] ∧
    schnorrDecodableGroups.twinDHKEMROAnswer d23 H
      (encTwinOracleQuery ⟨(5 : ℕ).bits, schnorrDecodableGroups.encode d23 g,
        schnorrDecodableGroups.encode d23 g⟩) = [] ∧
    schnorrDecodableGroups.twinDHKEMCCAWordAnswer d23 H x₁ x₂ out.ciphertext
      (.decaps, out.ciphertext) = [] ∧
    schnorrDecodableGroups.twinDHKEMCCAWordAnswer d23 H x₁ x₂ out.ciphertext
      (.decaps, (5 : ℕ).bits) = [] ∧
    schnorrDecodableGroups.twinDHKEMCCAWordAnswer d23 H x₁ x₂ out.ciphertext
      (.decaps, schnorrDecodableGroups.encode d23 g) =
        encSilentOption encBits (some (List.ofFn (H ⟨g, x₁ • g, x₂ • g⟩))) := by
  have h5 : schnorrDecodableGroups.isElem (d23, (5 : ℕ).bits) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have h5dec : schnorrDecodableGroups.decode d23 (5 : ℕ).bits = none :=
    schnorrDecodableGroups.decode_eq_none_iff.mpr
      ((schnorrDecodableGroups.isElem_eq_false_iff _ _).mp h5)
  have hne : schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23) ≠
      schnorrDecodableGroups.encode d23
        ((4 : ZMod (schnorrDecodableGroups.order d23)) •
          schnorrDecodableGroups.generator d23) := by
    intro h
    have h4 : (1 : ZMod (schnorrDecodableGroups.order d23)) •
        schnorrDecodableGroups.generator d23 =
        (4 : ZMod (schnorrDecodableGroups.order d23)) •
          schnorrDecodableGroups.generator d23 := by
      simpa only [one_smul] using schnorrDecodableGroups.encode_injective d23 h
    have hz : (1 : ZMod (schnorrDecodableGroups.order d23)) = 4 :=
      smul_left_injective _ (schnorrDecodableGroups.generator_ne_zero d23) h4
    revert hz
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact DecodablePrimeOrderGroupFamily.twinDHKEMDecapsWord_encapsWord _ d23 H 3 7 4
  · exact DecodablePrimeOrderGroupFamily.twinDHKEMDecapsWord_of_not_isElem _ d23 H 3 7 h5
  · exact DecodablePrimeOrderGroupFamily.twinDHKEMROAnswer_of_ne _ d23 H (fun h => by
      have hlen := congrArg List.length h
      rw [encTwinOracleQuery_apply, Turing.MultiTapeTM.length_encProd] at hlen
      simp only [List.length_nil] at hlen
      omega)
  · exact DecodablePrimeOrderGroupFamily.twinDHKEMROAnswer_of_decode_eq_none _ d23 H
      (Or.inl (by
        rw [twinOracleQueryDecoder.decode_enc]
        exact h5dec))
  · exact DecodablePrimeOrderGroupFamily.twinDHKEMCCAWordAnswer_decaps_self _ d23 H 3 7 _
  · rw [DecodablePrimeOrderGroupFamily.twinDHKEMCCAWordAnswer_decaps_of_ne _ d23 H 3 7
      (by
        rintro h
        have hct : (5 : ℕ).bits = _ := h
        have hmem : schnorrDecodableGroups.isElem (d23, (5 : ℕ).bits) = true := by
          rw [hct, DecodablePrimeOrderGroupFamily.twinDHKEMEncapsWord_ciphertext]
          exact schnorrDecodableGroups.isElem_encode _ _
        simp only [h5, Bool.false_eq_true] at hmem)]
    rw [DecodablePrimeOrderGroupFamily.twinDHKEMDecapsWord_of_not_isElem _ d23 H 3 7 h5]
    rfl
  · simp only [DecodablePrimeOrderGroupFamily.twinDHKEMEncapsWord_ciphertext]
    rw [DecodablePrimeOrderGroupFamily.twinDHKEMCCAWordAnswer_decaps_of_ne _ d23 H 3 7 hne,
      DecodablePrimeOrderGroupFamily.twinDHKEMDecapsWord_encode]

-- Uniform strict-(oracle-)PPT certificates and concrete `Q = 1` `WordCDH` / `CDH` bounds on
-- `d23` (`order d23 = 11`, nontrivial for `n = 6` since `1 / 11 + 8 / 2 ^ 6 < 1`).
example (n : ℕ) :
    IsPPTOn (encProd encUnary schnorrDecodableGroups.encDesc)
      DecodablePrimeOrderGroupFamily.encTwinDHKEMKeyPair
      (fun x => schnorrDecodableGroups.twinDHKEMKeyGenWordProb x.1 x.2) ∧
    IsOraclePPTOn (encStrongTwinDHInput schnorrDecodableGroups.toPrimeOrderGroupFamily) encBits
      (schnorrDecodableGroups.twinDHKEMToStrongTwinDHWord id oneQueryDHKEMAdv) ∧
    (1 : ℝ≥0) / 11 + 8 / 2 ^ 6 < 1 ∧
    Game.advantage
        (schnorrDecodableGroups.twinDHKEMCCAWordGame (fun _ => PMF.pure d23) id
          oneQueryDHKEMAdv true n)
        (schnorrDecodableGroups.twinDHKEMCCAWordGame (fun _ => PMF.pure d23) id
          oneQueryDHKEMAdv false n) ≤
      Game.succProbability (schnorrDecodableGroups.toPrimeOrderGroupFamily.cdhWordGame
        (fun _ => PMF.pure d23)
        (schnorrDecodableGroups.strongTwinDHToCDHWord
          (schnorrDecodableGroups.twinDHKEMToStrongTwinDHWord id oneQueryDHKEMAdv)) n) +
        (1 : ℝ≥0) / 11 + 8 / 2 ^ n ∧
    Game.advantage
        (schnorrDecodableGroups.twinDHKEMCCAWordGame (fun _ => PMF.pure d23) id
          oneQueryDHKEMAdv true n)
        (schnorrDecodableGroups.twinDHKEMCCAWordGame (fun _ => PMF.pure d23) id
          oneQueryDHKEMAdv false n) ≤
      Game.succProbability (schnorrDecodableGroups.toPrimeOrderGroupFamily.cdhGame
        (fun _ => PMF.pure d23)
        (schnorrDecodableGroups.strongTwinDHToTypedCDH
          (schnorrDecodableGroups.twinDHKEMToStrongTwinDHWord id oneQueryDHKEMAdv)) n) +
        (1 : ℝ≥0) / 11 + 8 / 2 ^ n := by
  have hpptKG : IsPPTOn (encProd encUnary schnorrDecodableGroups.encDesc)
      DecodablePrimeOrderGroupFamily.encTwinDHKEMKeyPair
      (fun x => schnorrDecodableGroups.twinDHKEMKeyGenWordProb x.1 x.2) :=
    schnorrDecodableGroups.isPPTOn_twinDHKEMKeyGenWordProb
      (by polytime : ComputableInPolyTime (fun x : ℕ × schnorrDecodableGroups.Desc => x.1)
        (encProd encUnary schnorrDecodableGroups.encDesc) encUnary)
      (by polytime : ComputableInPolyTime (fun x : ℕ × schnorrDecodableGroups.Desc => x.2)
        (encProd encUnary schnorrDecodableGroups.encDesc) schnorrDecodableGroups.encDesc)
  have hpptRed := schnorrDecodableGroups.isOraclePPTOn_twinDHKEMToStrongTwinDHWord
    isOraclePPT_oneQueryDHKEMAdv ComputableInPolyTime.id'
  have hm : ∀ d ∈ (PMF.pure d23).support, 11 ≤ schnorrDecodableGroups.order d := fun d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    rfl
  have hQ : ∀ d ∈ (PMF.pure d23).support,
      ∀ x₁ x₂ y : ZMod (schnorrDecodableGroups.order d), ∀ key : List Bool,
        key.length = id n →
          (oneQueryDHKEMAdv n (encTwinDHKEMChallenge
            schnorrDecodableGroups.toPrimeOrderGroupFamily
            ⟨d, schnorrDecodableGroups.encode d (x₁ • schnorrDecodableGroups.generator d),
              schnorrDecodableGroups.encode d (x₂ • schnorrDecodableGroups.generator d),
              schnorrDecodableGroups.encode d (y • schnorrDecodableGroups.generator d),
              key⟩)).IsQueryBounded 1 := by
    rintro d _ x₁ x₂ y key _
    rw [oneQueryDHKEMAdv]
    exact (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
      .pure _ 0).mono (le_refl 1)
  refine ⟨hpptKG, hpptRed, by norm_num, ?_, ?_⟩
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using
      schnorrDecodableGroups.advantage_twinDHKEMCCAWordGame_le_cdhWordGame
        (fun _ => PMF.pure d23) id oneQueryDHKEMAdv (n := n) (m := 11) (Q := 1)
        (by decide) hm hQ
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using
      schnorrDecodableGroups.advantage_twinDHKEMCCAWordGame_le_cdhGame
        (fun _ => PMF.pure d23) id oneQueryDHKEMAdv (n := n) (m := 11) (Q := 1)
        (by decide) hm hQ

private theorem twinDHKEMCCAWordGameAt_zeroChallengeAdv
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (bit : Bool) (n : ℕ) :
    (F.twinDHKEMCCAWordGameAt (fun _ => 1) (twinDHKEMZeroChallengeAdv (F.encode d 0))
        bit n d) true =
      (if bit then (1 : ℝ≥0∞) else (2 : ℝ≥0∞)⁻¹) *
        ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).map
          (Nat.cast : ℕ → ZMod (F.order d))) 0 := by
  let c0 := F.encode d 0
  let _ : Fintype (F.Carrier d) :=
    Fintype.ofBijective _ (F.toPrimeOrderGroupFamily.smul_generator_bijective d)
  let _ : Fintype (TwinQuery (F.Carrier d)) :=
    Fintype.ofEquiv (F.Carrier d × F.Carrier d × F.Carrier d)
      ⟨fun (Y, Z₁, Z₂) => ⟨Y, Z₁, Z₂⟩, fun q => (q.Y, q.Z₁, q.Z₂),
        fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  have hbit (x₁ x₂ y : ℕ) (H : TwinQuery (F.Carrier d) → BitString 1) :
      (ProbComp.eval (ProbComp.uniform (BitString 1))).bind (fun random =>
        let out := F.twinDHKEMEncapsWord d H
          ((x₁ : ZMod (F.order d)) • F.generator d)
          ((x₂ : ZMod (F.order d)) • F.generator d) (y : ZMod (F.order d))
        ProbComp.eval ((twinDHKEMZeroChallengeAdv c0 n (encTwinDHKEMChallenge
          F.toPrimeOrderGroupFamily
          ⟨d, F.encode d ((x₁ : ZMod (F.order d)) • F.generator d),
            F.encode d ((x₂ : ZMod (F.order d)) • F.generator d),
            out.ciphertext, if bit then out.key else List.ofFn random⟩)).run fun req =>
          pure (F.twinDHKEMCCAWordAnswer d H (x₁ : ZMod (F.order d)) (x₂ : ZMod (F.order d))
            out.ciphertext req))) true =
        if (y : ZMod (F.order d)) = 0 then
          if bit then (1 : ℝ≥0∞) else (2 : ℝ≥0∞)⁻¹
        else 0 := by
    dsimp only [twinDHKEMZeroChallengeAdv]
    simp only [kemChallengeFieldsDecoder_dropDelimited,
      DecodablePrimeOrderGroupFamily.twinDHKEMEncapsWord_ciphertext,
      DecodablePrimeOrderGroupFamily.twinDHKEMEncapsWord_key]
    by_cases hy : (y : ZMod (F.order d)) = 0
    · simp only [hy, zero_smul, c0, beq_self_eq_true, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, map_pure, pure_bind,
        DecodablePrimeOrderGroupFamily.twinDHKEMCCAWordAnswer_hash, ProbComp.eval_pure,
        DecodablePrimeOrderGroupFamily.twinDHKEMROAnswer_encTwinOracleQuery,
        List.take_of_length_le (by simp only [List.length_ofFn, le_refl] :
          (List.ofFn (H _)).length ≤ 1)]
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_apply, ProbComp.eval_uniform,
          PMF.uniformOfFintype_apply, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, pow_one, Nat.cast_ofNat, PMF.pure_apply]
        rw [tsum_eq_single (H ⟨0, 0, 0⟩)]
        · simp only [beq_self_eq_true, ↓reduceIte, mul_one]
        · intro r hr
          have hne : (List.ofFn (H ⟨0, 0, 0⟩) == List.ofFn r) = false :=
            beq_false_of_ne fun heq => hr (List.ofFn_injective heq).symm
          simp only [hne, Bool.true_eq_false, ↓reduceIte, mul_zero]
      · simp only [↓reduceIte, beq_self_eq_true, PMF.pure_apply, PMF.bind_const]
    · have hc0 : c0 = F.encode d ((0 : ZMod (F.order d)) • F.generator d) :=
        (congrArg (F.encode d) (zero_smul (ZMod (F.order d)) (F.generator d))).symm
      have hne : F.encode d ((y : ZMod (F.order d)) • F.generator d) ≠ c0 := fun h =>
        hy (F.toPrimeOrderGroupFamily.smul_generator_injective d
          (F.encode_injective d (h.trans hc0)))
      simp only [hy, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true, ProbOracleComp.run_pure,
        ProbComp.eval_pure, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false]
  rw [F.twinDHKEMCCAWordGameAt_eq (fun _ => 1) (twinDHKEMZeroChallengeAdv c0) bit n d]
  simp only [PMF.bind_apply, hbit, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.map_apply]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  by_cases ha : (a : ZMod (F.order d)) = 0
  · simp only [ha, ↓reduceIte, mul_comm]
  · simp only [ha, ↓reduceIte, Ne.symm ha, mul_zero]

private theorem neg_twinDHKEMROMINDCCA (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    ¬ F.TwinDHKEMROMINDCCA (fun _ => PMF.pure d) (fun _ => 1) := by
  intro hcca
  let c0 := F.encode d 0
  have hneg := hcca (twinDHKEMZeroChallengeAdv c0) (isOraclePPT_twinDHKEMZeroChallengeAdv c0)
  have hlow : ∀ n, (1 / 2 : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ ≤
      Game.advantage
        (F.twinDHKEMCCAWordGame (fun _ => PMF.pure d) (fun _ => 1)
          (twinDHKEMZeroChallengeAdv c0) true n)
        (F.twinDHKEMCCAWordGame (fun _ => PMF.pure d) (fun _ => 1)
          (twinDHKEMZeroChallengeAdv c0) false n) + (1 / 2 : ℝ≥0) ^ n := by
    intro n
    let p0 := ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).map
      (Nat.cast : ℕ → ZMod (F.order d))) 0
    have hclose := (F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp n d) {0}
    simp only [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card] at hclose
    have hle_exp : (F.order d : ℝ≥0)⁻¹ ≤ p0.toNNReal + (1 / 2 : ℝ≥0) ^ n := by
      rw [one_div_pow, ← ENNReal.coe_le_coe, ENNReal.coe_add,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
        ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero), ENNReal.coe_natCast]
      exact hclose
    have hadv : (1 / 2 : ℝ≥0) * p0.toNNReal ≤
        Game.advantage
          (F.twinDHKEMCCAWordGame (fun _ => PMF.pure d) (fun _ => 1)
            (twinDHKEMZeroChallengeAdv c0) true n)
          (F.twinDHKEMCCAWordGame (fun _ => PMF.pure d) (fun _ => 1)
            (twinDHKEMZeroChallengeAdv c0) false n) := by
      rw [DecodablePrimeOrderGroupFamily.twinDHKEMCCAWordGame_pure,
        DecodablePrimeOrderGroupFamily.twinDHKEMCCAWordGame_pure,
        Game.advantage, NNReal.nnDist_eq]
      refine le_trans ?_ (le_max_left _ _)
      rw [← ENNReal.coe_le_coe, ENNReal.coe_sub, Game.coe_succProbability_ennreal,
        Game.coe_succProbability_ennreal, twinDHKEMCCAWordGameAt_zeroChallengeAdv F d true n,
        twinDHKEMCCAWordGameAt_zeroChallengeAdv F d false n]
      have hne : p0 ≠ ⊤ := PMF.apply_ne_top _ _
      simp only [↓reduceIte, Bool.false_eq_true, one_mul, ENNReal.coe_mul,
        ENNReal.coe_toNNReal hne]
      have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by norm_num
      have hp0 : ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).map
          (Nat.cast : ℕ → ZMod (F.order d))) 0 = p0 := rfl
      have hhalf : (2 : ℝ≥0∞)⁻¹ * p0 + (2 : ℝ≥0∞)⁻¹ * p0 = p0 := by
        rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      rw [hcoe, hp0]
      have heq : 2⁻¹ * p0 = p0 - 2⁻¹ * p0 :=
        (ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top (by norm_num) hne)).symm.trans
          (congrArg (· - 2⁻¹ * p0) hhalf)
      exact heq.le
    calc (1 / 2 : ℝ≥0) * (F.order d : ℝ≥0)⁻¹
        ≤ (1 / 2 : ℝ≥0) * (p0.toNNReal + (1 / 2 : ℝ≥0) ^ n) :=
          mul_le_mul_of_nonneg_left hle_exp (by positivity)
      _ ≤ p0.toNNReal * (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) ^ n := by
          rw [mul_add, mul_comm (1 / 2 : ℝ≥0)]
          exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (by norm_num))
      _ ≤ _ := by
          rw [mul_comm _ (1 / 2 : ℝ≥0)]
          exact add_le_add hadv le_rfl
  exact not_negligible_const
    (mul_ne_zero (by norm_num) (inv_ne_zero (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)))
    (negligible_of_le (hneg.add (negligible_geometric (show (1 / 2 : ℝ≥0) < 1 by norm_num))) hlow)

-- Non-vacuity refutations: fixed-group `TwinDHKEMROMINDCCA (fun _ => PMF.pure d) (fun _ => 1)`
-- fails for every `F` and `d` via a `1`-query adversary exploiting the `1 / q` `y = 0` event.
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    ¬ schnorrDecodableGroups.TwinDHKEMROMINDCCA (fun _ => PMF.pure d23) (fun _ => 1) ∧
    ¬ F.TwinDHKEMROMINDCCA (fun _ => PMF.pure d) (fun _ => 1) :=
  ⟨neg_twinDHKEMROMINDCCA schnorrDecodableGroups d23, neg_twinDHKEMROMINDCCA F d⟩

-- Asymptotic `WordCDH` / `CDH` reductions instantiated on constant `d23` setup with linear `id`
-- key length.
example :
    (schnorrDecodableGroups.toPrimeOrderGroupFamily.WordCDH (fun _ => PMF.pure d23) →
      schnorrDecodableGroups.TwinDHKEMROMINDCCA (fun _ => PMF.pure d23) id) ∧
    (schnorrDecodableGroups.toPrimeOrderGroupFamily.CDH (fun _ => PMF.pure d23) →
      schnorrDecodableGroups.TwinDHKEMROMINDCCA (fun _ => PMF.pure d23) id) := by
  have hL : PolynomiallyBounded (fun _ => (schnorrDecodableGroups.encDesc d23).length) := by
    fun_prop
  have hDesc : ∀ (_ : ℕ) d, d ∈ (PMF.pure d23).support →
      (schnorrDecodableGroups.encDesc d).length ≤ (schnorrDecodableGroups.encDesc d23).length := by
    intro _ d hd
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    rfl
  exact ⟨fun hWord => DecodablePrimeOrderGroupFamily.WordCDH.twinDHKEMROMINDCCA
      hWord hL hDesc ComputableInPolyTime.id',
    fun hCDH => DecodablePrimeOrderGroupFamily.CDH.twinDHKEMROMINDCCA
      hCDH hL hDesc ComputableInPolyTime.id'⟩

end TwinDHKEMChecks

/-! ### Word-level Twin-DH PKE ROM IND-CCA checks (`TwinDH.PKE`) -/

section TwinDHPKEChecks

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped Cslib.Crypto.Encryption ENNReal NNReal

private theorem listXor_flip_ne {n : ℕ} (hn : 1 ≤ n) {w : List Bool} (hw : w.length = n) :
    BitString.listXor n [w, List.replicate n true] ≠ w := by
  intro h
  have h0 := BitString.getD_listXor_pair n w (List.replicate n true) 0 (by omega)
  rw [h] at h0
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < w.length),
    List.getElem?_replicate, show (0 : ℕ) < n by omega, ↓reduceIte, Option.getD_some,
    Bool.xor_true] at h0
  cases h0v : w[0] <;> simp [h0v] at h0

private theorem listXor_double_flip {n : ℕ} (k : List Bool) (b : Bool) :
    BitString.listXor n [k, BitString.listXor n
      [BitString.listXor n [k, List.replicate n b], List.replicate n true]] =
      List.replicate n (!b) := by
  refine List.ext_getElem (by simp [BitString.length_listXor]) fun i hi _ => ?_
  have hin : i < n := by simpa [BitString.length_listXor] using hi
  have h1 := BitString.getD_listXor_pair n k
    (BitString.listXor n [BitString.listXor n [k, List.replicate n b], List.replicate n true])
    i hin
  have h2 := BitString.getD_listXor_pair n (BitString.listXor n [k, List.replicate n b])
    (List.replicate n true) i hin
  have h3 := BitString.getD_listXor_pair n k (List.replicate n b) i hin
  have hl1 : i < (BitString.listXor n
      [BitString.listXor n [k, List.replicate n b], List.replicate n true]).length := by
    simp [BitString.length_listXor, hin]
  have hl2 : i < (BitString.listXor n [k, List.replicate n b]).length := by
    simp [BitString.length_listXor, hin]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hl1,
    List.getElem?_eq_getElem hl2, List.getElem?_replicate, hin, ↓reduceIte, Option.getD_some,
    List.getElem_replicate] at h1 h2 h3 ⊢
  rw [h1, h2, h3]
  cases k[i]?.getD false <;> cases b <;> rfl

private def twinDHPKEMaulAdv : TwinDHPKEROMAdversary where
  choose n _ := pure { msg₀ := List.replicate n false, msg₁ := List.replicate n true, state := [] }
  guess n _ ct := do
    let ct' := encProd encBits encBits
      (undelimit ct, BitString.listXor n [dropDelimited ct, List.replicate n true])
    let reply ← List.take (n + 1) <$> ProbOracleComp.query (.decrypt, ct')
    return (reply == encSilentOption encBits (some (List.replicate n false)))

private theorem isPPT_twinDHPKEMaulAdv : twinDHPKEMaulAdv.IsPPT where
  choose := by
    change IsOraclePPT (Operation := TwinDHPKEOp) (Encryption.encChoiceOut encBits)
      (fun n _ => pure
        { msg₀ := List.replicate n false, msg₁ := List.replicate n true, state := [] })
    ppt
  guess := by
    change IsOraclePPTOn (Operation := TwinDHPKEOp) Encryption.encGuessInput encBool (fun x => do
      let ct' := encProd encBits encBits
        (undelimit x.2.2, BitString.listXor x.1 [dropDelimited x.2.2, List.replicate x.1 true])
      let reply ← List.take (x.1 + 1) <$> ProbOracleComp.query (.decrypt, ct')
      return (reply == encSilentOption encBits (some (List.replicate x.1 false))))
    have hxor : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          Encryption.otpWordDecrypt x.1 (dropDelimited x.2.2) (List.replicate x.1 true))
        Encryption.encGuessInput encBits := by polytime
    have hct' : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => encProd encBits encBits
          (undelimit x.2.2, BitString.listXor x.1 [dropDelimited x.2.2, List.replicate x.1 true]))
        Encryption.encGuessInput encBits :=
      ((by polytime : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => undelimit x.2.2)
        Encryption.encGuessInput encBits).prod hxor).encoding_comp
    have _ : IsOraclePPTOn Encryption.encGuessInput encBits (fun x =>
        List.take (x.1 + 1) <$> ProbOracleComp.query
          (spec := fun _ : TwinDHPKEOp × List Bool => List Bool)
          (.decrypt, encProd encBits encBits (undelimit x.2.2,
            BitString.listXor x.1 [dropDelimited x.2.2, List.replicate x.1 true]))) :=
      IsOraclePPTOn.query_take TwinDHPKEOp.decrypt hct' (by polytime)
    realize_ppt

private theorem isQueryBounded_twinDHPKEMaulAdv :
    twinDHPKEMaulAdv.IsQueryBounded (fun _ => 0) (fun _ => 1) := by
  refine ⟨fun _ _ => .pure _ 0, fun n _ _ => ?_⟩
  exact (OracleComp.IsCostBounded.bind
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    fun _ => .pure _ 0).mono (le_refl 1)

private theorem eval_twinDHPKECCAWordGame_maulAdv (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (bit : Bool) {n : ℕ} (hn : 1 ≤ n) :
    F.twinDHPKECCAWordGame Encryption.xorSymmetricCipher id (fun _ k => k)
        setup twinDHPKEMaulAdv bit n = PMF.pure bit := by
  have hAt (d : F.Desc) :
      F.twinDHPKECCAWordGameAt Encryption.xorSymmetricCipher id (fun _ k => k)
        twinDHPKEMaulAdv bit n d = PMF.pure bit := by
    let _ : Fintype (F.Carrier d) :=
      Fintype.ofBijective _ (F.toPrimeOrderGroupFamily.smul_generator_bijective d)
    let _ : Fintype (TwinQuery (F.Carrier d)) :=
      Fintype.ofEquiv (F.Carrier d × F.Carrier d × F.Carrier d)
        ⟨fun (Y, Z₁, Z₂) => ⟨Y, Z₁, Z₂⟩, fun q => (q.Y, q.Z₁, q.Z₂),
          fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
    have hite (c : Prop) [Decidable c] (a b : List Bool) :
        (if c then (pure a : ProbComp (List Bool)) else pure b) =
          pure (if c then a else b) := by split_ifs <;> rfl
    simp only [DecodablePrimeOrderGroupFamily.twinDHPKECCAWordGameAt, twinDHPKEMaulAdv,
      ProbOracleComp.run_pure, ProbComp.eval_pure, List.length_replicate, beq_self_eq_true,
      Bool.and_self, ↓reduceIte, PMF.bind_bind, PMF.pure_bind,
      DecodablePrimeOrderGroupFamily.twinDHKEMKeyGenWordProb, F.smul_encode,
      DecodablePrimeOrderGroupFamily.run_twinDHPKEEncryptWordProb, Encryption.hybridEncrypt,
      Encryption.xorSymmetricCipher_encrypt, bind_map_left,
      DecodablePrimeOrderGroupFamily.twinDHKEMEncapsWord_ciphertext,
      DecodablePrimeOrderGroupFamily.twinDHKEMEncapsWord_key,
      DecodablePrimeOrderGroupFamily.run_twinDHPKEDecryptFunctionOracle,
      ProbOracleComp.run_bind, ProbOracleComp.run_query,
      map_pure, hite, pure_bind, ProbComp.eval_bind, PMF.monad_bind_eq_bind]
    have hinner (H : TwinQuery (F.Carrier d) → BitString n) (x₁ x₂ y : ℕ) :
        let ctK := F.encode d ((y : ZMod (F.order d)) • F.generator d)
        let k := List.ofFn (H ⟨(y : ZMod (F.order d)) • F.generator d,
          (y : ZMod (F.order d)) • ((x₁ : ZMod (F.order d)) • F.generator d),
          (y : ZMod (F.order d)) • ((x₂ : ZMod (F.order d)) • F.generator d)⟩)
        let ctD := BitString.listXor n
          [k, if bit then List.replicate n true else List.replicate n false]
        let ctStar := encProd encBits encBits (ctK, ctD)
        let ct' := encProd encBits encBits
          (undelimit ctStar, BitString.listXor n [dropDelimited ctStar, List.replicate n true])
        (List.take (n + 1) (if ct' == ctStar then [] else encSilentOption encBits
          (Encryption.hybridDecrypt (fun _ c => F.isElem (d, c))
            (fun _ _ c => (F.twinDHKEMDecapsWord d H (x₁ : ZMod (F.order d))
              (x₂ : ZMod (F.order d)) c).map fun a => a)
            Encryption.xorSymmetricCipher.decrypt n [] ct')) ==
          encSilentOption encBits (some (List.replicate n false))) = bit := by
      intro ctK k ctD ctStar ct'
      have hctD_len : ctD.length = n := BitString.length_listXor _ _
      have hct'_eq : ct' = encProd encBits encBits
          (ctK, BitString.listXor n [ctD, List.replicate n true]) := by
        simp only [ct', ctStar, encProd_apply, encBits_apply, undelimit_delimit_append,
          dropDelimited_delimit_append]
      have hne : (ct' == ctStar) = false := beq_false_of_ne fun heq =>
        listXor_flip_ne hn hctD_len (by
          rw [hct'_eq] at heq
          exact (Prod.mk.inj ((encProd encBits encBits).injective heq)).2)
      have hcap := F.twinDHKEMDecapsWord_encapsWord d H (x₁ : ZMod (F.order d))
        (x₂ : ZMod (F.order d)) (y : ZMod (F.order d))
      rw [F.twinDHKEMEncapsWord_ciphertext, F.twinDHKEMEncapsWord_key] at hcap
      have hbit : (if bit then List.replicate n true else List.replicate n false) =
          List.replicate n bit := by cases bit <;> rfl
      have hdec : Encryption.hybridDecrypt (fun _ c => F.isElem (d, c))
          (fun _ _ c => (F.twinDHKEMDecapsWord d H (x₁ : ZMod (F.order d))
            (x₂ : ZMod (F.order d)) c).map fun a => a)
          Encryption.xorSymmetricCipher.decrypt n [] ct' = some (List.replicate n (!bit)) := by
        rw [hct'_eq, Encryption.hybridDecrypt]
        simp only [encProd_apply, encBits_apply, undelimit_delimit_append,
          dropDelimited_delimit_append, beq_self_eq_true, ctK, F.isElem_encode, Bool.and_self,
          ↓reduceIte, hcap, Option.map_some, Option.bind_eq_bind, Option.bind_some,
          Encryption.xorSymmetricCipher_decrypt, BitString.length_listXor, ctD, k, hbit,
          listXor_double_flip]
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, hdec,
        List.take_of_length_le (by simp [encSilentOption_some, encBits_apply] :
          (encSilentOption encBits (some (List.replicate n (!bit)))).length ≤ n + 1)]
      cases bit with
      | true => simp
      | false =>
        refine beq_false_of_ne fun heq => ?_
        have hrep := Option.some.inj ((encSilentOption encBits).injective heq)
        have h0 := congrArg (fun l => l[0]?) hrep
        simp only [Bool.not_false, List.getElem?_replicate, show (0 : ℕ) < n by omega,
          ↓reduceIte, Option.some.injEq] at h0
        exact Bool.noConfusion h0
    simp only [hinner, PMF.bind_const]
  simp only [DecodablePrimeOrderGroupFamily.twinDHPKECCAWordGame, funext hAt, PMF.bind_const]

-- Correctness, non-canonical and out-of-group rejection on `d23` with `xorSymmetricCipher`.
example (n : ℕ) (H : TwinQuery (schnorrDecodableGroups.Carrier d23) → BitString n)
    (keys : DecodablePrimeOrderGroupFamily.TwinDHKEMKeyPair)
    (hkeys : keys ∈ (ProbComp.eval (schnorrDecodableGroups.twinDHKEMKeyGenWordProb n d23)).support)
    (msg ct : List Bool) (hmsg : msg.length = n)
    (hct : ct ∈ (ProbComp.eval ((schnorrDecodableGroups.twinDHPKEEncryptWordProb
      Encryption.xorSymmetricCipher id (fun _ k => k) n d23
      keys.leftPublic keys.rightPublic msg).run
        fun req => pure (schnorrDecodableGroups.twinDHKEMROAnswer d23 H req.2))).support) :
    (schnorrDecodableGroups.twinDHPKEDecryptFunctionOracle Encryption.xorSymmetricCipher id
        (fun _ k => k) n d23 keys.leftSecret keys.rightSecret ct).run
        (fun req => pure (schnorrDecodableGroups.twinDHKEMROAnswer d23 H req.2)) =
      pure (some msg) ∧
    schnorrDecodableGroups.twinDHPKEDecryptFunctionOracle Encryption.xorSymmetricCipher id
        (fun _ k => k) n d23 keys.leftSecret keys.rightSecret [] = pure none ∧
    (schnorrDecodableGroups.twinDHPKEDecryptFunctionOracle Encryption.xorSymmetricCipher id
        (fun _ k => k) n d23 keys.leftSecret keys.rightSecret
        (encProd encBits encBits ((5 : ℕ).bits, List.replicate n false))).run
        (fun req => pure (schnorrDecodableGroups.twinDHKEMROAnswer d23 H req.2)) =
      pure none := by
  have hlaw : (BitString.uniformList n).map (fun k => k) =
      ProbComp.eval (Encryption.xorSymmetricCipher.keyGen n) := by
    change (BitString.uniformList n).map id = _
    simp [BitString.eval_sampleList, PMF.map_id]
  have h5 : schnorrDecodableGroups.isElem (d23, (5 : ℕ).bits) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  refine ⟨?_, ?_, ?_⟩
  · exact schnorrDecodableGroups.run_twinDHPKEDecryptFunctionOracle_of_mem_support
      Encryption.xorSymmetricCipher id (fun _ k => k) n d23 H hkeys hmsg
      (fun k hk => by
        rw [← hlaw, PMF.mem_support_map_iff]
        exact ⟨k, BitString.mem_support_uniformList_iff.mpr hk, rfl⟩) hct
  · exact schnorrDecodableGroups.twinDHPKEDecryptFunctionOracle_of_not_canonical
      Encryption.xorSymmetricCipher id (fun _ k => k) n d23 _ _ (by
        intro h; have hl := congrArg List.length h
        rw [Turing.MultiTapeTM.length_encProd] at hl; simp at hl)
  · rw [schnorrDecodableGroups.run_twinDHPKEDecryptFunctionOracle]
    simp [Encryption.hybridDecrypt, encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, h5]

-- Strict-(oracle-)PPT certificates and concrete `Q = 1` (`q₁ = 0, q₂ = 1`) `WordCDH` + DEM and
-- typed `CDH` + DEM bounds on `d23` (`m = 11`, nontrivial for `n = 6`: `2 * (1/11 + 8/64) < 1`).
example (n : ℕ) :
    IsOraclePPTOn (encProd encUnary encBits) encBits (fun p =>
      schnorrDecodableGroups.twinDHPKEEncryptWordProb Encryption.xorSymmetricCipher id
        (fun _ k => k) p.1 d23
        (schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23))
        (schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23)) p.2) ∧
    IsOraclePPTOn (encProd encUnary encBits) (encSilentOption encBits) (fun p =>
      schnorrDecodableGroups.twinDHPKEDecryptFunctionOracle Encryption.xorSymmetricCipher id
        (fun _ k => k) p.1 d23 3 7 p.2) ∧
    IsOraclePPT encBool (DecodablePrimeOrderGroupFamily.twinDHPKEToKEMHiddenBit
      Encryption.xorSymmetricCipher id (fun _ k => k) twinDHPKEMaulAdv) ∧
    IsOraclePPT encBool (schnorrDecodableGroups.twinDHPKEToDEM Encryption.xorSymmetricCipher id
      (fun _ k => k) (fun _ => pure d23) id (fun k _ => k + 1) twinDHPKEMaulAdv) ∧
    2 * ((1 : ℝ≥0) / 11 + 8 / 2 ^ 6) < 1 ∧
    Game.advantage
        (schnorrDecodableGroups.twinDHPKECCAWordGame Encryption.xorSymmetricCipher id
          (fun _ k => k) (fun _ => PMF.pure d23) twinDHPKEMaulAdv false n)
        (schnorrDecodableGroups.twinDHPKECCAWordGame Encryption.xorSymmetricCipher id
          (fun _ k => k) (fun _ => PMF.pure d23) twinDHPKEMaulAdv true n) ≤
      2 * (Game.succProbability (schnorrDecodableGroups.toPrimeOrderGroupFamily.cdhWordGame
          (fun _ => PMF.pure d23) (schnorrDecodableGroups.strongTwinDHToCDHWord
            (schnorrDecodableGroups.twinDHKEMToStrongTwinDHWord id
              (DecodablePrimeOrderGroupFamily.twinDHPKEToKEMHiddenBit Encryption.xorSymmetricCipher
                id (fun _ k => k) twinDHPKEMaulAdv))) n) + (1 : ℝ≥0) / 11 + 8 / 2 ^ n) +
        Game.advantage
          (ProbComp.eval (Encryption.xorSymmetricCipher.ccaOneTimeGame
            (schnorrDecodableGroups.twinDHPKEToDEM Encryption.xorSymmetricCipher id (fun _ k => k)
              (fun _ => pure d23) id (fun k _ => k + 1) twinDHPKEMaulAdv) false n))
          (ProbComp.eval (Encryption.xorSymmetricCipher.ccaOneTimeGame
            (schnorrDecodableGroups.twinDHPKEToDEM Encryption.xorSymmetricCipher id (fun _ k => k)
              (fun _ => pure d23) id (fun k _ => k + 1) twinDHPKEMaulAdv) true n)) ∧
    Game.advantage
        (schnorrDecodableGroups.twinDHPKECCAWordGame Encryption.xorSymmetricCipher id
          (fun _ k => k) (fun _ => PMF.pure d23) twinDHPKEMaulAdv false n)
        (schnorrDecodableGroups.twinDHPKECCAWordGame Encryption.xorSymmetricCipher id
          (fun _ k => k) (fun _ => PMF.pure d23) twinDHPKEMaulAdv true n) ≤
      2 * (Game.succProbability (schnorrDecodableGroups.toPrimeOrderGroupFamily.cdhGame
          (fun _ => PMF.pure d23) (schnorrDecodableGroups.strongTwinDHToTypedCDH
            (schnorrDecodableGroups.twinDHKEMToStrongTwinDHWord id
              (DecodablePrimeOrderGroupFamily.twinDHPKEToKEMHiddenBit Encryption.xorSymmetricCipher
                id (fun _ k => k) twinDHPKEMaulAdv))) n) + (1 : ℝ≥0) / 11 + 8 / 2 ^ n) +
        Game.advantage
          (ProbComp.eval (Encryption.xorSymmetricCipher.ccaOneTimeGame
            (schnorrDecodableGroups.twinDHPKEToDEM Encryption.xorSymmetricCipher id (fun _ k => k)
              (fun _ => pure d23) id (fun k _ => k + 1) twinDHPKEMaulAdv) false n))
          (ProbComp.eval (Encryption.xorSymmetricCipher.ccaOneTimeGame
            (schnorrDecodableGroups.twinDHPKEToDEM Encryption.xorSymmetricCipher id (fun _ k => k)
              (fun _ => pure d23) id (fun k _ => k + 1) twinDHPKEMaulAdv) true n)) := by
  have hlaw : (BitString.uniformList n).map (fun k => k) =
      ProbComp.eval (Encryption.xorSymmetricCipher.keyGen n) := by
    change (BitString.uniformList n).map id = _
    simp [BitString.eval_sampleList, PMF.map_id]
  have hsym : ∀ k ∈ (ProbComp.eval (Encryption.xorSymmetricCipher.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (Encryption.xorSymmetricCipher.decrypt n k ct)).length ≤
        n + 1 := by
    intro k _ ct
    simp only [Encryption.xorSymmetricCipher_decrypt]
    split_ifs <;> simp [encSilentOption_some, encSilentOption_none, encBits_apply,
      BitString.length_listXor]
  have hm : ∀ d ∈ (ProbComp.eval (pure d23 : ProbComp schnorrDecodableGroups.Desc)).support,
      11 ≤ schnorrDecodableGroups.order d := fun d hd => by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd; rfl
  have hsetup : IsPPTOn encUnary schnorrDecodableGroups.encDesc (fun _ => pure d23) := by
    have _ : ComputableInPolyTime (fun _ : ℕ => d23) encUnary schnorrDecodableGroups.encDesc :=
      ComputableInPolyTime.const d23
    ppt
  refine ⟨?_, ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · exact schnorrDecodableGroups.isOraclePPTOn_twinDHPKEEncryptWordProb
      Encryption.xorSymmetricCipher ComputableInPolyTime.id' (by polytime)
      (by polytime) (ComputableInPolyTime.const d23) (ComputableInPolyTime.const _)
      (ComputableInPolyTime.const _) (by polytime)
  · exact schnorrDecodableGroups.isOraclePPTOn_twinDHPKEDecryptFunctionOracle
      Encryption.xorSymmetricCipher ComputableInPolyTime.id' (by polytime)
      (by polytime) (ComputableInPolyTime.const d23) (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.const 7) (by polytime)
  · exact DecodablePrimeOrderGroupFamily.isOraclePPT_twinDHPKEToKEMHiddenBit
      Encryption.xorSymmetricCipher ComputableInPolyTime.id' (by polytime) isPPT_twinDHPKEMaulAdv
  · exact schnorrDecodableGroups.isOraclePPT_twinDHPKEToDEM Encryption.xorSymmetricCipher
      ComputableInPolyTime.id' (by polytime) (by polytime) hsetup ComputableInPolyTime.id'
      isPPT_twinDHPKEMaulAdv
  · simpa only [ProbComp.eval_pure, zero_add, Nat.cast_one, Nat.cast_ofNat] using
      schnorrDecodableGroups.advantage_twinDHPKECCAWordGame_le_cdhWordGame
        Encryption.xorSymmetricCipher id (fun _ k => k) (fun _ => pure d23) id (fun k _ => k + 1)
        twinDHPKEMaulAdv (n := n) (m := 11) (q₁ := 0) (q₂ := 1) (by decide) hm hlaw
        (Encryption.xorSymmetricCipher_ciphertextLengthLE n) hsym
        (isQueryBounded_twinDHPKEMaulAdv.1 n) (isQueryBounded_twinDHPKEMaulAdv.2 n)
  · simpa only [ProbComp.eval_pure, zero_add, Nat.cast_one, Nat.cast_ofNat] using
      schnorrDecodableGroups.advantage_twinDHPKECCAWordGame_le_cdhGame
        Encryption.xorSymmetricCipher id (fun _ k => k) (fun _ => pure d23) id (fun k _ => k + 1)
        twinDHPKEMaulAdv (n := n) (m := 11) (q₁ := 0) (q₂ := 1) (by decide) hm hlaw
        (Encryption.xorSymmetricCipher_ciphertextLengthLE n) hsym
        (isQueryBounded_twinDHPKEMaulAdv.1 n) (isQueryBounded_twinDHPKEMaulAdv.2 n)

-- Asymptotic `WordCDH`, `CDH`, and `OneTimeAuthenticatedEncryption` instantiations on `d23`
-- (joint satisfiability of setup, key-length, postprocessor, and key-law hypotheses).
example (E : SymmetricCipher)
    (hlaw : ∀ n, (BitString.uniformList n).map (fun k => k) = ProbComp.eval (E.keyGen n)) :
    (schnorrDecodableGroups.toPrimeOrderGroupFamily.WordCDH (fun _ => PMF.pure d23) →
      E.OneTimeINDCCA →
      schnorrDecodableGroups.TwinDHPKEROMINDCCA E id (fun _ k => k) (fun _ => PMF.pure d23)) ∧
    (schnorrDecodableGroups.toPrimeOrderGroupFamily.CDH (fun _ => PMF.pure d23) →
      E.OneTimeINDCCA →
      schnorrDecodableGroups.TwinDHPKEROMINDCCA E id (fun _ k => k) (fun _ => PMF.pure d23)) ∧
    (schnorrDecodableGroups.toPrimeOrderGroupFamily.CDH (fun _ => PMF.pure d23) →
      E.OneTimeAuthenticatedEncryption →
      schnorrDecodableGroups.TwinDHPKEROMINDCCA E id (fun _ k => k) (fun _ => PMF.pure d23)) := by
  have hsetup : IsPPTOn encUnary schnorrDecodableGroups.encDesc (fun _ => pure d23) := by
    have _ : ComputableInPolyTime (fun _ : ℕ => d23) encUnary schnorrDecodableGroups.encDesc :=
      ComputableInPolyTime.const d23
    ppt
  have hid : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary := ComputableInPolyTime.id'
  refine ⟨fun hW hD => ?_, fun hC hD => ?_, fun hC hAE => ?_⟩
  · simpa only [ProbComp.eval_pure] using
      DecodablePrimeOrderGroupFamily.WordCDH.twinDHPKEROMINDCCA hsetup hid (by polytime) hlaw
        (by simpa only [ProbComp.eval_pure] using hW) hD
  · simpa only [ProbComp.eval_pure] using
      DecodablePrimeOrderGroupFamily.CDH.twinDHPKEROMINDCCA hsetup hid (by polytime) hlaw
        (by simpa only [ProbComp.eval_pure] using hC) hD
  · simpa only [ProbComp.eval_pure] using
      DecodablePrimeOrderGroupFamily.CDH.twinDHPKEROMINDCCA_of_oneTimeAE hsetup hid (by polytime)
        hlaw (by simpa only [ProbComp.eval_pure] using hC) hAE

-- Non-vacuity and DEM-CCA necessity: pairing any group family and setup with the malleable
-- `Encryption.xorSymmetricCipher` gives exact advantage `= 1` at every `n ≥ 1` via the `1`-query
-- PPT adversary `twinDHPKEMaulAdv`, refuting `TwinDHPKEROMINDCCA`.
example (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
        (F.twinDHPKECCAWordGame Encryption.xorSymmetricCipher id (fun _ k => k)
          setup twinDHPKEMaulAdv false n)
        (F.twinDHPKECCAWordGame Encryption.xorSymmetricCipher id (fun _ k => k)
          setup twinDHPKEMaulAdv true n) = 1 ∧
    ¬ schnorrDecodableGroups.TwinDHPKEROMINDCCA Encryption.xorSymmetricCipher id (fun _ k => k)
      (fun _ => PMF.pure d23) ∧
    ¬ F.TwinDHPKEROMINDCCA Encryption.xorSymmetricCipher id (fun _ k => k) setup := by
  have hadv (G : DecodablePrimeOrderGroupFamily) (s : ℕ → PMF G.Desc) {k : ℕ} (hk : 1 ≤ k) :
      Game.advantage
        (G.twinDHPKECCAWordGame Encryption.xorSymmetricCipher id (fun _ x => x)
          s twinDHPKEMaulAdv false k)
        (G.twinDHPKECCAWordGame Encryption.xorSymmetricCipher id (fun _ x => x)
          s twinDHPKEMaulAdv true k) = 1 := by
    rw [eval_twinDHPKECCAWordGame_maulAdv G s false hk,
      eval_twinDHPKECCAWordGame_maulAdv G s true hk, Game.advantage]
    simp [Game.succProbability, PMF.pure_apply, NNReal.nnDist_eq]
  have hneg (G : DecodablePrimeOrderGroupFamily) (s : ℕ → PMF G.Desc) :
      ¬ G.TwinDHPKEROMINDCCA Encryption.xorSymmetricCipher id (fun _ x => x) s := by
    intro hcca
    have hneg1 := hcca twinDHPKEMaulAdv isPPT_twinDHPKEMaulAdv
    have hconst : Negligible (fun _ => (1 : ℝ≥0)) := fun c =>
      (hneg1 c).congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk => by
        dsimp only
        rw [hadv G s hk]⟩)
    exact not_negligible_const one_ne_zero hconst
  exact ⟨hadv F setup hn, hneg schnorrDecodableGroups (fun _ => PMF.pure d23), hneg F setup⟩

end TwinDHPKEChecks

end CslibFrontierTests.Crypto.TwinDH
