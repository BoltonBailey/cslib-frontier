/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann, Abdulrahman Diaa, Erik Demaine.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann, Abdulrahman Diaa, Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MAC.Concrete
import CslibFrontier.Crypto.Computational.MAC.RandomNonce
import CslibFrontier.Crypto.Computational.PseudorandomFunction.NMAC.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixHybrid.Independent
import CslibFrontier.Crypto.Computational.PseudorandomFunction.XorConcrete
import CslibFrontier.Crypto.Primitives.AuthCodes.Concrete
import CslibFrontier.Crypto.Primitives.AuthCodes.EntropyBounds
import CslibFrontier.Crypto.Protocols.MAC.CarterWegman.Instantiations
import CslibFrontier.Tactic.PPT
import Mathlib.Data.Set.Finite.List

/-!
# Authentication codes, MAC verification-query boundaries, Carter–Wegman, and Cascade tests

Consolidated executable `decide` checks, entropy/deception witnesses, broken linear auth-code
refutations, `WithinVqQueries` non-vacuity, Carter–Wegman MACs, and Cascade prefix hybrids.
-/

set_option linter.privateModule false

/-! ## AuthCodes -/

section AuthCodesSection

namespace CslibFrontierTests.Crypto.AuthCodes

open scoped ENNReal
open Cslib.Crypto.Primitives.AuthCodes

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Cyclic 3-key non-Cartesian authentication code encoding 2 source states into 3 messages via
`encode k s = k + s (mod 3)`. -/
def toyAuthCode : AuthCode (Fin 2) (Fin 3) (Fin 3) where
  encode k s := ⟨(k.val + s.val) % 3, Nat.mod_lt _ (by decide)⟩
  encode_injective k s₁ s₂ h := by revert k s₁ s₂ h; decide

/-- Nonemptiness witness that message `0 : Fin 3` has at least one consistent key in `toyAuthCode`
(`k = 0`). -/
theorem toyAuthCodeConsistent0Nonempty : (toyAuthCode.consistentKeys 0).Nonempty :=
  ⟨0, by decide⟩

/-- Concrete decidability, consistent-key, impersonation, substitution, and Bayes conditioning
checks on the non-Cartesian `toyAuthCode`. -/
theorem toyAuthCodeChecks :
    toyAuthCode.valid 0 1 ∧
    ¬ toyAuthCode.valid 0 2 ∧
    (toyAuthCode.consistentKeys 0).card = 2 ∧
    (∀ m : Fin 3, impProb toyAuthCode m = (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹) ∧
    subCondProb toyAuthCode 0 1 toyAuthCodeConsistent0Nonempty = (2 : ℝ≥0∞)⁻¹ ∧
    subCondProb toyAuthCode 0 2 toyAuthCodeConsistent0Nonempty = (2 : ℝ≥0∞)⁻¹ ∧
    subJointProb toyAuthCode 0 1 = (3 : ℝ≥0∞)⁻¹ := by
  have hdec01 : toyAuthCode.valid 0 1 := by decide
  have hdec02 : ¬ toyAuthCode.valid 0 2 := by decide
  have hcard0 : (toyAuthCode.consistentKeys 0).card = 2 := by decide
  have himp : ∀ m : Fin 3, impProb toyAuthCode m = (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ := by
    intro m
    rw [impProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
    have hcard : (Finset.univ.filter fun k : Fin 3 => toyAuthCode.valid k m).card = 2 := by
      revert m; decide
    have hK : Fintype.card (Fin 3) = 3 := by decide
    simp only [hcard, hK, Set.mem_ofPred_eq]
    norm_num
  have hsub1 : subCondProb toyAuthCode 0 1 toyAuthCodeConsistent0Nonempty = (2 : ℝ≥0∞)⁻¹ := by
    rw [subCondProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset]
    have hfilt :
        ((toyAuthCode.consistentKeys 0).filter fun k : Fin 3 => toyAuthCode.valid k 1).card =
          1 := by decide
    have hc : (toyAuthCode.consistentKeys 0).card = 2 := by decide
    simp only [Set.mem_ofPred_eq, hfilt, hc, Nat.cast_one, one_mul]
    norm_num
  have hsub2 : subCondProb toyAuthCode 0 2 toyAuthCodeConsistent0Nonempty = (2 : ℝ≥0∞)⁻¹ := by
    rw [subCondProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset]
    have hfilt :
        ((toyAuthCode.consistentKeys 0).filter fun k : Fin 3 => toyAuthCode.valid k 2).card =
          1 := by decide
    have hc : (toyAuthCode.consistentKeys 0).card = 2 := by decide
    simp only [Set.mem_ofPred_eq, hfilt, hc, Nat.cast_one, one_mul]
    norm_num
  have hjoint : subJointProb toyAuthCode 0 1 = (3 : ℝ≥0∞)⁻¹ := by
    rw [← subCondProb_mul_impProb toyAuthCode 0 1 toyAuthCodeConsistent0Nonempty, hsub1, himp 0,
      ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  exact ⟨hdec01, hdec02, hcard0, himp, hsub1, hsub2, hjoint⟩

/-- Concrete `ZMod 5` tag evaluation, consistent-key cardinality, exact `5⁻¹` impersonation &
conditional substitution, and non-vacuity witness for
`CartesianAuthCode.sq_card_tag_le_card_key`. -/
theorem affineAuthCodeChecks :
    (affineAuthCode (ZMod 5)).tag (2, 3) 4 = 1 ∧
    (affineAuthCode (ZMod 5)).toAuthCode.valid (2, 3) (4, 1) ∧
    ¬ (affineAuthCode (ZMod 5)).toAuthCode.valid (2, 3) (4, 2) ∧
    ((affineAuthCode (ZMod 5)).toAuthCode.consistentKeys (1, 2)).card = 5 ∧
    impProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) = (5 : ℝ≥0∞)⁻¹ ∧
    subCondProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, 4)
      (CartesianAuthCode.consistentKeys_nonempty (affineAuthCode (ZMod 5))
        (isPairwiseIndependentHash_affineAuthCode (ZMod 5)) 1 2) = (5 : ℝ≥0∞)⁻¹ ∧
    subJointProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, 4) =
      (5 : ℝ≥0∞)⁻¹ * (5 : ℝ≥0∞)⁻¹ ∧
    Fintype.card (ZMod 5) ^ 2 ≤ Fintype.card (ZMod 5 × ZMod 5) := by
  have ht5 : (affineAuthCode (ZMod 5)).tag (2, 3) 4 = 1 := by decide
  have hv5 : (affineAuthCode (ZMod 5)).toAuthCode.valid (2, 3) (4, 1) := by decide
  have hnv5 : ¬ (affineAuthCode (ZMod 5)).toAuthCode.valid (2, 3) (4, 2) := by decide
  have hc5 : ((affineAuthCode (ZMod 5)).toAuthCode.consistentKeys (1, 2)).card = 5 := by decide
  have hm := CartesianAuthCode.consistentKeys_nonempty (affineAuthCode (ZMod 5))
    (isPairwiseIndependentHash_affineAuthCode (ZMod 5)) 1 2
  have himp5 : impProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) = (5 : ℝ≥0∞)⁻¹ := by
    simpa [ZMod.card] using affineAuthCode_impProb (ZMod 5) 1 2
  have hsub5 : subCondProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, 4) hm =
      (5 : ℝ≥0∞)⁻¹ := by
    simpa [ZMod.card] using affineAuthCode_subCondProb (ZMod 5) (by decide : (1 : ZMod 5) ≠ 3) 2 4
  have hjoint5 : subJointProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, 4) =
      (5 : ℝ≥0∞)⁻¹ * (5 : ℝ≥0∞)⁻¹ := by
    rw [← subCondProb_mul_impProb _ _ _ hm, hsub5, himp5]
  have hsq5 : Fintype.card (ZMod 5) ^ 2 ≤ Fintype.card (ZMod 5 × ZMod 5) :=
    CartesianAuthCode.sq_card_tag_le_card_key (affineAuthCode (ZMod 5)) 1 3 2
      (fun u => (affineAuthCode_impProb (ZMod 5) 1 u).le) hm
      (fun t' => (affineAuthCode_subCondProb (ZMod 5) (by decide : (1 : ZMod 5) ≠ 3) 2 t').le)
  exact ⟨ht5, hv5, hnv5, hc5, himp5, hsub5, hjoint5, hsq5⟩

/-- Negative boundary Cartesian code over `F` with one-parameter linear tag `a * s`. Note that
because `tag a 0 = 0` for every key `a`, it already fails impersonation at `s = 0` (`impProb = 1`),
so it does not separate impersonation optimality from substitution optimality. -/
def linearAuthCode (F : Type*) [Mul F] : CartesianAuthCode F F F where
  tag a s := a * s

/-- Nonemptiness witness that `(2, 3)` has consistent key `4` in `linearAuthCode (ZMod 5)`. -/
theorem linearAuthCodeConsistent23Nonempty :
    ((linearAuthCode (ZMod 5)).toAuthCode.consistentKeys (2, 3)).Nonempty :=
  ⟨4, by decide⟩

/-- Negative boundary witnesses for `linearAuthCode (ZMod 5)`: `(0, 0)` validates under every key
(`impProb = 1`), `(0, 1)` has `consistentKeys = ∅`, and `(2, 3)` determines key `4 = 3 * 2⁻¹`
making substitution to `(4, 1)` succeed with `subCondProb = 1 > 5⁻¹`. -/
theorem linearAuthCodeNegativeChecks :
    impProb (linearAuthCode (ZMod 5)).toAuthCode (0, 0) = 1 ∧
    (linearAuthCode (ZMod 5)).toAuthCode.consistentKeys (0, 1) = ∅ ∧
    impProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) = (5 : ℝ≥0∞)⁻¹ ∧
    subCondProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) (4, 1)
      linearAuthCodeConsistent23Nonempty = 1 ∧
    (5 : ℝ≥0∞)⁻¹ < subCondProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) (4, 1)
      linearAuthCodeConsistent23Nonempty := by
  have hz5 : impProb (linearAuthCode (ZMod 5)).toAuthCode (0, 0) = 1 := by
    rw [impProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
    have hall : (Finset.univ.filter fun k : ZMod 5 =>
        k ∈ {k | (linearAuthCode (ZMod 5)).toAuthCode.valid k (0, 0)}).card = 5 := by decide
    have hK : Fintype.card (ZMod 5) = 5 := ZMod.card 5
    rw [hall, hK, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hempty5 : (linearAuthCode (ZMod 5)).toAuthCode.consistentKeys (0, 1) = ∅ := by decide
  have hnz5 : impProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) = (5 : ℝ≥0∞)⁻¹ := by
    rw [impProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
    have h1 : (Finset.univ.filter fun k : ZMod 5 =>
        k ∈ {k | (linearAuthCode (ZMod 5)).toAuthCode.valid k (2, 3)}).card = 1 := by decide
    have hK : Fintype.card (ZMod 5) = 5 := ZMod.card 5
    rw [h1, hK, Nat.cast_one, one_mul]
    norm_num
  have hsub5 : subCondProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) (4, 1)
      linearAuthCodeConsistent23Nonempty = 1 := by
    rw [subCondProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset]
    have hfilt : (((linearAuthCode (ZMod 5)).toAuthCode.consistentKeys (2, 3)).filter
        fun k : ZMod 5 => k ∈ {k | (linearAuthCode (ZMod 5)).toAuthCode.valid k (4, 1)}).card =
          1 := by decide
    have hc : ((linearAuthCode (ZMod 5)).toAuthCode.consistentKeys (2, 3)).card = 1 := by decide
    rw [hfilt, hc, Nat.cast_one, one_mul, inv_one]
  have hlt5 : (5 : ℝ≥0∞)⁻¹ < subCondProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) (4, 1)
      linearAuthCodeConsistent23Nonempty := by
    rw [hsub5]
    norm_num
  exact ⟨hz5, hempty5, hnz5, hsub5, hlt5⟩

end CslibFrontierTests.Crypto.AuthCodes

end AuthCodesSection

/-! ## AuthCodesEntropyBounds -/

section AuthCodesEntropyBoundsSection

namespace CslibFrontierTests.Crypto.AuthCodesEntropyBounds

open Cslib.Crypto.Primitives.AuthCodes
open Cslib.Probability

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete non-vacuity and sharpness witness over `ZMod 5` under uniform keys and uniform
source prior: achieves `P_I = P_S = 1 / 5 = 1 / √25` and `H(K) = 2 log₂ 5`,
`H(K | M) = I(M; K) = log₂ 5`. -/
theorem affineAuthCodeZMod5UniformWitness :
    let c := (affineAuthCode (ZMod 5)).toAuthCode
    let pS := PMF.uniformOfFintype (ZMod 5)
    let pK := PMF.uniformOfFintype (ZMod 5 × ZMod 5)
    impersonationProb c pK = (1 : ℝ) / 5 ∧
      substitutionProb c pS pK = (1 : ℝ) / 5 ∧
      max (impersonationProb c pK) (substitutionProb c pS pK) = (Real.sqrt 25)⁻¹ ∧
      (Real.sqrt 25)⁻¹ = (1 : ℝ) / 5 ∧
      PMF.entropy pK = 2 * Real.logb 2 5 ∧
      PMF.conditionalEntropy (authMsgKeyPMF c pS pK) = Real.logb 2 5 ∧
      PMF.mutualInfo (authMsgKeyPMF c pS pK) = Real.logb 2 5 ∧
      (2 : ℝ) ^ (-PMF.mutualInfo (authMsgKeyPMF c pS pK)) ≤ impersonationProb c pK ∧
      (2 : ℝ) ^ (-PMF.conditionalEntropy (authMsgKeyPMF c pS pK)) ≤
        substitutionProb c pS pK ∧
      (2 : ℝ) ^ (-PMF.entropy pK) ≤ impersonationProb c pK * substitutionProb c pS pK ∧
      (Fintype.card (ZMod 5) : ℝ) / (Fintype.card (ZMod 5 × ZMod 5) : ℝ) ≤
        impersonationProb c pK ∧
      (Real.sqrt (Fintype.card (ZMod 5 × ZMod 5) : ℝ))⁻¹ ≤
        max (impersonationProb c pK) (substitutionProb c pS pK) := by
  have hPI := affineAuthCode_impersonationProb (ZMod 5)
  have hPS := affineAuthCode_substitutionProb (ZMod 5) (PMF.uniformOfFintype (ZMod 5))
  have hmax := max_deceptionProb_of_isPairwiseIndependentHash (affineAuthCode (ZMod 5))
    (isPairwiseIndependentHash_affineAuthCode (ZMod 5)) (by decide)
    (PMF.uniformOfFintype (ZMod 5))
  have hent := entropies_of_isPairwiseIndependentHash (affineAuthCode (ZMod 5))
    (isPairwiseIndependentHash_affineAuthCode (ZMod 5)) (by decide)
    (PMF.uniformOfFintype (ZMod 5))
  have hcard : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp [ZMod.card]
  have hcard2 : (Fintype.card (ZMod 5 × ZMod 5) : ℝ) = 25 := by
    simp [Fintype.card_prod, ZMod.card]
  have hsqrt : (Real.sqrt 25)⁻¹ = (1 : ℝ) / 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, hsqrt, ?_, ?_, ?_,
    impersonationProb_ge_rpow_neg_mutualInfo _ _ _,
    substitutionProb_ge_rpow_neg_conditionalEntropy _ _ _,
    rpow_neg_entropy_le_impersonationProb_mul_substitutionProb _ _ _,
    impersonationProb_ge_card_div _ _,
    inv_sqrt_card_key_le_max_deceptionProb _ _ _⟩
  · simpa [hcard, one_div] using hPI
  · simpa [hcard, one_div] using hPS
  · simpa [hcard2] using hmax
  · simpa [hcard] using hent.1
  · simpa [hcard] using hent.2.1
  · simpa [hcard] using hent.2.2

/-- Non-uniform source prior witness (`pS = PMF.pure 0` over `ZMod 5`): `affineAuthCode (ZMod 5)`
retains exact sharpness `P_I = P_S = 1 / 5` and exact entropies `H(K | M) = I(M; K) = log₂ 5`. -/
theorem affineAuthCodeZMod5PointSourceWitness :
    let c := (affineAuthCode (ZMod 5)).toAuthCode
    let pS : PMF (ZMod 5) := PMF.pure 0
    let pK := PMF.uniformOfFintype (ZMod 5 × ZMod 5)
    substitutionProb c pS pK = (1 : ℝ) / 5 ∧
      PMF.conditionalEntropy (authMsgKeyPMF c pS pK) = Real.logb 2 5 ∧
      PMF.mutualInfo (authMsgKeyPMF c pS pK) = Real.logb 2 5 := by
  have hPS := affineAuthCode_substitutionProb (ZMod 5) (PMF.pure (0 : ZMod 5))
  have hent := entropies_of_isPairwiseIndependentHash (affineAuthCode (ZMod 5))
    (isPairwiseIndependentHash_affineAuthCode (ZMod 5)) (by decide) (PMF.pure (0 : ZMod 5))
  have hcard : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp [ZMod.card]
  exact ⟨by simpa [hcard, one_div] using hPS,
    by simpa [hcard] using hent.2.1,
    by simpa [hcard] using hent.2.2⟩

/-- Non-uniform (deterministic) key strategy `pK = PMF.pure (0, 0)` over `ZMod 5`: the product
entropy bound reduces to `1 = 2 ^ 0 ≤ P_I * P_S`, forcing `P_I = 1` and `P_S = 1`. -/
theorem affineAuthCodeZMod5NonUniformKeyWitness :
    let c := (affineAuthCode (ZMod 5)).toAuthCode
    let pS := PMF.uniformOfFintype (ZMod 5)
    let pK : PMF (ZMod 5 × ZMod 5) := PMF.pure (0, 0)
    PMF.entropy pK = 0 ∧
      impersonationProb c pK = 1 ∧
      substitutionProb c pS pK = 1 := by
  let c := (affineAuthCode (ZMod 5)).toAuthCode
  let pS := PMF.uniformOfFintype (ZMod 5)
  let pK : PMF (ZMod 5 × ZMod 5) := PMF.pure (0, 0)
  have hH : PMF.entropy pK = 0 := PMF.entropy_pure (0, 0)
  have hprod : (1 : ℝ) ≤ impersonationProb c pK * substitutionProb c pS pK := by
    have h := rpow_neg_entropy_le_impersonationProb_mul_substitutionProb c pS pK
    simpa [hH] using h
  have hPI_le : impersonationProb c pK ≤ 1 := impersonationProb_le_one c pK
  have hPS_le : substitutionProb c pS pK ≤ 1 := substitutionProb_le_one c pS pK
  have hPI_nn : 0 ≤ impersonationProb c pK := impersonationProb_nonneg c pK
  have hPS_nn : 0 ≤ substitutionProb c pS pK := substitutionProb_nonneg c pS pK
  have hPI : impersonationProb c pK = 1 := le_antisymm hPI_le (by nlinarith)
  have hPS : substitutionProb c pS pK = 1 := le_antisymm hPS_le (by nlinarith)
  exact ⟨hH, hPI, hPS⟩

/-- Non-field ring witness (`ZMod 4`): `affineAuthCode_impersonationProb` holds under
`[AddGroup F] [Mul F]` without requiring `[Field F]`. -/
theorem affineAuthCodeZMod4ImpersonationWitness :
    impersonationProb (affineAuthCode (ZMod 4)).toAuthCode
      (PMF.uniformOfFintype (ZMod 4 × ZMod 4)) = (1 : ℝ) / 4 := by
  have h := affineAuthCode_impersonationProb (ZMod 4)
  have hcard : (Fintype.card (ZMod 4) : ℝ) = 4 := by simp [ZMod.card]
  simpa [hcard, one_div] using h

/-- Singleton source witness (`S = Unit`): `entropies_of_isPairwiseIndependentHash` holds without
`[Nontrivial S]`. -/
theorem singletonSourceEntropiesWitness :
    let c : CartesianAuthCode Unit (Fin 2) (Fin 2 × Fin 2) := ⟨fun k _ => k.2⟩
    let pS : PMF Unit := PMF.pure ()
    let pK := PMF.uniformOfFintype (Fin 2 × Fin 2)
    PMF.entropy pK = 2 * Real.logb 2 2 ∧
      PMF.conditionalEntropy (authMsgKeyPMF c.toAuthCode pS pK) = Real.logb 2 2 ∧
      PMF.mutualInfo (authMsgKeyPMF c.toAuthCode pS pK) = Real.logb 2 2 := by
  let c : CartesianAuthCode Unit (Fin 2) (Fin 2 × Fin 2) := ⟨fun k _ => k.2⟩
  have hh : IsPairwiseIndependentHash c.tag := by
    refine ⟨fun () y => ?_, fun hx _ _ => (hx (Subsingleton.elim _ _)).elim⟩
    have hc : ({i : Fin 2 × Fin 2 | c.tag i () = y} : Finset (Fin 2 × Fin 2)).card = 2 := by
      fin_cases y <;> decide
    rw [Finset.dens, hc]
    norm_num
  have hent := entropies_of_isPairwiseIndependentHash c hh (by decide) (PMF.pure ())
  simpa [Fintype.card_fin] using hent

end CslibFrontierTests.Crypto.AuthCodesEntropyBounds

end AuthCodesEntropyBoundsSection

/-! ## ConcreteAuthCodesAont -/

section ConcreteAuthCodesAontSection

namespace CslibFrontierTests.Crypto.ConcreteAuthCodesAont

open Cslib.Crypto Cslib.Crypto.Primitives.AuthCodes
open CslibFrontierTests.Crypto.AuthCodes (linearAuthCode)
open scoped NNReal
private theorem fact_prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
attribute [local instance] fact_prime5

/-- Explicit impersonation break on `linearAuthCode (ZMod 5)`: forging `(0, 0)` succeeds with
probability `1`, refuting `Game.SuccWithin` at error `(2 : ℝ≥0)⁻¹`. -/
private theorem linearAuthCodeMod5_impersonation_break :
    ¬ Game.SuccWithin (impersonationGame fun _ => (linearAuthCode (ZMod 5)).toAuthCode)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  intro hsucc
  have hle : Game.succProbability
      (impersonationGame (fun _ => (linearAuthCode (ZMod 5)).toAuthCode)
        (fun _ => PMF.pure ((0 : ZMod 5), (0 : ZMod 5))) 0) ≤ (2 : ℝ≥0)⁻¹ :=
    hsucc 0 () _ trivial
  have h1 : Game.succProbability
      (impersonationGame (fun _ => (linearAuthCode (ZMod 5)).toAuthCode)
        (fun _ => PMF.pure ((0 : ZMod 5), (0 : ZMod 5))) 0) = 1 := by
    have hval : ∀ k : ZMod 5,
        (linearAuthCode (ZMod 5)).toAuthCode.valid k ((0 : ZMod 5), (0 : ZMod 5)) := fun k => by
      rw [CartesianAuthCode.valid_iff]
      simp only [linearAuthCode, mul_zero]
    have htrue : (impersonationGame (fun _ => (linearAuthCode (ZMod 5)).toAuthCode)
        (fun _ => PMF.pure ((0 : ZMod 5), (0 : ZMod 5))) 0) true = 1 := by
      rw [impersonationGame, PMF.bind_comm]
      simp only [PMF.pure_bind, hval, decide_true, PMF.bind_const, PMF.pure_apply, ite_true]
    rw [Game.succProbability, htrue, ENNReal.toNNReal_one]
  rw [h1, ← NNReal.coe_le_coe] at hle
  norm_num at hle

/-- Explicit key-recovery substitution break on `linearAuthCode (ZMod 5)` on source `s = 1`:
observing `(1, t)` reveals `a = t`, so forging `(2, 2 * t)` succeeds with probability `1 > 2⁻¹`. -/
private theorem linearAuthCodeMod5_substitution_break :
    ¬ Game.SuccWithin
        (substitutionGame (fun _ => linearAuthCode (ZMod 5)) (fun _ => PMF.pure (1 : ZMod 5)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  let adv : ∀ _n : ℕ, ZMod 5 × ZMod 5 → PMF (ZMod 5 × ZMod 5) :=
    fun _ p => PMF.pure (2, 2 * p.2)
  intro hsucc
  have hle : Game.succProbability
      (substitutionGame (fun _ => linearAuthCode (ZMod 5)) (fun _ => PMF.pure (1 : ZMod 5))
        adv 0) ≤ (2 : ℝ≥0)⁻¹ :=
    hsucc 0 () adv trivial
  have h1 : Game.succProbability
      (substitutionGame (fun _ => linearAuthCode (ZMod 5)) (fun _ => PMF.pure (1 : ZMod 5))
        adv 0) = 1 := by
    have hne : (2 : ZMod 5) ≠ 1 := by decide
    have htag : ∀ k : ZMod 5,
        (linearAuthCode (ZMod 5)).tag k 2 = 2 * (linearAuthCode (ZMod 5)).tag k 1 := fun k => by
      simp only [linearAuthCode, mul_one, mul_comm]
    have htrue : (substitutionGame (fun _ => linearAuthCode (ZMod 5))
        (fun _ => PMF.pure (1 : ZMod 5)) adv 0) true = 1 := by
      simp only [substitutionGame, adv, PMF.pure_bind, ← htag, eq_true hne, true_and, decide_true,
        PMF.bind_const, PMF.pure_apply, ite_true]
    rw [Game.succProbability, htrue, ENNReal.toNNReal_one]
  rw [h1, ← NNReal.coe_le_coe] at hle
  norm_num at hle


end CslibFrontierTests.Crypto.ConcreteAuthCodesAont

end ConcreteAuthCodesAontSection

/-! ## ConcreteMAC -/

section ConcreteMACSection

namespace CslibFrontierTests.Crypto.ConcreteMAC

open Cslib Cslib.Crypto Cslib.Probability ProbOracleComp Turing.MultiTapeTM
open scoped NNReal ENNReal
private noncomputable def alwaysAcceptMAC : MACScheme where
  keyGen _ := pure []
  sign _ msg := pure msg
  verify _ _ _ := true
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := fun _ _ _ _ _ _ _ => rfl

private def oneVqForger : VqForger :=
  fun n _ => do
    let _ ← ProbOracleComp.query (true, encProd encBits encBits (List.replicate n false, []))
    return ()

/-- Positive/negative budget boundary for `WithinVqQueries`: `oneVqForger` fits `⟨0, 1⟩`, fails
`⟨0, 0⟩`, and wins `alwaysAcceptMAC.sufCmaVqGame` at `n = 128` with probability `1`. -/
theorem withinVqQueries_boundary_and_refutation_128 :
    WithinVqQueries 128 ⟨0, 1⟩ oneVqForger ∧
      ¬ WithinVqQueries 128 ⟨0, 0⟩ oneVqForger ∧
      Game.succProbability (alwaysAcceptMAC.sufCmaVqGame oneVqForger 128).eval = 1 ∧
      ¬ Game.SuccWithin (fun f n => (alwaysAcceptMAC.sufCmaVqGame f n).eval)
        WithinVqQueries (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hFit : WithinVqQueries 128 ⟨0, 1⟩ oneVqForger := by
    refine ⟨?_, ?_⟩
    · exact ((IsWordSigningQueryBounded.query_verify _).bind fun _ => .pure () 0)
    · exact ((IsWordVerificationQueryBounded.query_verify _).bind fun _ => .pure () 0)
  have hNotZero : ¬ WithinVqQueries 128 ⟨0, 0⟩ oneVqForger := by
    rintro ⟨_, hQv⟩
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp hQv).1 (by decide)
  have hEval : (alwaysAcceptMAC.sufCmaVqGame oneVqForger 128).eval = PMF.pure true := by
    simp only [MACScheme.sufCmaVqGame, alwaysAcceptMAC, oneVqForger,
      OracleComp.interpret_bind, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
      StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    dsimp only [MACScheme.sufCmaVqOracle, StateT.run]
    simp only [List.length_replicate, beq_self_eq_true, Bool.true_and, encProd_apply,
      encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, ↓reduceIte,
      List.contains_nil, Bool.not_false, Bool.false_or, ProbComp.eval_pure, PMF.pure_bind]
  have hProb : Game.succProbability (alwaysAcceptMAC.sufCmaVqGame oneVqForger 128).eval = 1 := by
    rw [hEval]
    simp [Game.succProbability]
  refine ⟨hFit, hNotZero, hProb, fun h => ?_⟩
  have hLe := h 128 ⟨0, 1⟩ oneVqForger hFit
  rw [hProb] at hLe
  exact absurd (NNReal.coe_le_coe.mpr hLe) (by norm_num)

end CslibFrontierTests.Crypto.ConcreteMAC

end ConcreteMACSection

/-! ## CarterWegman -/

section CarterWegmanSection

namespace CslibFrontierTests.Crypto.CarterWegman

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.CarterWegman Turing.MultiTapeTM

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Concrete polynomial Carter–Wegman sign and verify over `ZMod 7`:
-- `polyHash 3 [2, 4] = ((1 * 3 + 2) * 3 + 4) = 19 ≡ 5 (mod 7)`,
-- `xpolyHash 3 [2, 4] = 3 * 5 = 15 ≡ 1 (mod 7)`,
-- `sign xpolyHash 3 4 [2, 4] = 1 + 4 = 5 (mod 7)`.
example : sign (xpolyHash (F := ZMod 7)) 3 4 [2, 4] = 5 := by decide

example : verify (xpolyHash (F := ZMod 7)) 3 4 [2, 4] 5 = true := by decide

example : verify (xpolyHash (F := ZMod 7)) 3 4 [2, 4] 6 = false := by decide

-- Concrete pad reconstruction: `-xpolyHash 3 [2, 4] + 5 = -1 + 5 = 4 (mod 7)`.
example : -xpolyHash (F := ZMod 7) 3 [2, 4] + 5 = 4 := by decide

-- Concrete `checkCounterSlot`, `checkCounterEUF`, and `checkCounterSUF` checks on a two-slot
-- pad log.
example :
    checkCounterSlot (xpolyHash (F := ZMod 7)) 3 [([2, 4], 4), ([1], 2)] (0, [2, 4], 5) =
      false := by decide

example :
    checkCounterSUF (xpolyHash (F := ZMod 7)) 3 [([2, 4], 4), ([1], 2)] (0, [2, 4], 5) =
      false := by decide

-- Out-of-bounds counter slot is rejected.
example :
    checkCounterSlot (xpolyHash (F := ZMod 7)) 3 [([2, 4], 4)] (1, [1], 0) = false := by decide

/-- Concrete adaptive one-time forger over `ZMod 7` messages of length at most `2`:
queries `[1, 2]` and outputs `([2, 1], t + 1)`. -/
noncomputable def sampleOneTimeForger :
    OneTimeForger {m : List (ZMod 7) // m.length ≤ 2} (ZMod 7) where
  query := PMF.pure ⟨[1, 2], by decide⟩
  forge _ t := PMF.pure (⟨[2, 1], by decide⟩, t + 1)

/-- Concrete two-query adaptive counter forger over `ZMod 7` messages of length at most `2`:
queries `m₀ = [1, 2]` (receiving `t₀`), queries `m₁ = [2, 1]` (receiving `t₁`), and outputs a
forgery attempt `(0, [0, 3], t₀ + t₁)` against counter slot `0`. -/
noncomputable def sampleCounterForger :
    CounterForger {m : List (ZMod 7) // m.length ≤ 2} (ZMod 7) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ := do
    let t₀ ← OracleComp.query (spec := fun _ : {m : List (ZMod 7) // m.length ≤ 2} => ZMod 7)
      ⟨[1, 2], by decide⟩
    let t₁ ← OracleComp.query (spec := fun _ : {m : List (ZMod 7) // m.length ≤ 2} => ZMod 7)
      ⟨[2, 1], by decide⟩
    return (0, ⟨[0, 3], by decide⟩, t₀ + t₁)

-- Concrete instantiation of one-time, two-query adaptive counter, and zero-query polynomial
-- Carter–Wegman security over `ZMod 7` (`ℓ = 2`).
example :
    Pr[oneTimeGame (PMF.uniformOfFintype (ZMod 7))
      (fun k (m : {m : List (ZMod 7) // m.length ≤ 2}) => xpolyHash k m)
      sampleOneTimeForger] ≤ (2 + 1) / Fintype.card (ZMod 7) ∧
    Pr[counterGame (PMF.uniformOfFintype (ZMod 7))
      (fun k (m : {m : List (ZMod 7) // m.length ≤ 2}) => xpolyHash k m)
      sampleCounterForger] ≤ (2 + 1) / Fintype.card (ZMod 7) ∧
    Pr[counterStrongGame (PMF.uniformOfFintype (ZMod 7))
      (fun k (m : {m : List (ZMod 7) // m.length ≤ 2}) => xpolyHash k m)
      sampleCounterForger] ≤ (2 + 1) / Fintype.card (ZMod 7) ∧
    Pr[zeroQueryGame (PMF.uniformOfFintype (ZMod 7)) (xpolyHash (F := ZMod 7))
      (PMF.pure ([1, 2], 5))] = (Fintype.card (ZMod 7) : ℝ)⁻¹ :=
  ⟨oneTimeGame_xpolyHash_le 2 sampleOneTimeForger,
   counterGame_xpolyHash_le 2 sampleCounterForger,
   counterStrongGame_xpolyHash_le 2 sampleCounterForger,
   zeroQueryGame_apply_true _ _ _⟩

-- Concrete `checkNonceSUF` and `checkRandomNonceSUF` checks over `ZMod 7`:
-- issued nonce `0` with `m₀ = [2, 4]`, `t₀ = 5`, pad function `fun x => if x = 0 then 4 else 1`.
-- Unissued nonce `1` with `m' = [2, 4]` and `t' = xpolyHash 3 [2, 4] + 1 = 1 + 1 = 2` is accepted
-- by `checkNonceSUF` and `checkRandomNonceSUF`.
example :
    checkNonceSUF (xpolyHash (F := ZMod 7)) 3 (fun x : ZMod 7 => if x = 0 then 4 else 1)
      [((([2, 4], 0), 5))] (([2, 4], 1), 2) = true := by decide

-- Repeated nonce in transcript (`0` used twice) is rejected by `checkNonceSUF`.
example :
    checkNonceSUF (xpolyHash (F := ZMod 7)) 3 (fun _ : ZMod 7 => 4)
      [((([2, 4], 0), 5)), ((([1], 0), 0))] (([2, 4], 1), 5) = false := by decide

example :
    checkRandomNonceSUF (xpolyHash (F := ZMod 7)) 3 (fun x : ZMod 7 => if x = 0 then 4 else 1)
      [((([2, 4], 0), 5))] (([2, 4], 1), 2) = true := by decide

-- An accepted candidate under an issued nonce fixes the order of the digest difference.
example : (3 : ZMod 7) ≠ 1 ∧ (3 : ZMod 7) - 1 = 6 - 4 := by
  let hash (_ : Unit) (m : ZMod 7) := m
  let tr : List ((ZMod 7 × Bool) × ZMod 7) := [((1, false), 4)]
  let table : Bool → ZMod 7 := fun _ => 0
  have he : ((1, false), 4) ∈ tr := by decide
  have hcheck : checkNonceSUF hash () (reconstructPadFn hash () tr table) tr ((3, false), 6) =
      true := by
    rw [show tr = [((1, false), 4)] from rfl, reconstructPadFn_cons, reconstructPadFn_nil]
    decide
  exact difference_of_checkNonceSUF_reusedNonce hash () tr table he hcheck

/-- Concrete two-query adaptive nonce-based forger over `ZMod 7` messages of length at most `2`:
queries `(m₀ = [1, 2], x₀ = 0)` (receiving `t₀`), queries `(m₁ = [2, 1], x₁ = 1)` (receiving `t₁`),
and outputs a forgery attempt `(([0, 3], 2), t₀ + t₁)` at an unissued nonce `x' = 2`. -/
noncomputable def sampleNonceForger :
    NonceForger {m : List (ZMod 7) // m.length ≤ 2} (ZMod 7) (ZMod 7) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ := do
    let t₀ ← OracleComp.query
      (spec := fun _ : {m : List (ZMod 7) // m.length ≤ 2} × ZMod 7 => ZMod 7)
      (⟨[1, 2], by decide⟩, 0)
    let t₁ ← OracleComp.query
      (spec := fun _ : {m : List (ZMod 7) // m.length ≤ 2} × ZMod 7 => ZMod 7)
      (⟨[2, 1], by decide⟩, 1)
    return ((⟨[0, 3], by decide⟩, 2), t₀ + t₁)

-- Concrete instantiation of two-query adaptive nonce-based Carter–Wegman security over `ZMod 7`
-- (`ℓ = 2`): forgery probability (even at an unissued nonce `x' = 2`) is at most `3 / 7`.
example :
    Pr[nonceStrongGame (PMF.uniformOfFintype (ZMod 7))
      (fun k (m : {m : List (ZMod 7) // m.length ≤ 2}) => xpolyHash k m)
      sampleNonceForger] ≤ (2 + 1) / Fintype.card (ZMod 7) ∧
    Pr[nonceGame (PMF.uniformOfFintype (ZMod 7))
      (fun k (m : {m : List (ZMod 7) // m.length ≤ 2}) => xpolyHash k m)
      sampleNonceForger] ≤ (2 + 1) / Fintype.card (ZMod 7) :=
  ⟨nonceStrongGame_xpolyHash_le 2 sampleNonceForger,
   nonceGame_xpolyHash_le 2 sampleNonceForger⟩

/-- Concrete two-query adaptive randomized Carter–Wegman forger over `ZMod 7` messages of length at
most `2`: queries `m₀ = [1, 2]` (receiving `(x₀, t₀)`), queries `m₁ = [2, 1]` (receiving
`(x₁, t₁)`), and outputs `(([0, 3], x₀), t₀ + t₁)`. -/
noncomputable def sampleRandomNonceForger :
    RandomNonceForger {m : List (ZMod 7) // m.length ≤ 2} (ZMod 7) (ZMod 7) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ := do
    let p₀ ← OracleComp.query
      (spec := fun _ : {m : List (ZMod 7) // m.length ≤ 2} => ZMod 7 × ZMod 7)
      ⟨[1, 2], by decide⟩
    let p₁ ← OracleComp.query
      (spec := fun _ : {m : List (ZMod 7) // m.length ≤ 2} => ZMod 7 × ZMod 7)
      ⟨[2, 1], by decide⟩
    return ((⟨[0, 3], by decide⟩, p₀.1), p₀.2 + p₁.2)

theorem isQueryBounded_sampleRandomNonceForger (s : sampleRandomNonceForger.Coins) :
    (sampleRandomNonceForger.forge s).IsQueryBounded 2 :=
  .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0

-- Concrete instantiation of two-query adaptive randomized Carter–Wegman security over `ZMod 7`
-- (`ℓ = 2`, `Q = 2`): forgery probability is at most `2^2 / (2 * 7) + 1 / 7 + 3 / 7`.
example :
    Pr[randomNonceStrongGame (PMF.uniformOfFintype (ZMod 7))
      (fun k (m : {m : List (ZMod 7) // m.length ≤ 2}) => xpolyHash k m)
      sampleRandomNonceForger] ≤
      (2 : ℝ) ^ 2 / (2 * Fintype.card (ZMod 7)) + (Fintype.card (ZMod 7) : ℝ)⁻¹ +
        (2 + 1) / Fintype.card (ZMod 7) :=
  randomNonceStrongGame_xpolyHash_le 2 isQueryBounded_sampleRandomNonceForger

-- A repeated nonce selects the first reply and subtracts its tag from the candidate tag.
example :
    let tr : List ((Bool × Bool) × ZMod 7) := [((false, false), 1), ((true, false), 2)]
    nonceDifferenceGuess tr ((true, false), 4) = some ⟨⟨false, true⟩, 3⟩ ∧
      nonceDifferenceGuess tr ((true, true), 4) = none := by
  dsimp only
  constructor
  · simp [nonceDifferenceGuess, show (4 : ZMod 7) - 1 = 3 by decide]
  · simp [nonceDifferenceGuess]

-- The word predictor takes the first response at the candidate nonce and abstains at a fresh one.
example :
    let log : List NonceTaggedMessage :=
      [⟨⟨[true], [false]⟩, [false]⟩, ⟨⟨[false], [false]⟩, [true]⟩]
    noncePredictWord 1 1 ⟨⟨[true], [false]⟩, [true]⟩ log = ⟨⟨[false], [true]⟩, [false]⟩ ∧
      noncePredictWord 1 1 ⟨⟨[], [true]⟩, [true]⟩ log = ⟨⟨[false], [false]⟩, []⟩ := ⟨rfl, rfl⟩

/-! ### Computational `NonceMACScheme` and `MACScheme` Carter–Wegman tests -/

-- Exact wire-layout preservation for `encNonceMessage` and `encNonceTaggedMessage`.
example (m : NonceMessage) :
    encNonceMessage m = encProd encBits encBits (m.msg, m.nonce) := rfl

example (x : NonceTaggedMessage) :
    encNonceTaggedMessage x =
      encProd (encProd encBits encBits) encBits ((x.msg, x.nonce), x.tag) := rfl

-- `DecidableEq NonceTaggedMessage` and `encNonceTaggedMessage` distinguish changes in each field.
example :
    let base : NonceTaggedMessage := ⟨⟨[false], [true]⟩, [false, true]⟩
    let diffMsg : NonceTaggedMessage := ⟨⟨[true], [true]⟩, [false, true]⟩
    let diffNonce : NonceTaggedMessage := ⟨⟨[false], [false]⟩, [false, true]⟩
    let diffTag : NonceTaggedMessage := ⟨⟨[false], [true]⟩, [true, false]⟩
    base ≠ diffMsg ∧ base ≠ diffNonce ∧ base ≠ diffTag ∧
      encNonceTaggedMessage base ≠ encNonceTaggedMessage diffMsg ∧
      encNonceTaggedMessage base ≠ encNonceTaggedMessage diffNonce ∧
      encNonceTaggedMessage base ≠ encNonceTaggedMessage diffTag := by
  decide

/-- Identity schedule `id : ℕ → ℕ` is computable in plain polynomial time in unary. -/
theorem computableInPolyTime_id : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary := by
  polytime

/-- Two-query adaptive `NonceMACForger` that queries `0^n` at nonce `0^n` (receiving `t₀`),
then queries `1^n` at nonce `true :: 0^(n-1)` (receiving `t₁`), and outputs a candidate forgery
`⟨⟨0^n, true :: 0^(n-1)⟩, BitString.listXor n [t₀, t₁]⟩`. -/
def twoQueryNonceMACForger : NonceMACForger :=
  fun n _ => do
    let t₀ ← List.take n <$>
      ProbOracleComp.query
        ((), encProd encBits encBits (List.replicate n false, List.replicate n false))
    let t₁ ← List.take n <$>
      ProbOracleComp.query
        ((), encProd encBits encBits
          (List.replicate n true, true :: List.replicate (n - 1) false))
    return ⟨⟨List.replicate n false, true :: List.replicate (n - 1) false⟩,
      BitString.listXor n [t₀, t₁]⟩

/-- `twoQueryNonceMACForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_twoQueryNonceMACForger :
    IsOraclePPT encNonceTaggedMessage twoQueryNonceMACForger := by
  have hq0 : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take p.1 <$>
          ProbOracleComp.query
            ((), encProd encBits encBits (List.replicate p.1 false, List.replicate p.1 false))) :=
    IsOraclePPTOn.query_take () (by polytime) (by polytime)
  have hq1 : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun q : (ℕ × List Bool) × List Bool =>
        List.take q.1.1 <$>
          ProbOracleComp.query
            ((), encProd encBits encBits
              (List.replicate q.1.1 true, true :: List.replicate (q.1.1 - 1) false))) :=
    IsOraclePPTOn.query_take () (by polytime) (by polytime)
  have hstep1 := hq1.map_with
    (output := encNonceTaggedMessage)
    (f := fun (q : (ℕ × List Bool) × List Bool) t₁ =>
      (⟨⟨List.replicate q.1.1 false, true :: List.replicate (q.1.1 - 1) false⟩,
        BitString.listXor q.1.1 [q.2, t₁]⟩ : NonceTaggedMessage))
    (by polytime)
  unfold twoQueryNonceMACForger
  exact (hq0.bind_with hstep1).isOraclePPT

-- Concrete `IsOraclePPT` admissibility check for `prfNonceToPrfDistinguisher` on the two-query
-- adaptive `NonceMACForger` and `BitString.LinearHash.wordHash`.
example :
    IsOraclePPT encBool
      (prfNonceToPrfDistinguisher id
        (fun n => BitString.sampleList (n * id n))
        BitString.LinearHash.wordHash
        twoQueryNonceMACForger) :=
  isOraclePPT_prfNonceToPrfDistinguisher
    computableInPolyTime_id
    (isPPTOn_linearHashSeed computableInPolyTime_id)
    computableInPolyTime_linearHashWordHash
    isOraclePPT_twoQueryNonceMACForger

-- End-to-end asymptotic `NonceMACScheme.SUFCMA` and `NonceMACScheme.EUFCMA` checks for
-- `linearHashNonceMAC`, plus quantitative SUF-CMA bound instantiated on `twoQueryNonceMACForger`.
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    (linearHashNonceMAC id family computableInPolyTime_id hprf.polyTime).SUFCMA ∧
    (linearHashNonceMAC id family computableInPolyTime_id hprf.polyTime).EUFCMA :=
  ⟨hprf.sufCma_linearHashNonceMAC computableInPolyTime_id,
   hprf.eufCma_linearHashNonceMAC computableInPolyTime_id⟩

example {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) (n : ℕ) :
    (ProbComp.eval
      ((linearHashNonceMAC id family computableInPolyTime_id hfamily).sufCmaGame
        twoQueryNonceMACForger n) true).toReal ≤
      ((2 : ℝ) ^ n)⁻¹ + ((2 : ℝ) ^ n)⁻¹ +
        (Game.advantage
          (ProbComp.eval
            (prfRealGame id family
              (prfNonceToPrfDistinguisher id (fun k => BitString.sampleList (k * id k))
                BitString.LinearHash.wordHash twoQueryNonceMACForger) n))
          (ProbComp.eval
            (prfIdealGame id id
              (prfNonceToPrfDistinguisher id (fun k => BitString.sampleList (k * id k))
                BitString.LinearHash.wordHash twoQueryNonceMACForger) n)) : ℝ) :=
  sufCmaGame_linearHashNonceMAC_toReal_le
    computableInPolyTime_id hfamily n twoQueryNonceMACForger

-- Counter-stateful use: the nonce of counter `j` is the `n`-bit little-endian binary
-- representation of `j`, so counter `0` is the all-zero nonce `0ⁿ`.
example : BitString.lowBits 3 0 = List.replicate 3 false ∧
    BitString.lowBits 3 6 = [false, true, true] := by decide

-- The counter signing oracle unfolds in a client: once `2 ^ L` tags are issued, every request
-- receives the empty word and leaves the state unchanged.
example (M : NonceMACScheme) (n : ℕ) (sk : List Bool) (request : Unit × List Bool)
    (issued : List NonceTaggedMessage) :
    M.counterSigningOracle n sk request (2 ^ M.nonceLen n, issued) =
      pure ([], 2 ^ M.nonceLen n, issued) := by
  simp [NonceMACScheme.counterSigningOracle]

-- A request of the wrong length is refused without using a counter value: the reply is the empty
-- word and the state, counter included, is unchanged.
example (M : NonceMACScheme) (n j : ℕ) (sk msg : List Bool) (hmsg : msg.length ≠ M.msgLen n)
    (issued : List NonceTaggedMessage) :
    M.counterSigningOracle n sk ((), msg) (j, issued) = pure ([], j, issued) := by
  simp [NonceMACScheme.counterSigningOracle, hmsg]

-- The counter game unfolds in a client: a forger that outputs a message of the wrong length
-- without querying never wins.
example (M : NonceMACScheme) (n : ℕ) (msg nonce tag : List Bool) (hmsg : msg.length ≠ M.msgLen n) :
    ProbComp.eval (M.counterSufCmaGame (fun _ _ => pure ⟨⟨msg, nonce⟩, tag⟩) n) =
      PMF.pure false := by
  have hbeq : (msg.length == M.msgLen n) = false := beq_false_of_ne hmsg
  simp only [NonceMACScheme.counterSufCmaGame, OracleComp.interpret_pure, StateT.run_pure,
    bind_pure_comp, map_pure, hbeq, Bool.false_and, ProbComp.eval_map]
  exact PMF.map_const _ _

-- `CounterSUFCMA` unfolds in a client to indistinguishability from the always-losing game.
example (M : NonceMACScheme) (h : M.CounterSUFCMA) :
    Game.Indistinguishable (fun adversary n => ProbComp.eval (M.counterSufCmaGame adversary n))
      (fun _ _ => PMF.pure false) (IsOraclePPT encNonceTaggedMessage) :=
  h

/-- Two-query adaptive `NonceMACForger` for the counter signing oracle: queries raw `n`-bit
messages `0^n` and `1^n`, decodes `(nonce₀, tag₀)` and `(nonce₁, tag₁)`, and returns a candidate
forgery on `(0^n, nonce₁)` with `BitString.listXor n [tag₀, tag₁]`. -/
private def twoQueryCounterNonceMACForger : NonceMACForger :=
  fun n _ => do
    let reply₀ ← List.take (3 * n + 1) <$> ProbOracleComp.query ((), List.replicate n false)
    let reply₁ ← List.take (3 * n + 1) <$> ProbOracleComp.query ((), List.replicate n true)
    return ⟨⟨List.replicate n false, undelimit reply₁⟩,
      BitString.listXor n [dropDelimited reply₀, dropDelimited reply₁]⟩

/-- `twoQueryCounterNonceMACForger` is uniformly strict oracle-PPT. -/
private theorem isOraclePPT_twoQueryCounterNonceMACForger :
    IsOraclePPT encNonceTaggedMessage twoQueryCounterNonceMACForger := by
  ppt [twoQueryCounterNonceMACForger]

-- The counter-to-nonce reduction is oracle-PPT on `twoQueryCounterNonceMACForger`, for any
-- polynomial-time truncation bound.
example {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPT encNonceTaggedMessage
      ((linearHashNonceMAC id family computableInPolyTime_id hfamily).counterForger
        (fun n ℓ => n + ℓ) twoQueryCounterNonceMACForger) :=
  NonceMACScheme.isOraclePPT_counterForger (by polytime) isOraclePPT_twoQueryCounterNonceMACForger

-- End-to-end: under a PRF, the counter-mode two-query forger has negligible success against the
-- counter-stateful linear-hash Carter–Wegman MAC, and running it at `n = 2` advances the counter
-- to `2`, records both `(msg, nonce, tag)` triples, and decodes `nonce₁` and the full 2-bit tags.
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      ((linearHashNonceMAC id family computableInPolyTime_id hprf.polyTime).counterSufCmaGame
        twoQueryCounterNonceMACForger n))) :=
  (hprf.counterSufCma_linearHashNonceMAC computableInPolyTime_id).negligible _
    isOraclePPT_twoQueryCounterNonceMACForger

example :
    let counterTagMAC : NonceMACScheme := {
      msgLen := fun _ => 2
      nonceLen := fun _ => 2
      msgLen_polyTime := by fun_prop
      nonceLen_polyTime := by fun_prop
      keyGen _ := pure []
      sign _ msg nonce := pure
        (if msg.length == 2 && nonce.length == 2 then [msg.headD false, msg.headD false] else [])
      verify _ msg nonce tag :=
        msg.length == 2 && nonce.length == 2 && tag == [msg.headD false, msg.headD false]
      keyGen_ppt := by ppt
      sign_ppt := by ppt
      verify_polyTime := by polytime
      verify_sign _ _ _ msg hmsg nonce hnonce tag htag := by
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
        subst htag
        simp [hmsg, hnonce] }
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (counterTagMAC.counterSigningOracle 2 []))
      (twoQueryCounterNonceMACForger 2 [])).run (0, [])) =
      PMF.pure (⟨⟨[false, false], [true, false]⟩, [true, true]⟩,
        (2, [⟨⟨[true, true], [true, false]⟩, [true, true]⟩,
             ⟨⟨[false, false], [false, false]⟩, [false, false]⟩])) := by
  intro counterTagMAC
  dsimp only [counterTagMAC, twoQueryCounterNonceMACForger, NonceMACScheme.counterSigningOracle,
    StateT.run]
  simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, OracleComp.interpret_map,
    ProbOracleComp.interpret_query]
  exact congrArg PMF.pure (by decide)

/-- Two-query adaptive `Forger` for randomized Carter–Wegman (`MACScheme`): queries `0^n`
(receiving encoded `(nonce₀, tag₀)` of length `3 * n + 1`), queries `1^n` (receiving encoded
`(nonce₁, tag₁)`), and outputs `(0^n, raw₁)` as its candidate forgery. -/
private def twoQueryRandomMACForger : Forger :=
  fun n _ => do
    let _ ← List.take (3 * n + 1) <$>
      ProbOracleComp.query ((), List.replicate n false)
    let raw₁ ← List.take (3 * n + 1) <$>
      ProbOracleComp.query ((), List.replicate n true)
    return (List.replicate n false, raw₁)

/-- `twoQueryRandomMACForger` is uniformly strict oracle-PPT. -/
private theorem isOraclePPT_twoQueryRandomMACForger :
    IsOraclePPT (encProd encBits encBits) twoQueryRandomMACForger := by
  ppt [twoQueryRandomMACForger]

/-- `twoQueryRandomMACForger` makes at most `2` signing queries. -/
private theorem isQueryBounded_twoQueryRandomMACForger (k : ℕ) :
    (twoQueryRandomMACForger k []).IsQueryBounded 2 := by
  unfold twoQueryRandomMACForger
  refine OracleComp.IsCostBounded.bind (n := 1) (m := 1) ?_ fun _ => ?_
  · rw [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query ((), List.replicate k false)
  · refine OracleComp.IsCostBounded.bind (n := 1) (m := 0) ?_ fun _ => ?_
    · rw [OracleComp.isCostBounded_map_iff]
      exact ProbOracleComp.IsQueryBounded.query ((), List.replicate k true)
    · exact OracleComp.IsCostBounded.pure _ 0

-- `randomMAC.verify` rejects a non-canonical empty word even when the underlying verifier accepts.
example (M : NonceMACScheme) (nonceLenOfKey : List Bool → ℕ)
    (hpoly : ComputableInPolyTime nonceLenOfKey encBits encUnary)
    (hlen : ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, nonceLenOfKey sk = M.nonceLen n)
    (sk msg : List Bool) :
    (M.randomMAC nonceLenOfKey hpoly hlen).verify sk msg [] = false := by
  simp [NonceMACScheme.randomMAC]

-- `randomMAC.verify` rejects a canonically framed tag whose nonce has the wrong length.
example (M : NonceMACScheme) (nonceLenOfKey : List Bool → ℕ)
    (hpoly : ComputableInPolyTime nonceLenOfKey encBits encUnary)
    (hlen : ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, nonceLenOfKey sk = M.nonceLen n)
    (sk msg nonce tag : List Bool) (hnl : nonce.length ≠ nonceLenOfKey sk) :
    (M.randomMAC nonceLenOfKey hpoly hlen).verify sk msg
      (encProd encBits encBits (nonce, tag)) = false := by
  simp [NonceMACScheme.randomMAC, encProd_apply, encBits_apply, undelimit_delimit_append, hnl]

-- `randomNonceForger` preserves the query budget of `twoQueryRandomMACForger`.
example (k : ℕ) :
    (NonceMACScheme.randomNonceForger id id (fun n _ => n)
      twoQueryRandomMACForger k []).IsQueryBounded 2 :=
  NonceMACScheme.isQueryBounded_randomNonceForger id id (fun n _ => n)
    (isQueryBounded_twoQueryRandomMACForger k)

-- Concrete `IsOraclePPT` admissibility check for `prfRandomNonceToPrfDistinguisher` on the
-- two-query adaptive `Forger` and `BitString.LinearHash.wordHash`.
example :
    IsOraclePPT encBool
      (prfRandomNonceToPrfDistinguisher id
        (fun n => BitString.sampleList (n * id n))
        BitString.LinearHash.wordHash
        twoQueryRandomMACForger) :=
  isOraclePPT_prfRandomNonceToPrfDistinguisher
    computableInPolyTime_id
    (isPPTOn_linearHashSeed computableInPolyTime_id)
    computableInPolyTime_linearHashWordHash
    isOraclePPT_twoQueryRandomMACForger

-- End-to-end asymptotic `MACScheme.SUFCMA`, `MACScheme.EUFCMA`, and `MACScheme.OneTimeEUFCMA`
-- checks for `linearHashRandomMAC`, plus quantitative SUF-CMA bound instantiated on
-- `twoQueryRandomMACForger`.
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    (linearHashRandomMAC id family computableInPolyTime_id hprf.polyTime).SUFCMA ∧
    (linearHashRandomMAC id family computableInPolyTime_id hprf.polyTime).EUFCMA ∧
    (linearHashRandomMAC id family computableInPolyTime_id hprf.polyTime).OneTimeEUFCMA :=
  ⟨hprf.sufCma_linearHashRandomMAC computableInPolyTime_id,
   hprf.eufCma_linearHashRandomMAC computableInPolyTime_id,
   hprf.oneTimeEUFCMA_linearHashRandomMAC computableInPolyTime_id⟩

example {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) (n : ℕ) :
    (ProbComp.eval
      ((linearHashRandomMAC id family computableInPolyTime_id hfamily).sufCmaGame
        twoQueryRandomMACForger n) true).toReal ≤
      (2 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) + ((2 : ℝ) ^ n)⁻¹ + ((2 : ℝ) ^ n)⁻¹ +
        (Game.advantage
          (ProbComp.eval
            (prfRealGame id family
              (prfRandomNonceToPrfDistinguisher id
                (fun k => BitString.sampleList (k * id k))
                BitString.LinearHash.wordHash twoQueryRandomMACForger) n))
          (ProbComp.eval
            (prfIdealGame id id
              (prfRandomNonceToPrfDistinguisher id
                (fun k => BitString.sampleList (k * id k))
                BitString.LinearHash.wordHash twoQueryRandomMACForger) n)) : ℝ) :=
  sufCmaGame_linearHashRandomMAC_toReal_le
    computableInPolyTime_id hfamily (isQueryBounded_twoQueryRandomMACForger n)

private noncomputable def constTagNonceMAC : NonceMACScheme where
  msgLen := fun _ => 2
  nonceLen := fun _ => 2
  msgLen_polyTime := by fun_prop
  nonceLen_polyTime := by fun_prop
  keyGen _ := pure []
  sign _ msg nonce := pure (if (msg.length == 2) && (nonce.length == 2) then [true, false] else [])
  verify _ msg nonce tag := (msg.length == 2) && (nonce.length == 2) && (tag == [true, false])
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign _ _ _ msg hmsg nonce hnonce tag htag := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    subst htag
    simp [hmsg, hnonce]

-- Full-tag recovery witness at `n = 2`: because `twoQueryRandomMACForger` retains `3 * n + 1 = 7`
-- bits (all bits of `encProd encBits encBits (nonce₁, [true, false])`), it preserves the 2-bit
-- tag on `1^2` and wins `randomMAC.sufCmaGame` on `0^2` whenever `nonce₁ ≠ nonce₀`.
example :
    let R := constTagNonceMAC.randomMAC (fun _ => 2) (by fun_prop) (fun _ _ _ => rfl)
    true ∈ (ProbComp.eval (R.sufCmaGame twoQueryRandomMACForger 2)).support := by
  intro R
  simp only [R, MACScheme.sufCmaGame, NonceMACScheme.randomMAC, constTagNonceMAC,
    twoQueryRandomMACForger, OracleComp.interpret_bind, OracleComp.interpret_pure,
    OracleComp.interpret_map, ProbOracleComp.interpret_query,
    StateT.run_bind, StateT.run_pure, StateT.run_map,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind, PMF.bind_map,
    Function.comp_def]
  dsimp only [MACScheme.signingPairOracle, MACScheme.signingPairOracleOn, StateT.run]
  simp only [List.length_replicate, beq_self_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind,
    BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨[false, false], BitString.mem_support_uniformList_iff.mpr rfl,
    [true, true], BitString.mem_support_uniformList_iff.mpr rfl, ?_⟩
  decide

/-! ### Canonical key- and tag-framing regressions for `carterWegmanNonceMAC` -/

private def delimitMalleated : List Bool → List Bool
  | [] => [true]
  | b :: w => true :: b :: delimitMalleated w

private theorem delimitMalleated_ne_delimit : ∀ w : List Bool, delimitMalleated w ≠ delimit w
  | [] => by decide
  | _ :: w => fun h => by
    simp only [delimitMalleated, delimit_cons, List.cons.injEq, true_and] at h
    exact delimitMalleated_ne_delimit w h

private theorem carterWegmanValidKey_delimitMalleated (w : List Bool) :
    carterWegmanValidKey (delimitMalleated w) = false := by
  have hund : ∀ u : List Bool, undelimit (delimitMalleated u) = u := by
    intro u
    induction u with
    | nil => rfl
    | cons _ u ih => simp only [delimitMalleated, undelimit_true_cons_cons, ih]
  have hdrop : ∀ u : List Bool, dropDelimited (delimitMalleated u) = [] := by
    intro u
    induction u with
    | nil => rfl
    | cons _ u ih => simp only [delimitMalleated, dropDelimited_true_cons_cons, ih]
  rw [Bool.eq_false_iff]
  intro hvalid
  have heq := (carterWegmanValidKey_eq_true_iff _).mp hvalid
  simp only [hund w, hdrop w, encProd_apply, encBits_apply, List.append_nil] at heq
  exact delimitMalleated_ne_delimit w heq.symm

-- Positive `n = 1` round-trip and canonical tag-framing boundary checks on `carterWegmanNonceMAC`,
-- plus the canonical `n = 0` boundary `[false] = encProd ([], [])` with framed tag `[true]`.
example :
    let family : List Bool → List Bool → List Bool := List.zipWith xor
    let hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
        (encProd encBits encBits) encBits := by polytime
    let mac := carterWegmanNonceMAC id (fun n => BitString.sampleList (n * id n))
      BitString.LinearHash.wordHash family computableInPolyTime_id
      (isPPTOn_linearHashSeed computableInPolyTime_id)
      computableInPolyTime_linearHashWordHash hfamily
    let sk1 := encProd encBits encBits ([true], [false])
    carterWegmanValidKey sk1 = true ∧
      carterWegmanNonceSign? id BitString.LinearHash.wordHash family sk1 [true] [false] =
        some [true] ∧
      mac.sign sk1 [true] [false] = pure [true, true] ∧
      mac.verify sk1 [true] [false] [true, true] = true ∧
      mac.verify sk1 [true] [false] [true, false] = false ∧
      mac.verify sk1 [true] [false] [false, true] = false ∧
      mac.verify sk1 [true] [false] [true] = false ∧
      mac.verify sk1 [true] [false] [] = false ∧
      mac.verify sk1 [true] [false] [false] = false ∧
      carterWegmanValidKey [false] = true ∧
      mac.sign [false] [] [] = pure [true] ∧
      mac.verify [false] [] [] [true] = true ∧
      mac.verify [false] [] [] [] = false ∧
      mac.verify [false] [] [] [false] = false := by
  intro family hfamily mac sk1
  have hvalid1 : carterWegmanValidKey sk1 = true := by
    simpa only [sk1, encProd_apply, encBits_apply] using
      carterWegmanValidKey_delimit_append [true] [false]
  have hsign1 :
      carterWegmanNonceSign? id BitString.LinearHash.wordHash family sk1 [true] [false] =
        some [true] := by
    decide
  refine ⟨hvalid1, hsign1, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_, by decide, by decide, by decide⟩
  · simp [mac, carterWegmanNonceMAC, hsign1]
  · simp only [mac, carterWegmanNonceMAC]
    congr 1

-- Negative regression 1: same-length non-canonical `delimitMalleated k` is universally rejected
-- by `.sign` (returns `[false]`) and `.verify` (returns `false`) and never aliases canonical
-- `encProd encBits encBits (k, [])`.
example (msgLen : ℕ → ℕ) (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool) (family : List Bool → List Bool → List Bool)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (k msg nonce tag : List Bool) :
    let mac := carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily
    let sk := encProd encBits encBits (k, [])
    let sk' := delimitMalleated k
    let m0 := List.replicate (msgLen 0) false
    carterWegmanNonceSign? msgLen hash family sk' msg nonce = none ∧
      mac.sign sk' msg nonce = pure [false] ∧
      mac.verify sk' msg nonce tag = false ∧
      mac.sign sk' m0 [] ≠ mac.sign sk m0 [] ∧
      mac.verify sk' m0 [] [true] ≠ mac.verify sk m0 [] [true] := by
  intro mac sk sk' m0
  have hbad : carterWegmanValidKey sk' = false := carterWegmanValidKey_delimitMalleated k
  have hnone := carterWegmanNonceSign?_eq_none_of_invalid msgLen hash family sk' msg nonce
    (.inl hbad)
  have hsign' := carterWegmanNonceMAC_sign_eq_reject_of_invalid msgLen seed hash family hmsgLen
    hseed hhash hfamily sk' msg nonce (.inl hbad)
  have hver' := carterWegmanNonceMAC_verify_eq_false_of_invalid msgLen seed hash family hmsgLen
    hseed hhash hfamily sk' msg nonce tag (.inl hbad)
  have hsign'0 := carterWegmanNonceMAC_sign_eq_reject_of_invalid msgLen seed hash family hmsgLen
    hseed hhash hfamily sk' m0 [] (.inl hbad)
  have hver'0 := carterWegmanNonceMAC_verify_eq_false_of_invalid msgLen seed hash family hmsgLen
    hseed hhash hfamily sk' m0 [] [true] (.inl hbad)
  have hdrop0 : dropDelimited (delimit k) = [] := by
    simpa only [List.append_nil] using dropDelimited_delimit_append k []
  have hvk0 : carterWegmanValidKey (delimit k) = true := by
    simpa only [List.append_nil] using carterWegmanValidKey_delimit_append k []
  have hxor0 (xs : List (List Bool)) : BitString.listXor 0 xs = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [BitString.length_listXor]
  have hsign0 : mac.sign sk m0 [] = pure [true] := by
    simp [mac, carterWegmanNonceMAC, carterWegmanNonceSign?, sk, m0, hdrop0, hvk0, hxor0]
  have hver0 : mac.verify sk m0 [] [true] = true := by
    simp [mac, carterWegmanNonceMAC, carterWegmanNonceSign?, sk, m0, hdrop0, hvk0, hxor0]
  refine ⟨hnone, hsign', hver', ?_, ?_⟩
  · rw [hsign'0, hsign0]
    intro heq
    have hmem := congrArg (fun p => ([false] : List Bool) ∈ (ProbComp.eval p).support) heq
    simp at hmem
  · rw [hver'0, hver0]
    decide

-- Negative regression 2: malformed keys `[]`, `[true]`, and `delimitMalleated k` fail verification
-- unconditionally, canonical `[false]` rejects empty tags `[]` and rejection sentinels `[false]`,
-- and `[true]` no longer aliases `[false]` when `msgLen 0 = 0`.
example (msgLen : ℕ → ℕ) (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool) (family : List Bool → List Bool → List Bool)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (k msg nonce tag : List Bool) :
    let mac := carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily
    mac.verify [] msg nonce tag = false ∧
      mac.verify [true] msg nonce tag = false ∧
      mac.verify (delimitMalleated k) msg nonce tag = false ∧
      mac.verify [false] msg nonce [] = false ∧
      mac.verify [false] msg nonce [false] = false ∧
      (msgLen 0 = 0 →
        mac.sign [true] [] [] ≠ mac.sign [false] [] [] ∧
        mac.verify [true] [] [] [true] ≠ mac.verify [false] [] [] [true]) := by
  intro mac
  have hbad0 : carterWegmanValidKey [] = false := by decide
  have hbad1 : carterWegmanValidKey [true] = false := by decide
  have hbadM : carterWegmanValidKey (delimitMalleated k) = false :=
    carterWegmanValidKey_delimitMalleated k
  refine ⟨
    carterWegmanNonceMAC_verify_eq_false_of_invalid _ _ _ _ _ _ _ _ _ _ _ _ (.inl hbad0),
    carterWegmanNonceMAC_verify_eq_false_of_invalid _ _ _ _ _ _ _ _ _ _ _ _ (.inl hbad1),
    carterWegmanNonceMAC_verify_eq_false_of_invalid _ _ _ _ _ _ _ _ _ _ _ _ (.inl hbadM),
    carterWegmanNonceMAC_verify_eq_false_of_invalid _ _ _ _ _ _ _ _ _ _ _ _
      (.inr (.inr (.inr (by decide)))),
    carterWegmanNonceMAC_verify_eq_false_of_invalid _ _ _ _ _ _ _ _ _ _ _ _
      (.inr (.inr (.inr (by decide)))),
    fun h0 => ?_⟩
  have hxor0 (xs : List (List Bool)) : BitString.listXor 0 xs = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [BitString.length_listXor]
  have hsignF : mac.sign [false] [] [] = pure [true] := by
    have hvk : carterWegmanValidKey [false] = true := by decide
    simp [mac, carterWegmanNonceMAC, carterWegmanNonceSign?, hvk, h0, hxor0]
  have hsignT : mac.sign [true] [] [] = pure [false] :=
    carterWegmanNonceMAC_sign_eq_reject_of_invalid _ _ _ _ _ _ _ _ _ _ _ (.inl hbad1)
  have hverF : mac.verify [false] [] [] [true] = true := by
    have hvk : carterWegmanValidKey [false] = true := by decide
    simp [mac, carterWegmanNonceMAC, carterWegmanNonceSign?, hvk, h0, hxor0]
  have hverT : mac.verify [true] [] [] [true] = false :=
    carterWegmanNonceMAC_verify_eq_false_of_invalid _ _ _ _ _ _ _ _ _ _ _ _ (.inl hbad1)
  refine ⟨?_, by simp [hverT, hverF]⟩
  rw [hsignT, hsignF]
  intro heq
  have hmem := congrArg (fun p => ([false] : List Bool) ∈ (ProbComp.eval p).support) heq
  simp at hmem

-- Negative regression 3: on wrong message or nonce lengths, `.sign` returns explicit `[false]`
-- rather than silent `[]`, `carterWegmanNonceSign?` returns `none`, and `.verify` rejects
-- `[false]`.
example (msgLen : ℕ → ℕ) (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool) (family : List Bool → List Bool → List Bool)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (k prfKey msg nonce : List Bool)
    (hbad : msg.length ≠ msgLen prfKey.length ∨ nonce.length ≠ prfKey.length) :
    let mac := carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily
    let sk := encProd encBits encBits (k, prfKey)
    carterWegmanNonceSign? msgLen hash family sk msg nonce = none ∧
      mac.sign sk msg nonce = pure [false] ∧
      mac.sign sk msg nonce ≠ pure [] ∧
      mac.verify sk msg nonce [false] = false := by
  intro mac sk
  have hdrop : dropDelimited sk = prfKey := by simp [sk]
  have hinv : carterWegmanValidKey sk = false ∨
      msg.length ≠ msgLen (dropDelimited sk).length ∨
      nonce.length ≠ (dropDelimited sk).length := by
    rw [hdrop]
    exact .inr hbad
  have hsign := carterWegmanNonceMAC_sign_eq_reject_of_invalid msgLen seed hash family hmsgLen
    hseed hhash hfamily sk msg nonce hinv
  refine ⟨carterWegmanNonceSign?_eq_none_of_invalid msgLen hash family sk msg nonce hinv,
    hsign, ?_,
    carterWegmanNonceMAC_verify_eq_false_of_invalid msgLen seed hash family hmsgLen
      hseed hhash hfamily sk msg nonce [false] (.inr (.inr (.inr (by decide))))⟩
  rw [hsign]
  intro heq
  have hmem := congrArg (fun p => ([false] : List Bool) ∈ (ProbComp.eval p).support) heq
  simp at hmem

-- Negative regression 4: `randomMAC` applied to `carterWegmanNonceMAC` inherits canonical key
-- and inner tag framing rejection.
example (msgLen : ℕ → ℕ) (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool) (family : List Bool → List Bool → List Bool)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (k prfKey msg nonce fullTag : List Bool) :
    let mac := carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily
    let hlen : ∀ n, ∀ sk ∈ (ProbComp.eval (mac.keyGen n)).support,
        (dropDelimited sk).length = n := by
      intro n sk hsk
      simp only [mac, carterWegmanNonceMAC, carterWegmanKeyGen, ProbComp.eval_bind,
        ProbComp.eval_pure, BitString.eval_sampleList, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hsk
      rcases hsk with ⟨_, -, pk, hpk, rfl⟩
      simpa using BitString.length_of_mem_support_uniformList hpk
    let rmac := mac.randomMAC (fun sk => (dropDelimited sk).length) (by fun_prop) hlen
    let sk := encProd encBits encBits (k, prfKey)
    rmac.verify [] msg fullTag = false ∧
      rmac.verify [true] msg fullTag = false ∧
      rmac.verify sk msg (encProd encBits encBits (nonce, [])) = false ∧
      rmac.verify sk msg (encProd encBits encBits (nonce, [false])) = false := by
  intro mac hlen rmac sk
  have hv0 := carterWegmanNonceMAC_verify_eq_false_of_invalid msgLen seed hash family hmsgLen
    hseed hhash hfamily [] msg (undelimit fullTag) (dropDelimited fullTag) (.inl (by decide))
  have hv1 := carterWegmanNonceMAC_verify_eq_false_of_invalid msgLen seed hash family hmsgLen
    hseed hhash hfamily [true] msg (undelimit fullTag) (dropDelimited fullTag) (.inl (by decide))
  have hve := carterWegmanNonceMAC_verify_eq_false_of_invalid msgLen seed hash family hmsgLen
    hseed hhash hfamily sk msg nonce [] (.inr (.inr (.inr (by decide))))
  have hvf := carterWegmanNonceMAC_verify_eq_false_of_invalid msgLen seed hash family hmsgLen
    hseed hhash hfamily sk msg nonce [false] (.inr (.inr (.inr (by decide))))
  have hdn : dropDelimited (delimit nonce) = [] := by
    simpa only [List.append_nil] using dropDelimited_delimit_append nonce []
  refine ⟨by simp [rmac, mac, NonceMACScheme.randomMAC, hv0],
    by simp [rmac, mac, NonceMACScheme.randomMAC, hv1],
    by simp [rmac, mac, NonceMACScheme.randomMAC, hdn, hve],
    by simp [rmac, mac, NonceMACScheme.randomMAC, hvf]⟩

end CslibFrontierTests.Crypto.CarterWegman

end CarterWegmanSection

/-! ## Cascade -/

section CascadeSection

namespace CslibFrontierTests.Crypto.Cascade

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

private def toggle (key block : List Bool) : List Bool :=
  if block.headD false then key.map (!·) else key

example : cascadeFamily (fun _ => 1) toggle [true, false] [] = [true, false] :=
  cascadeFamily_nil _ _ _

example : cascadeFamily (fun _ => 1) toggle [true, false] [true, false] = [false, true] := by
  decide

example :
    cascadeFamily (fun _ => 2) toggle [true, false, true] ([true, false] ++ [true, false, true]) =
      cascadeFamily (fun _ => 2) toggle
        (cascadeFamily (fun _ => 2) toggle [true, false, true] [true, false]) [true, false, true] :=
  cascadeFamily_append (fun key block _ => by
    unfold toggle
    split <;> simp) _ (by decide)

example : ComputableInPolyTime
    (fun p : List Bool × List Bool => cascadeFamily (fun _ => 1) (fun key _ => key) p.1 p.2)
    (encProd encBits encBits) encBits :=
  computableInPolyTime_cascadeFamily (ComputableInPolyTime.const 1) (fun _ _ _ => rfl)
    (ComputableInPolyTime.fst encBits encBits)

private def boundedWords (_ : ℕ) (word : List Bool) : Bool := decide (word.length ≤ 2)

private def compareReplies : OracleDistinguisher := fun _ _ => do
  let empty ← ProbOracleComp.query ((), [])
  let twoBits ← ProbOracleComp.query ((), [true, false])
  let repeated ← ProbOracleComp.query ((), [true, false])
  let malformed ← ProbOracleComp.query ((), [true, false, true])
  return empty != twoBits && twoBits == repeated && malformed.isEmpty

-- The final hybrid handles different valid lengths, a repeat, and an invalid word.
example :
    ProbComp.eval (cascadePrefixHybridGame boundedWords (fun _ => 1) toggle compareReplies 2 2) =
      ProbComp.eval (prfIdealGameOn boundedWords id compareReplies 2) :=
  eval_cascadePrefixHybridGame_eq_ideal _ _ fun query hquery => by
    simpa [boundedWords] using hquery

-- At one block of depth, distinct queries sharing a first block reuse its sampled label.
example :
    ProbComp.eval (prefixHybridOracle (boundedWords 2) (cascadeFamily (fun _ => 1) toggle)
        2 1 [true, true] [([true], [true, false])]) =
      PMF.pure ([false, true], [([true], [true, false])]) := by
  simp [prefixHybridOracle, boundedWords, ProbComp.eval_pure, memoize, cascadeFamily,
    BitString.listRows, BitString.listRow, toggle]

-- The eager table keeps the actual lengths of both the empty prefix and the two-bit prefix.
noncomputable local instance : Fintype {word : List Bool // word.length ≤ 2} :=
  (List.finite_length_le Bool 2).fintype

example :
    ProbComp.eval (cascadePrefixHybridGame boundedWords (fun _ => 1) toggle compareReplies 2 2) =
      (PMF.uniformOfFintype ({word : List Bool // word.length ≤ 2} → BitString 2)).bind
        fun table => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun request => PMF.pure (if boundedWords 2 request.2 then
            cascadeFamily (fun _ => 1) toggle
              (List.ofFn (table ⟨request.2.take 2, by simp⟩)) (request.2.drop 2)
            else []))) (compareReplies 2 []) :=
  eval_prefixHybridGame_eq_eager boundedWords (cascadeFamily (fun _ => 1) toggle) compareReplies 2 2

noncomputable local instance : Fintype {word : List Bool // word.length ≤ 1} :=
  (List.finite_length_le Bool 1).fintype

-- A word at the old cut uses its own label. Reading another bit switches to its child table.
example :
    let short : {word : List Bool // word.length ≤ 1} → BitString 1 := fun _ _ => true
    let children : BitString 1 → BitString 1 → BitString 1 :=
      fun parent block _ => parent 0 && block 0
    prefixHybridSplitAnswer (cascadeFamily (fun _ => 1) toggle) short children [true] = [true] ∧
      prefixHybridSplitAnswer (cascadeFamily (fun _ => 1) toggle) short children
        [true, false] = [false] := by
  exact ⟨(prefixHybridSplitAnswer_of_length_le (by decide)).trans rfl,
    (prefixHybridSplitAnswer_of_lt_length (by decide)).trans rfl⟩

example :
    ProbComp.eval (cascadePrefixHybridGame boundedWords (fun _ => 1) toggle compareReplies 2 2) =
      (PMF.uniformOfFintype
        (({word : List Bool // word.length ≤ 1} → BitString 2) ×
          (BitString 1 → BitString 1 → BitString 2))).bind fun tables =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun request => PMF.pure (if boundedWords 2 request.2 then
            prefixHybridSplitAnswer (cascadeFamily (fun _ => 1) toggle)
              tables.1 tables.2 request.2 else []))) (compareReplies 2 []) :=
  eval_prefixHybridGame_add_eq_split boundedWords (cascadeFamily (fun _ => 1) toggle)
    compareReplies 2 1 1 (by decide) (cascadeFamily_nil _ _) (fun _ _ h => h)

private def realValid (_ : ℕ) (word : List Bool) : Bool :=
  [[false], [true, false], [true, true]].contains word

-- An earlier short reply picks the next query, which is then repeated.
private def adaptiveSides : OracleDistinguisher := fun _ _ => do
  let short ← ProbOracleComp.query ((), [false])
  let long := [true, short.headD false]
  let first ← ProbOracleComp.query ((), long)
  let repeated ← ProbOracleComp.query ((), long)
  return first == repeated && short.headD false

private theorem adaptiveSides_prefixFree :
    IsPrefixFreeOn (realValid 2) 2 (adaptiveSides 2 []) := by
  have h : WordPrefixFree (fun _ => true) [[false], [true, false], [true, true]] := by
    unfold WordPrefixFree
    decide
  intro _ _ _ _ _ x _ hx y _ hy hne hprefix
  exact h x (by simpa [realValid] using hx) rfl y (by simpa [realValid] using hy) rfl hne hprefix

private theorem length_toggle (key block : List Bool) :
    (toggle key block).length = key.length := by
  unfold toggle
  split <;> simp

example :
    let Labels := {word : List Bool // word.length ≤ 1} → BitString 2
    ProbComp.eval (cascadePrefixHybridGame realValid (fun _ => 1) toggle adaptiveSides 2 1) =
      (PMF.uniformOfFintype (Labels × Labels)).bind fun tables =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun request =>
          PMF.pure (prefixHybridIndependentLabelOracle (realValid 2)
            (cascadeFamily (fun _ => 1) toggle) tables.1 tables.2 request.2)))
          (adaptiveSides 2 []) :=
  eval_prefixHybridGame_eq_independentLabels realValid (cascadeFamily (fun _ => 1) toggle)
    adaptiveSides 2 1
    (fun seed suffix hseed =>
      (length_cascadeFamily (fun key block _ => length_toggle key block) seed suffix).trans hseed)
    adaptiveSides_prefixFree

example :
    ProbComp.eval (cascadePrefixHybridGame realValid (fun _ => 1) toggle adaptiveSides 2 1) =
      cascadeChildTableGame realValid (fun _ => 1) toggle adaptiveSides 2 1
        ((PMF.uniformOfFintype (BitString 1 → BitString 2)).map fun keys parent block =>
          BitString.ofList 2 (toggle (List.ofFn (keys parent)) (List.ofFn block))) :=
  eval_cascadePrefixHybridGame_eq_childTables_real realValid (fun _ => 1) toggle adaptiveSides 2 1
    (by decide) (fun _ _ => Nat.one_dvd _) (fun key block _ => length_toggle key block)
    adaptiveSides_prefixFree

example :
    ProbComp.eval (cascadePrefixHybridGame realValid (fun _ => 1) toggle adaptiveSides 2 2) =
      cascadeChildTableGame realValid (fun _ => 1) toggle adaptiveSides 2 1
        (PMF.uniformOfFintype (BitString 1 → BitString 1 → BitString 2)) :=
  eval_cascadePrefixHybridGame_succ_eq_childTables_ideal realValid (fun _ => 1) toggle adaptiveSides
    2 1 (by decide) (fun _ _ => Nat.one_dvd _)

-- A new parent takes the next channel, while a repeat keeps that channel and state.
example :
    let old : CascadeChildRouterState := ⟨[[false]], [([false], [false, true])]⟩
    let next : CascadeChildRouterState := { old with parents := [[false], [true]] }
    let forwarded : FunctionOracleComp ℕ (List Bool × CascadeChildRouterState) := do
      let reply ← ProbOracleComp.query (1, [false])
      return (reply.take 2, next)
    cascadeChildRoute (boundedWords 2) (fun _ => 1) toggle 2 1 [true, false] old = forwarded ∧
      cascadeChildRoute (boundedWords 2) (fun _ => 1) toggle 2 1 [true, false] next =
        forwarded := by
  dsimp only
  constructor <;> simp [cascadeChildRoute, boundedWords, List.idxOf_cons_ne]

-- A cached query at the cut and an invalid long word consume no child-oracle call.
example :
    let state : CascadeChildRouterState := ⟨[], [([false], [false, true])]⟩
    cascadeChildRoute (boundedWords 2) (fun _ => 1) toggle 2 1 [false] state =
      pure ([false, true], state) ∧
    cascadeChildRoute (boundedWords 2) (fun _ => 1) toggle 2 1 [true, false, true] state =
      pure ([], state) :=
  ⟨rfl, rfl⟩

private theorem adaptiveSides_isQueryBounded : (adaptiveSides 2 []).IsQueryBounded 3 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

example :
    (cascadeChildRouter (realValid 2) (fun _ => 1) toggle 2 1
      (adaptiveSides 2 [])).IsQueryBounded 3 :=
  isQueryBounded_cascadeChildRouter _ _ _ _ _ adaptiveSides_isQueryBounded

-- A short label determines the order in which the two parents are visited.
private def visitBothParents : FunctionOracleComp Unit Bool := do
  let short ← ProbOracleComp.query ((), [false])
  let start := short.headD false
  let first ← ProbOracleComp.query ((), [start, false])
  let other ← ProbOracleComp.query ((), [!start, true])
  let replay ← ProbOracleComp.query ((), [start, false])
  return first == replay && first != other

example :
    let distribution := PMF.uniformOfFintype (BitString 1 → BitString 2)
    (ProbOracleComp.runWith (cascadeChildChannelOracle distribution)
      (cascadeChildRouter (boundedWords 2) (fun _ => 1) toggle 2 1 visitBothParents) []).map
        Prod.fst =
      cascadeChildPrefixGame (boundedWords 2) (fun _ => 1) toggle 2 1 distribution
        visitBothParents :=
  runWith_cascadeChildRouter_eq_prefixGame (boundedWords 2) (fun _ => 1) toggle 2 1
    (PMF.uniformOfFintype (BitString 1 → BitString 2)) visitBothParents

-- The prefix-indexed oracle reads the next block and records the sampled row under its parent.
example :
    let row : BitString 1 → BitString 2 := fun block _ => block 0
    let initial : CascadeChildPrefixState 1 2 := ⟨[], fun _ => none⟩
    cascadeChildPrefixOracle (boundedWords 2) (fun _ => 1) toggle 2 1 (PMF.pure row)
      [false, true] initial =
      PMF.pure ([true, true], { initial with
        parentRows := Function.update initial.parentRows [false] (some row) }) := by
  have hword : List.ofFn (BitString.ofList 1 [true]) = [true] := BitString.ofFn_ofList rfl
  have hbit : BitString.ofList 1 [true] 0 = true := by
    simpa using congrArg (fun word : List Bool => word.headD false) hword
  simp [cascadeChildPrefixOracle, boundedWords, RandomOracle.answer, hbit]

-- An out-of-order channel leaves the table empty for the actual first request.
example (distribution : PMF (BitString 1 → BitString 2)) :
    cascadeChildChannelOracle distribution (1, [true]) [] = PMF.pure ([], []) ∧
    cascadeChildChannelOracle distribution (0, [true]) [] =
      distribution.map (fun row => (List.ofFn (row (BitString.ofList 1 [true])), [row])) :=
  ⟨rfl, rfl⟩

-- The word used as a short index is also visited as a parent, with a separate child table.
example :
    let distribution := PMF.uniformOfFintype (BitString 1 → BitString 2)
    (ProbOracleComp.runWith (cascadeChildChannelOracle distribution)
      (cascadeChildRouter (boundedWords 2) (fun _ => 1) toggle 2 1 visitBothParents) []).map
        Prod.fst =
      cascadeChildTableGame boundedWords (fun _ => 1) toggle (fun _ _ => visitBothParents) 2 1
        (PMF.uniformOfFintype (BitString 1 → BitString 1 → BitString 2)) := by
  calc
    _ = cascadeChildPrefixGame (boundedWords 2) (fun _ => 1) toggle 2 1
        (PMF.uniformOfFintype (BitString 1 → BitString 2)) visitBothParents :=
      runWith_cascadeChildRouter_eq_prefixGame (boundedWords 2) (fun _ => 1) toggle 2 1
        (PMF.uniformOfFintype (BitString 1 → BitString 2)) visitBothParents
    _ = _ := by
      simpa only [PMF.pi_uniformOfFintype] using
        cascadeChildPrefixGame_eq_childTableGame boundedWords (fun _ => 1) toggle
          (fun _ _ => visitBothParents) 2 1 (PMF.uniformOfFintype (BitString 1 → BitString 2))

-- The first long query sends channel zero and reads at most two bits of its reply.
example :
    encodedCascadeChildRouter (boundedWords 2) (fun _ => 1) toggle 2 1 (do
      let reply ← ProbOracleComp.query ((), [true, false])
      return reply == [true, false]) =
      (do
        let reply ← ProbOracleComp.query ((), encMultiKeyRequest (0, [false]))
        return reply.take 2 == [true, false]) := by
  simp only [encodedCascadeChildRouter, cascadeChildRouter, bind_pure_comp,
    OracleComp.interpret_map, StateT.run_map, ProbOracleComp.interpret_query]
  simp [StateT.run, cascadeChildRoute, boundedWords, Functor.map_map]

-- Skipping channel zero cannot allocate channel one. Once zero is assigned, channel one
-- can be used and its subsequent calls leave the cursor unchanged.
example (table : Fin 2 → BitString 1 → BitString 2) :
    cascadeChildFiniteOracle table (1, [true]) 0 = PMF.pure ([], 0) ∧
      cascadeChildFiniteOracle table (1, [true]) 1 =
        PMF.pure (List.ofFn (table 1 (BitString.ofList 1 [true])), 2) ∧
      cascadeChildFiniteOracle table (1, [true]) 2 =
        PMF.pure (List.ofFn (table 1 (BitString.ofList 1 [true])), 2) :=
  ⟨rfl, rfl, rfl⟩

private theorem visitBothParents_isQueryBounded : visitBothParents.IsQueryBounded 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

example :
    let source := PMF.uniformOfFintype (BitString 1 → BitString 2)
    let router := cascadeChildRouter (boundedWords 2) (fun _ => 1) toggle 2 1 visitBothParents
    (ProbOracleComp.runWith (cascadeChildChannelOracle source) router []).map Prod.fst =
      (PMF.pi (fun _ : Fin 4 => source)).bind fun table =>
        (ProbOracleComp.runWith (cascadeChildFiniteOracle table) router 0).map Prod.fst :=
  runWith_cascadeChildChannelOracle_eq_finite
    (PMF.uniformOfFintype (BitString 1 → BitString 2))
    (isQueryBounded_cascadeChildRouter (boundedWords 2) (fun _ => 1) toggle 2 1
      visitBothParents_isQueryBounded)

-- Mixed-length, prefix-free queries use the single-key PRF game across one adjacent step.
example :
    let reduction := cascadeChildDistinguisher realValid (fun _ => 1) (fun _ => 1)
      (fun _ => 3) (fun _ => 2) toggle adaptiveSides
    Game.advantage
        (ProbComp.eval (cascadePrefixHybridGame realValid (fun _ => 1) toggle adaptiveSides 2 1))
        (ProbComp.eval (cascadePrefixHybridGame realValid (fun _ => 1) toggle adaptiveSides 2 2)) =
      (4 : ℕ) * Game.advantage
        (ProbComp.eval (prfRealGame (fun _ => 1) toggle reduction 2))
        (ProbComp.eval (prfIdealGame (fun _ => 1) id reduction 2)) :=
  advantage_cascadePrefixHybridGame_succ_eq realValid (fun _ => 1) (fun _ => 1)
    (fun _ => 3) (fun _ => 2) toggle adaptiveSides 2 (by decide) (fun _ _ => Nat.one_dvd _)
    (fun key block _ => length_toggle key block) adaptiveSides_prefixFree
    adaptiveSides_isQueryBounded (by decide)

-- The uniform reduction crosses two depths and three channels, with padding in both draws.
example :
    let reduction := cascadeDistinguisher realValid (fun _ => 1) (fun _ => 2)
      (fun _ => 3) toggle adaptiveSides
    (reduction 2 []).IsQueryBounded 3 ∧
    Game.advantage
      (ProbComp.eval (prfRealGameOn realValid (cascadeFamily (fun _ => 1) toggle) adaptiveSides 2))
      (ProbComp.eval (prfIdealGameOn realValid id adaptiveSides 2)) =
      (16 : NNReal) * Game.advantage
        (ProbComp.eval (prfRealGame (fun _ => 1) toggle reduction 2))
        (ProbComp.eval (prfIdealGame (fun _ => 1) id reduction 2)) := by
  have hcut : ∀ word, realValid 2 word = true → word.length ≤ 2 * 1 := by
    intro word hw
    have hmem : word ∈ [[false], [true, false], [true, true]] := by
      simpa [realValid] using hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> decide
  refine ⟨isQueryBounded_cascadeDistinguisher adaptiveSides_isQueryBounded, ?_⟩
  exact advantage_cascade_eq_dyadic (hops := fun _ => 2) (count := fun _ => 3)
    2 (by decide) (fun _ _ => Nat.one_dvd _) hcut
    (fun key block _ => length_toggle key block) adaptiveSides_prefixFree
    adaptiveSides_isQueryBounded

-- Strict oracle-PPT adaptive multi-query client (`hops = 2`, `count = 3`) over `realValid`.
-- Against `toggle`, it distinguishes the real cascade from an ideal oracle (`1/2` vs `1/4`).
private def adaptivePrefixPair : OracleDistinguisher := fun n _ => do
  let short ← List.take n <$> ProbOracleComp.query ((), [false])
  let long := [true, short.headD false]
  let first ← List.take n <$> ProbOracleComp.query ((), long)
  let repeated ← List.take n <$> ProbOracleComp.query ((), long)
  return first == repeated && first == short

private theorem isOraclePPT_adaptivePrefixPair : IsOraclePPT encBool adaptivePrefixPair := by
  ppt [adaptivePrefixPair]

private theorem isQueryBounded_adaptivePrefixPair (n : ℕ) :
    (adaptivePrefixPair n []).IsQueryBounded 3 := by
  unfold adaptivePrefixPair
  refine OracleComp.IsCostBounded.bind (n := 1) (m := 2) ?_ fun _ => ?_
  · rw [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · refine OracleComp.IsCostBounded.bind (n := 1) (m := 1) ?_ fun _ => ?_
    · rw [OracleComp.isCostBounded_map_iff]
      exact ProbOracleComp.IsQueryBounded.query _
    · refine OracleComp.IsCostBounded.bind (n := 1) (m := 0) ?_ fun _ => ?_
      · rw [OracleComp.isCostBounded_map_iff]
        exact ProbOracleComp.IsQueryBounded.query _
      · exact .pure _ _

private theorem adaptivePrefixPair_prefixFree :
    IsPrefixFreeOn (realValid 2) 2 (adaptivePrefixPair 2 []) := by
  have h : WordPrefixFree (fun _ => true) [[false], [true, false], [true, true]] := by
    unfold WordPrefixFree
    decide
  intro _ _ _ _ _ x _ hx y _ hy hne hprefix
  exact h x (by simpa [realValid] using hx) rfl y (by simpa [realValid] using hy) rfl hne hprefix

-- Positive witness (`hops = 2`, `count = 3`) exercising the existential-free double-sum bound
-- `advantage_cascade_le_sum`, its non-uniform pointwise corollary `advantage_cascade_le_pointwise`,
-- the index-uniform advised strict oracle-PPT certificate
-- `isOraclePPTOn_cascadeChildDistinguisherAt` (outside any per-`n` existential), and the uniform
-- reduction `cascadeDistinguisher`.
example :
    let uniform := cascadeDistinguisher realValid (fun _ => 1) (fun _ => 2)
      (fun _ => 3) toggle adaptivePrefixPair
    IsOraclePPT encBool uniform ∧ (uniform 2 []).IsQueryBounded 3 ∧
    IsOraclePPTOn
      (encProd (encProd encUnary encBits) (encProd encUnary (encProd encUnary encNat))) encBool
      (fun p : (ℕ × List Bool) × ℕ × ℕ × ℕ =>
        cascadeChildDistinguisherAt realValid (fun _ => 1) p.2.1 p.2.2.1 p.2.2.2 toggle
          adaptivePrefixPair p.1.1 p.1.2) ∧
    (Game.advantage
        (ProbComp.eval (prfRealGameOn realValid (cascadeFamily (fun _ => 1) toggle)
          adaptivePrefixPair 2))
        (ProbComp.eval (prfIdealGameOn realValid id adaptivePrefixPair 2)) ≤
      ∑ depth ∈ Finset.range 2, ∑ channel ∈ Finset.range 3,
        let reduction :=
          cascadeChildDistinguisherAt realValid (fun _ => 1) depth 3 channel toggle
            adaptivePrefixPair
        Game.advantage
          (ProbComp.eval (prfRealGame (fun _ => 1) toggle reduction 2))
          (ProbComp.eval (prfIdealGame (fun _ => 1) id reduction 2))) ∧
    ∃ depth < 2, ∃ channel < 3,
      let reduction :=
        cascadeChildDistinguisherAt realValid (fun _ => 1) depth 3 channel toggle adaptivePrefixPair
      (reduction 2 []).IsQueryBounded 3 ∧
      Game.advantage
          (ProbComp.eval (prfRealGameOn realValid (cascadeFamily (fun _ => 1) toggle)
            adaptivePrefixPair 2))
          (ProbComp.eval (prfIdealGameOn realValid id adaptivePrefixPair 2)) ≤
        (2 * 3 : ℕ) * Game.advantage
          (ProbComp.eval (prfRealGame (fun _ => 1) toggle reduction 2))
          (ProbComp.eval (prfIdealGame (fun _ => 1) id reduction 2)) := by
  have hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => realValid p.1 p.2)
      (encProd encUnary encBits) encBool := by
    have heq : (fun p : ℕ × List Bool => realValid p.1 p.2) =
        fun p => p.2 == [false] || (p.2 == [true, false] || p.2 == [true, true]) := by
      funext ⟨_, w⟩
      simp only [realValid, List.contains_cons, List.contains_nil, Bool.or_false]
    rw [heq]
    polytime
  have hEval : ComputableInPolyTime (fun p : List Bool × List Bool => toggle p.1 p.2)
      (encProd encBits encBits) encBits := by
    polytime [toggle]
  have hcut : ∀ word, realValid 2 word = true → word.length ≤ 2 * 1 := by
    intro word hw
    have hmem : word ∈ [[false], [true, false], [true, true]] := by
      simpa [realValid] using hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> decide
  have hsum := advantage_cascade_le_sum
    (valid := realValid) (inLen := fun _ => 1) (family := toggle) (adversary := adaptivePrefixPair)
    2 2 3 (by decide) (fun _ _ => Nat.one_dvd _) hcut
    (fun key block _ => length_toggle key block) adaptivePrefixPair_prefixFree
    (isQueryBounded_adaptivePrefixPair 2)
  obtain ⟨depth, hdepth, channel, hchannel, hadv⟩ := advantage_cascade_le_pointwise
    (valid := realValid) (inLen := fun _ => 1) (family := toggle) (adversary := adaptivePrefixPair)
    2 2 3 (by decide) (by decide) (by decide) (fun _ _ => Nat.one_dvd _) hcut
    (fun key block _ => length_toggle key block) adaptivePrefixPair_prefixFree
    (isQueryBounded_adaptivePrefixPair 2)
  refine ⟨isOraclePPT_cascadeDistinguisher hvalid (.const 1) (.const 2) (.const 3)
      (fun key block _ => length_toggle key block) hEval isOraclePPT_adaptivePrefixPair,
    isQueryBounded_cascadeDistinguisher (isQueryBounded_adaptivePrefixPair 2),
    isOraclePPTOn_cascadeChildDistinguisherAt hvalid (.const 1)
      (fun key block _ => length_toggle key block) hEval isOraclePPT_adaptivePrefixPair
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime),
    hsum, depth, hdepth, channel, hchannel,
    isQueryBounded_cascadeChildDistinguisherAt (isQueryBounded_adaptivePrefixPair 2), hadv⟩

-- Boundary & negative witness for the fair-coin dyadic oversampling factor in
-- `advantage_cascade_eq_dyadic`: power-of-two caps hit the exact 4x factor (`dyadicSize 1^2 = 4`,
-- `dyadicSize 2^2 = 16 = 4 * 4`, and `4 * 2^a * 2^b` in general), so on a concrete positive-
-- advantage cascade game at `hops = 2, count = 2`, the uniform `cascadeDistinguisher` strictly
-- fails the exact `hops * count` bound.
private def constZeroBlock (key _ : List Bool) : List Bool := List.replicate key.length false

private def queryZeroBit : OracleDistinguisher := fun n _ => do
  let r ← ProbOracleComp.query ((), [false])
  return r == List.replicate n false

example (a b : ℕ) :
    dyadicSize 1 * dyadicSize 1 = 4 * (1 * 1) ∧
    dyadicSize 2 * dyadicSize 2 = 16 ∧ 16 = 4 * (2 * 2) ∧
    dyadicSize (2 ^ a) * dyadicSize (2 ^ b) = 4 * (2 ^ a * 2 ^ b) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [dyadicSize, Nat.log_pow Nat.one_lt_two, pow_succ]
  ring

example :
    let valid : ℕ → List Bool → Bool := fun _ w => decide (w = [false])
    let reduction := cascadeDistinguisher valid (fun _ => 1) (fun _ => 2) (fun _ => 2)
      constZeroBlock queryZeroBit
    let advCascade := Game.advantage
      (ProbComp.eval (prfRealGameOn valid (cascadeFamily (fun _ => 1) constZeroBlock)
        queryZeroBit 1))
      (ProbComp.eval (prfIdealGameOn valid id queryZeroBit 1))
    advCascade = 1 / 2 ∧
    ¬ (advCascade ≤ (2 * 2 : ℕ) * Game.advantage
        (ProbComp.eval (prfRealGame (fun _ => 1) constZeroBlock reduction 1))
        (ProbComp.eval (prfIdealGame (fun _ => 1) id reduction 1))) := by
  intro valid reduction advCascade
  have hreal : ProbComp.eval (prfRealGameOn valid (cascadeFamily (fun _ => 1) constZeroBlock)
      queryZeroBit 1) = PMF.pure true := by
    have hrows : BitString.listRows 1 1 [false] = [[false]] := rfl
    simp [prfRealGameOn, queryZeroBit, BitString.uniformList, valid, prfOracleOn, cascadeFamily,
      hrows, constZeroBlock, Function.comp_def, PMF.map, PMF.bind_const]
  have hideal : ProbComp.eval (prfIdealGameOn valid id queryZeroBit 1) =
      (BitString.uniformList 1).map (fun r => r == [false]) := by
    simp only [prfIdealGameOn, queryZeroBit, OracleComp.interpret_bind,
      ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
      cachedRandomFunctionOracle, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      valid, PMF.map_bind, PMF.pure_map, id_eq]
    rw [show ((cachedSamplerOracle (fun w => decide (w = [false])) (BitString.sampleList 1)
          [false]).run []).eval =
        (BitString.uniformList 1).map fun r => (r, [([false], r)]) by
      change ProbComp.eval (cachedSamplerOracle _ _ _ _) = _
      rw [eval_cachedSamplerOracle, BitString.eval_sampleList]
      simp [cachedDistOracle, memoize, PMF.map, Function.comp_def]]
    simp [PMF.map, Function.comp_def]
  have hidealSucc : Game.succProbability (ProbComp.eval (prfIdealGameOn valid id queryZeroBit 1)) =
      (1 / 2 : NNReal) := by
    rw [hideal]
    apply NNReal.eq
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, BitString.uniformList,
      PMF.map_comp, Function.comp_def, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply,
      Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_one]
    rw [Fintype.sum_eq_single (fun _ : Fin 1 => false) fun f hf => ite_eq_right fun h =>
      hf (funext fun i => by fin_cases i; simpa using h.symm)]
    norm_num
  have hadv : advCascade = 1 / 2 := by
    dsimp only [advCascade]
    rw [hreal]
    apply NNReal.eq
    rw [Game.coe_advantage, hidealSucc]
    simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one]
    norm_num
  have hdyad := advantage_cascade_eq_dyadic (valid := valid) (inLen := fun _ => 1)
    (hops := fun _ => 2) (count := fun _ => 2) (family := constZeroBlock)
    (adversary := queryZeroBit) 1 (by decide) (fun _ _ => Nat.one_dvd _)
    (fun w hw => by rw [of_decide_eq_true hw]; decide)
    (fun key _ _ => List.length_replicate)
    (isPrefixFreeOn_of_isQueryBounded_one _ _
      ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0))
    ((ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ => .pure _ 1)
  refine ⟨hadv, fun hle => ?_⟩
  change advCascade = _ at hdyad
  rw [hadv, show dyadicSize 2 * dyadicSize 2 = 16 by decide] at hdyad
  rw [hadv] at hle
  have hleR := NNReal.coe_le_coe.mpr hle
  have hdyadR := congrArg (fun x : NNReal => (x : ℝ)) hdyad
  dsimp only [reduction] at hleR
  push_cast at hleR hdyadR
  linarith

private def nmacToyPRF (key block : List Bool) : List Bool :=
  key.map (fun bit => bit ^^ (block.headD false && !(block.getLastD true)))

/-- With a one-bit key and a two-bit block, the cascade produces `[true]`. Padding it to
`[true, false]` makes the outer evaluator flip its key bit. -/
example :
    PRF.hashThenPRF (PRF.nmacDigest (· + 1) nmacToyPRF 1) nmacToyPRF
      ([true], [false]) [false, true] = [true] := by
  decide

private def nmacQueryPair : OracleDistinguisher := fun n _ => do
  let r₀ ← List.take n <$> ProbOracleComp.query ((), List.replicate n false)
  let r₁ ← List.take n <$> ProbOracleComp.query ((), List.replicate n true)
  return r₀ == r₁

private theorem isOraclePPT_nmacQueryPair : IsOraclePPT encBool nmacQueryPair := by
  ppt [nmacQueryPair]

private theorem isQueryBounded_nmacQueryPair (n : ℕ) :
    (nmacQueryPair n []).IsQueryBounded 2 := by
  unfold nmacQueryPair
  refine OracleComp.IsCostBounded.bind (n := 1) (m := 1) ?_ fun _ => ?_
  · rw [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query ((), List.replicate n false)
  · refine OracleComp.IsCostBounded.bind (n := 1) (m := 0) ?_ fun _ => ?_
    · rw [OracleComp.isCostBounded_map_iff]
      exact ProbOracleComp.IsQueryBounded.query ((), List.replicate n true)
    · exact .pure _ _

/-- Uniform concrete NMAC cascade bound instantiated at `n = 2`, `Q = 2` (`Q ≤ 2 ^ width 2` and
`(2.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 2 < 1`) with non-trivial `toggle` PRF and strict-PPT 2-query
distinguisher `nmacQueryPair`, certifying both explicit wrappers. -/
example :
    ((2 : ℕ).choose 2 : NNReal) / (2 : NNReal) ^ 2 < 1 ∧
    (let valid := PRF.boundedBlockWordValid id (fun _ => 2)
    let outer := PRF.hashThenPRFWordReduction id id valid
      (PRF.nmacDigest id toggle) nmacQueryPair
    let inner := UHF.cascadeMultiQueryReduction id (fun _ => 2) (fun _ => 2) valid toggle
      (fun p => PRF.hashThenPRFWordIdealQueries id valid nmacQueryPair (p.1, []))
    IsOraclePPT encBool outer ∧ (outer 2 []).IsQueryBounded 2 ∧
    IsOraclePPT encBool inner ∧ (inner 2 []).IsQueryBounded 2 ∧
    Game.advantage
        (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid
          (PRF.nmacDigest id toggle) toggle nmacQueryPair 2))
        ((ProbComp.eval
          (PRF.hashThenPRFWordIdealRun id valid nmacQueryPair (2, []))).map Prod.fst) ≤
      Game.advantage (ProbComp.eval (prfRealGame id toggle outer 2))
          (ProbComp.eval (prfIdealGame id id outer 2)) +
        (((dyadicSize (2 + 1) * dyadicSize 2 : ℕ) : NNReal) *
          Game.advantage (ProbComp.eval (prfRealGame id toggle inner 2))
            (ProbComp.eval (prfIdealGame id id inner 2)) +
          ((2 : ℕ).choose 2 : NNReal) / (2 : NNReal) ^ 2)) := by
  have hEval : ComputableInPolyTime (fun p : List Bool × List Bool => toggle p.1 p.2)
      (encProd encBits encBits) encBits := by
    polytime [toggle]
  have hId : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary := by polytime
  have hValid := PRF.computableInPolyTime_boundedBlockWordValid hId (.const 2)
  have hCollect : IsPPTOn (encProd encUnary encUnary) (encList encBits)
      (fun p => PRF.hashThenPRFWordIdealQueries id (PRF.boundedBlockWordValid id (fun _ => 2))
        nmacQueryPair (p.1, [])) :=
    (PRF.isPPTOn_hashThenPRFWordIdealQueries (valid := PRF.boundedBlockWordValid id (fun _ => 2))
      (outLen := id) hId hValid isOraclePPT_nmacQueryPair).preprocess
      (input := encProd encUnary encUnary) (prepare := fun p : ℕ × ℕ => (p.1, [])) (by polytime)
  refine ⟨by norm_num,
    PRF.isOraclePPT_hashThenPRFWordReduction (keyLen := id) (outLen := id)
      (valid := PRF.boundedBlockWordValid id (fun _ => 2))
      (H := PRF.nmacDigest id toggle) hId hId hValid
      (PRF.computableInPolyTime_nmacDigest hId (fun key block _ => length_toggle key block) hEval)
      isOraclePPT_nmacQueryPair,
    PRF.isQueryBounded_hashThenPRFWordReduction id id _ _ (isQueryBounded_nmacQueryPair 2),
    UHF.isOraclePPT_cascadeMultiQueryReduction hId (.const 2) (.const 2) hValid
      (fun key block _ => length_toggle key block) hEval hCollect,
    UHF.isQueryBounded_cascadeMultiQueryReduction id (fun _ => 2) (fun _ => 2) _ toggle _ 2 [],
    PRF.advantage_nmac_le (width := id) (ℓ := fun _ => 2) (Q := fun _ => 2)
      (fun key block _ => length_toggle key block) nmacQueryPair 2
      (isQueryBounded_nmacQueryPair 2) le_rfl⟩

/-- The uniform NMAC bound applies across all parameters and query caps `Q ≥ 2`, including
width zero (`n = 0`) and caps exceeding the positive-width block alphabet (`Q > 2 ^ n`),
using the same explicit `inner` wrapper. -/
example (n Q : ℕ) (hQ : 2 ≤ Q) :
    let valid := PRF.boundedBlockWordValid id (fun _ => 2)
    let outer := PRF.hashThenPRFWordReduction id id valid
      (PRF.nmacDigest id toggle) nmacQueryPair
    let inner := UHF.cascadeMultiQueryReduction id (fun _ => 2) (fun _ => Q) valid toggle
      (fun p => PRF.hashThenPRFWordIdealQueries id valid nmacQueryPair (p.1, []))
    Game.advantage
        (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid
          (PRF.nmacDigest id toggle) toggle nmacQueryPair n))
        ((ProbComp.eval
          (PRF.hashThenPRFWordIdealRun id valid nmacQueryPair (n, []))).map Prod.fst) ≤
      Game.advantage (ProbComp.eval (prfRealGame id toggle outer n))
          (ProbComp.eval (prfIdealGame id id outer n)) +
        (((dyadicSize (2 + 1) * dyadicSize Q : ℕ) : NNReal) *
          Game.advantage (ProbComp.eval (prfRealGame id toggle inner n))
            (ProbComp.eval (prfIdealGame id id inner n)) +
          (Q.choose 2 : NNReal) / (2 : NNReal) ^ n) :=
  PRF.advantage_nmac_le (width := id) (ℓ := fun _ => 2) (Q := fun _ => Q)
    (fun key block _ => length_toggle key block) nmacQueryPair n
    ((isQueryBounded_nmacQueryPair n).mono hQ) le_rfl

section NMACConcreteTests

/-- Non-vacuous `Q ≤ 1` concrete NMAC transfer instantiated with `List.zipWith xor` at `εF = 0`. -/
example :
    let valid := PRF.boundedBlockWordValid id (fun _ => 1)
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (PRF.hashThenPRFWordRealGame id valid
        (PRF.nmacDigest id (List.zipWith xor)) (List.zipWith xor) A n))
      (fun A n => (ProbComp.eval (PRF.hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst)
      (fun n q A => q ≤ 1 ∧ Game.WithinQueries n q A) (fun _ _ => 0) :=
  PRF.indistinguishableWithin_nmac_oneQuery (width := id) (ℓ := fun _ => 1)
    (fun _ _ h => by simp [h]) (fun _ => le_rfl)
    (PRF.prf_zipWithXor_indistinguishableWithin_oneQuery id fun _ => le_rfl)

private theorem nmacConcreteRHS_eq :
    (1 / 128 : NNReal) + ((dyadicSize (2 + 1) * dyadicSize 4 : ℕ) * (1 / 128 : NNReal) +
      (Nat.choose 4 2 : NNReal) / (2 : NNReal) ^ 10) = 270 / 1024 := by
  have hd3 : dyadicSize 3 = 4 := by decide
  have hd4 : dyadicSize 4 = 8 := by decide
  have hch : Nat.choose 4 2 = 6 := by decide
  rw [hd3, hd4, ← NNReal.coe_inj]
  push_cast [hch]
  norm_num

/-- Unconditional concrete `< 1` RHS arithmetic check for `PRF.advantage_nmac_le` at
`ℓ = 2`, `Q = 4`, `n = 10` (`1 / 128 + 32 / 128 + 6 / 1024 = 270 / 1024 < 1`). -/
example :
    (1 / 128 : NNReal) + ((dyadicSize (2 + 1) * dyadicSize 4 : ℕ) * (1 / 128 : NNReal) +
        (Nat.choose 4 2 : NNReal) / (2 : NNReal) ^ 10) = 270 / 1024 ∧
      (270 / 1024 : NNReal) < 1 := by
  refine ⟨nmacConcreteRHS_eq, ?_⟩
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num

/-- Eventual `< 1` witness derived from `(hF : PseudorandomFunction F)` via `PRF.advantage_nmac_le`
and its `IsOraclePPT` reduction certificates at `ℓ = 2`, `Q = 4`: both reductions eventually have
advantage `≤ 1 / 128`, placing the NMAC advantage at `≤ 270 / 1024 < 1` for all large `n`. -/
example {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F) :
    let valid := PRF.boundedBlockWordValid id (fun _ => 2)
    ∀ᶠ n in Filter.atTop,
      Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid
            (PRF.nmacDigest id F) F nmacQueryPair n))
          ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id valid nmacQueryPair (n, []))).map
            Prod.fst) ≤ (270 / 1024 : NNReal) ∧
        Game.advantage
            (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid
              (PRF.nmacDigest id F) F nmacQueryPair n))
            ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id valid nmacQueryPair (n, []))).map
              Prod.fst) < 1 := by
  intro valid
  have hId : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary := by polytime
  have hValid := PRF.computableInPolyTime_boundedBlockWordValid hId (.const 2)
  have hCollect : IsPPTOn (encProd encUnary encUnary) (encList encBits)
      (fun p => PRF.hashThenPRFWordIdealQueries id valid nmacQueryPair (p.1, [])) :=
    (PRF.isPPTOn_hashThenPRFWordIdealQueries (valid := valid) (outLen := id) hId hValid
      isOraclePPT_nmacQueryPair).preprocess (input := encProd encUnary encUnary)
      (prepare := fun p : ℕ × ℕ => (p.1, [])) (by polytime)
  have hOuter := hF.secure _ (PRF.isOraclePPT_hashThenPRFWordReduction (keyLen := id)
    (outLen := id) (valid := valid) (H := PRF.nmacDigest id F) hId hId hValid
    (PRF.computableInPolyTime_nmacDigest hId hF.length_eq hF.polyTime) isOraclePPT_nmacQueryPair)
  have hInner := hF.secure _ (UHF.isOraclePPT_cascadeMultiQueryReduction hId (.const 2) (.const 4)
    hValid hF.length_eq hF.polyTime hCollect)
  have hOuterEv := (hOuter 0).eventually_le_const (by positivity : (0 : NNReal) < 1 / 128)
  have hInnerEv := (hInner 0).eventually_le_const (by positivity : (0 : NNReal) < 1 / 128)
  have hlt : (270 / 1024 : NNReal) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  filter_upwards [hOuterEv, hInnerEv, Filter.eventually_ge_atTop 10] with n ho hi hn
  simp only [pow_zero, one_mul] at ho hi
  have hbound := PRF.advantage_nmac_le (width := id) (ℓ := fun _ => 2) (Q := fun _ => 4)
    hF.length_eq nmacQueryPair n ((isQueryBounded_nmacQueryPair n).mono (by decide)) le_rfl
  have hbirth : (Nat.choose 4 2 : NNReal) / (2 : NNReal) ^ n ≤
      (Nat.choose 4 2 : NNReal) / (2 : NNReal) ^ 10 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hn)
  have hle := hbound.trans ((add_le_add ho (add_le_add
    (mul_le_mul_of_nonneg_left hi (by positivity)) hbirth)).trans_eq nmacConcreteRHS_eq)
  exact ⟨hle, hle.trans_lt hlt⟩

private def toggleTwoQueryCollision : OracleDistinguisher :=
  twoQueryRelationDistinguisher id
    (fun n => List.replicate n false)
    (fun n => List.replicate (n - 1) false ++ [true])
    (fun _ y => y)

/-- Negative `2`-query strict oracle-PPT witness refuting a fixed-`n = 10` PRF bound of `1 / 128`
on `toggle`: querying `0^10` and `0^9 ‖ 1` yields exact advantage `1023 / 1024 > 1 / 128`. -/
example :
    (toggleTwoQueryCollision 10 []).IsQueryBounded 2 ∧
      IsOraclePPT encBool toggleTwoQueryCollision ∧
      Game.advantage
          (ProbComp.eval (prfRealGame id toggle toggleTwoQueryCollision 10))
          (ProbComp.eval (prfIdealGame id id toggleTwoQueryCollision 10)) =
        (1023 / 1024 : NNReal) ∧
      (1 / 128 : NNReal) <
        Game.advantage
          (ProbComp.eval (prfRealGame id toggle toggleTwoQueryCollision 10))
          (ProbComp.eval (prfIdealGame id id toggleTwoQueryCollision 10)) ∧
      ¬ (∀ outer,
        Game.advantage (ProbComp.eval (prfRealGame id toggle outer 10))
          (ProbComp.eval (prfIdealGame id id outer 10)) ≤ (1 / 128 : NNReal)) := by
  have hQ : (toggleTwoQueryCollision 10 []).IsQueryBounded 2 :=
    isQueryBounded_twoQueryRelationDistinguisher id _ _ _ 10 []
  have hPPT : IsOraclePPT encBool toggleTwoQueryCollision :=
    isOraclePPT_twoQueryRelationDistinguisher .id' (by polytime) (by polytime) (by polytime)
  have hadv :
      Game.advantage
          (ProbComp.eval (prfRealGame id toggle toggleTwoQueryCollision 10))
          (ProbComp.eval (prfIdealGame id id toggleTwoQueryCollision 10)) =
        (1023 / 1024 : NNReal) := by
    rw [← eval_prfRealGameOn_length_eq id toggle toggleTwoQueryCollision 10,
      ← eval_prfIdealGameOn_length_eq id id toggleTwoQueryCollision 10]
    have hcoll := advantage_twoQueryCollision_precompose_eq
      (valid := fun m q => q.length == id m) (encode := fun _ q => [q.headD false])
      (outLen := id) (F := toggle)
      (x₀ := fun n => List.replicate n false)
      (x₁ := fun n => List.replicate (n - 1) false ++ [true]) (n := 10)
      (by decide) (by decide) (by decide) (by decide)
    rw [toggleTwoQueryCollision, show toggle = fun k q => toggle k [q.headD false] from rfl, hcoll,
      ← NNReal.coe_inj, NNReal.coe_sub (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))]
    push_cast
    norm_num
  have hgt : (1 / 128 : NNReal) < (1023 / 1024 : NNReal) := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  refine ⟨hQ, hPPT, hadv, hadv ▸ hgt, fun hOuter => not_lt_of_ge (hOuter toggleTwoQueryCollision)
    (hadv ▸ hgt)⟩

/-- Concrete boundary collapses at `n = 0`, at `1` query (`n = 2`), and at `ℓ = 0` (`n = 2`),
plus concrete `width := fun _ => 0, F := toggle` length-necessity separation at `n = 4`. -/
example :
    let valid1 := PRF.boundedBlockWordValid id (fun _ => 2)
    let valid0 := PRF.boundedBlockWordValid id (fun _ => 0)
    let validW := PRF.boundedBlockWordValid (fun _ => 0) (fun _ => 2)
    let outer1 :=
      PRF.hashThenPRFWordReduction id id valid1 (PRF.nmacDigest id toggle)
        PRF.nmacLengthDistinguisher
    let outer0 :=
      PRF.hashThenPRFWordReduction id id valid0 (PRF.nmacDigest id toggle) nmacQueryPair
    Game.advantage
        (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid1 (PRF.nmacDigest id toggle)
          toggle nmacQueryPair 0))
        ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id valid1 nmacQueryPair (0, []))).map
          Prod.fst) = 0 ∧
      Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid1 (PRF.nmacDigest id toggle)
            toggle PRF.nmacLengthDistinguisher 2))
          ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id valid1
            PRF.nmacLengthDistinguisher (2, []))).map Prod.fst) =
        Game.advantage (ProbComp.eval (prfRealGame id toggle outer1 2))
          (ProbComp.eval (prfIdealGame id id outer1 2)) ∧
      Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid0 (PRF.nmacDigest id toggle)
            toggle nmacQueryPair 2))
          ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id valid0 nmacQueryPair (2, []))).map
            Prod.fst) =
        Game.advantage (ProbComp.eval (prfRealGame id toggle outer0 2))
          (ProbComp.eval (prfIdealGame id id outer0 2)) ∧
      ProbOracleComp.IsQueryBounded (PRF.nmacLengthDistinguisher 4 []) 1 ∧
      Cslib.Probability.IsOraclePPT Cslib.Encoding.encBool PRF.nmacLengthDistinguisher ∧
      Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id validW
            (PRF.nmacDigest (fun _ => 0) (PRF.widthGuardedFamily (fun _ => 0) toggle))
            (PRF.widthGuardedFamily (fun _ => 0) toggle) PRF.nmacLengthDistinguisher 4))
          ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id validW
            PRF.nmacLengthDistinguisher (4, []))).map Prod.fst) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (PRF.hashThenPRFWordRealGame id validW
          (PRF.nmacDigest (fun _ => 0) (PRF.widthGuardedFamily (fun _ => 0) toggle))
          (PRF.widthGuardedFamily (fun _ => 0) toggle) A m))
        (fun A m => (ProbComp.eval (PRF.hashThenPRFWordIdealRun id validW A (m, []))).map Prod.fst)
        Game.WithinQueries (fun _ _ => 1 / 2) :=
  ⟨PRF.advantage_nmac_zero_eq (fun key block _ => length_toggle key block) nmacQueryPair,
    PRF.advantage_nmac_eq_outer_of_queryBounded_one
      (fun key block _ => length_toggle key block) PRF.nmacLengthDistinguisher 2
      (PRF.isQueryBounded_nmacLengthDistinguisher 2) le_rfl,
    PRF.advantage_nmac_eq_outer_of_zero_blocks
      (fun key block _ => length_toggle key block) nmacQueryPair 2 (Or.inl rfl) le_rfl,
    PRF.isQueryBounded_nmacLengthDistinguisher 4,
    PRF.isOraclePPT_nmacLengthDistinguisher,
    PRF.advantage_nmac_widthGuarded_nmacLengthDistinguisher_eq_one (by decide : 0 < 4),
    PRF.not_indistinguishableWithin_nmac_of_width_lt (by decide : 0 < 4)
      (PRF.isQueryBounded_nmacLengthDistinguisher 4) (by norm_num)⟩

/-- Section 3b: sharp `Q = 1` vs `Q = 2` (`= 3 / 4`) NMAC separation on `List.zipWith xor` at
`n = 2`. -/
example :
    let valid := PRF.boundedBlockWordValid id (fun _ => 1)
    Game.advantage (ProbComp.eval (prfRealGame id (List.zipWith xor) PRF.nmacLengthDistinguisher 2))
        (ProbComp.eval (prfIdealGame id id PRF.nmacLengthDistinguisher 2)) = 0 ∧
      Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid
            (PRF.nmacDigest id (List.zipWith xor)) (List.zipWith xor)
            PRF.nmacLengthDistinguisher 2))
          ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id valid
            PRF.nmacLengthDistinguisher (2, []))).map Prod.fst) = 0 ∧
      ProbOracleComp.IsQueryBounded (PRF.nmacXorDistinguisher id 2 []) 2 ∧
      Cslib.Probability.IsOraclePPT Cslib.Encoding.encBool (PRF.nmacXorDistinguisher id) ∧
      Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid
            (PRF.nmacDigest id (List.zipWith xor)) (List.zipWith xor)
            (PRF.nmacXorDistinguisher id) 2))
          ((ProbComp.eval
            (PRF.hashThenPRFWordIdealRun id valid (PRF.nmacXorDistinguisher id) (2, []))).map
            Prod.fst) = 3 / 4 := by
  refine ⟨PRF.advantage_prf_zipWithXor_oneQuery_eq_zero id le_rfl
      (PRF.isQueryBounded_nmacLengthDistinguisher 2),
    PRF.advantage_nmac_zipWithXor_oneQuery_eq_zero le_rfl
      (PRF.isQueryBounded_nmacLengthDistinguisher 2),
    PRF.isQueryBounded_nmacXorDistinguisher id 2,
    PRF.isOraclePPT_nmacXorDistinguisher .id', ?_⟩
  rw [PRF.advantage_nmac_zipWithXor_twoQuery_eq (fun _ => by decide) le_rfl,
    ← NNReal.coe_inj, NNReal.coe_sub (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))]
  push_cast
  norm_num

/-- Section 3c: universal `O(2 ^ n)`-query pigeonhole chaining-state collision floor on
`nmacCascadeCollisionDistinguisher` with concrete parameter `n = 2`, `Q = 15`, `ℓ = 3`,
showing `3 / 4 ≤ Adv` and rejecting `1 / 2`. -/
example :
    let valid := PRF.boundedBlockWordValid id (fun _ => 3)
    ProbOracleComp.IsQueryBounded (PRF.nmacCascadeCollisionDistinguisher id 2 []) 15 ∧
      (3 / 4 : NNReal) ≤
        Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid
            (PRF.nmacDigest id toggle) toggle (PRF.nmacCascadeCollisionDistinguisher id) 2))
          ((ProbComp.eval
            (PRF.hashThenPRFWordIdealRun id valid (PRF.nmacCascadeCollisionDistinguisher id)
              (2, []))).map Prod.fst) ∧
      ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (PRF.hashThenPRFWordRealGame id valid
          (PRF.nmacDigest id toggle) toggle A m))
        (fun A m => (ProbComp.eval (PRF.hashThenPRFWordIdealRun id valid A (m, []))).map Prod.fst)
        Game.WithinQueries (fun _ _ => 1 / 2) := by
  have hLen : ∀ key block, block.length = id key.length → (toggle key block).length = key.length :=
    fun key block _ => length_toggle key block
  refine ⟨(PRF.isQueryBounded_nmacCascadeCollisionDistinguisher id 2).mono (by decide), ?_, ?_⟩
  · have hsub : (3 / 4 : NNReal) ≤ 1 - ((2 : NNReal) ^ 2)⁻¹ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_sub (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))]
      push_cast
      norm_num
    exact hsub.trans (PRF.advantage_nmac_cascadeCollision_ge hLen le_rfl le_rfl)
  · have hlt : (1 / 2 : NNReal) < 1 - ((2 : NNReal) ^ 2)⁻¹ := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))]
      push_cast
      norm_num
    exact PRF.not_indistinguishableWithin_nmac_universal (n := 2) (r := 15) hLen le_rfl le_rfl
      ((PRF.isQueryBounded_nmacCascadeCollisionDistinguisher id 2).mono (by decide)) hlt

end NMACConcreteTests

end CslibFrontierTests.Crypto.Cascade

end CascadeSection
