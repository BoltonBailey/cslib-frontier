/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger, Jiahao Zhang, Josh Liebow-Feeser,
Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger, Jiahao Zhang, Josh Liebow-Feeser,
Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Foundations.BooleanAnalysis.Affinity
import CslibFrontier.Foundations.BooleanAnalysis.CorrelationImmunity
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.DegreeOneWeight
import CslibFrontier.Foundations.BooleanAnalysis.DerandomizedBLR
import CslibFrontier.Foundations.BooleanAnalysis.InnerProductPTF
import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Foundations.BooleanAnalysis.LinearityRejection
import CslibFrontier.Foundations.BooleanAnalysis.LongCode
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Foundations.BooleanAnalysis.Noise
import CslibFrontier.Foundations.BooleanAnalysis.ParityPTF
import CslibFrontier.Foundations.BooleanAnalysis.Regularity
import CslibFrontier.Foundations.BooleanAnalysis.TransitiveSymmetric
import CslibFrontier.Foundations.BooleanAnalysis.Tribes
import CslibFrontier.Foundations.BooleanAnalysis.Unate
import CslibFrontier.Foundations.BooleanAnalysis.UncertaintyPrinciple
import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Logics.Propositional.CSP.HastadTest
import CslibFrontier.MachineLearning.UniformLearning.ExactLowDegree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Boolean analysis boundary witnesses, non-vacuity checks, and axiom guards

Consolidated concrete boundary checks, counterexamples, and axiom guards for
`CslibFrontier.Foundations.BooleanAnalysis.*`:
* Correlation immunity and `𝔽₂`-degree tightness (`immune` 1-CI / not 2-CI, `resilient`);
* Noise stability negative-rate boundary: `majority 3` satisfies `Stab_{-1} = -1` without being a
  literal, so `-1 < ρ` is necessary;
* Exact low-degree learning on balanced and unbalanced 1-bit dictator samples;
* Håstad's Dictator-vs.-No-Notables test: empty test and noiseless Odd BLR (`δ = 0`) fail soundness;
* PTF degree/sparsity boundaries for inner product and parity (`n = 0`, `p = 0`, strict bounds);
* Linearity vs. affinity testing separation (`negParity₂` has BLR acceptance `0` and affinity `1`);
* Unateness and LTF separations (`notAnd`, `parity₂`);
* Transitive-symmetric vs. symmetric separations (`Tribes_{2,2}`, `and₂`, dictator);
* Biased-parity identity and upper bound (Arora–Barak Ex. 17.1 corrected), Khintchine–Kahane
  sharpness (`IsLeast ... 2`), Fourier regularity vs. non-constant character, derandomized BLR
  non-small-bias counterexample, strict open-interval noise stability for `par₂`, uncertainty
  principle equality attainment (`χ_{0}`), and unequal degree-one dictator coefficients;
* Infinite-coordinate `lowDegree` boundary witness (`allTrue` on `ℕ → Bool` lies in no
  `lowDegree ℝ ℕ D`, justifying the `[Finite ι]` guard on `ℕ`-valued `BitString.totalDegree`);
* Minimal-axiom guard for `DecisionTree.leafCount_le_two_pow_depth`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.BooleanAnalysis

open Cslib Cslib.BitString Finset
open scoped BigOperators

section CorrelationImmunity

private theorem isCorrelationImmune_one_of_hammingDist {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h : ∀ i, hammingDist f (parityOn {i}) * 2 = 2 ^ n) : IsCorrelationImmune 1 f := by
  intro S hS hS1
  obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm hS1 hS.card_pos)
  rw [fourierCoeff_signVal, Fintype.card_fin, sub_eq_zero,
    eq_div_iff (pow_ne_zero _ two_ne_zero), one_mul]
  exact_mod_cast (h i).symm.trans (mul_comm _ _)

private theorem card_le_totalDegree_of_not_even {n : ℕ} (f : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) (h : ¬ Even #{x | (∀ i ∈ Sᶜ, x i = false) ∧ f x = true}) :
    #S ≤ totalDegree (fun x => bitVal (ZMod 2) (f x)) := by
  by_contra hlt
  refine h ?_
  convert (subsetMobius_bitVal_eq_zero_iff (R := ZMod 2) f S).1
    (mem_lowDegree_iff_subsetMobius_eq_zero.1
      (mem_lowDegree_totalDegree fun x => bitVal (ZMod 2) (f x)) S (not_le.1 hlt))

private def immune (x : Fin 3 → Bool) : Bool := (x 0 ^^ x 1) && (x 1 ^^ x 2)

private theorem isCorrelationImmune_immune : IsCorrelationImmune 1 immune :=
  isCorrelationImmune_one_of_hammingDist (by decide)

private theorem totalDegree_immune : totalDegree (fun x => bitVal (ZMod 2) (immune x)) = 2 :=
  le_antisymm (by simpa using isCorrelationImmune_immune.totalDegree_le_card_sub (R := ZMod 2))
    (card_le_totalDegree_of_not_even immune {0, 1} (by decide))

-- `immune` is 1-CI with tight `𝔽₂`-degree 2, hence not 2-CI.
example : IsCorrelationImmune 1 immune ∧ ¬ IsCorrelationImmune 2 immune ∧
    #{x | immune x = true} = 2 := by
  refine ⟨isCorrelationImmune_immune, fun h => ?_, by decide⟩
  have := h.totalDegree_le_card_sub (R := ZMod 2)
  rw [totalDegree_immune] at this
  simp at this

private def resilient (x : Fin 4 → Bool) : Bool := x 0 ^^ x 1 ^^ (x 2 && x 3)

example : IsCorrelationImmune 1 resilient ∧
    totalDegree (fun x => bitVal (ZMod 2) (resilient x)) = 2 := by
  have hci : IsCorrelationImmune 1 resilient := isCorrelationImmune_one_of_hammingDist (by decide)
  have hexp : 𝔼 x, signVal (resilient x) = 0 := by
    have h := fourierCoeff_signVal resilient ∅
    rw [fourierCoeff_empty, show hammingDist resilient (parityOn ∅) = 8 by decide] at h
    rw [h]; norm_num
  have hle := hci.totalDegree_le_card_sub_sub_one (R := ZMod 2) hexp (by simp)
  exact ⟨hci, le_antisymm (by simpa using hle)
    (card_le_totalDegree_of_not_even resilient {2, 3} (by decide))⟩

end CorrelationImmunity

section DegreeOneEndpoint

private theorem noiseStability_neg_one_majority_three :
    noiseStability (-1) (fun x => signVal (majority 3 x)) = -1 := by
  have hodd : IsOdd (majority 3) := by intro f; revert f; decide
  rw [noiseStability_eq_sum]
  conv_rhs => rw [← sum_fourierCoeff_sq_signVal (majority 3), ← sum_neg_distrib]
  refine sum_congr rfl fun S _ => ?_
  rcases Nat.even_or_odd #S with he | ho
  · rw [hodd.fourierCoeff_of_even he]; ring
  · rw [ho.neg_one_pow]; ring

private theorem not_exists_majority_three_eq_xor :
    ¬ ∃ (i : Fin 3) (b : Bool), majority 3 = fun x => b ^^ x i := by
  rintro ⟨i, b, h⟩
  have h₀ := congrFun h 0
  have h₁ := congrFun h ![true, false, false]
  have h₂ := congrFun h ![false, true, false]
  revert h₀ h₁ h₂ i b
  decide

-- Equality at negative noise rate fails at the `ρ = -1` endpoint.
example : ¬ (noiseStability (-1) (fun x => signVal (majority 3 x)) = -1 ↔
    ∃ (i : Fin 3) (b : Bool), majority 3 = fun x => b ^^ x i) := fun h =>
  not_exists_majority_three_eq_xor (h.1 noiseStability_neg_one_majority_three)

end DegreeOneEndpoint

section ExactLearning

open Cslib.MachineLearning Cslib.MachineLearning.UniformLearning Cslib.MachineLearning.PACLearning

private abbrev dictatorSample : LabeledSample (Fin 1 → Bool) Bool 2 :=
  ![(fun _ => false, false), (fun _ => true, true)]

private abbrev unbalancedDictatorSample : LabeledSample (Fin 1 → Bool) Bool 3 :=
  ![(fun _ => false, false), (fun _ => false, false), (fun _ => true, true)]

example : exactLowDegreeHypothesis 1 dictatorSample = fun x => x 0 := by
  have hchi : (fun x : Fin 1 → Bool => signVal (x 0)) = chi ℝ {0} :=
    funext fun x => (chi_singleton 0 x).symm
  refine exactLowDegreeHypothesis_eq le_rfl ?_ fun S _ => ?_
  · rw [hchi]; exact chi_mem_lowDegree {0}
  · rw [hchi, fourierCoeff_chi]
    have hS : S = ∅ ∨ S = {0} := by
      rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
      · exact Or.inl h
      · exact Or.inr (eq_singleton_iff_unique_mem.2 ⟨Subsingleton.elim i 0 ▸ hi,
          fun j _ => Subsingleton.elim j 0⟩)
    rcases hS with rfl | rfl <;>
      norm_num [empiricalCoeff, dictatorSample, Fin.sum_univ_two, chi_singleton]

example : exactLowDegreeHypothesis 1 unbalancedDictatorSample = fun x => x 0 := by
  have hchi : (fun x : Fin 1 → Bool => signVal (x 0)) = chi ℝ {0} :=
    funext fun x => (chi_singleton 0 x).symm
  have hempty : empiricalCoeff unbalancedDictatorSample ∅ = 1 / 3 := by
    norm_num [empiricalCoeff, unbalancedDictatorSample, Fin.sum_univ_three]
  refine exactLowDegreeHypothesis_eq le_rfl ?_ fun S _ => ?_
  · rw [hchi]; exact chi_mem_lowDegree {0}
  · rw [hchi, fourierCoeff_chi]
    have hS : S = ∅ ∨ S = {0} := by
      rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
      · exact Or.inl h
      · exact Or.inr (eq_singleton_iff_unique_mem.2 ⟨Subsingleton.elim i 0 ▸ hi,
          fun j _ => Subsingleton.elim j 0⟩)
    rcases hS with rfl | rfl
    · rw [hempty]; norm_num
    · norm_num [empiricalCoeff, unbalancedDictatorSample, Fin.sum_univ_three, chi_singleton]

end ExactLearning

section HastadTestBoundary

open Cslib.Logic.PL.CSP

-- The empty test fails soundness.
example {α β : ℝ} : ¬ IsDictatorVsNoNotables e3LinArity paritySem α β fun _ => [] := by
  intro h
  obtain ⟨err, herr, hs⟩ := h.exists_error
  obtain ⟨ε, ⟨hε0, hε1⟩, herrε⟩ : ∃ ε ∈ Set.Ioo (0 : ℝ) 1, err ε < 1 - α :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos) (herr.eventually
      (gt_mem_nhds (sub_pos.2 (h.lt.trans_le h.le_one))))).exists
  have hb := hs ε hε0 hε1.le 1 one_pos (fun _ => 0) (fun _ => by simp) fun i => by
    simp [stableInfluence_eq_sum, fourierCoeff, hε0.le]
  rw [expectedSatFraction_nil] at hb
  linarith

-- Soundness fails without noise (`hastadTest 0 1` = Odd BLR).
example {α : ℝ} (hα : α < 1) :
    ¬ IsDictatorVsNoNotables e3LinArity paritySem α 1 (hastadTest 0 1) := by
  intro h
  obtain ⟨err, herr, hs⟩ := h.exists_error_satFraction
  obtain ⟨ε, ⟨hε0, hε1⟩, herrε⟩ : ∃ ε ∈ Set.Ioo (0 : ℝ) 1, err ε < 1 - α :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos)
      (herr.eventually (gt_mem_nhds (sub_pos.2 hα)))).exists
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε0 (show 1 - ε < 1 by linarith)
  have hinf (i : Fin (2 * N + 1)) :
      stableInfluence (1 - ε) i (fun x => signVal (parityOn univ x)) ≤ ε := by
    rw [stableInfluence_eq_sum, sum_eq_single_of_mem univ (by simp) fun S _ hS => by
      simp [fourierCoeff_signVal_parityOn, hS]]
    simp only [fourierCoeff_signVal_parityOn, ite_true, one_pow, mul_one, card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
    calc (1 - ε) ^ (2 * N) ≤ (1 - ε) ^ N :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      _ ≤ ε := hN.le
  have hb := hs ε hε0 hε1.le _ (by omega) _ hinf
  rw [satFraction_hastadTest (by norm_num) (by norm_num), hastadAcceptance_parityOn, card_univ,
    Fintype.card_fin, ite_eq_left (by simp)] at hb
  norm_num at hb
  linarith

end HastadTestBoundary

section PTFBoundaries

private def pairSets : Finset (Finset (Fin (2 + 2))) := {∅, {0, 2}, {1, 3}}

-- Inner product PTF sparsity: holds on `univ`, fails on `pairSets` (size 3 < 4), and `n = 0`.
example :
    IsPTFOn (univ : Finset (Finset (Fin (2 + 2))))
      (fun z : BitString (2 + 2) => fstBits z ⬝ᵥ sndBits z) ∧
    ¬ IsPTFOn pairSets (fun z : BitString (2 + 2) => fstBits z ⬝ᵥ sndBits z) ∧
    (∀ z : BitString (0 + 0), fstBits z ⬝ᵥ sndBits z = false) := by
  refine ⟨isPTFOn_of_fourierCoeff_eq_zero fun S hS => absurd (mem_univ S) hS, fun h => ?_,
    fun z => by rw [dotProduct, Fin.sum_univ_zero]; rfl⟩
  have hle := h.two_pow_le_card_dotProduct_fstBits_sndBits
  rw [show #pairSets = 3 by decide] at hle
  norm_num at hle

-- Parity PTF degree: tight at `n = 2, 3`, `n = 0` boundary, and `p = 0` non-omission witness.
example :
    IsPTF 2 (parity 2) ∧ ¬ IsPTF 1 (parity 2) ∧
    IsPTFOn ({univ} : Finset (Finset (Fin 2))) (parity 2) ∧
    ¬ IsPTFOn ({∅, {0}, {1}} : Finset (Finset (Fin 2))) (parity 2) ∧
    IsPTF 0 (parity 0) ∧
    (∀ x : BitString 0, parity 0 x = false) := by
  refine ⟨isPTF_parity_iff.2 le_rfl, by rw [isPTF_parity_iff]; norm_num,
    by rw [parity, isPTFOn_parityOn_iff]; exact mem_singleton_self _,
    by rw [parity, isPTFOn_parityOn_iff]; decide,
    isPTF_parity_iff.2 le_rfl, fun x => by simp [parity, parityOn_eq_sum]; rfl⟩

end PTFBoundaries

section LinearityVsAffinity

private def negParity₂ (x : Fin 2 → Bool) : Bool := true ^^ parityOn {0, 1} x

-- Negated parity is always rejected by BLR yet always accepted by both affinity tests.
example : blrAcceptance negParity₂ = 0 ∧ affinityAcceptance negParity₂ = 1 ∧
    anchoredAffinityAcceptance negParity₂ = 1 := by
  refine ⟨?_, affinityAcceptance_xor_parityOn true {0, 1},
    anchoredAffinityAcceptance_xor_parityOn true {0, 1}⟩
  have hd : hammingDist negParity₂ (parityOn {0, 1}) = 4 := by decide
  have hδ : (hammingDist negParity₂ (parityOn {0, 1}) : ℝ) / 2 ^ Fintype.card (Fin 2) = 1 := by
    rw [hd, Fintype.card_fin]; norm_num
  have hle := blrAcceptance_le_of_hammingDist_parityOn negParity₂ hδ
  have hnonneg : 0 ≤ blrAcceptance negParity₂ :=
    expect_nonneg fun x _ => expect_nonneg fun y _ => by split_ifs <;> norm_num
  norm_num at hle
  linarith

end LinearityVsAffinity

section UnateAndLTF

private def notAnd (x : Fin 2 → Bool) : Bool :=
  threshold 2 2 (![true, false] + fun i => x i)

-- `¬x₀ ∧ x₁` is an LTF (hence unate) yet neither monotone nor antitone.
example : IsPTF 1 notAnd ∧ ¬ Monotone notAnd ∧ ¬ Antitone notAnd := by
  refine ⟨(isPTF_one_threshold 2 2).comp_add_comp _ _, fun h => ?_, fun h => ?_⟩
  · have := h (show ![false, true] ≤ ![true, true] by decide); revert this; decide
  · have := h (show ![false, false] ≤ ![false, true] by decide); revert this; decide

-- `parity₂` is neither unate nor an LTF.
example : ¬ IsUnate (parityOn ({0, 1} : Finset (Fin 2))) ∧
    ¬ IsPTF 1 (parityOn ({0, 1} : Finset (Fin 2))) := by
  have hnu : ¬ IsUnate (parityOn ({0, 1} : Finset (Fin 2))) := by
    intro h
    have h0 := (abs_fourierCoeff_singleton_eq_influence_iff _ 0).2 (h 0)
    have hchi : (fun x => signVal (parityOn ({0, 1} : Finset (Fin 2)) x)) = chi ℝ {0, 1} :=
      funext fun x => (chi_eq_signVal_parityOn _ x).symm
    have hne : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
    rw [hchi, fourierCoeff_chi, influence_chi] at h0
    simp [hne] at h0
  exact ⟨hnu, fun h => hnu h.isUnate⟩

end UnateAndLTF

section TransitiveSymmetric

-- `Tribes_{2,2}` is transitive-symmetric but not symmetric; a dictator is not transitive-symmetric.
example :
    Equiv.swap (0 : Fin 2) 1 ∈ aut (fun x : Fin 2 → Bool => x 0 && x 1) ∧
    Equiv.swap (0 : Fin 2) 1 ∉ aut (fun x : Fin 2 → Bool => x 0) ∧
    MulAction.IsPretransitive (aut (tribes 2 2)) (Fin (2 * 2)) ∧
    ¬ BooleanFunction.IsSymmetric (tribes 2 2) ∧
    ¬ MulAction.IsPretransitive (aut fun x : Fin 2 → Bool => x 0) (Fin 2) := by
  refine ⟨by decide, by decide, isPretransitive_aut_iff.2 (by decide), ?_, by
    rw [isPretransitive_aut_iff]; decide⟩
  intro h
  have := h ![true, true, false, false] ![true, false, true, false] (by decide)
  revert this
  decide

end TransitiveSymmetric

section BiasedParityAndSharpness

-- Arora–Barak, Exercise 17.1 (corrected): biased parity identity and upper bound for `δ ≤ 1/2`.
example (n k : ℕ) (S : Finset (Fin n)) (hS : #S = k) (δ : ℝ) :
    bernoulliAverage (1 - δ) (fun x : Fin n → Bool => if parityOn S x then 1 else 0) =
      1 / 2 - (2 * δ - 1) ^ k / 2 := by
  rw [bernoulliAverage_parityOn, hS]

example (k : ℕ) (δ : ℝ) (hδ : δ ≤ 1 / 2) :
    bernoulliAverage (1 - δ) (fun x : Fin k → Bool => if parityOn univ x then 1 else 0) ≤
      1 / 2 + (1 - 2 * δ) ^ k := by
  have h := parityOn_bernoulliAverage_le δ (univ : Finset (Fin k))
  rw [card_univ, Fintype.card_fin] at h
  have : (0 : ℝ) ≤ (1 - 2 * δ) ^ k := pow_nonneg (by linarith) k
  linarith

-- Khintchine–Kahane sharpness: `2` is the least constant over `Fin 2 → ℝ`.
example : IsLeast {c : ℝ | ∀ w : Fin 2 → ℝ,
    𝔼 x : Fin 2 → Bool, ‖∑ i, signVal (x i) • w i‖ ^ 2 ≤
      c * (𝔼 x : Fin 2 → Bool, ‖∑ i, signVal (x i) • w i‖) ^ 2} 2 :=
  ⟨fun w => expect_norm_sum_sq_le_two_mul_sq w,
    fun _ hc => two_le_of_forall_expect_norm_sum_sq_le hc⟩

-- Fourier regularity separation: constants are `0`-regular; `χ_{0}` is `1`-regular and nonconstant.
example (c : ℝ) :
    IsFourierRegular 0 (fun _ : Fin 3 → Bool => c) ∧
    (¬ ∃ d, chi ℝ ({0} : Finset (Fin 3)) = fun _ => d) ∧
    IsFourierRegular 1 (chi ℝ ({0} : Finset (Fin 3))) :=
  ⟨isFourierRegular_zero_iff.2 ⟨c, rfl⟩,
   fun h => not_isFourierRegular_chi (singleton_nonempty 0) zero_lt_one
     (isFourierRegular_zero_iff.2 h),
   fun T _ => by rw [fourierCoeff_chi]; split_ifs <;> norm_num⟩

-- Derandomized BLR counterexample: point mass at `0` accepts `conj` with prob 1, so it is not
-- `ε`-biased for `ε < 3/4`.
private def conj3 (x : Fin 3 → Bool) : Bool := x 0 && x 1

private theorem derandomizedBLRAcceptance_pure_conj3 :
    derandomizedBLRAcceptance (PMF.pure 0) conj3 = 1 := by
  have h (x : Fin 3 → Bool) : ∑ y, ((PMF.pure 0 y).toReal *
      if (conj3 x ^^ conj3 y) = conj3 (x + y) then (1 : ℝ) else 0) = 1 := by
    rw [sum_eq_single 0 (fun y _ hy => by simp [PMF.pure_apply, hy]) (by simp)]
    simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, add_zero,
      show conj3 0 = false from rfl, Bool.xor_false]
  simp only [derandomizedBLRAcceptance_def, h, Fintype.expect_const]

example {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 3 / 4) :
    ¬ IsSmallBias ε (PMF.pure (0 : Fin 3 → Bool)) := by
  intro hX
  obtain ⟨S, hS⟩ := exists_le_abs_fourierCoeff_of_le_derandomizedBLRAcceptance hε hX
    (θ := 1) (f := conj3) (by rw [derandomizedBLRAcceptance_pure_conj3]; norm_num)
  have hd : ∀ S : Finset (Fin 3),
      2 ≤ hammingDist conj3 (parityOn S) ∧ hammingDist conj3 (parityOn S) ≤ 6 := by decide
  obtain ⟨h2, h6⟩ := hd S
  have h2' : (2 : ℝ) ≤ hammingDist conj3 (parityOn S) := by exact_mod_cast h2
  have h6' : (hammingDist conj3 (parityOn S) : ℝ) ≤ 6 := by exact_mod_cast h6
  have habs : |fourierCoeff (fun x => signVal (conj3 x)) S| ≤ 1 / 2 := by
    rw [fourierCoeff_signVal, abs_le, Fintype.card_fin]
    constructor <;> linarith
  have h := hS.trans habs
  rw [one_pow] at h
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - ε by linarith)
  nlinarith [Real.sqrt_nonneg (1 - ε)]

-- Open-interval strict noise stability for `par₂`: strictly below `1/2` at `ρ = 1/2` and strictly
-- above `-1/3` at `ρ = -1/3`.
private def par₂ (x : Fin 2 → Bool) : Bool := x 0 ^^ x 1

private theorem not_exists_par₂_eq_xor :
    ¬ ∃ (i : Fin 2) (b : Bool), par₂ = fun x => b ^^ x i := by
  rintro ⟨i, b, h⟩
  have h1 := congrFun h ![false, false]
  have h2 := congrFun h ![false, true]
  have h3 := congrFun h ![true, false]
  fin_cases i <;> cases b <;> simp [par₂] at h1 h2 h3

private theorem expect_signVal_par₂ : 𝔼 x, signVal (par₂ x) = 0 := by
  rw [← fourierCoeff_empty, fourierCoeff_signVal, Fintype.card_fin]
  have hd : hammingDist par₂ (parityOn ∅) = 2 := by decide
  rw [hd]
  norm_num

example : noiseStability (1 / 2) (fun x => signVal (par₂ x)) ≠ 1 / 2 ∧
    noiseStability (-1 / 3) (fun x => signVal (par₂ x)) ≠ -1 / 3 :=
  ⟨fun h => not_exists_par₂_eq_xor ((noiseStability_signVal_eq_iff_of_expect_eq_zero (by norm_num)
      (by norm_num) expect_signVal_par₂).1 h),
   fun h => not_exists_par₂_eq_xor ((noiseStability_signVal_eq_iff_of_neg (by norm_num)
      (by norm_num) par₂).1 h)⟩

-- Uncertainty principle attainment: `χ_{0}` on two bits attains `4 · 1 = 2^2`.
example :
    2 ^ Fintype.card (Fin 2) ≤
      #{x : Fin 2 → Bool | chi ℝ {(0 : Fin 2)} x ≠ 0} *
        #{S : Finset (Fin 2) | fourierCoeff (chi ℝ {(0 : Fin 2)}) S ≠ 0} ∧
    #{x : Fin 2 → Bool | chi ℝ {(0 : Fin 2)} x ≠ 0} *
      #{S : Finset (Fin 2) | fourierCoeff (chi ℝ {(0 : Fin 2)}) S ≠ 0} =
    2 ^ Fintype.card (Fin 2) := by
  have hne : chi ℝ {(0 : Fin 2)} ≠ 0 := fun h => by simpa using congrFun h 0
  have h1 : ({x | chi ℝ {(0 : Fin 2)} x ≠ 0} : Finset (Fin 2 → Bool)) = univ :=
    filter_true_of_mem fun x _ => by rw [← abs_pos, abs_chi]; exact one_pos
  have h2 : #{S : Finset (Fin 2) | fourierCoeff (chi ℝ {(0 : Fin 2)}) S ≠ 0} = 1 := by
    simp only [fourierCoeff_chi, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    exact card_eq_one.2 ⟨{0}, by ext S; simp [eq_comm]⟩
  refine ⟨two_pow_card_le_card_mul_card_fourierCoeff_ne_zero hne, ?_⟩
  rw [h1, h2]
  simp

-- Dictator on two voters has unequal degree-one Fourier coefficients (Condorcet limit boundary).
example :
    fourierCoeff (fun x : Fin 2 → Bool => signVal (x 0)) {0} ≠
      fourierCoeff (fun x : Fin 2 → Bool => signVal (x 0)) {1} := by
  have h (S : Finset (Fin 2)) := fourierCoeff_signVal_xor false 0 S
  simp only [Bool.false_xor, signVal_false] at h
  rw [h, h]
  simp

-- Infinite-coordinate boundary witness: on `ℕ → Bool`, `allTrue` is non-constant yet lies in no
-- `lowDegree ℝ ℕ D`, so `{D | allTrue ∈ lowDegree ℝ ℕ D} = ∅` (requiring `[Finite ι]` on
-- `ℕ`-valued `BitString.totalDegree` to prevent `sInf ∅ = 0` from colliding with constants).
open scoped Classical in
example :
    let allTrue : (ℕ → Bool) → ℝ := fun x => if ∀ n, x n = true then 1 else 0
    allTrue (fun _ => true) ≠ allTrue (fun _ => false) ∧
      ∀ D : ℕ, allTrue ∉ lowDegree ℝ ℕ D := by
  intro allTrue
  refine ⟨by simp [allTrue], fun D hD => ?_⟩
  have hfin : ∀ g ∈ lowDegree ℝ ℕ D, ∃ U : Finset ℕ,
      ∀ x y : ℕ → Bool, (∀ i ∈ U, x i = y i) → g x = g y := by
    intro g hg
    refine Submodule.span_induction (p := fun g _ => ∃ U : Finset ℕ,
      ∀ x y : ℕ → Bool, (∀ i ∈ U, x i = y i) → g x = g y) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨S, _, rfl⟩
      refine ⟨S, fun x y hxy => ?_⟩
      simp only [monomial_apply]
      congr 1
      exact propext (forall₂_congr fun i hi => by rw [hxy i hi])
    · exact ⟨∅, fun _ _ _ => rfl⟩
    · rintro g₁ g₂ _ _ ⟨U₁, h₁⟩ ⟨U₂, h₂⟩
      refine ⟨U₁ ∪ U₂, fun x y hxy => ?_⟩
      simp only [Pi.add_apply, h₁ x y fun i hi => hxy i (mem_union_left _ hi),
        h₂ x y fun i hi => hxy i (mem_union_right _ hi)]
    · rintro r g _ ⟨U, hU⟩
      refine ⟨U, fun x y hxy => ?_⟩
      simp only [Pi.smul_apply, hU x y hxy]
  obtain ⟨U, hU⟩ := hfin allTrue hD
  have heq := hU (fun _ => true) (fun n => decide (n ∈ U)) fun i hi => by simp [hi]
  have h1 : allTrue (fun _ => true) = 1 := by simp [allTrue]
  have h0 : allTrue (fun n => decide (n ∈ U)) = 0 := by
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset U
    simp only [allTrue, ite_eq_right_iff, one_ne_zero, imp_false, not_forall]
    exact ⟨m, by simp [hm]⟩
  linarith

end BiasedParityAndSharpness

section AxiomGuards

/-- info: 'Cslib.DecisionTree.leafCount_le_two_pow_depth' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DecisionTree.leafCount_le_two_pow_depth

end AxiomGuards

end CslibFrontierTests.BooleanAnalysis
