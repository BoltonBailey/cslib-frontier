/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.Mechanism.Indirect
import CslibFrontier.GameTheory.Mechanism.MultiUnit
import CslibFrontier.GameTheory.Mechanism.Randomized
import CslibFrontier.GameTheory.Mechanism.VickreyVCG
import CslibFrontier.GameTheory.SocialChoice.GibbardSatterthwaiteReduction
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Indirect mechanisms, revelation principles, and multi-unit auctions: client checks

This `module` tests the public surface (without unfolding unexposed bodies) of:
* `CslibFrontier.GameTheory.SocialChoice.GibbardSatterthwaiteReduction` (single-voter monotonicity
  and Nisan's induced social welfare function on 3-voter majority rule over `Bool`, plus failure of
  single-voter monotonicity for anti-majority rule);
* `CslibFrontier.GameTheory.Mechanism.VCG` and `VickreyVCG` (VCG run directly on
  `Vickrey.singleItemFeasible` agreeing with `Vickrey.mechanism` on `![3, 5, 4]`, and separation
  between `IsIROn` on nonnegative valuations vs `Set.univ`);
* `CslibFrontier.GameTheory.Mechanism.Randomized` (explicit expected-utility and branch-manipulation
  check on `coinFlipMechanism`, universal-to-expected truthfulness on a uniform mixture of two
  distinct constant zero-payment mechanisms, and a countably supported St. Petersburg boundary
  witness whose divergent misreport series satisfies the raw `tsum` inequality via `tsum = 0` yet is
  rejected by `IsTruthfulInExpectationOn` and `IsTruthfulInExpectation`);
* `CslibFrontier.GameTheory.Mechanism.Indirect` (a 2-player incomplete-information game whose
  ex-post Nash equilibrium is not dominant until restricted to `Set.range` via Proposition 9.23,
  dominant-strategy revelation simulation of a scaled-bid auction, a two-equilibrium witness
  exercising `IndirectMechanism.exists_truthful_of_implementsInDominantStrategies` and
  `IndirectMechanism.exists_truthful_of_implementsInExPostNash`, discrete 1-player and 2-player
  PMF Bayesian checks exercising `BayesianGame.ofPMF`, `BayesianMechanism.revelation_isTruthful`,
  `BayesianMechanism.exists_truthful_of_implementsInBayesNash`,
  `BayesianMechanism.exists_truthful_hasIntegrableInterimPayment`,
  `BayesianMechanism.revelation_integral_payment_eq`,
  `BayesianMechanism.interimUtility_eq_sub_interimPayment`,
  `SingleParameter.Mechanism.interimOptimal_iff_toBayesianGame`,
  `IndirectMechanism.revelation_hasIntegrableUtilityOn`, and
  `IndirectMechanism.revelation_isBICOn`, plus a `1 / x 1` on `(0, 1)²` non-integrable boundary
  witness separating `BayesianMechanism.InterimTruthful` from `BayesianMechanism.IsTruthful`);
* `CslibFrontier.GameTheory.Mechanism.MultiUnit` (2-unit, 3-bidder `(k + 1)`-st price vs
  discriminatory `(j + 1)`-st price shading on `![10, 8, 5]`, plus excess supply `k > |ι|`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.IndirectRevelation

open Cslib.GameTheory Cslib.GameTheory.SingleParameter
open Cslib.GameTheory.SocialChoice

/-! ### 1. Nisan's SWF and single-voter monotonicity (`GibbardSatterthwaiteReduction`) -/

section NisanSWF

open SocialChoiceFunction

open Classical in
/-- Three-voter majority rule on `Bool`: `true` wins iff at least two of the three voters rank
`true` above `false`. -/
noncomputable def boolMajority : SocialChoiceFunction (Fin 3) Bool := fun P =>
  decide (2 ≤ (Finset.univ.filter fun i : Fin 3 => (P i).Prefers true false).card)

open Classical in
theorem isSingleMonotone_boolMajority : boolMajority.IsSingleMonotone := by
  intro P Q i hPQ hne
  have hcard_le : ∀ {R S : Profile (Fin 3) Bool},
      (∀ j : Fin 3, (R j).Prefers true false → (S j).Prefers true false) →
      (Finset.univ.filter fun j => (R j).Prefers true false).card ≤
        (Finset.univ.filter fun j => (S j).Prefers true false).card := fun h =>
    Finset.card_le_card fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ j, h j (Finset.mem_filter.1 hj).2⟩
  cases hP : boolMajority P <;> cases hQ : boolMajority Q
  · exact absurd (hP.trans hQ.symm) hne
  · -- `boolMajority P = false` and `boolMajority Q = true`: voter `i` switched `false ≻ true` to
    -- `true ≻ false`.
    have hcP : (Finset.univ.filter fun j : Fin 3 => (P j).Prefers true false).card < 2 := by
      unfold boolMajority at hP
      exact of_decide_eq_false hP |> not_le.1
    have hcQ : 2 ≤ (Finset.univ.filter fun j : Fin 3 => (Q j).Prefers true false).card := by
      unfold boolMajority at hQ
      exact of_decide_eq_true hQ
    have hPi : ¬ (P i).Prefers true false := fun h => by
      have hle : (Finset.univ.filter fun j : Fin 3 => (Q j).Prefers true false).card ≤
          (Finset.univ.filter fun j : Fin 3 => (P j).Prefers true false).card :=
        hcard_le fun j hj => by
          rcases eq_or_ne j i with rfl | hji
          · exact h
          · rw [hPQ j hji]; exact hj
      omega
    have hQi : (Q i).Prefers true false := by
      by_contra h
      have hle : (Finset.univ.filter fun j : Fin 3 => (Q j).Prefers true false).card ≤
          (Finset.univ.filter fun j : Fin 3 => (P j).Prefers true false).card :=
        hcard_le fun j hj => by
          rcases eq_or_ne j i with rfl | hji
          · exact absurd hj h
          · rw [hPQ j hji]; exact hj
      omega
    exact ⟨(P i).prefers_of_not_prefers Bool.false_ne_true.symm hPi, hQi⟩
  · -- Symmetric case `boolMajority P = true` and `boolMajority Q = false`.
    have hcP : 2 ≤ (Finset.univ.filter fun j : Fin 3 => (P j).Prefers true false).card := by
      unfold boolMajority at hP
      exact of_decide_eq_true hP
    have hcQ : (Finset.univ.filter fun j : Fin 3 => (Q j).Prefers true false).card < 2 := by
      unfold boolMajority at hQ
      exact of_decide_eq_false hQ |> not_le.1
    have hQi : ¬ (Q i).Prefers true false := fun h => by
      have hle : (Finset.univ.filter fun j : Fin 3 => (P j).Prefers true false).card ≤
          (Finset.univ.filter fun j : Fin 3 => (Q j).Prefers true false).card :=
        hcard_le fun j hj => by
          rcases eq_or_ne j i with rfl | hji
          · exact h
          · rw [← hPQ j hji]; exact hj
      omega
    have hPi : (P i).Prefers true false := by
      by_contra h
      have hle : (Finset.univ.filter fun j : Fin 3 => (P j).Prefers true false).card ≤
          (Finset.univ.filter fun j : Fin 3 => (Q j).Prefers true false).card :=
        hcard_le fun j hj => by
          rcases eq_or_ne j i with rfl | hji
          · exact absurd hj h
          · rw [← hPQ j hji]; exact hj
      omega
    exact ⟨hPi, (Q i).prefers_of_not_prefers Bool.false_ne_true.symm hQi⟩
  · exact absurd (hP.trans hQ.symm) hne

open Classical in
theorem surjective_boolMajority : Function.Surjective boolMajority := by
  obtain ⟨r⟩ := Ranking.nonempty Bool
  intro b
  cases b
  · refine ⟨fun _ => r.toTop false, ?_⟩
    unfold boolMajority
    have hempty : (Finset.univ.filter fun i : Fin 3 =>
        ((r.toTop false).Prefers true false)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro _ _
      exact (r.toTop false).asymm (r.isTop_toTop false true Bool.false_ne_true.symm)
    rw [hempty, Finset.card_empty]
    decide
  · refine ⟨fun _ => r.toTop true, ?_⟩
    unfold boolMajority
    have huniv : (Finset.univ.filter fun i : Fin 3 =>
        ((r.toTop true).Prefers true false)) = Finset.univ := by
      rw [Finset.filter_true_of_mem]
      intro _ _
      exact r.isTop_toTop true false Bool.false_ne_true
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    decide

open Classical in
theorem not_isDictatorial_boolMajority : ¬ boolMajority.IsDictatorial := by
  rintro ⟨i, hi⟩
  obtain ⟨r⟩ := Ranking.nonempty Bool
  let rTrue := r.toTop true
  let rFalse := r.toTop false
  let P : Profile (Fin 3) Bool := fun j => if j = i then rTrue else rFalse
  have hcard : (Finset.univ.filter fun j : Fin 3 => (P j).Prefers true false).card = 1 := by
    have hset : (Finset.univ.filter fun j : Fin 3 => (P j).Prefers true false) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, P]
      rcases eq_or_ne j i with rfl | hj
      · simp only [↓reduceIte, iff_true]
        exact r.isTop_toTop true false Bool.false_ne_true
      · rw [ite_eq_right hj]
        exact iff_of_false (rFalse.asymm (r.isTop_toTop false true Bool.false_ne_true.symm)) hj
    rw [hset, Finset.card_singleton]
  have hP : boolMajority P = false := by
    unfold boolMajority
    rw [hcard]
    decide
  have hpref : (P i).Prefers false true := by
    have := hi P true (surjective_boolMajority true)
    rw [hP] at this
    exact this Bool.false_ne_true.symm
  have htop : (P i).Prefers true false := by
    simp only [P, ↓reduceIte]
    exact r.isTop_toTop true false Bool.false_ne_true
  exact (P i).asymm htop hpref

/-- Nonvacuity of Nisan's Lemmas 9.10–9.11: on two alternatives (`Bool`), 3-voter majority rule is
single-voter monotone, strategy-proof, onto, and non-dictatorial, and its `nisanSWF` is an
antisymmetric Pareto IIA social welfare function with no dictator (showing Arrow's `|A| ≥ 3`
hypothesis is what rules this out for three or more alternatives). -/
example :
    let hf := isSingleMonotone_iff_isStrategyProof.1 isSingleMonotone_boolMajority
    let F := boolMajority.nisanSWF hf surjective_boolMajority
    F.IsPareto ∧ F.IsIIA ∧ ¬ F.IsDictatorial ∧
      ∀ P a b, (F P).AtLeast a b → (F P).AtLeast b a → a = b := by
  intro hf F
  exact ⟨nisanSWF_isPareto hf surjective_boolMajority,
    nisanSWF_isIIA hf surjective_boolMajority,
    mt (nisanSWF_isDictatorial_iff hf surjective_boolMajority).1 not_isDictatorial_boolMajority,
    fun P _ _ => nisanSWF_antisymm hf surjective_boolMajority P⟩

/-- Anti-majority rule (`fun P => !(boolMajority P)`) fails single-voter monotonicity: switching one
voter on a unanimous `false` profile still chooses `true`, and switching a second voter flips the
outcome from `true` to `false` when that voter prefers `true` to `false`. -/
example : ¬ (SocialChoiceFunction.IsSingleMonotone fun P => !(boolMajority P)) := by
  classical
  intro hm
  obtain ⟨r⟩ := Ranking.nonempty Bool
  let rT := r.toTop true
  let rF := r.toTop false
  let P : Profile (Fin 3) Bool := ![rT, rF, rF]
  let Q : Profile (Fin 3) Bool := ![rT, rT, rF]
  have hPQ : ∀ j : Fin 3, j ≠ 1 → P j = Q j := by
    intro j hj
    fin_cases j
    · rfl
    · exact absurd rfl hj
    · rfl
  have hP : boolMajority P = false := by
    unfold boolMajority
    have hset : (Finset.univ.filter fun j : Fin 3 => (P j).Prefers true false) = {0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases j
      · simp only [P, Matrix.cons_val_zero, Fin.zero_eta, iff_true]
        exact r.isTop_toTop true false Bool.false_ne_true
      · simp only [P, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.mk_one,
          show (1 : Fin 3) ≠ 0 by decide, iff_false]
        exact rF.asymm (r.isTop_toTop false true Bool.false_ne_true.symm)
      · exact iff_of_false (rF.asymm (r.isTop_toTop false true Bool.false_ne_true.symm))
          (by decide)
    rw [hset, Finset.card_singleton]
    decide
  have hQ : boolMajority Q = true := by
    unfold boolMajority
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆
        Finset.univ.filter fun j : Fin 3 => (Q j).Prefers true false := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact r.isTop_toTop true false Bool.false_ne_true
      · exact r.isTop_toTop true false Bool.false_ne_true
    have hcard := Finset.card_le_card hsub
    have hpair : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    rw [hpair] at hcard
    exact decide_eq_true hcard
  have hne : (!(boolMajority P)) ≠ (!(boolMajority Q)) := by rw [hP, hQ]; decide
  have hstep := (hm (P := P) (Q := Q) 1 hPQ hne).2
  dsimp only at hstep
  rw [hP, hQ] at hstep
  exact rT.asymm (r.isTop_toTop true false Bool.false_ne_true) hstep

end NisanSWF

/-! ### 2. Restricted domains and `singleItemFeasible` VCG (`VCG`, `VickreyVCG`) -/

section DomainsBridge

/-- VCG run directly on `Vickrey.singleItemFeasible` (pulled back along `Subtype.val`) agrees with
`Vickrey.mechanism` on `![3, 5, 4]`: bidder `1` gets `1` and pays `4`, while `0` and `2` pay `0`. -/
example :
    let M := (Mechanism.vcg (Vickrey.vcgOutcome (ι := Fin 3))).toSingleParameter Subtype.val
    let b : Fin 3 → ℝ := ![3, 5, 4]
    M.allocation b 1 = 1 ∧ M.payment b 1 = 4 ∧ M.payment b 0 = 0 ∧ M.payment b 2 = 0 := by
  intro M b
  have hb : 0 ≤ b := fun i => by fin_cases i <;> norm_num [b]
  have hw : Vickrey.Wins b 1 := by
    intro j hj
    fin_cases j
    · norm_num [b]
    · exact absurd rfl hj
    · norm_num [b]
  rw [show M.allocation b = Vickrey.mechanism.allocation b from
        Vickrey.vcg_singleItemFeasible_allocation hb,
      show M.payment b = Vickrey.mechanism.payment b from
        Vickrey.vcg_singleItemFeasible_payment hb]
  refine ⟨Vickrey.allocation_eq_one_iff.2 hw, ?_, ?_, ?_⟩
  · change Vickrey.highestOtherBid b 1 * Vickrey.allocation b 1 = 4
    rw [Vickrey.allocation_eq_one_iff.2 hw, mul_one]
    refine le_antisymm (Vickrey.highestOtherBid_le_iff.2 ⟨by norm_num, fun j hj => ?_⟩) ?_
    · fin_cases j
      · norm_num [b]
      · exact absurd rfl hj
      · norm_num [b]
    · exact le_of_eq_of_le (by norm_num [b])
        (Vickrey.le_highestOtherBid (b := b) (i := 1) (j := 2) (by decide))
  · change Vickrey.highestOtherBid b 0 * Vickrey.allocation b 0 = 0
    rw [Vickrey.allocation_eq_zero_iff.2 fun h => absurd (h.unique hw) (by decide), mul_zero]
  · change Vickrey.highestOtherBid b 2 * Vickrey.allocation b 2 = 0
    rw [Vickrey.allocation_eq_zero_iff.2 fun h => absurd (h.unique hw) (by decide), mul_zero]

/-- Why `Mechanism.vcg_isIROn` requires nonnegative valuations on `V`: for the single-outcome rule
`fun _ => ()` on `Unit`, VCG is `IsIROn` on `{v | 0 ≤ v}` (`vcg_isIROn`), yet fails `IsIROn` on
`Set.univ` because a negative valuation `fun _ => -1` gets utility `-1 < 0`. -/
example :
    let f : (Unit → Unit → ℝ) → Unit := fun _ => ()
    (Mechanism.vcg f).IsIROn (fun _ => {v : Unit → ℝ | 0 ≤ v}) ∧
      ¬ (Mechanism.vcg f).IsIROn (fun _ => Set.univ) := by
  intro f
  have hwm : Mechanism.IsWelfareMaximizingOn f (fun _ => {v : Unit → ℝ | 0 ≤ v}) := by
    intro b _ ω
    cases ω
    exact le_rfl
  refine ⟨Mechanism.vcg_isIROn hwm fun _ _ hv => hv, fun hIR => ?_⟩
  have h := hIR () (fun _ _ => -1) (fun _ => Set.mem_univ _)
  have hpiv : Mechanism.clarkePivot (Ω := Unit) () (fun _ _ => (-1 : ℝ)) = 0 := by
    have hempty : (Finset.univ : Finset Unit).erase () = ∅ := by decide
    refine le_antisymm (Finset.sup'_le _ _ fun _ _ => ?_) ?_
    · rw [hempty, Finset.sum_empty]
    · have := Finset.le_sup' (fun ω : Unit => ∑ j ∈ (Finset.univ : Finset Unit).erase (), (-1 : ℝ))
        (Finset.mem_univ ())
      rwa [hempty, Finset.sum_empty] at this
  have hpay : (Mechanism.vcg f).payment (fun _ _ => (-1 : ℝ)) () = 0 := by
    change Mechanism.clarkePivot () _ - ∑ j ∈ (Finset.univ : Finset Unit).erase (), (-1 : ℝ) = 0
    have hempty : (Finset.univ : Finset Unit).erase () = ∅ := by decide
    rw [hpiv, hempty, Finset.sum_empty, sub_zero]
  simp only [Cslib.GameTheory.Mechanism.utility, f, hpay, sub_zero] at h
  norm_num at h

end DomainsBridge

/-! ### 3. Randomized mechanisms (`Randomized`) -/

section RandomizedChecks

/-- Concrete evaluation of `coinFlipMechanism`: for `v = (10, 4)`, expected utility is `6` at every
reported profile (hence `IsTruthfulInExpectation`), whereas on `coinFlipBranch true` misreporting
`(0, 5)` increases ex-post utility from `8` to `10`. -/
example :
    let v : Bool → ℝ := fun c => if c then 10 else 4
    let misreport : Unit → Bool → ℝ := fun _ c => if c then 0 else 5
    RandomizedMechanism.coinFlipMechanism.expectedUtility () v misreport = 6 ∧
      RandomizedMechanism.coinFlipMechanism.expectedUtility () v (fun _ => v) = 6 ∧
      (RandomizedMechanism.coinFlipBranch true).utility () v (fun _ => v) = 8 ∧
      (RandomizedMechanism.coinFlipBranch true).utility () v misreport = 10 := by
  intro v misreport
  rw [RandomizedMechanism.coinFlipMechanism_expectedUtility,
    RandomizedMechanism.coinFlipMechanism_expectedUtility]
  simp only [Cslib.GameTheory.Mechanism.utility, RandomizedMechanism.coinFlipBranch_outcome,
    RandomizedMechanism.coinFlipBranch_payment, v, misreport]
  norm_num

/-- Constant outcome mechanism with zero payment on `Bool` for testing randomized mixtures. -/
noncomputable def constZeroMech (c : Bool) : Mechanism (Fin 2) Bool where
  outcome _ := c
  payment _ _ := 0

theorem constZeroMech_injective : Function.Injective constZeroMech := by
  intro c₁ c₂ h
  exact congrArg (fun M => M.outcome 0) h

/-- Nonvacuity of `IsUniversallyDSICOn.isTruthfulInExpectationOn_of_support_finite` on a genuine
2-branch mixture (not a point mass): tossing a fair coin between two constant zero-payment
mechanisms (`true` vs `false`) has support of size `2`, is universally DSIC, and is therefore
truthful in expectation. -/
example :
    let R : RandomizedMechanism (Fin 2) Bool :=
      ⟨(Cslib.Probability.PMF.uniformOfFintype Bool).map constZeroMech⟩
    constZeroMech true ≠ constZeroMech false ∧
      R.IsUniversallyDSIC ∧ R.IsTruthfulInExpectation := by
  intro R
  have hne : constZeroMech true ≠ constZeroMech false :=
    fun h => Bool.noConfusion (constZeroMech_injective h)
  have hsupp : R.dist.support = {constZeroMech true, constZeroMech false} := by
    ext M
    simp only [R, PMF.support_map, Set.mem_image,
      Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and, Bool.exists_bool,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hU : R.IsUniversallyDSIC := by
    intro M hM i b v _ _
    rw [hsupp, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl <;>
      simp only [Cslib.GameTheory.Mechanism.utility, constZeroMech, le_rfl]
  have hfin : R.dist.support.Finite := by
    rw [hsupp]
    exact (Set.finite_singleton _).insert _
  exact ⟨hne, hU, hU.isTruthfulInExpectationOn_of_support_finite hfin⟩

/-- Geometric `PMF` on `ℕ` assigning probability `2^{-(n + 1)}` to each `n : ℕ`. -/
noncomputable def geomHalfPMF : PMF ℕ :=
  ⟨fun n => (2 : ENNReal)⁻¹ ^ (n + 1), by
    rw [CompleteLattice.summable.hasSum_iff]
    have h : (fun n : ℕ => (2 : ENNReal)⁻¹ ^ (n + 1)) =
        fun n : ℕ => (2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ ^ n := funext fun n => pow_succ' _ n
    have hne : (2 : ENNReal)⁻¹ ≠ ⊤ := by simp
    rw [h, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      show (1 : ENNReal) - (2 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ by
        rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right hne],
      ENNReal.mul_inv_cancel (by simp) hne]⟩

open Classical in
/-- Branch `n` of a countably supported randomized mechanism on normalized single-item valuations
(`Ω = Bool`): reporting `b () true = 0` yields outcome `false` and payment `0`, while any nonzero
bid `b () true ≠ 0` yields outcome `true` and pays out `+2^n` (`payment = -2^n`). -/
noncomputable def stPetersburgBranch (n : ℕ) : Mechanism Unit Bool where
  outcome b := if b () true = 0 then false else true
  payment b _ := if b () true = 0 then 0 else -(2 : ℝ) ^ n

theorem stPetersburgBranch_injective : Function.Injective stPetersburgBranch := by
  intro n₁ n₂ h
  have hpay := congrArg (fun M : Mechanism Unit Bool => M.payment (fun _ _ => 1) ()) h
  simp only [stPetersburgBranch, one_ne_zero, ↓reduceIte, neg_inj] at hpay
  exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hpay

/-- Boundary witness for the `HasSummableUtilityOn` guard in `IsTruthfulInExpectationOn`:
mixing `stPetersburgBranch n` with probability `2^{-(n + 1)}` gives a mechanism on normalized
nonnegative single-item valuations `V () = {v | v false = 0 ∧ 0 ≤ v true}` where:
1. at `v₀ = 0`, truthful reporting is strictly dominated by misreporting `v₁ = (0, 1)` in every
   realization in `R.dist.support` (`0 < 2 ^ n`);
2. the raw real `tsum` collapses the divergent misreport series to `0`, so the unguarded inequality
   `R.expectedUtility i v b ≤ R.expectedUtility i v (Function.update b i v)` holds everywhere on `V`
   via `0 ≤ 0`;
3. `IsTruthfulInExpectationOn V` (and hence `IsTruthfulInExpectation`) rejects `R`. -/
example :
    let R : RandomizedMechanism Unit Bool := ⟨geomHalfPMF.map stPetersburgBranch⟩
    let V : Unit → Set (Bool → ℝ) := fun _ => {v | v false = 0 ∧ 0 ≤ v true}
    let v₀ : Bool → ℝ := fun _ => 0
    let v₁ : Bool → ℝ := fun c => if c then 1 else 0
    (∀ M ∈ R.dist.support, M.utility () v₀ (fun _ => v₀) < M.utility () v₀ (fun _ => v₁)) ∧
      R.expectedUtility () v₀ (fun _ => v₀) = 0 ∧
      R.expectedUtility () v₀ (fun _ => v₁) = 0 ∧
      (∀ (i : Unit) (b : Unit → Bool → ℝ) (v : Bool → ℝ), (∀ j, b j ∈ V j) → v ∈ V i →
        R.expectedUtility i v b ≤ R.expectedUtility i v (Function.update b i v)) ∧
      ¬ R.IsTruthfulInExpectationOn V ∧
      ¬ R.IsTruthfulInExpectation := by
  classical
  intro R V v₀ v₁
  have hprob (n : ℕ) : (R.dist (stPetersburgBranch n)).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [show R.dist (stPetersburgBranch n) = geomHalfPMF n from
      Cslib.Probability.PMF.map_apply_of_injective geomHalfPMF stPetersburgBranch_injective n]
    change ((2 : ENNReal)⁻¹ ^ (n + 1)).toReal = (1 / 2 : ℝ) ^ (n + 1)
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hnsum : ∀ (v : Bool → ℝ) (b : Unit → Bool → ℝ), 0 ≤ v true → b () true ≠ 0 →
      ¬ R.SummableUtility () v b := by
    intro v b hv hb hsum
    have hnat : Summable fun n : ℕ =>
        (R.dist (stPetersburgBranch n)).toReal * (stPetersburgBranch n).utility () v b :=
      hsum.comp_injective stPetersburgBranch_injective
    have hle : ∀ n : ℕ, (1 / 2 : ℝ) ≤
        (R.dist (stPetersburgBranch n)).toReal * (stPetersburgBranch n).utility () v b := by
      intro n
      rw [hprob n]
      simp only [Cslib.GameTheory.Mechanism.utility, stPetersburgBranch, ite_eq_right hb,
        sub_neg_eq_add]
      have hpow : (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n = 1 / 2 := by
        rw [pow_succ', mul_assoc, ← mul_pow]
        norm_num
      have hterm : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * v true := mul_nonneg (by positivity) hv
      linarith [mul_add ((1 / 2 : ℝ) ^ (n + 1)) (v true) ((2 : ℝ) ^ n)]
    have hconst : Summable (fun _ : ℕ => (1 / 2 : ℝ)) :=
      hnat.of_nonneg_of_le (fun _ => by norm_num) hle
    have hzero : (1 / 2 : ℝ) = 0 := (summable_const_iff _).1 hconst
    norm_num at hzero
  have hexp_zero : ∀ (v : Bool → ℝ) (b : Unit → Bool → ℝ), v ∈ V () →
      R.expectedUtility () v b = 0 := by
    intro v b hv
    rw [RandomizedMechanism.expectedUtility_def]
    by_cases hb : b () true = 0
    · have hzero : (fun M : Mechanism Unit Bool => (R.dist M).toReal * M.utility () v b) =
          fun _ => 0 := by
        funext M
        by_cases hM : M ∈ R.dist.support
        · obtain ⟨n, _, rfl⟩ := (PMF.mem_support_map_iff stPetersburgBranch geomHalfPMF M).1 hM
          simp only [Cslib.GameTheory.Mechanism.utility, stPetersburgBranch, hb, ↓reduceIte,
            hv.1, sub_zero, mul_zero]
        · rw [PMF.mem_support_iff, not_not] at hM
          simp only [hM, ENNReal.toReal_zero, zero_mul]
      rw [hzero, tsum_zero]
    · exact tsum_eq_zero_of_not_summable (hnsum v b hv.2 hb)
  have hv0_mem : v₀ ∈ V () := ⟨rfl, le_rfl⟩
  have hv1_mem : v₁ ∈ V () := ⟨rfl, by norm_num [v₁]⟩
  have hnot_on : ¬ R.IsTruthfulInExpectationOn V := fun hT =>
    hnsum v₀ (fun _ => v₁) le_rfl (by norm_num [v₁])
      (hT.1 () (fun _ => v₁) v₀ (fun _ => hv1_mem) hv0_mem)
  refine ⟨fun M hM => ?_, hexp_zero v₀ (fun _ => v₀) hv0_mem,
    hexp_zero v₀ (fun _ => v₁) hv0_mem, fun i b v _ hv => ?_, hnot_on,
    fun hT => hnot_on (hT.mono fun _ _ _ => Set.mem_univ _)⟩
  · obtain ⟨n, _, rfl⟩ := (PMF.mem_support_map_iff stPetersburgBranch geomHalfPMF M).1 hM
    simp only [Cslib.GameTheory.Mechanism.utility, stPetersburgBranch, v₀, v₁, ↓reduceIte,
      one_ne_zero, sub_zero, zero_sub, neg_neg]
    positivity
  · cases i
    rw [hexp_zero v b hv, hexp_zero v (Function.update b () v) hv]

end RandomizedChecks

/-! ### 4. Incomplete-information games and Revelation Principles (`Indirect`) -/

section RevelationChecks

/-- A 2-player incomplete-information game with types `Bool` and actions `Fin 3` separating
`IsExPostNash` from `IsDominantStrategyEquilibrium` and illustrating **Proposition 9.23**:
action `2` is never played under `s i b = if b then 1 else 0`, so `s` is ex-post Nash; yet if the
opponent played `2`, only `2` would pay `1 > 0`, so `s` is **not** dominant until the action spaces
are restricted to `Set.range (s i) = {0, 1}` via `restrictRange`. -/
def spoilerGame : IncompleteInfoGame (Fin 2) (fun _ => Bool) (fun _ => Fin 3) where
  utility i ti x :=
    if x (1 - i) = 2 then (if x i = 2 then 1 else 0)
    else if x i = (if ti then 1 else 0) then 2 else 0

/-- Truth-revealing encoding of `Bool` into `Fin 3`, omitting action `2` from its range. -/
def boolToFin3 (b : Bool) : Fin 3 := if b then 1 else 0

example :
    spoilerGame.IsExPostNash (fun _ => boolToFin3) ∧
      ¬ spoilerGame.IsDominantStrategyEquilibrium (fun _ => boolToFin3) ∧
      (spoilerGame.restrictRange (fun _ => boolToFin3)).IsDominantStrategyEquilibrium
        (fun _ t => ⟨boolToFin3 t, ⟨t, rfl⟩⟩) := by
  have hEx : spoilerGame.IsExPostNash (fun _ => boolToFin3) := by
    intro i t xi'
    have hopp : boolToFin3 (t (1 - i)) ≠ 2 := by
      cases t (1 - i) <;> decide
    have hne_i : 1 - i ≠ i := by fin_cases i <;> decide
    simp only [spoilerGame, Function.update_self, Function.update_of_ne hne_i]
    rw [ite_eq_right hopp, ite_eq_right hopp]
    simp only [boolToFin3]
    split_ifs <;> norm_num
  have hNotDom : ¬ spoilerGame.IsDominantStrategyEquilibrium (fun _ => boolToFin3) := by
    intro hDom
    have h := hDom 0 false (fun _ => 2)
    simp only [spoilerGame, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) - 0 ≠ 0), boolToFin3] at h
    norm_num at h
  exact ⟨hEx, hNotDom, hEx.isDominantStrategyEquilibrium_restrictRange⟩

/-- **Dominant-Strategy Revelation Principle (Proposition 9.25)** on a scaled-signal single-item
auction: each bidder `i : Fin 2` submits a signal `xᵢ : ℝ` interpreted as twice its valuation, and
the highest-signal bidder wins and pays half the opponent's signal. Doubling one's true value
(`s i v = 2 * v`) is a dominant-strategy equilibrium, whereas unscaled reporting (`id`) is not;
`revelation s` turns this indirect mechanism into a truthful direct mechanism charging exact
second-price payments. -/
noncomputable def doubledSignalAuction : IndirectMechanism (Fin 2) (fun _ => ℝ) (Fin 2) where
  outcome x := if x 1 ≤ x 0 then 0 else 1
  payment x i := if (if x 1 ≤ x 0 then (0 : Fin 2) else 1) = i then x (1 - i) / 2 else 0

/-- Two-bidder single-item valuation: value `v` if `winner = i`, and `0` otherwise. -/
def twoBidderSingleItemVal (i : Fin 2) (v : ℝ) (winner : Fin 2) : ℝ :=
  if winner = i then v else 0

theorem doubledSignalAuction_equilibrium :
    (doubledSignalAuction.toIncompleteInfoGame twoBidderSingleItemVal).IsDominantStrategyEquilibrium
      (fun _ v => 2 * v) := by
  intro i v x
  dsimp only at x
  fin_cases i
  · have h10 : (1 : Fin 2) - 0 = 1 := by decide
    simp only [Fin.zero_eta, IndirectMechanism.toIncompleteInfoGame_utility, doubledSignalAuction,
      twoBidderSingleItemVal, h10, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    by_cases h1 : x 1 ≤ x 0 <;> by_cases h2 : x 1 ≤ 2 * v <;>
      simp only [h1, h2, ↓reduceIte, Fin.reduceEq] <;> linarith
  · have h11 : (1 : Fin 2) - 1 = 0 := by decide
    simp only [Fin.mk_one, IndirectMechanism.toIncompleteInfoGame_utility, doubledSignalAuction,
      twoBidderSingleItemVal, h11, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    by_cases h1 : x 1 ≤ x 0 <;> by_cases h2 : 2 * v ≤ x 0 <;>
      simp only [h1, h2, ↓reduceIte, Fin.reduceEq] <;> linarith

example :
    let s : Fin 2 → ℝ → ℝ := fun _ v => 2 * v
    let D := doubledSignalAuction.revelation s
    ¬ (doubledSignalAuction.toIncompleteInfoGame twoBidderSingleItemVal).IsExPostNash
        (fun _ => id) ∧
      D.IsTruthful twoBidderSingleItemVal ∧
      D.outcome ![3, 5] = 1 ∧ D.payment ![3, 5] 1 = 3 ∧ D.payment ![3, 5] 0 = 0 := by
  intro s D
  have hNotId : ¬ (doubledSignalAuction.toIncompleteInfoGame twoBidderSingleItemVal).IsExPostNash
      (fun _ => id) := by
    intro hEx
    -- At `t = ![4, 5]`, if player `0` plays `4` (`id`) and `1` plays `5`, player `1` wins (`5 > 4`)
    -- and pays `4 / 2 = 2` (so player `0` gets `0`), whereas if player `0` bids `6`, player `0`
    -- wins at price `5 / 2 = 2.5` for utility `4 - 2.5 = 1.5 > 0`!
    have h := hEx 0 ![4, 5] 6
    simp only [IndirectMechanism.toIncompleteInfoGame_utility, doubledSignalAuction,
      twoBidderSingleItemVal, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), id_eq] at h
    norm_num at h
  refine ⟨hNotId, doubledSignalAuction.revelation_isTruthful doubledSignalAuction_equilibrium,
    ?_, ?_, ?_⟩
  · simp only [D, IndirectMechanism.revelation_outcome, doubledSignalAuction, s]
    norm_num
  · simp only [D, IndirectMechanism.revelation_payment, doubledSignalAuction, s]
    norm_num
  · simp only [D, IndirectMechanism.revelation_payment, doubledSignalAuction, s]
    norm_num

/-- **Two-equilibrium witness for Proposition 9.25 and Corollary 9.26**: on `ι = Unit`,
`T = fun _ => Unit`, `X = fun _ => Bool`, `Ω = Bool`, with valuation `1` for `true` and `0` for
`false`, mechanism `M` outputting `x ()` and charging `1` iff `x () = true` gives player `()`
constant utility `0`. Both `s₁ := fun _ _ => true` (the unique equilibrium implementing
`f := fun _ => true`, with payment `1`) and `s₂ := fun _ _ => false` (implementing
`fun _ => false ≠ f`, with payment `0`) are dominant-strategy and ex-post Nash equilibria.
Unpacking both `exists_truthful_of_implementsInDominantStrategies` and
`exists_truthful_of_implementsInExPostNash` pins `s = s₁` and `D.payment t () = 1`, while the
non-implementing equilibrium `s₂` fails `∀ t, M.outcome (fun j => s₂ j (t j)) = f t`. -/
example :
    let val : ∀ _ : Unit, Unit → Bool → ℝ := fun _ _ ω => if ω then 1 else 0
    let M : IndirectMechanism Unit (fun _ => Bool) Bool :=
      { outcome := fun x => x ()
        payment := fun x _ => if x () then 1 else 0 }
    let f : (Unit → Unit) → Bool := fun _ => true
    let s₁ : ∀ _ : Unit, Unit → Bool := fun _ _ => true
    let s₂ : ∀ _ : Unit, Unit → Bool := fun _ _ => false
    M.ImplementsInDominantStrategies val f ∧
      M.ImplementsInExPostNash val f ∧
      (∃ s : ∀ _ : Unit, Unit → Bool, s = s₁ ∧
        ∃ D : IndirectMechanism Unit (fun _ => Unit) Bool,
          D.IsTruthful val ∧ D.outcome = f ∧ ∀ t, D.payment t () = 1) ∧
      (∃ s : ∀ _ : Unit, Unit → Bool, s = s₁ ∧
        ∃ D : IndirectMechanism Unit (fun _ => Unit) Bool,
          D.IsTruthful val ∧ D.outcome = f ∧ ∀ t, D.payment t () = 1) ∧
      (M.toIncompleteInfoGame val).IsDominantStrategyEquilibrium s₂ ∧
      (M.toIncompleteInfoGame val).IsExPostNash s₂ ∧
      (∀ t : Unit → Unit, M.payment (fun j => s₂ j (t j)) () = 0) ∧
      ¬ (∀ t : Unit → Unit, M.outcome (fun j => s₂ j (t j)) = f t) := by
  intro val M f s₁ s₂
  have hutil : ∀ (i : Unit) (ti : Unit) (x : Unit → Bool),
      (M.toIncompleteInfoGame val).utility i ti x = 0 := fun _ _ x => by
    simp only [IndirectMechanism.toIncompleteInfoGame_utility, M, val, sub_self]
  have hdom₁ : (M.toIncompleteInfoGame val).IsDominantStrategyEquilibrium s₁ := fun i ti x => by
    rw [hutil, hutil]
  have hdom₂ : (M.toIncompleteInfoGame val).IsDominantStrategyEquilibrium s₂ := fun i ti x => by
    rw [hutil, hutil]
  have hImplDom : M.ImplementsInDominantStrategies val f := ⟨s₁, hdom₁, fun _ => rfl⟩
  have hImplEx : M.ImplementsInExPostNash val f := ⟨s₁, hdom₁.isExPostNash, fun _ => rfl⟩
  have hpin : ∀ s : ∀ _ : Unit, Unit → Bool,
      (∀ t, M.outcome (fun j => s j (t j)) = f t) → s = s₁ := fun s hs => by
    funext i u
    cases i
    cases u
    exact hs (fun _ => ())
  obtain ⟨sD, _, hsD_out, DD, hDD_tr, hDD_out, hDD_pay⟩ :=
    M.exists_truthful_of_implementsInDominantStrategies hImplDom
  obtain ⟨sE, _, hsE_out, DE, hDE_tr, hDE_out, hDE_pay⟩ :=
    M.exists_truthful_of_implementsInExPostNash hImplEx
  have hsD_eq : sD = s₁ := hpin sD hsD_out
  have hsE_eq : sE = s₁ := hpin sE hsE_out
  have hDD_pay1 : ∀ t, DD.payment t () = 1 := fun t => by
    rw [hDD_pay t, hsD_eq]
    simp only [M, s₁, ↓reduceIte]
  have hDE_pay1 : ∀ t, DE.payment t () = 1 := fun t => by
    rw [hDE_pay t, hsE_eq]
    simp only [M, s₁, ↓reduceIte]
  have hnot_s₂ : ¬ (∀ t, M.outcome (fun j => s₂ j (t j)) = f t) := fun h => by
    have h0 := h (fun _ => ())
    simp only [M, s₂, f, Bool.false_eq_true] at h0
  exact ⟨hImplDom, hImplEx, ⟨sD, hsD_eq, DD, hDD_tr, hDD_out, hDD_pay1⟩,
    ⟨sE, hsE_eq, DE, hDE_tr, hDE_out, hDE_pay1⟩, hdom₂, hdom₂.isExPostNash, fun _ => rfl, hnot_s₂⟩

/-- **Bayesian Revelation Principle (Proposition 9.44)** on a discrete `BayesianMechanism` built
from `PMF` priors: one buyer (`Unit`) has valuation `4` (`true`) or `0` (`false`) under a uniform
prior on `Bool`, and submits an inverted bit `x : Bool` where `false` buys the item at posted price
`1` and `true` declines (`0`). Playing `s _ b := !b` is a Bayes–Nash equilibrium (while `id` is
not), and `M.revelation s` is truthful in the Bayesian sense with identical interim payments. -/
noncomputable def invertedPostedPrice :
    BayesianMechanism Unit (fun _ => Bool) (fun _ => Bool) Bool where
  outcome x := !(x ())
  payment x _ := if !(x ()) then 1 else 0
  prior _ := (Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure
  valuation _ t ω := if t && ω then 4 else 0

instance (i : Unit) : MeasureTheory.IsProbabilityMeasure (invertedPostedPrice.prior i) := by
  dsimp only [invertedPostedPrice]
  infer_instance

example :
    let s : Unit → Bool → Bool := fun _ b => !b
    let f : (Unit → Bool) → Bool := fun t => t ()
    invertedPostedPrice.toBayesianGame.InterimOptimal s ∧
      ¬ invertedPostedPrice.toBayesianGame.InterimOptimal (fun _ => id) ∧
      invertedPostedPrice.ImplementsInBayesNash f ∧
      (invertedPostedPrice.revelation s).IsTruthful ∧
      (∃ D : BayesianMechanism Unit (fun _ => Bool) (fun _ => Bool) Bool,
        D.IsTruthful ∧
        D.outcome = f ∧
        MeasureTheory.Integrable (fun t => D.payment t ()) (MeasureTheory.Measure.pi D.prior) ∧
        ∫ t, D.payment t () ∂MeasureTheory.Measure.pi D.prior =
          ∫ t, invertedPostedPrice.payment (fun j => s j (t j)) ()
            ∂MeasureTheory.Measure.pi invertedPostedPrice.prior) ∧
      (∃ D : BayesianMechanism Unit (fun _ => Bool) (fun _ => Bool) Bool,
        D.IsTruthful ∧
        D.HasIntegrableInterimPayment (fun _ => id) ∧
        D.prior = invertedPostedPrice.prior ∧
        D.valuation = invertedPostedPrice.valuation ∧
        D.outcome = f ∧
        (∀ t, D.payment t = invertedPostedPrice.payment (fun j => s j (t j))) ∧
        ∀ i ti, D.interimPayment (fun _ => id) i ti =
          invertedPostedPrice.interimPayment s i (s i ti)) ∧
      (invertedPostedPrice.revelation s).interimPayment (fun _ => id) () true =
        invertedPostedPrice.interimPayment s () false ∧
      ∫ t, (invertedPostedPrice.revelation s).payment t ()
          ∂MeasureTheory.Measure.pi (invertedPostedPrice.revelation s).prior =
        ∫ ti, invertedPostedPrice.interimPayment s () (s () ti)
          ∂invertedPostedPrice.prior () := by
  intro s f
  have hutil : ∀ (σ : Unit → Bool → Bool) (ti xi : Bool),
      invertedPostedPrice.toBayesianGame.interimUtility σ () ti xi =
        (if ti && !xi then 4 else 0) - (if !xi then 1 else 0) := by
    intro σ ti xi
    rw [BayesianMechanism.interimUtility_eq_sub_interimPayment .of_finite .of_finite,
      BayesianMechanism.interimPayment_def]
    simp only [invertedPostedPrice, Function.update_self, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul]
  have hBN : invertedPostedPrice.toBayesianGame.InterimOptimal s := by
    rw [BayesianGame.interimOptimal_iff]
    intro i ti xi'
    cases i
    rw [hutil, hutil]
    cases ti <;> cases xi' <;> simp only [s] <;> norm_num
  have hNotId : ¬ invertedPostedPrice.toBayesianGame.InterimOptimal (fun _ => id) := by
    rw [BayesianGame.interimOptimal_iff]
    intro h
    have := h () true false
    rw [hutil, hutil] at this
    norm_num [id_eq] at this
  have hout : ∀ t : Unit → Bool,
      invertedPostedPrice.outcome (fun j => s j (t j)) = f t := fun t => by
    simp only [invertedPostedPrice, s, f, Bool.not_not]
  have hImpl : invertedPostedPrice.ImplementsInBayesNash f :=
    ⟨s, fun _ _ _ _ => .of_finite, hBN, hout⟩
  obtain ⟨s', _, _, hMout, D, hDtr, _, _, hDout, _, _, hDex⟩ :=
    BayesianMechanism.exists_truthful_of_implementsInBayesNash hImpl
  have hs_eq : s' = s := by
    funext i b
    cases i
    have hb := hMout (fun _ => b)
    dsimp only [invertedPostedPrice, f, s] at hb ⊢
    exact (Bool.not_not (s' () b)).symm.trans (congrArg Bool.not hb)
  subst hs_eq
  obtain ⟨hDint_ex, hDeq_ex⟩ := hDex () .of_finite
  have hRevTr : (invertedPostedPrice.revelation s).IsTruthful :=
    BayesianMechanism.revelation_isTruthful
      ⟨fun _ => inferInstance, fun _ => Filter.Eventually.of_forall fun _ => trivial,
        fun _ _ _ _ => .of_finite, hBN⟩
  exact ⟨hBN, hNotId, hImpl, hRevTr, ⟨D, hDtr, hDout, hDint_ex, hDeq_ex⟩,
    BayesianMechanism.exists_truthful_hasIntegrableInterimPayment
      (fun _ _ _ _ => .of_finite) (fun _ _ => .of_finite) hBN hout,
    BayesianMechanism.revelation_interimPayment_eq invertedPostedPrice s () true,
    (BayesianMechanism.revelation_integral_payment_eq (M := invertedPostedPrice) (s := s) ()
      .of_finite).2.2⟩

/-- Any function on a measurable space with measurable singletons is integrable against a finite
measure supported almost everywhere on a finite set. -/
theorem integrable_of_ae_mem_finite {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure ν] {S : Set α} (hfin : S.Finite)
    (hae : ∀ᵐ x ∂ν, x ∈ S) (f : α → ℝ) : MeasureTheory.Integrable f ν := by
  have hres : ν.restrict S = ν := MeasureTheory.Measure.restrict_eq_self_of_ae_mem hae
  rw [← hres]
  change MeasureTheory.IntegrableOn f S ν
  have hI : ∀ s : Finset α, MeasureTheory.IntegrableOn f (s : Set α) ν := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.coe_empty, MeasureTheory.integrableOn_empty]
    | cons a s ha ih =>
      rw [Finset.coe_cons]
      have h1 : MeasureTheory.IntegrableOn f {a} ν := by
        refine (MeasureTheory.integrable_const (f a)).congr ?_
        filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_singleton a)] with x hx
        rw [Set.mem_singleton_iff.1 hx]
      exact h1.union ih
  simpa only [Set.Finite.coe_toFinset] using hI hfin.toFinset

/-- **2-player Bayesian client check** exercising `BayesianGame.ofPMF`,
`BayesianMechanism.exists_truthful_of_implementsInBayesNash`,
`BayesianMechanism.revelation_integral_payment_eq`,
`SingleParameter.Mechanism.interimOptimal_iff_toBayesianGame`,
`IndirectMechanism.revelation_hasIntegrableUtilityOn`, and
`IndirectMechanism.revelation_isBICOn` with independent uniform priors on `{1, 2} ⊆ [0,
2]`:
1. `BayesianGame.ofPMF` and `BayesianMechanism.exists_truthful_of_implementsInBayesNash` turn
   `doubledSignalAuction` into a 2-player Bayesian implementation of highest-value allocation via
   `fun _ v => 2 * v`, yielding a truthful direct `BayesianMechanism` with probability priors and
   integrable interim utilities and payments.
2. `SingleParameter.Mechanism.interimOptimal_iff_toBayesianGame` transfers 2-player Vickrey DSIC
   (with integrability only required on `0 ≤ z`) to `Vickrey.mechanism.InterimOptimal μ (fun _ => 2)
   (fun _ v => v)` and `(Vickrey.mechanism.toBayesianGame μ).InterimOptimalOn`, while refuting
   `InterimOptimal` for constant zero bidding `fun _ _ => 0` via the 2-player interim utility.
3. `IndirectMechanism.revelation_hasIntegrableUtilityOn` and
   `IndirectMechanism.revelation_isBICOn` produce a Bayesian incentive-compatible direct
   `Mechanism (Fin 2) (Fin 2)` with integrable interim utilities under probability priors `μVal` on
   the 2-point single-item domains `V i`. -/
example :
    let d : Fin 2 → PMF ℝ :=
      fun _ => (Cslib.Probability.PMF.uniformOfFintype Bool).map fun c => if c then 2 else 1
    let μ : Fin 2 → MeasureTheory.Measure ℝ := fun i => (d i).toMeasure
    let G := doubledSignalAuction.toIncompleteInfoGame twoBidderSingleItemVal
    let B := BayesianGame.ofPMF G d
    let M2 : BayesianMechanism (Fin 2) (fun _ => ℝ) (fun _ => ℝ) (Fin 2) :=
      { toIndirectMechanism := doubledSignalAuction
        prior := μ
        valuation := twoBidderSingleItemVal }
    let f2 : (Fin 2 → ℝ) → Fin 2 := fun t => if t 1 ≤ t 0 then 0 else 1
    let V : Fin 2 → Set (Fin 2 → ℝ) :=
      fun i => {twoBidderSingleItemVal i 1, twoBidderSingleItemVal i 2}
    let dVal : Fin 2 → PMF (Fin 2 → ℝ) :=
      fun i => (Cslib.Probability.PMF.uniformOfFintype Bool).map
        fun c => twoBidderSingleItemVal i (if c then 2 else 1)
    let μVal : Fin 2 → MeasureTheory.Measure (Fin 2 → ℝ) := fun i => (dVal i).toMeasure
    let sVal : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i v => 2 * v i
    B.InterimOptimal (fun _ v => 2 * v) ∧
      M2.ImplementsInBayesNash f2 ∧
      (∃ s : Fin 2 → ℝ → ℝ,
        M2.toBayesianGame.HasIntegrableUtility s ∧
        M2.toBayesianGame.InterimOptimal s ∧
        (∀ t, M2.outcome (fun j => s j (t j)) = f2 t) ∧
        ∃ D : BayesianMechanism (Fin 2) (fun _ => ℝ) (fun _ => ℝ) (Fin 2),
          D.IsTruthful ∧
          D.prior = M2.prior ∧ D.valuation = M2.valuation ∧ D.outcome = f2 ∧
          (∀ t, D.payment t = M2.payment (fun j => s j (t j))) ∧
          (∀ i ti, D.interimPayment (fun _ => id) i ti = M2.interimPayment s i (s i ti)) ∧
          ∀ i, MeasureTheory.Integrable (fun t => M2.payment (fun j => s j (t j)) i)
              (MeasureTheory.Measure.pi M2.prior) →
            MeasureTheory.Integrable (fun t => D.payment t i)
              (MeasureTheory.Measure.pi D.prior) ∧
            ∫ t, D.payment t i ∂MeasureTheory.Measure.pi D.prior =
              ∫ t, M2.payment (fun j => s j (t j)) i ∂MeasureTheory.Measure.pi M2.prior) ∧
      (∃ D : BayesianMechanism (Fin 2) (fun _ => ℝ) (fun _ => ℝ) (Fin 2),
        D.IsTruthful ∧
        D.HasIntegrableInterimPayment (fun _ => id) ∧
        D.prior = M2.prior ∧ D.valuation = M2.valuation ∧ D.outcome = f2 ∧
        (∀ t, D.payment t = M2.payment (fun j => 2 * t j)) ∧
        ∀ i ti, D.interimPayment (fun _ => id) i ti =
          M2.interimPayment (fun _ v => 2 * v) i (2 * ti)) ∧
      ∫ t, (M2.revelation (fun _ v => 2 * v)).payment t 1
          ∂MeasureTheory.Measure.pi (M2.revelation (fun _ v => 2 * v)).prior =
        ∫ ti, M2.interimPayment (fun _ v => 2 * v) 1 (2 * ti) ∂M2.prior 1 ∧
      Vickrey.mechanism.InterimOptimal μ (fun _ => 2) (fun _ v => v) ∧
      (Vickrey.mechanism.toBayesianGame μ).InterimOptimalOn (fun _ => Set.Icc 0 2)
        (fun _ v => ⟨max 0 v, Set.mem_Ici.2 (le_max_left 0 v)⟩) ∧
      ¬ Vickrey.mechanism.InterimOptimal μ (fun _ => 2) (fun _ _ => 0) ∧
      (∀ i, MeasureTheory.IsProbabilityMeasure (μVal i)) ∧
      Mechanism.HasIntegrableUtilityOn (doubledSignalAuction.revelation sVal) μVal V ∧
      Mechanism.IsBICOn (doubledSignalAuction.revelation sVal) μVal V ∧
      (doubledSignalAuction.revelation sVal).payment
        ![twoBidderSingleItemVal 0 1, twoBidderSingleItemVal 1 2] 1 = 1 := by
  intro d μ G B M2 f2 V dVal μVal sVal
  have hM2_prob : ∀ i : Fin 2, MeasureTheory.IsProbabilityMeasure (M2.prior i) := fun i => by
    dsimp only [M2, μ]
    infer_instance
  have hVal_prob : ∀ i : Fin 2, MeasureTheory.IsProbabilityMeasure (μVal i) := fun i => by
    dsimp only [μVal]
    infer_instance
  have hd_supp : ∀ j : Fin 2, (d j).support = ({1, 2} : Set ℝ) := fun j => by
    ext x
    simp only [d, PMF.support_map, Set.mem_image,
      Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and, Bool.exists_bool,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hμ_ae : ∀ j : Fin 2, ∀ᵐ t ∂μ j, t ∈ ({1, 2} : Set ℝ) := fun j => by
    rw [MeasureTheory.ae_iff]
    change (d j).toMeasure {t | t ∉ ({1, 2} : Set ℝ)} = 0
    rw [PMF.toMeasure_apply_eq_zero_iff _ (by measurability), hd_supp j]
    exact Set.disjoint_left.2 fun _ h1 h2 => h2 h1
  have hpi_ae : ∀ᵐ v ∂MeasureTheory.Measure.pi μ,
      v ∈ Set.pi Set.univ (fun _ : Fin 2 => ({1, 2} : Set ℝ)) := by
    have hall : ∀ᵐ v ∂MeasureTheory.Measure.pi μ, ∀ j : Fin 2, v j ∈ ({1, 2} : Set ℝ) := by
      rw [MeasureTheory.ae_all_iff]
      intro j
      exact (MeasureTheory.Measure.quasiMeasurePreserving_eval μ j).ae (hμ_ae j)
    filter_upwards [hall] with v hv j _
    exact hv j
  have hpi_fin : (Set.pi Set.univ (fun _ : Fin 2 => ({1, 2} : Set ℝ))).Finite :=
    Set.Finite.pi fun _ => (Set.finite_singleton _).insert _
  have hint_pi : ∀ f : (Fin 2 → ℝ) → ℝ,
      MeasureTheory.Integrable f (MeasureTheory.Measure.pi μ) :=
    integrable_of_ae_mem_finite hpi_fin hpi_ae
  -- 1. `BayesianGame.ofPMF` and `BayesianMechanism.exists_truthful_of_implementsInBayesNash` on
  -- 2-player `doubledSignalAuction`.
  have hB_eq : B.InterimOptimal (fun _ v => 2 * v) := by
    refine BayesianGame.interimOptimal_of_isExPostNash ?_ (fun i ti xi => ?_)
    · rw [BayesianGame.ofPMF_toIncompleteInfoGame]
      exact doubledSignalAuction_equilibrium.isExPostNash
    · have hpr : B.prior = μ := funext fun j => BayesianGame.ofPMF_prior G d j
      rw [hpr]
      exact hint_pi _
  have hM2_BN : M2.toBayesianGame.InterimOptimal (fun _ v => 2 * v) := by
    refine BayesianGame.interimOptimal_of_isExPostNash ?_ (fun i ti xi => ?_)
    · intro i t xi'
      simp only [BayesianMechanism.toBayesianGame_utility]
      simpa only [M2, IndirectMechanism.toIncompleteInfoGame_utility] using
        doubledSignalAuction_equilibrium.isExPostNash i t xi'
    · rw [BayesianMechanism.toBayesianGame_prior]
      exact hint_pi _
  have hM2_intU : M2.toBayesianGame.HasIntegrableUtility (fun _ v => 2 * v) := fun _ _ _ _ => by
    rw [BayesianMechanism.toBayesianGame_prior]
    exact hint_pi _
  have hM2_out : ∀ t : Fin 2 → ℝ, M2.outcome (fun j => 2 * t j) = f2 t := fun t => by
    simp only [M2, doubledSignalAuction, f2]
    by_cases h : t 1 ≤ t 0
    · have h2 : 2 * t 1 ≤ 2 * t 0 := by linarith
      simp only [h, h2, ↓reduceIte]
    · have h2 : ¬ 2 * t 1 ≤ 2 * t 0 := by linarith
      simp only [h, h2, ↓reduceIte]
  have hM2_impl : M2.ImplementsInBayesNash f2 :=
    ⟨fun _ v => 2 * v, hM2_intU, hM2_BN, hM2_out⟩
  -- 2. Transfer the interim inequalities for two-player Vickrey.
  have hsupp : ∀ j : Fin 2, ∀ᵐ t ∂μ j, t ∈ Set.Icc (0 : ℝ) 2 := fun j => by
    filter_upwards [hμ_ae j] with t ht
    rcases ht with rfl | rfl <;> constructor <;> norm_num
  have hVickrey_BN_on :
      (Vickrey.mechanism.toBayesianGame μ).InterimOptimalOn (fun _ => Set.Icc 0 2)
        (fun _ v => ⟨max 0 v, Set.mem_Ici.2 (le_max_left 0 v)⟩) := by
    intro i v hv z
    rw [BayesianGame.interimUtility_def, BayesianGame.interimUtility_def,
      SingleParameter.Mechanism.toBayesianGame_prior]
    refine MeasureTheory.integral_mono_ae (hint_pi _) (hint_pi _) ?_
    filter_upwards [hpi_ae] with t ht
    simp only [SingleParameter.Mechanism.toBayesianGame_utility]
    have hnonneg_t : ∀ j : Fin 2, 0 ≤ t j := fun j => by
      rcases ht j (Set.mem_univ j) with h1 | h2
      · rw [h1]; norm_num
      · rw [Set.mem_singleton_iff.1 h2]; norm_num
    have hcoe_eq : ∀ w : Set.Ici (0 : ℝ),
        (fun j : Fin 2 => ((Function.update
          (fun k => (⟨max 0 (t k), Set.mem_Ici.2 (le_max_left 0 (t k))⟩ : Set.Ici (0 : ℝ)))
          i w j : Set.Ici (0 : ℝ)) : ℝ)) = Function.update t i (w : ℝ) := fun w => by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self]
      · simp only [Function.update_of_ne hj, max_eq_right (hnonneg_t j)]
    rw [hcoe_eq z, hcoe_eq ⟨max 0 v, Set.mem_Ici.2 (le_max_left 0 v)⟩]
    have hupd : Function.update (Function.update t i (z : ℝ)) i v =
        Function.update t i (max 0 v) := by
      rw [Function.update_idem, max_eq_right hv.1]
    rw [← hupd]
    refine Vickrey.mechanism_isDSIC i (Function.update t i (z : ℝ)) v ?_ hv.1
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa only [Function.update_self, Pi.zero_apply] using Set.mem_Ici.1 z.property
    · simpa only [Function.update_of_ne hj, Pi.zero_apply] using hnonneg_t j
  have hVickrey_BN : Vickrey.mechanism.InterimOptimal μ (fun _ => 2) (fun _ v => v) :=
    (Vickrey.mechanism.interimOptimal_iff_toBayesianGame μ (fun _ => 2) (fun _ v => v) hsupp
      (fun _ _ _ => hint_pi _) (fun _ _ _ => hint_pi _)).2
      ⟨fun _ _ hv => hv.1, hVickrey_BN_on⟩
  -- Non-vacuity: constant zero bidding is NOT Bayes–Nash in 2-player Vickrey (bidder 1 with value
  -- 2 loses tie-breaks at bid 0 for utility 0, whereas bidding 1 wins against 0 at price 0 for 2).
  have hNotZero : ¬ Vickrey.mechanism.InterimOptimal μ (fun _ => 2) (fun _ _ => 0) := by
    intro h0
    have hdev := (h0 1 2 ⟨by norm_num, le_rfl⟩).2 1 (by norm_num)
    have hupd0 : Function.update (fun _ : Fin 2 => (0 : ℝ)) 1 0 = fun _ => 0 :=
      Function.update_eq_self 1 (fun _ : Fin 2 => (0 : ℝ))
    have hw0 : Vickrey.Wins (fun _ : Fin 2 => (0 : ℝ)) 0 := fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · exact ⟨le_rfl, fun h => absurd h (by decide)⟩
    have hA0 : Vickrey.mechanism.interimAllocation μ (fun _ _ => 0) 1 0 = 0 := by
      have hall0 : Vickrey.mechanism.allocation (fun _ : Fin 2 => (0 : ℝ)) 1 = 0 :=
        Vickrey.allocation_eq_zero_iff.2 fun h => absurd (h.unique hw0) (by decide)
      simp only [SingleParameter.Mechanism.interimAllocation, hupd0, hall0,
        MeasureTheory.integral_zero]
    have hP0 : Vickrey.mechanism.interimPayment μ (fun _ _ => 0) 1 0 = 0 := by
      have hpay0 : Vickrey.mechanism.payment (fun _ : Fin 2 => (0 : ℝ)) 1 = 0 := by
        change Vickrey.highestOtherBid _ 1 * Vickrey.allocation _ 1 = 0
        rw [Vickrey.allocation_eq_zero_iff.2 fun h => absurd (h.unique hw0) (by decide), mul_zero]
      simp only [SingleParameter.Mechanism.interimPayment, hupd0, hpay0,
        MeasureTheory.integral_zero]
    have hA1 : Vickrey.mechanism.interimAllocation μ (fun _ _ => 0) 1 1 = 1 := by
      have hw1 : Vickrey.Wins (Function.update (fun _ : Fin 2 => (0 : ℝ)) 1 1) 1 := by
        intro j hj
        have hne : j ≠ 1 := hj
        rw [Function.update_self, Function.update_of_ne hne]
        exact ⟨by norm_num, fun _ => by norm_num⟩
      have hall1 : Vickrey.mechanism.allocation (Function.update (fun _ : Fin 2 => (0 : ℝ)) 1 1) 1 =
          1 := Vickrey.allocation_eq_one_iff.2 hw1
      simp only [SingleParameter.Mechanism.interimAllocation, hall1, MeasureTheory.integral_const,
        MeasureTheory.probReal_univ, one_smul]
    have hP1 : Vickrey.mechanism.interimPayment μ (fun _ _ => 0) 1 1 = 0 := by
      have hhob : Vickrey.highestOtherBid (Function.update (fun _ : Fin 2 => (0 : ℝ)) 1 1) 1 = 0 :=
        le_antisymm (Vickrey.highestOtherBid_le_iff.2 ⟨le_rfl, fun j hj => by
          simp only [Function.update_of_ne hj, le_rfl]⟩) (Vickrey.highestOtherBid_nonneg _ 1)
      have hpay1 : Vickrey.mechanism.payment (Function.update (fun _ : Fin 2 => (0 : ℝ)) 1 1) 1 =
          0 := by
        change Vickrey.highestOtherBid _ 1 * Vickrey.allocation _ 1 = 0
        rw [hhob, zero_mul]
      simp only [SingleParameter.Mechanism.interimPayment, hpay1, MeasureTheory.integral_zero]
    rw [hA0, hP0, hA1, hP1] at hdev
    norm_num at hdev
  -- 3. `IndirectMechanism.revelation_isBICOn` on 2-player `doubledSignalAuction`.
  have hVal_ae : ∀ j : Fin 2, ∀ᵐ v ∂μVal j, v ∈ V j := fun j => by
    have hsuppVal : (dVal j).support = V j := by
      ext v
      simp only [dVal, V, PMF.support_map, Set.mem_image,
        Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and, Bool.exists_bool,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [MeasureTheory.ae_iff]
    change (dVal j).toMeasure {v | v ∉ V j} = 0
    rw [PMF.toMeasure_apply_eq_zero_iff _ (by measurability), hsuppVal]
    exact Set.disjoint_left.2 fun _ h1 h2 => h2 h1
  have hpiVal_ae : ∀ᵐ b ∂MeasureTheory.Measure.pi μVal, b ∈ Set.pi Set.univ V := by
    have hall : ∀ᵐ b ∂MeasureTheory.Measure.pi μVal, ∀ j : Fin 2, b j ∈ V j := by
      rw [MeasureTheory.ae_all_iff]
      intro j
      exact (MeasureTheory.Measure.quasiMeasurePreserving_eval μVal j).ae (hVal_ae j)
    filter_upwards [hall] with b hb j _
    exact hb j
  have hpiVal_fin : (Set.pi Set.univ V).Finite :=
    Set.Finite.pi fun _ => (Set.finite_singleton _).insert _
  have hint_piVal : ∀ f : (Fin 2 → Fin 2 → ℝ) → ℝ,
      MeasureTheory.Integrable f (MeasureTheory.Measure.pi μVal) :=
    integrable_of_ae_mem_finite hpiVal_fin hpiVal_ae
  have hBIC : Mechanism.IsBICOn (doubledSignalAuction.revelation sVal) μVal V := by
    refine doubledSignalAuction.revelation_isBICOn μVal V
      ⟨hVal_prob, hVal_ae, fun _ _ _ _ => hint_piVal _, ?_⟩
    intro i v hv xi'
    rw [BayesianGame.interimUtility_def, BayesianGame.interimUtility_def]
    refine MeasureTheory.integral_mono (hint_piVal _) (hint_piVal _) fun b => ?_
    simp only [IndirectMechanism.toIncompleteInfoGame_utility]
    -- Every `v ∈ V i` has the form `twoBidderSingleItemVal i c` with `v i = c`.
    have hv_eq : v = twoBidderSingleItemVal i (v i) := by
      rcases hv with rfl | rfl <;>
        funext w <;> simp only [twoBidderSingleItemVal, ↓reduceIte]
    have hdom := doubledSignalAuction_equilibrium i (v i)
      (Function.update (fun j => sVal j (b j)) i xi')
    simp only [IndirectMechanism.toIncompleteInfoGame_utility, Function.update_idem] at hdom
    simpa only [← hv_eq, sVal] using hdom
  have hIntVal : Mechanism.HasIntegrableUtilityOn (doubledSignalAuction.revelation sVal) μVal V :=
    doubledSignalAuction.revelation_hasIntegrableUtilityOn μVal V fun _ _ _ _ => hint_piVal _
  have hpay_val : (doubledSignalAuction.revelation sVal).payment
      ![twoBidderSingleItemVal 0 1, twoBidderSingleItemVal 1 2] 1 = 1 := by
    have h11 : (1 : Fin 2) - 1 = 0 := by decide
    simp only [IndirectMechanism.revelation_payment, doubledSignalAuction, sVal, h11,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [twoBidderSingleItemVal, ↓reduceIte]
    norm_num
  exact ⟨hB_eq, hM2_impl, BayesianMechanism.exists_truthful_of_implementsInBayesNash hM2_impl,
    BayesianMechanism.exists_truthful_hasIntegrableInterimPayment hM2_intU (fun _ _ => hint_pi _)
      hM2_BN hM2_out,
    (BayesianMechanism.revelation_integral_payment_eq (M := M2) (s := fun _ v => 2 * v) 1
      (hint_pi _)).2.2,
    hVickrey_BN, hVickrey_BN_on, hNotZero, hVal_prob, hIntVal, hBIC, hpay_val⟩

open Classical in
/-- **Exceptional null-type witness for Proposition 9.44**: player `false` has deterministic prior
`PMF.pure 1` (so every `ti ≠ 1` has prior mass `0`), while player `true` has an arbitrary
probability prior `ν` on `ℝ` and `bad : ℝ → ℝ` is completely arbitrary (requiring neither
measurability nor `ν`-integrability). Because `bad (x true)` cancels in `valuation - payment` and
occurs in `payment` only on the null event `x false ≠ 1`, `ImplementsInBayesNash` and
`exists_truthful_of_implementsInBayesNash` establish truthful implementation and ex-ante
product-measure payment integrability and expectation equality (`1`) with no integrability
assumption on the exceptional `ti = 0` payment slice `t ↦ bad (t true)`. -/
example (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν] (bad : ℝ → ℝ) :
    let μ : Bool → MeasureTheory.Measure ℝ :=
      fun b => if b then ν else (PMF.pure (1 : ℝ)).toMeasure
    let M : BayesianMechanism Bool (fun _ => ℝ) (fun _ => ℝ) (Bool × ℝ) :=
      { outcome := fun x => (decide (x false = 1), bad (x true))
        payment := fun x b => if b then 0 else if x false = 1 then 1 else bad (x true)
        prior := μ
        valuation := fun b ti ω =>
          if b then 0
          else (if decide (ti = 1) == ω.1 then 2 else 0) + (if ω.1 then 1 else ω.2) }
    M.ImplementsInBayesNash M.outcome ∧
      ∃ D : BayesianMechanism Bool (fun _ => ℝ) (fun _ => ℝ) (Bool × ℝ),
        D.IsTruthful ∧
        D.outcome = M.outcome ∧
        MeasureTheory.Integrable (fun t => D.payment t false) (MeasureTheory.Measure.pi D.prior) ∧
        ∫ t, D.payment t false ∂MeasureTheory.Measure.pi D.prior = 1 := by
  intro μ M
  have hprob : ∀ b : Bool, MeasureTheory.IsProbabilityMeasure (M.prior b) := fun b => by
    cases b <;> dsimp only [M, μ] <;> infer_instance
  have hpayoff : ∀ (b : Bool) (ti : ℝ) (x : Bool → ℝ),
      M.toBayesianGame.utility b ti x =
        if b then 0 else if decide (ti = 1) == decide (x false = 1) then 2 else 0 := by
    intro b ti x
    cases b
    · simp only [BayesianMechanism.toBayesianGame_utility, M, Bool.false_eq_true, ↓reduceIte]
      by_cases hx : x false = 1 <;> simp only [hx, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right]
    · simp only [BayesianMechanism.toBayesianGame_utility, M, ↓reduceIte, sub_zero]
  have hintU : M.toBayesianGame.HasIntegrableUtility (fun _ => id) := by
    intro b ti _ xi
    cases b
    · simp only [hpayoff, Bool.false_eq_true, ↓reduceIte, Function.update_self]
      exact MeasureTheory.integrable_const _
    · simp only [hpayoff, ↓reduceIte]
      exact MeasureTheory.integrable_zero _ _ _
  have hBN : M.toBayesianGame.InterimOptimal (fun _ => id) := by
    rw [BayesianGame.interimOptimal_iff]
    intro b ti xi'
    rw [BayesianGame.interimUtility_def, BayesianGame.interimUtility_def]
    cases b
    · simp only [hpayoff, Bool.false_eq_true, ↓reduceIte, Function.update_self, id_eq,
        BEq.rfl, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
      split_ifs <;> norm_num
    · simp only [hpayoff, ↓reduceIte, MeasureTheory.integral_zero, le_rfl]
  have hImpl : M.ImplementsInBayesNash M.outcome :=
    ⟨fun _ => id, hintU, hBN, fun _ => rfl⟩
  obtain ⟨s, _, _, hs_out, D, hDtr, hDpr, _, hDout, hDpay, _, hDex⟩ :=
    BayesianMechanism.exists_truthful_of_implementsInBayesNash hImpl
  have h0 : ∀ᵐ x ∂μ false, x = (1 : ℝ) := by
    rw [MeasureTheory.ae_iff]
    change (PMF.pure (1 : ℝ)).toMeasure {x : ℝ | x ≠ 1} = 0
    rw [PMF.toMeasure_apply_eq_zero_iff _ (by measurability), PMF.support_pure]
    exact Set.disjoint_singleton_left.2 fun h => h rfl
  have h1 : ∀ᵐ t ∂MeasureTheory.Measure.pi M.prior, s false (t false) = 1 := by
    have hae : ∀ᵐ t ∂MeasureTheory.Measure.pi μ, t false = 1 :=
      (MeasureTheory.Measure.quasiMeasurePreserving_eval μ false).ae h0
    filter_upwards [hae] with t ht
    have hout_t := congrArg Prod.fst (hs_out t)
    dsimp only [M] at hout_t
    simp only [ht, decide_true] at hout_t
    rw [ht]
    exact of_decide_eq_true hout_t
  have hp_ae : (fun t => M.payment (fun j => s j (t j)) false) =ᵐ[MeasureTheory.Measure.pi M.prior]
      fun _ => (1 : ℝ) := by
    filter_upwards [h1] with t ht
    simp only [M, Bool.false_eq_true, ↓reduceIte, ht]
  have hp_int : MeasureTheory.Integrable (fun t => M.payment (fun j => s j (t j)) false)
      (MeasureTheory.Measure.pi M.prior) :=
    (MeasureTheory.integrable_const (1 : ℝ)).congr hp_ae.symm
  obtain ⟨hDint, hDeq⟩ := hDex false hp_int
  have hval1 : ∫ t, M.payment (fun j => s j (t j)) false ∂MeasureTheory.Measure.pi M.prior = 1 := by
    rw [MeasureTheory.integral_congr_ae hp_ae, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul]
  exact ⟨hImpl, D, hDtr, hDout, hDint, hDeq.trans hval1⟩

open Classical in
/-- Boundary witness separating `BayesianMechanism.InterimTruthful` from
`BayesianMechanism.IsTruthful`: two players hold independent uniform priors on
`Set.Ioo (0 : ℝ) 1`, valuations are identically `0`, and player `0` receives subsidy `1 / x 1`
(`payment x 0 = -(1 / x 1)`) only when reporting `1 / 2`.
1. Each prior is a genuine probability measure (`volume (Ioo 0 1) = 1`).
2. For every true type `ti ≠ 1 / 2` and every opponent type `t 1 ∈ Set.Ioo 0 1`, misreporting
   `1 / 2` strictly dominates truth-telling (`0 < 1 < 1 / t 1`) with infinite extended expectation
   (`∫⁻ t, ENNReal.ofReal (utility 0 ti (update t 0 (1 / 2))) = ⊤`).
3. Because `t ↦ 1 / t 1` is not Bochner-integrable on `(0, 1)²`, `MeasureTheory.integral_undef`
   collapses the misreport interim utility to `0`, so the raw comparison `D.InterimTruthful` holds
   via `0 ≤ 0`, while the guarded predicate `D.IsTruthful` rejects `D`. -/
example :
    let prior : Fin 2 → MeasureTheory.Measure ℝ :=
      fun _ => MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)
    let D : BayesianMechanism (Fin 2) (fun _ => ℝ) (fun _ => ℝ) Unit :=
      { outcome := fun _ => ()
        payment := fun x i => if i = 0 ∧ x 0 = 1 / 2 then -(1 / x 1) else 0
        prior := prior
        valuation := fun _ _ _ => 0 }
    (∀ i, MeasureTheory.IsProbabilityMeasure (D.prior i)) ∧
      (∀ (ti : ℝ) (t : Fin 2 → ℝ), ti ≠ 1 / 2 → t 1 ∈ Set.Ioo (0 : ℝ) 1 →
        D.toBayesianGame.utility 0 ti (Function.update t 0 ti) = 0 ∧
        1 < D.toBayesianGame.utility 0 ti (Function.update t 0 (1 / 2))) ∧
      (∀ ti : ℝ,
        (∫⁻ t, ENNReal.ofReal (D.toBayesianGame.utility 0 ti (Function.update t 0 (1 / 2)))
          ∂MeasureTheory.Measure.pi D.prior) = ⊤) ∧
      D.InterimTruthful ∧
      ¬ D.IsTruthful := by
  intro prior D
  have : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp only [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one]⟩
  have hdiv : ¬ MeasureTheory.Integrable (fun t : Fin 2 → ℝ => (1 : ℝ) / t 1)
      (MeasureTheory.Measure.pi prior) := by
    intro hint
    have hinv : MeasureTheory.Integrable (fun t : Fin 2 → ℝ => (t 1)⁻¹)
        (MeasureTheory.Measure.pi prior) := by
      simpa only [one_div] using hint
    have h' : MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo (0 : ℝ) 1)
        MeasureTheory.volume :=
      ((MeasureTheory.measurePreserving_eval prior 1).integrable_comp
        measurable_inv.aestronglyMeasurable).mp hinv
    have h'' : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr h'
    rcases intervalIntegrable_inv_iff.mp h'' with h01 | hmem
    · norm_num at h01
    · exact hmem Set.left_mem_uIcc
  have hmis_eq : ∀ (ti : ℝ) (t : Fin 2 → ℝ),
      D.toBayesianGame.utility 0 ti (Function.update t 0 (1 / 2)) = 1 / t 1 := fun ti t => by
    simp only [BayesianMechanism.toBayesianGame_utility, D, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), and_self, ↓reduceIte, zero_sub,
      neg_neg]
  have hinterim0 : ∀ (i : Fin 2) (ti xi : ℝ),
      D.toBayesianGame.interimUtility (fun _ => id) i ti xi = 0 := by
    intro i ti xi
    rw [BayesianGame.interimUtility_def, BayesianMechanism.toBayesianGame_prior]
    by_cases h : i = 0 ∧ xi = 1 / 2
    · obtain ⟨rfl, rfl⟩ := h
      have hfun : (fun t : Fin 2 → ℝ =>
          D.toBayesianGame.utility 0 ti (Function.update (fun j => t j) 0 (1 / 2))) =
          fun t : Fin 2 → ℝ => (1 : ℝ) / t 1 := funext fun t => hmis_eq ti t
      simp only [id_eq, hfun]
      exact MeasureTheory.integral_undef hdiv
    · have hzero : (fun t : Fin 2 → ℝ =>
          D.toBayesianGame.utility i ti (Function.update (fun j => t j) i xi)) =
          fun _ => (0 : ℝ) := by
        funext t
        have hnot : ¬ (i = 0 ∧ Function.update t i xi 0 = 1 / 2) := by
          rintro ⟨rfl, hx0⟩
          rw [Function.update_self] at hx0
          exact h ⟨rfl, hx0⟩
        simp only [BayesianMechanism.toBayesianGame_utility, D, ite_eq_right hnot, sub_self]
      simp only [id_eq, hzero, MeasureTheory.integral_zero]
  have hae1 : ∀ᵐ t ∂MeasureTheory.Measure.pi prior, t 1 ∈ Set.Ioo (0 : ℝ) 1 :=
    (MeasureTheory.measurePreserving_eval prior 1).quasiMeasurePreserving.ae
      (MeasureTheory.ae_restrict_mem measurableSet_Ioo)
  refine ⟨fun _ => inferInstance, ?_, ?_, ?_, ?_⟩
  · intro ti t hti ht1
    refine ⟨?_, ?_⟩
    · simp only [BayesianMechanism.toBayesianGame_utility, D, Function.update_self, hti, and_false,
        ↓reduceIte, sub_self]
    · rw [hmis_eq ti t, one_lt_div ht1.1]
      exact ht1.2
  · intro ti
    simp_rw [hmis_eq ti]
    by_contra hne
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun t : Fin 2 → ℝ => (1 : ℝ) / t 1)
        (MeasureTheory.Measure.pi prior) :=
      (measurable_const.div (measurable_pi_apply (1 : Fin 2))).aestronglyMeasurable
    have hnn : 0 ≤ᵐ[MeasureTheory.Measure.pi prior] fun t : Fin 2 → ℝ => (1 : ℝ) / t 1 :=
      hae1.mono fun _ ht => div_nonneg zero_le_one ht.1.le
    exact hdiv ((MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmeas hnn).mp hne)
  · intro i ti _ xi'
    rw [hinterim0, hinterim0]
  · intro hT
    have h0 := hT.integrable 0 0 trivial (1 / 2)
    have hfun : (fun t : Fin 2 → ℝ =>
        D.toBayesianGame.utility 0 0 (Function.update (fun j => t j) 0 (1 / 2))) =
        fun t : Fin 2 → ℝ => (1 : ℝ) / t 1 := funext fun t => hmis_eq 0 t
    rw [BayesianMechanism.toBayesianGame_prior] at h0
    simp only [id_eq, hfun] at h0
    exact hdiv h0

end RevelationChecks

/-! ### 5. Multi-unit `k`-item auctions (`MultiUnit`) -/

section MultiUnitChecks

open SingleParameter.MultiUnit

/-- **2-unit, 3-bidder `(k + 1)`-st price vs discriminatory `(j + 1)`-st price** ([Nisan2007],
§9.3.5.4, p. 221):
on bids `b = ![10, 8, 5]`, bidders `0` and `1` win one item each;
* under `MultiUnit.mechanism 2`, both winners pay the 3rd-highest bid `5`, and the auction is DSIC,
  IR, and welfare-maximizing;
* under `MultiUnit.nextBidMechanism 2`, bidder `0` (with true value `10`) pays the 2nd-highest bid
  `8` for utility `2`, whereas shading to `![6, 8, 5]` drops bidder `0` to 2nd place (`rank = 1`,
  still winning!) at price `5` for utility `5 > 2`, witnessing `¬ (nextBidMechanism 2).IsDSIC`. -/
example :
    let b : Fin 3 → ℝ := ![10, 8, 5]
    let bShaded : Fin 3 → ℝ := ![6, 8, 5]
    allocation 2 b 0 = 1 ∧ allocation 2 b 1 = 1 ∧ allocation 2 b 2 = 0 ∧
      (mechanism 2).payment b 0 = 5 ∧ (mechanism 2).payment b 1 = 5 ∧
      (mechanism 2).payment b 2 = 0 ∧
      (mechanism (ι := Fin 3) 2).IsDSIC ∧ (mechanism (ι := Fin 3) 2).IsIR ∧
      (nextBidMechanism 2).utility 0 10 b = 2 ∧
      (nextBidMechanism 2).utility 0 10 bShaded = 5 ∧
      ¬ (nextBidMechanism (ι := Fin 3) 2).IsDSIC := by
  classical
  intro b bShaded
  have hb0 : 0 ≤ b := fun i => by fin_cases i <;> norm_num [b]
  have hbS0 : 0 ≤ bShaded := fun i => by fin_cases i <;> norm_num [bShaded]
  have hr0 : PriorityOrder.rank b 0 = 0 := PriorityOrder.rank_eq_zero_of_gt fun j hj => by
    fin_cases j <;> first | exact absurd rfl hj | norm_num [b]
  have hr1 : PriorityOrder.rank b 1 = 1 :=
    PriorityOrder.rank_eq_one_of_between (top := 0) (by norm_num [b]) fun j hj1 hj0 => by
      fin_cases j <;> first | exact absurd rfl hj0 | exact absurd rfl hj1 | norm_num [b]
  have hr2 : PriorityOrder.rank b 2 = 2 := by
    have hset : (Finset.univ.filter fun j : Fin 3 => PriorityOrder.Beats b j 2) = {0, 1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j <;> simp only [PriorityOrder.Beats, b, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] <;> norm_num
    rw [PriorityOrder.rank, PriorityOrder.rankIn, hset]
    decide
  have hrS0 : PriorityOrder.rank bShaded 0 = 1 :=
    PriorityOrder.rank_eq_one_of_between (top := 1) (by norm_num [bShaded]) fun j hj0 hj1 => by
      fin_cases j <;> first | exact absurd rfl hj0 | exact absurd rfl hj1 | norm_num [bShaded]
  have hrS2 : PriorityOrder.rank bShaded 2 = 2 := by
    have hset : (Finset.univ.filter fun j : Fin 3 => PriorityOrder.Beats bShaded j 2) = {0, 1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j <;> simp only [PriorityOrder.Beats, bShaded, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] <;> norm_num
    rw [PriorityOrder.rank, PriorityOrder.rankIn, hset]
    decide
  have ha0 : allocation 2 b 0 = 1 := allocation_eq_one_iff.2 (by rw [Wins, hr0]; omega)
  have ha1 : allocation 2 b 1 = 1 := allocation_eq_one_iff.2 (by rw [Wins, hr1]; omega)
  have ha2 : allocation 2 b 2 = 0 := allocation_eq_zero_iff.2 (by rw [Wins, hr2]; omega)
  have haS0 : allocation 2 bShaded 0 = 1 := allocation_eq_one_iff.2 (by rw [Wins, hrS0]; omega)
  have hbRank2 : bidAtRank 2 b = 5 := by
    rw [bidAtRank_eq_of_rank_nonneg hb0 hr2]
    norm_num [b]
  have hbRank1 : bidAtRank 1 b = 8 := by
    rw [bidAtRank_eq_of_rank_nonneg hb0 hr1]
    norm_num [b]
  have hbSRank2 : bidAtRank 2 bShaded = 5 := by
    rw [bidAtRank_eq_of_rank_nonneg hbS0 hrS2]
    norm_num [bShaded]
  refine ⟨ha0, ha1, ha2, ?_, ?_, ?_, mechanism_isDSIC 2, mechanism_isIR 2, ?_, ?_,
    not_isDSIC_nextBidMechanism (by omega) (by rw [Fintype.card_fin]; omega)⟩
  · simp only [mechanism_payment, hbRank2, ha0, mul_one]
  · simp only [mechanism_payment, hbRank2, ha1, mul_one]
  · simp only [mechanism_payment, ha2, mul_zero]
  · simp only [SingleParameter.Mechanism.utility, nextBidMechanism_allocation,
      nextBidMechanism_payment, hr0, zero_add, hbRank1, ha0]
    norm_num
  · simp only [SingleParameter.Mechanism.utility, nextBidMechanism_allocation,
      nextBidMechanism_payment, hrS0, hbSRank2, haS0]
    norm_num

/-- Excess-supply edge case (`Fintype.card ι ≤ k`): with `3` identical items and `2` bidders bidding
`![7, 4]`, both bidders win an item and both pay `0`. -/
example :
    let b : Fin 2 → ℝ := ![7, 4]
    allocation 3 b 0 = 1 ∧ allocation 3 b 1 = 1 ∧
      (mechanism 3).payment b 0 = 0 ∧ (mechanism 3).payment b 1 = 0 := by
  intro b
  have ha : ∀ i : Fin 2, allocation 3 b i = 1 := fun i =>
    allocation_eq_one_iff.2
      ((PriorityOrder.rank_lt_card b i).trans_le (by rw [Fintype.card_fin]; omega))
  have hp : bidAtRank 3 b = 0 := bidAtRank_of_card_le b (by rw [Fintype.card_fin]; omega)
  exact ⟨ha 0, ha 1, by simp only [mechanism_payment, hp, zero_mul],
    by simp only [mechanism_payment, hp, zero_mul]⟩

end MultiUnitChecks

end CslibFrontierTests.GameTheory.IndirectRevelation
