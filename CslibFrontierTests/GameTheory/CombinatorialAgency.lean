/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.GameTheory.Contract.CombinatorialAgency
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Combinatorial agency tests and witnesses

Checked finite examples for `CslibFrontier.GameTheory.Contract.CombinatorialAgency`:

* Two-agent and three-agent noisy AND technologies (`γ = 1 / 4`, `c = 1`): explicit optimal
  contracts, coalition strong-Nash stability (`isStrongNash_optContract`), coexistence of the
  all-shirking Nash equilibrium, interior cardinality skipping (`andTech_skips_interior`), and
  exact POU values `11 / 3` and `29 / 3` (`andTech_pou_eq`).
* Zero-cost boundary witness (`Exercise 23.6`): with `c = ![1, 0]` on two agents under
  `andTech 2 (1 / 4)`, `optContract` still induces a strong equilibrium (`IsStrongEquilibrium`) for
  `![true, false]`, but NOT a strong Nash equilibrium (`IsStrongNash`).
* Two-agent and three-agent noisy OR technologies (`γ = 1 / 4`, `c = 1`): all team sizes attained
  (`orTech_transitions`, concrete thresholds `v = 5, 50, 500, 3000`), uniform constant bound
  `POU ≤ 2` (`orTech_pou_le_two`), and explicit `19 / 13` lower bound at `n = 2`.
* Anonymous non-convex/non-concave example (`Exercise 23.5`): first-best welfare skips `k = 1`
  everywhere while hidden-action agency strictly prefers `k = 1` at `v = 5`.
* Noiseless strictly monotone boundary witness (`t = (0, 1 / 4, 1)` on `Fin 2`, `c = 1`):
  `firstBestWelfare > 0` while `agencyPrincipalUtility = 0` at `v = 5 / 2`, so
  `priceOfUnaccountability t (fun _ => 1) = ⊤`.
* Zero-marginal-contribution boundary witness (2-of-3 majority `t = (0, 0, 1, 1)` on `Fin 3`):
  at `c = 1`, `optContract` and `anonOptPayment` return `none` on `k = 3` (`marginalContrib = 0`),
  `not_isPureNash_of_marginalContrib_eq_zero` rules out every contract `p : Fin 3 → ℝ`, pivotal
  `k = 2` (where inactive agent `2` has `marginalContrib = 0`) is implemented by `some ![1, 1, 0]`
  and admits `optPayment_le_of_limitedLiability`, `agencyPrincipalUtility` evaluates to
  `8 = firstBestWelfare` at `v = 10` (rather than bogus `10 > 8` via `1 / 0 = 0`), and
  `1 ≤ priceOfUnaccountability` holds; at zero cost `c = 0`, `optContract` returns
  `some (fun _ => 0)` without division and implements `allTrue` as a pure Nash equilibrium.
* Negative-marginal-contribution boundary witness (non-monotone `t(0) = 1 / 2, t(1) = 1 / 4` on
  `Fin 1`, `c = 1`): `Δ = -1 / 4 < 0` yields `¬ IsNashImplementable`, `optContract = none`,
  `optPayment = none`, `anonOptPayment = none`, `principalUtility = none`, and
  `agencyPrincipalUtility = 1 / 2 = firstBestWelfare` at `v = 1`.
-/

namespace CslibFrontierTests.GameTheory.CombinatorialAgency

open Cslib.GameTheory Cslib.GameTheory.Contract
open scoped ENNReal

/-! ### Noisy AND witnesses (`γ = 1 / 4`, `c = 1`) -/

/-- Optimal contract, payment, coalition stability, and bad shirking equilibrium for 2-agent AND. -/
example :
    let allTrue : Fin 2 → Bool := fun _ => true
    let allFalse : Fin 2 → Bool := fun _ => false
    optContract (andTech 2 (1 / 4)) (fun _ => 1) allTrue = some (fun _ => 8 / 3) ∧
      optPayment (andTech 2 (1 / 4)) (fun _ => 1) allTrue = some 3 ∧
      (∃ p, optContract (andTech 2 (1 / 4)) (fun _ => 1) allTrue = some p ∧
        (contractCostGame (andTech 2 (1 / 4)) (fun _ => 1) p).IsStrongNash allTrue ∧
        (contractCostGame (andTech 2 (1 / 4)) (fun _ => 1) p).IsPureNash allFalse) := by
  intro allTrue allFalse
  have hmc1 : ∀ i : Fin 2, marginalContrib (andTech 2 (1 / 4)) i allTrue = 3 / 8 := by
    intro i
    have ht : allTrue i = true := rfl
    rw [anon_marginalContrib (t := andTech 2 (1 / 4)) (f := andProb 2 (1 / 4))
      (andTech_eq 2 (1 / 4)) ht]
    have hc : countTrue allTrue = 2 := countTrue_true
    rw [hc]
    norm_num [andProb_eq]
  have hmc0 : ∀ i : Fin 2, marginalContrib (andTech 2 (1 / 4)) i allFalse = 1 / 8 := by
    intro i
    rw [← marginalContrib_update (andTech 2 (1 / 4)) i allFalse true]
    have hupd : Function.update allFalse i true i = true := Function.update_self i true allFalse
    rw [anon_marginalContrib (t := andTech 2 (1 / 4)) (f := andProb 2 (1 / 4))
      (andTech_eq 2 (1 / 4)) hupd]
    have hc1 : countTrue (Function.update allFalse i true) = 1 := by
      have himg :
          Finset.univ.filter
              (fun j : Fin 2 => Function.update allFalse i true j = true) =
            {i} := by
        ext j
        fin_cases i <;> fin_cases j <;> simp [allFalse]
      simp [countTrue_eq, himg]
    rw [hc1]
    norm_num [andProb_eq]
  have hct : countTrue allTrue = 2 := countTrue_true
  have hopt_eq : optContract (andTech 2 (1 / 4)) (fun _ => 1) allTrue = some (fun _ => 8 / 3) := by
    rw [optContract_eq_some (fun i _ => Or.inr (by rw [hmc1 i]; norm_num))]
    congr 1
    funext i
    simp only [allTrue, ↓reduceIte, hmc1 i]
    norm_num
  refine ⟨hopt_eq, ?_, ?_⟩
  · rw [anon_optPayment (t := andTech 2 (1 / 4)) (f := andProb 2 (1 / 4))
      (andTech_eq 2 (1 / 4)) 1 allTrue,
      hct, and_anonOptPayment (by norm_num) (by norm_num) 1 le_rfl]
    norm_num
  · obtain ⟨p, hp, hsn⟩ := isStrongNash_optContract (andTech 2 (1 / 4)) (fun _ => 1) allTrue
      (isStrictlyMonotone_andTech 2 (by norm_num) (by norm_num)) (fun _ => zero_lt_one)
    have hp_val : p = fun _ => 8 / 3 := Option.some.inj (hp.symm.trans hopt_eq)
    refine ⟨p, hp, hsn, ?_⟩
    rw [isPureNash_iff_marginalContrib _ _ _ _ fun i => by rw [hmc0 i]; norm_num]
    intro i
    refine ⟨fun h => absurd h (by simp [allFalse]), fun _ => ?_⟩
    rw [hp_val, hmc0 i]
    norm_num

/-- Exact Price of Unaccountability values for `n = 2` and `n = 3` at `γ = 1 / 4`. -/
example :
    priceOfUnaccountability (andTech 2 (1 / 4)) (fun _ => 1) = ENNReal.ofReal (11 / 3) ∧
      priceOfUnaccountability (andTech 3 (1 / 4)) (fun _ => 1) = ENNReal.ofReal (29 / 3) := by
  rw [andTech_pou_eq (by omega) (by norm_num) (by norm_num) zero_lt_one,
    andTech_pou_eq (by omega) (by norm_num) (by norm_num) zero_lt_one]
  norm_num

/-- Three-agent AND skips interior team sizes `1` and `2` at `v = 5`. -/
example :
    andProb 3 (1 / 4) 1 * 5 - 1 <
        max (andProb 3 (1 / 4) 0 * 5 - 0) (andProb 3 (1 / 4) 2 * 5 - 2) ∧
      ∃ p₀ p₁ p₂,
        anonOptPayment (andProb 3 (1 / 4)) 1 1 = some p₀ ∧
        anonOptPayment (andProb 3 (1 / 4)) 1 2 = some p₁ ∧
        anonOptPayment (andProb 3 (1 / 4)) 1 3 = some p₂ ∧
        andProb 3 (1 / 4) 2 * 5 - p₁ <
          max (andProb 3 (1 / 4) 1 * 5 - p₀) (andProb 3 (1 / 4) 3 * 5 - p₂) := by
  have h1 := (andTech_skips_interior (n := 3) (γ := 1 / 4) (c := 1)
    (by omega) (by norm_num) (by norm_num) zero_lt_one 5 1 zero_lt_one (by omega)).1
  have h2 := (andTech_skips_interior (n := 3) (γ := 1 / 4) (c := 1)
    (by omega) (by norm_num) (by norm_num) zero_lt_one 5 2 (by omega) (by omega)).2
  exact ⟨by simpa using h1, h2⟩

/-! ### Exercise 23.6 boundary: `IsStrongEquilibrium` without `IsStrongNash` when `c_1 = 0` -/

/-- With zero cost for agent `1`, `![true, false]` is a strong equilibrium but not strong Nash. -/
example :
    let tfProfile : Fin 2 → Bool := fun i => if i = 0 then true else false
    let zeroSecondCost : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    ∃ p, optContract (andTech 2 (1 / 4)) zeroSecondCost tfProfile = some p ∧
      (contractCostGame (andTech 2 (1 / 4)) zeroSecondCost p).IsStrongEquilibrium tfProfile ∧
      ¬ (contractCostGame (andTech 2 (1 / 4)) zeroSecondCost p).IsStrongNash tfProfile := by
  intro tfProfile zeroSecondCost
  let allTrue : Fin 2 → Bool := fun _ => true
  have ht := isStrictlyMonotone_andTech 2 (γ := 1 / 4) (by norm_num) (by norm_num)
  have hcn : ∀ i : Fin 2, 0 ≤ zeroSecondCost i := by
    intro i; fin_cases i <;> norm_num [zeroSecondCost]
  obtain ⟨p, hp_eq, hse⟩ := isStrongEquilibrium_optContract _ _ tfProfile ht hcn
  refine ⟨p, hp_eq, hse, fun hsn => ?_⟩
  have hc_tf : countTrue tfProfile = 1 := by
    have hf : Finset.univ.filter (fun i : Fin 2 => tfProfile i = true) = {0} := by
      ext i; fin_cases i <;> simp [tfProfile]
    simp [countTrue_eq, hf]
  have hmc0 : marginalContrib (andTech 2 (1 / 4)) 0 tfProfile = 1 / 8 := by
    have ht0 : tfProfile 0 = true := rfl
    rw [anon_marginalContrib (t := andTech 2 (1 / 4)) (f := andProb 2 (1 / 4))
      (andTech_eq 2 (1 / 4)) ht0, hc_tf]
    norm_num [andProb_eq]
  have himpl : IsNashImplementable (andTech 2 (1 / 4)) zeroSecondCost tfProfile := fun i hi => by
    fin_cases i
    · simp only [Fin.zero_eta]
      exact Or.inr (hmc0 ▸ by norm_num)
    · exact absurd hi (by decide)
  have hp_fun : p = fun i =>
      if tfProfile i then zeroSecondCost i / marginalContrib (andTech 2 (1 / 4)) i tfProfile
      else 0 :=
    Option.some.inj (hp_eq.symm.trans (optContract_eq_some himpl))
  have hopt0 : p 0 = 8 := by
    rw [hp_fun]
    simp only [tfProfile, zeroSecondCost, ↓reduceIte, hmc0]
    norm_num
  have hopt1 : p 1 = 0 := by
    rw [hp_fun]
    have hf1 : tfProfile 1 = false := rfl
    simp [hf1]
  have hp : (Finset.univ : Finset (Fin 2)).piecewise allTrue tfProfile = allTrue := by
    ext i; fin_cases i <;> simp [allTrue, tfProfile]
  have ht_tf : andTech 2 (1 / 4) tfProfile = 3 / 16 := by
    rw [andTech_eq, hc_tf]; norm_num [andProb_eq]
  have ht_all : andTech 2 (1 / 4) allTrue = 9 / 16 := by
    have hca : countTrue allTrue = 2 := countTrue_true
    rw [andTech_eq, hca]; norm_num [andProb_eq]
  refine hsn Finset.univ allTrue ⟨fun i _ => ?_, 0, Finset.mem_univ 0, ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta]
      rw [hp, contractCostGame_cost, contractCostGame_cost, hopt0, ht_all, ht_tf]
      norm_num [zeroSecondCost, tfProfile, allTrue]
    · simp only [Fin.mk_one]
      rw [hp, contractCostGame_cost, contractCostGame_cost, hopt1]
      norm_num [zeroSecondCost, tfProfile, allTrue]
  · rw [hp, contractCostGame_cost, contractCostGame_cost, hopt0, ht_all, ht_tf]
    norm_num [zeroSecondCost, tfProfile, allTrue]

/-! ### Noisy OR witnesses (`γ = 1 / 4`, `c = 1`) -/

/-- Two-agent OR (`γ = 1 / 4`) satisfies `19 / 13 ≤ POU ≤ 2`. -/
example :
    ENNReal.ofReal (19 / 13) ≤ priceOfUnaccountability (orTech 2 (1 / 4)) (fun _ => 1) ∧
      priceOfUnaccountability (orTech 2 (1 / 4)) (fun _ => 1) ≤ 2 := by
  have hle := le_priceOfUnaccountability (orTech 2 (1 / 4)) (fun _ => 1) (v := 52 / 9) (by norm_num)
  have hsw : (133 : ℝ) / 36 ≤ firstBestWelfare (orTech 2 (1 / 4)) (fun _ => 1) (52 / 9) := by
    rw [firstBestWelfare_anon (t := orTech 2 (1 / 4)) (f := orProb 2 (1 / 4)) (orTech_eq 2 (1 / 4))]
    calc
      (133 : ℝ) / 36 = orProb 2 (1 / 4) 1 * (52 / 9) - ((1 : ℕ) : ℝ) * 1 := by
        norm_num [orProb_eq]
      _ ≤ _ := Finset.le_sup'
        (fun k => orProb 2 (1 / 4) k * (52 / 9) - (k : ℝ) * 1)
        (Finset.mem_range.mpr (by decide : 1 < 2 + 1))
  have hu : agencyPrincipalUtility (orTech 2 (1 / 4)) (fun _ => 1) (52 / 9) = 91 / 36 := by
    rw [agencyPrincipalUtility_anon (t := orTech 2 (1 / 4)) (f := orProb 2 (1 / 4))
      (orTech_eq 2 (1 / 4)) (fun _ hk => orProb_strictMono (by norm_num) (by norm_num) hk)]
    apply le_antisymm
    · refine Finset.sup'_le ⟨0, Finset.mem_range.mpr (by omega)⟩ _ fun k hk => ?_
      have hkle : k ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      interval_cases k <;> norm_num [orProb_eq]
    · refine le_trans ?_ (Finset.le_sup' (s := Finset.range 3) _
        (Finset.mem_range.mpr (by decide : 0 < 3)))
      norm_num [orProb_eq]
  refine ⟨?_,
    orTech_pou_le_two (n := 2) (γ := 1 / 4) (by omega) (by norm_num) (by norm_num) zero_lt_one⟩
  calc
    ENNReal.ofReal (19 / 13) = ENNReal.ofReal ((133 / 36) / (91 / 36)) := by norm_num
    _ = ENNReal.ofReal (133 / 36) / ENNReal.ofReal (91 / 36) :=
      ENNReal.ofReal_div_of_pos (by norm_num)
    _ ≤ ENNReal.ofReal (firstBestWelfare (orTech 2 (1 / 4)) (fun _ => 1) (52 / 9)) /
        ENNReal.ofReal (agencyPrincipalUtility (orTech 2 (1 / 4)) (fun _ => 1) (52 / 9)) := by
      rw [hu]
      exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hsw) _
    _ ≤ priceOfUnaccountability (orTech 2 (1 / 4)) (fun _ => 1) := hle

/-- Three-agent OR (`γ = 1 / 4`) uniquely optimizes each cardinality `0..3` at `v = 5..3000`. -/
example :
    (∀ j ≤ 3, j ≠ 0 → ∃ pj p0,
      anonOptPayment (orProb 3 (1 / 4)) 1 j = some pj ∧
      anonOptPayment (orProb 3 (1 / 4)) 1 0 = some p0 ∧
      orProb 3 (1 / 4) j * 5 - pj < orProb 3 (1 / 4) 0 * 5 - p0) ∧
    (∀ j ≤ 3, j ≠ 1 → ∃ pj p1,
      anonOptPayment (orProb 3 (1 / 4)) 1 j = some pj ∧
      anonOptPayment (orProb 3 (1 / 4)) 1 1 = some p1 ∧
      orProb 3 (1 / 4) j * 50 - pj < orProb 3 (1 / 4) 1 * 50 - p1) ∧
    (∀ j ≤ 3, j ≠ 2 → ∃ pj p2,
      anonOptPayment (orProb 3 (1 / 4)) 1 j = some pj ∧
      anonOptPayment (orProb 3 (1 / 4)) 1 2 = some p2 ∧
      orProb 3 (1 / 4) j * 500 - pj < orProb 3 (1 / 4) 2 * 500 - p2) ∧
    (∀ j ≤ 3, j ≠ 3 → ∃ pj p3,
      anonOptPayment (orProb 3 (1 / 4)) 1 j = some pj ∧
      anonOptPayment (orProb 3 (1 / 4)) 1 3 = some p3 ∧
      orProb 3 (1 / 4) j * 3000 - pj < orProb 3 (1 / 4) 3 * 3000 - p3) := by
  have hstep : ∀ k (v : ℝ),
      (∀ j ≤ 3, j ≠ k →
        anonOptPayment (orProb 3 (1 / 4)) 1 j =
          some ((anonOptPayment (orProb 3 (1 / 4)) 1 j).getD 0) ∧
        anonOptPayment (orProb 3 (1 / 4)) 1 k =
          some ((anonOptPayment (orProb 3 (1 / 4)) 1 k).getD 0) ∧
        orProb 3 (1 / 4) j * v - (anonOptPayment (orProb 3 (1 / 4)) 1 j).getD 0 <
          orProb 3 (1 / 4) k * v - (anonOptPayment (orProb 3 (1 / 4)) 1 k).getD 0) →
      ∀ j ≤ 3, j ≠ k → ∃ pj pk,
        anonOptPayment (orProb 3 (1 / 4)) 1 j = some pj ∧
        anonOptPayment (orProb 3 (1 / 4)) 1 k = some pk ∧
        orProb 3 (1 / 4) j * v - pj < orProb 3 (1 / 4) k * v - pk :=
    fun _ _ h j hj hne => ⟨_, _, h j hj hne⟩
  refine ⟨hstep 0 5 ?_, hstep 1 50 ?_, hstep 2 500 ?_, hstep 3 3000 ?_⟩ <;>
    intro j hj hne <;> interval_cases j <;>
    first
    | exact absurd rfl hne
    | norm_num [orProb_eq, anonOptPayment_eq, Option.getD_some]

/-! ### Exercise 23.5: First-best vs hidden-action transition divergence -/

/-- First-best welfare always skips `k = 1`, whereas agency strictly selects `k = 1` at `v = 5`. -/
example :
    let mismatchProb : ℕ → ℝ := fun k => match k with | 0 => 1 / 10 | 1 => 1 / 2 | _ => 19 / 20
    let mismatchTech : (Fin 2 → Bool) → ℝ := fun a => mismatchProb (countTrue a)
    (∀ v : ℝ, mismatchProb 1 * v - 1 <
        max (mismatchProb 0 * v - 0) (mismatchProb 2 * v - 2)) ∧
      (∀ v : ℝ, firstBestWelfare mismatchTech (fun _ => 1) v =
        max (mismatchProb 0 * v - 0) (mismatchProb 2 * v - 2)) ∧
      (∀ j ≤ 2, j ≠ 1 → ∃ pj p1,
        anonOptPayment mismatchProb 1 j = some pj ∧
        anonOptPayment mismatchProb 1 1 = some p1 ∧
        mismatchProb j * 5 - pj < mismatchProb 1 * 5 - p1) := by
  intro mismatchProb mismatchTech
  have hdec : (1 - 0 : ℝ) / (mismatchProb 1 - mismatchProb 0) >
      (2 - 1 : ℝ) / (mismatchProb 2 - mismatchProb 1) := by
    norm_num [mismatchProb]
  have hs_all := fun v => strictly_decreasing_slope_skips (n := 2) (by omega) mismatchProb
    (fun k => (k : ℝ) * 1)
    (fun k hk => by interval_cases k <;> norm_num [mismatchProb])
    (fun k hk0 hkn => by
      have hk1 : k = 1 := by omega
      subst hk1; simpa [mismatchProb] using hdec) v
  refine ⟨fun v => by simpa using (hs_all v).2 1 zero_lt_one (by omega), fun v => ?_, ?_⟩
  · rw [firstBestWelfare_anon (t := mismatchTech) (f := mismatchProb) (fun _ => rfl)]
    simpa using (hs_all v).1
  · intro j hj hne
    interval_cases j
    · refine ⟨(anonOptPayment mismatchProb 1 0).getD 0,
        (anonOptPayment mismatchProb 1 1).getD 0, ?_, ?_, ?_⟩ <;>
        norm_num [mismatchProb, anonOptPayment_eq, Option.getD_some]
    · exact absurd rfl hne
    · refine ⟨(anonOptPayment mismatchProb 1 2).getD 0,
        (anonOptPayment mismatchProb 1 1).getD 0, ?_, ?_, ?_⟩ <;>
        norm_num [mismatchProb, anonOptPayment_eq, Option.getD_some]

/-! ### Noiseless strictly monotone boundary witness (`POU = ⊤`) -/

/-- A noiseless strictly monotone two-agent technology (`t(0) = 0`, `t(1) = 1 / 4`, `t(2) = 1`)
with unit costs has positive first-best welfare (`1 / 2`) but zero hidden-action principal utility
at `v = 5 / 2`, so `priceOfUnaccountability t (fun _ => 1) = ⊤`. -/
example :
    let noiselessProb : ℕ → ℝ := fun k => match k with | 0 => 0 | 1 => 1 / 4 | _ => 1
    let noiselessTech : (Fin 2 → Bool) → ℝ := fun a => noiselessProb (countTrue a)
    IsStrictlyMonotone noiselessTech ∧
      (∀ a, 0 ≤ noiselessTech a ∧ noiselessTech a ≤ 1) ∧
      priceOfUnaccountability noiselessTech (fun _ => 1) = ⊤ := by
  intro noiselessProb noiselessTech
  refine ⟨?_, ?_, ?_⟩
  · rw [isStrictlyMonotone_iff_marginalContrib_pos]
    intro i a
    have hupd : Function.update a i true i = true := Function.update_self i true a
    rw [← marginalContrib_update noiselessTech i a true,
      anon_marginalContrib (t := noiselessTech) (f := noiselessProb) (fun _ => rfl) hupd]
    have hpos : 0 < countTrue (Function.update a i true) := countTrue_pos_of_true hupd
    have hle : countTrue (Function.update a i true) ≤ 2 := countTrue_le _
    interval_cases countTrue (Function.update a i true) <;> norm_num [noiselessProb]
  · intro a
    have hle : countTrue a ≤ 2 := countTrue_le a
    dsimp [noiselessTech]
    interval_cases countTrue a <;> norm_num [noiselessProb]
  · have hsw : (1 : ℝ) / 2 ≤ firstBestWelfare noiselessTech (fun _ => 1) (5 / 2) := by
      rw [firstBestWelfare_anon (t := noiselessTech) (f := noiselessProb) (fun _ => rfl)]
      calc
        (1 : ℝ) / 2 = noiselessProb 2 * (5 / 2) - ((2 : ℕ) : ℝ) * 1 := by
          norm_num [noiselessProb]
        _ ≤ _ := Finset.le_sup'
          (fun k => noiselessProb k * (5 / 2) - (k : ℝ) * 1)
          (Finset.mem_range.mpr (by decide : 2 < 2 + 1))
    have hu : agencyPrincipalUtility noiselessTech (fun _ => 1) (5 / 2) ≤ 0 := by
      rw [agencyPrincipalUtility_anon (t := noiselessTech) (f := noiselessProb) (fun _ => rfl)
        (fun k hk => by interval_cases k <;> norm_num [noiselessProb])]
      refine Finset.sup'_le ⟨0, Finset.mem_range.mpr (by omega)⟩ _ fun k hk => ?_
      have hkle : k ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      interval_cases k <;> norm_num [noiselessProb]
    have htop : ENNReal.ofReal (firstBestWelfare noiselessTech (fun _ => 1) (5 / 2)) /
        ENNReal.ofReal (agencyPrincipalUtility noiselessTech (fun _ => 1) (5 / 2)) = ⊤ := by
      rw [ENNReal.ofReal_of_nonpos hu,
        ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by linarith)).ne']
    exact top_le_iff.mp (htop ▸ le_priceOfUnaccountability noiselessTech (fun _ => 1) (by norm_num))

/-! ### Zero-marginal-contribution boundary witness (2-of-3 majority) -/

/-- Under 2-of-3 majority (`t(a) = 1` iff `countTrue a ≥ 2`), active agents in `allTrue` (`k = 3`)
have `marginalContrib = 0`:
1. At unit cost `c = 1`, `optContract`, `optPayment`, and `anonOptPayment` return `none` on `k = 3`
   (rather than `0` via `1 / 0 = 0`), no contract `p : Fin 3 → ℝ` implements `allTrue` as a pure
   Nash equilibrium (`not_isPureNash_of_marginalContrib_eq_zero`), and at `v = 10`
   `agencyPrincipalUtility = 8 = firstBestWelfare` (preventing bogus `10 > 8`).
2. At zero cost `c = 0`, `optContract` takes the explicit zero-cost branch `some (fun _ => 0)` and
   implements `allTrue` as a pure Nash equilibrium. -/
example :
    let majProb : ℕ → ℝ := fun k => if 2 ≤ k then 1 else 0
    let majTech : (Fin 3 → Bool) → ℝ := fun a => majProb (countTrue a)
    let allTrue : Fin 3 → Bool := fun _ => true
    marginalContrib majTech 0 allTrue = 0 ∧
      optContract majTech (fun _ => 1) allTrue = none ∧
      optPayment majTech (fun _ => 1) allTrue = none ∧
      anonOptPayment majProb 1 3 = none ∧
      (∀ p : Fin 3 → ℝ, ¬ (contractCostGame majTech (fun _ => 1) p).IsPureNash allTrue) ∧
      agencyPrincipalUtility majTech (fun _ => 1) 10 = 8 ∧
      firstBestWelfare majTech (fun _ => 1) 10 = 8 ∧
      optContract majTech (fun _ => 0) allTrue = some (fun _ => 0) ∧
      (contractCostGame majTech (fun _ => 0) (fun _ => 0)).IsPureNash allTrue := by
  intro majProb majTech allTrue
  let twoTrue : Fin 3 → Bool := fun i => decide (i.val < 2)
  have hmc3 : marginalContrib majTech 0 allTrue = 0 := by
    rw [anon_marginalContrib (t := majTech) (f := majProb) (fun _ => rfl) (rfl : allTrue 0 = true),
      countTrue_true]
    norm_num [majProb]
  have hnone : optContract majTech (fun _ => 1) allTrue = none :=
    (optContract_eq_none_iff _ _ _).mpr ⟨0, rfl, one_ne_zero, hmc3.le⟩
  have hct2 : countTrue twoTrue = 2 := by
    have hf : Finset.univ.filter (fun i : Fin 3 => twoTrue i = true) = {0, 1} := by
      ext i
      fin_cases i <;> decide
    rw [countTrue_eq, hf]
    decide
  have himpl2 : IsNashImplementable majTech (fun _ => 1) twoTrue := fun i hi => by
    refine Or.inr ?_
    rw [anon_marginalContrib (t := majTech) (f := majProb) (fun _ => rfl) hi, hct2]
    norm_num [majProb]
  have hfb : firstBestWelfare majTech (fun _ => 1) 10 = 8 := by
    rw [firstBestWelfare_anon (t := majTech) (f := majProb) (fun _ => rfl)]
    apply le_antisymm
    · refine Finset.sup'_le ⟨0, Finset.mem_range.mpr (by omega)⟩ _ fun k hk => ?_
      have hkle : k ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      interval_cases k <;> norm_num [majProb]
    · refine le_trans ?_ (Finset.le_sup' (s := Finset.range 4) _
        (Finset.mem_range.mpr (by decide : 2 < 4)))
      norm_num [majProb]
  have hag : agencyPrincipalUtility majTech (fun _ => 1) 10 = 8 := by
    apply le_antisymm
    · exact (agencyPrincipalUtility_le_firstBestWelfare majTech (fun _ => 1)
        (fun a => by dsimp [majTech, majProb]; split_ifs <;> norm_num)
        (fun _ => zero_le_one) 10).trans_eq hfb
    · obtain ⟨u, hu_eq, hu_le⟩ :=
        principalUtility_le_agencyPrincipalUtility majTech (fun _ => 1) himpl2 10
      have hpu2 : principalUtility majTech (fun _ => 1) twoTrue 10 = some 8 := by
        rw [principalUtility_eq, anon_optPayment (t := majTech) (f := majProb) (fun _ => rfl), hct2]
        dsimp only [majTech]
        rw [hct2]
        norm_num [majProb, anonOptPayment_eq, Option.map_some]
      linarith [Option.some.inj (hu_eq.symm.trans hpu2)]
  have hzero_eq : optContract majTech (fun _ => 0) allTrue = some (fun _ => 0) := by
    rw [optContract_eq_some (fun _ _ => Or.inl rfl)]
    simp only [zero_div, ite_self]
  obtain ⟨pz, hpz, _, hnz⟩ := isPureNash_optContract majTech (fun _ => 0) allTrue
    (fun _ _ => Or.inl rfl) (fun _ => le_rfl)
  exact ⟨hmc3, hnone, by simp only [optPayment_eq, hnone, Option.map_none],
    by norm_num [majProb, anonOptPayment_eq],
    fun p => not_isPureNash_of_marginalContrib_eq_zero p (i := 0) rfl hmc3 zero_lt_one,
    hag, hfb, hzero_eq, Option.some.inj (hpz.symm.trans hzero_eq) ▸ hnz⟩

/-- On the pivotal `k = 2` profile `twoTrue = ![true, true, false]` of 2-of-3 majority (where
inactive agent `2` has `marginalContrib majTech 2 twoTrue = 0`), `optContract` evaluates to
`some (fun i => if i.val < 2 then 1 else 0)` and implements `twoTrue` as a pure Nash equilibrium,
`optPayment_le_of_limitedLiability` applies directly under `IsNashImplementable` (certifying that
every limited-liability contract `(p, q)` Nash-implementing `twoTrue` incurs expected payment at
least `2`), and `one_le_priceOfUnaccountability` applies without strict monotonicity. -/
example :
    let majProb : ℕ → ℝ := fun k => if 2 ≤ k then 1 else 0
    let majTech : (Fin 3 → Bool) → ℝ := fun a => majProb (countTrue a)
    let twoTrue : Fin 3 → Bool := fun i => decide (i.val < 2)
    let pTwo : Fin 3 → ℝ := fun i => if i.val < 2 then 1 else 0
    marginalContrib majTech 2 twoTrue = 0 ∧
      optContract majTech (fun _ => 1) twoTrue = some pTwo ∧
      (contractCostGame majTech (fun _ => 1) pTwo).IsPureNash twoTrue ∧
      (∀ p q : Fin 3 → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
        (∀ i b, (if twoTrue i then (1 : ℝ) else 0) -
            (p i * majTech twoTrue + q i * (1 - majTech twoTrue)) ≤
          (if b then 1 else 0) -
            (p i * majTech (Function.update twoTrue i b) +
              q i * (1 - majTech (Function.update twoTrue i b)))) →
        2 ≤ majTech twoTrue * ∑ i, p i + (1 - majTech twoTrue) * ∑ i, q i) ∧
      1 ≤ priceOfUnaccountability majTech (fun _ => 1) := by
  intro majProb majTech twoTrue pTwo
  have hct2 : countTrue twoTrue = 2 := by
    have hf : Finset.univ.filter (fun i : Fin 3 => twoTrue i = true) = {0, 1} := by
      ext i
      fin_cases i <;> decide
    rw [countTrue_eq, hf]
    decide
  have hmc2_inactive : marginalContrib majTech 2 twoTrue = 0 := by
    have hupd_t : Function.update twoTrue 2 true = fun _ => true := funext fun i => by
      fin_cases i <;> decide
    have hupd_f : Function.update twoTrue 2 false = twoTrue :=
      Function.update_eq_self_iff.mpr (by decide)
    rw [marginalContrib_eq, hupd_t, hupd_f]
    dsimp only [majTech]
    rw [countTrue_true, hct2]
    norm_num [majProb]
  have himpl2 : IsNashImplementable majTech (fun _ => 1) twoTrue := fun i hi => by
    refine Or.inr ?_
    rw [anon_marginalContrib (t := majTech) (f := majProb) (fun _ => rfl) hi, hct2]
    norm_num [majProb]
  have hopt2 : optContract majTech (fun _ => 1) twoTrue = some pTwo := by
    rw [optContract_eq_some himpl2]
    congr 1
    funext i
    by_cases hi : i.val < 2
    · rw [anon_marginalContrib (t := majTech) (f := majProb) (fun _ => rfl) (decide_eq_true hi),
        hct2]
      simp only [twoTrue, pTwo, hi, decide_true, ↓reduceIte, majProb]
      norm_num
    · simp only [twoTrue, pTwo, hi, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨p2, hp2, _, hn2⟩ := isPureNash_optContract majTech (fun _ => 1) twoTrue himpl2
    (fun _ => zero_le_one)
  have hmaj2 : majTech twoTrue = 1 := by
    dsimp only [majTech]
    rw [hct2]
    norm_num [majProb]
  refine ⟨hmc2_inactive, hopt2, Option.some.inj (hp2.symm.trans hopt2) ▸ hn2,
    fun p q hp hq hnash => ?_, ?_⟩
  · obtain ⟨pay, hpay, hle⟩ := optPayment_le_of_limitedLiability majTech (fun _ => 1) twoTrue
      himpl2 (hmaj2 ▸ zero_le_one) hmaj2.le hp hq hnash
    have hpay2 : optPayment majTech (fun _ => 1) twoTrue = some 2 := by
      rw [anon_optPayment (t := majTech) (f := majProb) (fun _ => rfl), hct2]
      norm_num [majProb, anonOptPayment_eq]
    linarith [Option.some.inj (hpay.symm.trans hpay2)]
  · exact one_le_priceOfUnaccountability majTech (fun _ => 1)
      (fun a => by dsimp [majTech, majProb]; split_ifs <;> norm_num)
      ⟨twoTrue, by rw [hmaj2]; norm_num⟩ (fun _ => zero_le_one)

/-! ### Negative-marginal-contribution boundary witness (non-monotone technology) -/

/-- Under a non-monotone 1-agent technology (`t(0) = 1 / 2`, `t(1) = 1 / 4`, so `Δ = -1 / 4 < 0`)
at positive effort cost `c = 1 > 0`, `allTrue` is not Nash-implementable (`¬ IsNashImplementable`)
and `optContract`, `optPayment`, `anonOptPayment`, and `principalUtility` all return `none` (ruling
out negative payment `optPayment = some (-1)` and bogus `principalUtility = some (5 / 4) > 1 / 2`),
while `agencyPrincipalUtility = 1 / 2 = firstBestWelfare` at `v = 1`. -/
example :
    let decProb : ℕ → ℝ := fun k => if k = 0 then 1 / 2 else 1 / 4
    let decTech : (Fin 1 → Bool) → ℝ := fun a => decProb (countTrue a)
    let allTrue : Fin 1 → Bool := fun _ => true
    marginalContrib decTech 0 allTrue = -1 / 4 ∧
      ¬ IsNashImplementable decTech (fun _ => 1) allTrue ∧
      optContract decTech (fun _ => 1) allTrue = none ∧
      optPayment decTech (fun _ => 1) allTrue = none ∧
      anonOptPayment decProb 1 1 = none ∧
      principalUtility decTech (fun _ => 1) allTrue 1 = none ∧
      agencyPrincipalUtility decTech (fun _ => 1) 1 = 1 / 2 ∧
      firstBestWelfare decTech (fun _ => 1) 1 = 1 / 2 := by
  intro decProb decTech allTrue
  have hmc : marginalContrib decTech 0 allTrue = -1 / 4 := by
    have ht0 : allTrue 0 = true := rfl
    rw [anon_marginalContrib (t := decTech) (f := decProb) (fun _ => rfl) ht0, countTrue_true]
    norm_num [decProb]
  have hnot_impl : ¬ IsNashImplementable decTech (fun _ => 1) allTrue := by
    intro himpl
    rcases himpl 0 rfl with hc0 | hpos
    · norm_num at hc0
    · linarith
  have hnone : optContract decTech (fun _ => 1) allTrue = none :=
    (optContract_eq_none_iff _ _ _).mpr ⟨0, rfl, one_ne_zero, by linarith⟩
  have hpay_none : optPayment decTech (fun _ => 1) allTrue = none := by
    simp only [optPayment_eq, hnone, Option.map_none]
  have hpu_none : principalUtility decTech (fun _ => 1) allTrue 1 = none := by
    simp only [principalUtility_eq, hpay_none, Option.map_none]
  have hfb : firstBestWelfare decTech (fun _ => 1) 1 = 1 / 2 := by
    rw [firstBestWelfare_anon (t := decTech) (f := decProb) (fun _ => rfl)]
    apply le_antisymm
    · refine Finset.sup'_le ⟨0, Finset.mem_range.mpr (by omega)⟩ _ fun k hk => ?_
      have hkle : k ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      interval_cases k <;> norm_num [decProb]
    · refine le_trans ?_ (Finset.le_sup' (s := Finset.range 2) _
        (Finset.mem_range.mpr (by decide : 0 < 2)))
      norm_num [decProb]
  have hag : agencyPrincipalUtility decTech (fun _ => 1) 1 = 1 / 2 := by
    apply le_antisymm
    · exact (agencyPrincipalUtility_le_firstBestWelfare decTech (fun _ => 1)
        (fun a => by dsimp [decTech, decProb]; split_ifs <;> norm_num)
        (fun _ => zero_le_one) 1).trans_eq hfb
    · obtain ⟨u, hu_eq, hu_le⟩ := principalUtility_le_agencyPrincipalUtility decTech (fun _ => 1)
        (isNashImplementable_false decTech (fun _ => 1)) 1
      have hpu0 : principalUtility decTech (fun _ => 1) (fun _ => false) 1 = some (1 / 2) := by
        simp only [principalUtility_eq, optPayment_false, Option.map_some, sub_zero]
        dsimp only [decTech]
        rw [countTrue_false]
        norm_num [decProb]
      have : u = 1 / 2 := Option.some.inj (hu_eq.symm.trans hpu0)
      linarith
  exact ⟨hmc, hnot_impl, hnone, hpay_none, by norm_num [decProb, anonOptPayment_eq],
    hpu_none, hag, hfb⟩

end CslibFrontierTests.GameTheory.CombinatorialAgency
