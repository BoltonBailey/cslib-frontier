/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.EisenbergGale
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Money-good reduction and the Garg–Kapoor auction algorithm for linear Arrow–Debreu markets

This module formalizes Sections 5.11 and 5.12 of [Vazirani2007] (pp. 121–124):

1. **Money-good reduction from linear Fisher to linear Arrow–Debreu markets ([Vazirani2007],
   Section 5.11, p. 122):** `LinearFisherMarket.toMoneyExchangeMarket` embeds an `m`-buyer,
   `n`-good linear Fisher market into an `(m + 1)`-agent, `(n + 1)`-good `LinearExchangeMarket`
   by adjoining money (`none : Option G`) as an extra good and a seller (`none : Option I`) who
   endows all market goods and derives utility exclusively from money. This reduction is distinct
   from the same-`(I, G)` proportional-endowment embedding `FisherMarket.toExchangeMarket`
   ([CodenottiVaradarajan2007], Section 6.1.7). We prove exact equivalence of equilibria
   (`isEquilibrium_iff_toMoneyExchangeMarket`) and rescaling recovery from any competitive
   equilibrium of the reduced exchange market (`isEquilibrium_of_toMoneyExchangeMarket`).

2. **The Garg–Kapoor `(1 + ε)`-auction algorithm for linear Arrow–Debreu markets ([Vazirani2007],
   Section 5.12, pp. 122–124):** starting from unit prices `p_j = 1` and unsold goods, each
   round processes agents in a fixed order `agents : List I`. Each agent with positive surplus
   spends on a maximum bang-per-buck good `g` by first buying any unsold units at `p_g`, next
   repricing its own holdings from `p_g` to `(1 + ε) p_g`, and then outbidding other holders of `g`
   at `p_g` to acquire units at `(1 + ε) p_g`. When no units of `g` remain unsold or at `p_g`,
   `p_g` is raised to `(1 + ε) p_g`, ending the current iteration and updating agents' endowment
   incomes. When total surplus drops to at most `ε · a_min` at the end of a round, any remaining
   unsold goods are assigned to an arbitrary agent so the market clears exactly.

## Main definitions

* `Cslib.GameTheory.Market.LinearFisherMarket.toMoneyExchangeMarket`,
  `Cslib.GameTheory.Market.LinearFisherMarket.toMoneyAllocation`,
  `Cslib.GameTheory.Market.LinearFisherMarket.toMoneyPrice`: the `(m + 1)`-agent, `(n + 1)`-good
  Fisher-to-Arrow–Debreu money reduction ([Vazirani2007], Section 5.11, p. 122).
* `Cslib.GameTheory.Market.LinearExchangeMarket.optUtility`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.IsApproxEquilibrium`: optimal bundle utility at
  positive prices and the `(1 - ε)^2`-approximate clearing equilibrium notion of [Vazirani2007],
  Section 5.12, p. 122.
* `Cslib.GameTheory.Market.LinearExchangeMarket.AuctionState`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.AuctionInv`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.AuctionIterResult`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.auctionIteration`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.AuctionStats`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.auctionAlgorithm`: state, invariants, per-iteration
  runner, counters, and full deterministic execution of the Garg–Kapoor auction algorithm.

## Main results

* `Cslib.GameTheory.Market.LinearFisherMarket.isEquilibrium_iff_toMoneyExchangeMarket`,
  `Cslib.GameTheory.Market.LinearFisherMarket.isEquilibrium_of_toMoneyExchangeMarket`:
  exact equilibrium correspondence for the Section 5.11 money-good reduction.
* `Cslib.GameTheory.Market.LinearExchangeMarket.auctionIteration_spec`: **Lemma 5.23**
  ([Vazirani2007], p. 123): each iteration executes at most
  `⌊log_{1+ε}(n p_max / (ε a_min))⌋ + 1` rounds (`O((1 / ε) log(n p_max / (ε a_min)))`).
* `Cslib.GameTheory.Market.LinearExchangeMarket.AuctionInv.totalPriceSteps_le`: **Lemma 5.24**
  ([Vazirani2007], p. 123): total price-raising iterations are at most
  `n · ⌊log_{1+ε} p_max⌋` (`O((n / ε) log p_max)`).
* `Cslib.GameTheory.Market.LinearExchangeMarket.AuctionInv.isApproxEquilibrium_finalAllocation`:
  **Lemma 5.25** ([Vazirani2007], p. 124): at termination (`totalSurplus ≤ ε · a_min`), the
  clearing allocation provides every agent utility at least `(1 - ε)^2` times her optimal bundle
  utility at the terminating prices.
* `Cslib.GameTheory.Market.LinearExchangeMarket.auctionAlgorithm_spec`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.auctionAlgorithm_turns_le_real`: **Theorem 5.26**
  ([Vazirani2007], p. 124): for unit-supply linear Arrow–Debreu markets with positive endowments
  and utilities in `[v_min, v_max]`, `auctionAlgorithm` terminates with a `(1 - ε)^2`-approximate
  equilibrium, at least one good at price `1`, all prices bounded by
  `p_max = (1 + ε) v_max / v_min`, and explicit iteration, round, and agent-turn bounds matching
  `O((m n / ε^2) log(v_max / v_min) log(n v_max / (ε a_min v_min)))`. Note that this certifies
  exact combinatorial iteration, round, and agent-turn counts rather than a Word-RAM or
  Turing-machine bit-complexity running time.

## Source notes

Three minor slips in the printed text of [Vazirani2007], Sections 5.11–5.12 (pp. 122–124) are
addressed explicitly:
1. Page 122 prints `a_i = ∑_{j=1}^m e_{ij}` where the sum is over the `n` goods (`G`).
2. Page 122 introduces `u_min, u_max` for minimum and maximum utilities, whereas page 124 writes
   `v_min, v_max`; both denote the same bounds on `E.utility i g`.
3. Page 124 bounds `p_max ≤ v_max / v_min`; because a good's price may be raised by `1 + ε` from
   a pre-raise price `≤ v_max / v_min`, the exact post-raise bound is
   `p_max ≤ (1 + ε) · v_max / v_min`, which changes the logarithmic factor only by an additive `1`.

## References

* [Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market

open Finset

/-! ### Section 5.11: Money-good reduction from linear Fisher to linear Arrow–Debreu -/

namespace LinearFisherMarket

section MoneyReduction

variable {I G : Type*}

/-- **Money-good Fisher-to-Arrow–Debreu reduction** ([Vazirani2007], Section 5.11, p. 122):
adjoin money (`none : Option G`) as the `(n + 1)`-st good and a seller (`none : Option I`) as the
`(m + 1)`-st agent. Each buyer `some i` brings `M.budget i` units of money and values only goods
`some g` according to `M.utility i g`; the seller `none` brings all market goods `M.supply g` and
values only money (`none`) with marginal utility `1`. -/
def toMoneyExchangeMarket (M : LinearFisherMarket I G) :
    LinearExchangeMarket (Option I) (Option G) where
  endowment
    | some i, none => M.budget i
    | some _, some _ => 0
    | none, none => 0
    | none, some g => M.supply g
  utility
    | some _, none => 0
    | some i, some g => M.utility i g
    | none, none => 1
    | none, some _ => 0
  endowment_nonneg i g := by
    cases i <;> cases g
    · exact le_rfl
    · exact M.supply_nonneg _
    · exact M.budget_nonneg _
    · exact le_rfl
  utility_nonneg i g := by
    cases i <;> cases g
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
    · exact M.utility_nonneg _ _

@[simp] theorem toMoneyExchangeMarket_endowment_some_none (M : LinearFisherMarket I G) (i : I) :
    M.toMoneyExchangeMarket.endowment (some i) none = M.budget i := by rfl

@[simp] theorem toMoneyExchangeMarket_endowment_some_some (M : LinearFisherMarket I G) (i : I)
    (g : G) :
    M.toMoneyExchangeMarket.endowment (some i) (some g) = 0 := by rfl

@[simp] theorem toMoneyExchangeMarket_endowment_none_none (M : LinearFisherMarket I G) :
    M.toMoneyExchangeMarket.endowment none none = 0 := by rfl

@[simp] theorem toMoneyExchangeMarket_endowment_none_some (M : LinearFisherMarket I G) (g : G) :
    M.toMoneyExchangeMarket.endowment none (some g) = M.supply g := by rfl

@[simp] theorem toMoneyExchangeMarket_utility_some_none (M : LinearFisherMarket I G) (i : I) :
    M.toMoneyExchangeMarket.utility (some i) none = 0 := by rfl

@[simp] theorem toMoneyExchangeMarket_utility_some_some (M : LinearFisherMarket I G) (i : I)
    (g : G) :
    M.toMoneyExchangeMarket.utility (some i) (some g) = M.utility i g := by rfl

@[simp] theorem toMoneyExchangeMarket_utility_none_none (M : LinearFisherMarket I G) :
    M.toMoneyExchangeMarket.utility none none = 1 := by rfl

@[simp] theorem toMoneyExchangeMarket_utility_none_some (M : LinearFisherMarket I G) (g : G) :
    M.toMoneyExchangeMarket.utility none (some g) = 0 := by rfl

/-- Extend a Fisher allocation `x : I → G → ℝ` to the money-good exchange market by giving each
buyer `some i` bundle `x i` (and zero money) and giving the seller `none` the entire money supply
`M.toFisherMarket.totalBudget` (and zero goods). -/
def toMoneyAllocation [Fintype I] [Fintype G] (M : LinearFisherMarket I G) (x : I → G → ℝ) :
    Option I → Option G → ℝ
  | some i, some g => x i g
  | some _, none => 0
  | none, none => M.toFisherMarket.totalBudget
  | none, some _ => 0

/-- Extend Fisher prices `p : G → ℝ` to the money-good exchange market with money numéraire price
`1`. -/
def toMoneyPrice (p : G → ℝ) : Option G → ℝ
  | none => 1
  | some g => p g

@[simp] theorem toMoneyPrice_none (p : G → ℝ) : toMoneyPrice p none = 1 := by rfl

@[simp] theorem toMoneyPrice_some (p : G → ℝ) (g : G) : toMoneyPrice p (some g) = p g := by rfl

variable [Fintype I] [Fintype G]

theorem toMoneyExchangeMarket_totalSupply_none (M : LinearFisherMarket I G) :
    M.toMoneyExchangeMarket.toExchangeMarket.totalSupply none = M.toFisherMarket.totalBudget := by
  rw [ExchangeMarket.totalSupply_eq_sum, FisherMarket.totalBudget_eq_sum, Fintype.sum_option]
  simp [toMoneyExchangeMarket]

theorem toMoneyExchangeMarket_totalSupply_some (M : LinearFisherMarket I G) (g : G) :
    M.toMoneyExchangeMarket.toExchangeMarket.totalSupply (some g) = M.supply g := by
  rw [ExchangeMarket.totalSupply_eq_sum, Fintype.sum_option]
  simp [toMoneyExchangeMarket]

omit [Fintype I] in
theorem toMoneyExchangeMarket_income_some (M : LinearFisherMarket I G) (p : Option G → ℝ) (i : I) :
    M.toMoneyExchangeMarket.toExchangeMarket.income p (some i) = p none * M.budget i := by
  rw [ExchangeMarket.income_eq, expenditure_eq_sum, Fintype.sum_option]
  simp [toMoneyExchangeMarket]

omit [Fintype I] in
theorem toMoneyExchangeMarket_income_none (M : LinearFisherMarket I G) (p : Option G → ℝ) :
    M.toMoneyExchangeMarket.toExchangeMarket.income p none =
      expenditure (fun g => p (some g)) M.supply := by
  rw [ExchangeMarket.income_eq, expenditure_eq_sum, expenditure_eq_sum, Fintype.sum_option]
  simp [toMoneyExchangeMarket]

/-- In any competitive equilibrium of `M.toMoneyExchangeMarket`, every good desired by some buyer
has strictly positive price. -/
private theorem price_some_pos_of_toMoneyExchangeMarket {M : LinearFisherMarket I G}
    (hgood : ∀ g, ∃ i, 0 < M.utility i g) {x' : Option I → Option G → ℝ} {p' : Option G → ℝ}
    (heq : M.toMoneyExchangeMarket.IsCompetitiveEquilibrium x' p') (g : G) :
    0 < p' (some g) := by
  classical
  obtain ⟨i, hig⟩ := hgood g
  by_contra hnot
  have hpg0 : p' (some g) = 0 := le_antisymm (not_lt.1 hnot) (heq.1 (some g))
  have hdem := Market.mem_demandSet.1
    ((ExchangeMarket.mem_demandSet M.toMoneyExchangeMarket.toExchangeMarket).1
      (heq.2.1 (some i)))
  let b' : Option G → ℝ := fun o => x' (some i) o + if o = some g then 1 else 0
  have hb'_feas : IsBudgetFeasible p'
      (M.toMoneyExchangeMarket.toExchangeMarket.income p' (some i)) b' := by
    refine ⟨fun o => ?_, ?_⟩
    · have h0 := hdem.1.1 o
      by_cases ho : o = some g
      · subst ho; simp [b']; linarith
      · simp [b', ho, h0]
    · have hexp : expenditure p' b' = expenditure p' (x' (some i)) := by
        rw [expenditure_eq_sum, expenditure_eq_sum]
        simp [b', mul_add, Finset.sum_add_distrib, hpg0]
      rw [hexp]
      exact hdem.1.2
  have hle := hdem.2 b' hb'_feas
  have hlt : M.toMoneyExchangeMarket.toExchangeMarket.utility (some i) (x' (some i)) <
      M.toMoneyExchangeMarket.toExchangeMarket.utility (some i) b' := by
    simp only [LinearExchangeMarket.toExchangeMarket_utility, linearUtility_eq_sum, b']
    have hadd : ∑ o : Option G,
        M.toMoneyExchangeMarket.utility (some i) o *
          (x' (some i) o + if o = some g then 1 else 0) =
        (∑ o : Option G, M.toMoneyExchangeMarket.utility (some i) o * x' (some i) o) +
          M.utility i g := by
      simp [mul_add, Finset.sum_add_distrib, toMoneyExchangeMarket]
    linarith
  linarith

/-- **Equilibrium correspondence for the Section 5.11 money-good reduction** ([Vazirani2007],
Section 5.11, p. 122): in a non-degenerate linear Fisher market `M`, `(x, p)` is a Fisher
equilibrium if and only if `(M.toMoneyAllocation x, toMoneyPrice p)` is a competitive equilibrium
of `M.toMoneyExchangeMarket`. -/
theorem isEquilibrium_iff_toMoneyExchangeMarket {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) {x : I → G → ℝ} {p : G → ℝ} :
    M.IsEquilibrium x p ↔
      M.toMoneyExchangeMarket.IsCompetitiveEquilibrium
        (M.toMoneyAllocation x) (toMoneyPrice p) := by
  have hns_opt : ∀ i : Option I, ∃ g : Option G, 0 < M.toMoneyExchangeMarket.utility i g := by
    rintro (_ | i)
    · exact ⟨none, by simp⟩
    · obtain ⟨g, hg⟩ := hnd.buyer_nonsatiated i
      exact ⟨some g, by simpa using hg⟩
  constructor
  · intro heq
    obtain ⟨hp_pos, hx_nn, hclear, hbud, hbpb⟩ :=
      (M.isEquilibrium_iff_bangPerBuck hnd.buyer_nonsatiated hnd.good_desired).1 heq
    have hp'_pos : ∀ g : Option G, 0 < toMoneyPrice p g := by
      rintro (_ | g)
      · exact zero_lt_one
      · exact hp_pos g
    have hval : expenditure p M.supply = M.toFisherMarket.totalBudget := by
      simpa only [LinearFisherMarket.toFisherMarket_supply] using
        heq.expenditure_supply_eq_totalBudget (fun i => by
          rw [LinearFisherMarket.toFisherMarket_utility]
          exact (isLocallyNonsatiated_linearUtility_iff (M.utility i)).2 (hnd.buyer_nonsatiated i))
    rw [LinearExchangeMarket.isCompetitiveEquilibrium_iff_bangPerBuck _ hp'_pos hns_opt]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (_ | i) (_ | g)
      · exact M.toFisherMarket.totalBudget_nonneg
      · exact le_rfl
      · exact le_rfl
      · exact hx_nn i g
    · rintro (_ | g)
      · rw [M.toMoneyExchangeMarket_totalSupply_none, Fintype.sum_option]
        simp [toMoneyAllocation]
      · rw [M.toMoneyExchangeMarket_totalSupply_some, Fintype.sum_option]
        simpa [toMoneyAllocation] using hclear g
    · rintro (_ | i)
      · rw [M.toMoneyExchangeMarket_income_none, expenditure_eq_sum, Fintype.sum_option]
        simp [toMoneyAllocation, toMoneyPrice, hval]
      · rw [M.toMoneyExchangeMarket_income_some, expenditure_eq_sum, Fintype.sum_option]
        have hb := hbud i
        rw [expenditure_eq_sum] at hb
        simpa [toMoneyAllocation, toMoneyPrice] using hb
    · rintro (_ | i) (_ | g) hpos (_ | g')
      · exact le_rfl
      · simp [toMoneyExchangeMarket, toMoneyPrice]
      · simp [toMoneyAllocation] at hpos
      · simp [toMoneyAllocation] at hpos
      · simp [toMoneyAllocation] at hpos
      · simp [toMoneyAllocation] at hpos
      · simp only [toMoneyExchangeMarket_utility_some_none, toMoneyPrice_none, zero_div,
          toMoneyExchangeMarket_utility_some_some, toMoneyPrice_some]
        exact div_nonneg (M.utility_nonneg i g) (hp_pos g).le
      · simpa only [toMoneyExchangeMarket_utility_some_some, toMoneyPrice_some,
          ← LinearFisherMarket.bangPerBuck_eq] using hbpb i g hpos g'
  · intro heq
    have hp_pos : ∀ g : G, 0 < p g := fun g =>
      price_some_pos_of_toMoneyExchangeMarket hnd.good_desired heq g
    have hp'_pos : ∀ g : Option G, 0 < toMoneyPrice p g := by
      rintro (_ | g)
      · exact zero_lt_one
      · exact hp_pos g
    obtain ⟨hx_nn, hclear, hbud, hbpb⟩ :=
      (LinearExchangeMarket.isCompetitiveEquilibrium_iff_bangPerBuck _ hp'_pos hns_opt).1 heq
    rw [M.isEquilibrium_iff_bangPerBuck hnd.buyer_nonsatiated hnd.good_desired]
    refine ⟨hp_pos, fun i g => hx_nn (some i) (some g), fun g => ?_, fun i => ?_,
      fun i g hpos g' => ?_⟩
    · have hcg := hclear (some g)
      rw [M.toMoneyExchangeMarket_totalSupply_some, Fintype.sum_option] at hcg
      simpa [toMoneyAllocation] using hcg
    · have hbi := hbud (some i)
      rw [M.toMoneyExchangeMarket_income_some, expenditure_eq_sum, Fintype.sum_option] at hbi
      rw [expenditure_eq_sum]
      simpa [toMoneyAllocation, toMoneyPrice] using hbi
    · simpa only [LinearFisherMarket.bangPerBuck_eq, toMoneyExchangeMarket_utility_some_some,
        toMoneyPrice_some] using hbpb (some i) (some g) hpos (some g')

/-- **Equilibrium recovery from the Section 5.11 money-good reduction** ([Vazirani2007],
Section 5.11, p. 122): in a non-degenerate linear Fisher market `M`, any competitive equilibrium
`(x', p')` of `M.toMoneyExchangeMarket` with positive money price `0 < p' none` projects directly
to an exact Fisher equilibrium `(fun i g => x' (some i) (some g), fun g => p' (some g) / p' none)`
of `M`. -/
theorem isEquilibrium_of_toMoneyExchangeMarket {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) {x' : Option I → Option G → ℝ} {p' : Option G → ℝ}
    (heq : M.toMoneyExchangeMarket.IsCompetitiveEquilibrium x' p')
    (hp_money : 0 < p' none) :
    M.IsEquilibrium (fun i g => x' (some i) (some g)) (fun g => p' (some g) / p' none) := by
  have hns_opt : ∀ i : Option I, ∃ g : Option G, 0 < M.toMoneyExchangeMarket.utility i g := by
    rintro (_ | i)
    · exact ⟨none, by simp⟩
    · obtain ⟨g, hg⟩ := hnd.buyer_nonsatiated i
      exact ⟨some g, by simpa using hg⟩
  have hp_some_pos : ∀ g : G, 0 < p' (some g) := fun g =>
    price_some_pos_of_toMoneyExchangeMarket hnd.good_desired heq g
  have hp'_pos : ∀ g : Option G, 0 < p' g := by
    rintro (_ | g)
    · exact hp_money
    · exact hp_some_pos g
  obtain ⟨hx_nn, hclear, hbud, hbpb⟩ :=
    (LinearExchangeMarket.isCompetitiveEquilibrium_iff_bangPerBuck _ hp'_pos hns_opt).1 heq
  have hx_none_goods : ∀ g : G, x' none (some g) = 0 := by
    intro g
    by_contra hne
    have hpos : 0 < x' none (some g) := lt_of_le_of_ne (hx_nn none (some g)) (Ne.symm hne)
    have hle := hbpb none (some g) hpos none
    simp only [toMoneyExchangeMarket_utility_none_none, toMoneyExchangeMarket_utility_none_some,
      zero_div] at hle
    exact not_lt_of_ge hle (div_pos one_pos hp_money)
  have hx_some_money : ∀ i : I, x' (some i) none = 0 := by
    intro i
    by_contra hne
    have hpos : 0 < x' (some i) none := lt_of_le_of_ne (hx_nn (some i) none) (Ne.symm hne)
    obtain ⟨g, hig⟩ := hnd.buyer_nonsatiated i
    have hle := hbpb (some i) none hpos (some g)
    simp only [toMoneyExchangeMarket_utility_some_none, toMoneyExchangeMarket_utility_some_some,
      zero_div] at hle
    exact not_lt_of_ge hle (div_pos hig (hp_some_pos g))
  rw [M.isEquilibrium_iff_bangPerBuck hnd.buyer_nonsatiated hnd.good_desired]
  refine ⟨fun g => div_pos (hp_some_pos g) hp_money, fun i g => hx_nn (some i) (some g),
    fun g => ?_, fun i => ?_, fun i g hpos g' => ?_⟩
  · have hcg := hclear (some g)
    rw [M.toMoneyExchangeMarket_totalSupply_some, Fintype.sum_option, hx_none_goods g, zero_add]
      at hcg
    exact hcg
  · have hbi := hbud (some i)
    rw [M.toMoneyExchangeMarket_income_some, expenditure_eq_sum, Fintype.sum_option,
      hx_some_money i, mul_zero, zero_add] at hbi
    have hsum : ∑ g : G, p' (some g) / p' none * x' (some i) (some g) =
        (∑ g : G, p' (some g) * x' (some i) (some g)) / p' none := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
    rw [expenditure_eq_sum, hsum, hbi, mul_div_cancel_left₀ _ hp_money.ne']
  · have hle := hbpb (some i) (some g) hpos (some g')
    simp only [toMoneyExchangeMarket_utility_some_some] at hle
    have h1 : M.utility i g' / (p' (some g') / p' none) =
        p' none * (M.utility i g' / p' (some g')) := by
      field_simp [hp_money.ne', (hp_some_pos g').ne']
    have h2 : M.utility i g / (p' (some g) / p' none) =
        p' none * (M.utility i g / p' (some g)) := by
      field_simp [hp_money.ne', (hp_some_pos g).ne']
    rw [LinearFisherMarket.bangPerBuck_eq, LinearFisherMarket.bangPerBuck_eq, h1, h2]
    exact mul_le_mul_of_nonneg_left hle hp_money.le

end MoneyReduction

end LinearFisherMarket

/-! ### Section 5.12: Garg–Kapoor `(1 + ε)`-auction algorithm for linear Arrow–Debreu markets -/

namespace LinearExchangeMarket

section ApproxEquilibrium

variable {I G : Type*} [Fintype G]

/-- Maximum bang-per-buck `max_g (E.utility i g / p g)` of trader `i` at prices `p` (`0` when `G`
is empty). -/
noncomputable def maxBangPerBuck (E : LinearExchangeMarket I G) (p : G → ℝ) (i : I) : ℝ :=
  if hG : (Finset.univ : Finset G).Nonempty then
    Finset.univ.sup' hG fun g => E.utility i g / p g
  else 0

theorem div_price_le_maxBangPerBuck (E : LinearExchangeMarket I G) (p : G → ℝ) (i : I) (g : G) :
    E.utility i g / p g ≤ E.maxBangPerBuck p i := by
  have hG : (Finset.univ : Finset G).Nonempty := ⟨g, Finset.mem_univ g⟩
  simpa only [maxBangPerBuck, hG, ↓reduceDIte] using
    Finset.le_sup' (fun g' => E.utility i g' / p g') (Finset.mem_univ g)

theorem maxBangPerBuck_nonneg (E : LinearExchangeMarket I G) {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (i : I) : 0 ≤ E.maxBangPerBuck p i := by
  by_cases hG : (Finset.univ : Finset G).Nonempty
  · obtain ⟨g, _⟩ := hG
    exact (div_nonneg (E.utility_nonneg i g) (hp g).le).trans (E.div_price_le_maxBangPerBuck p i g)
  · simp [maxBangPerBuck, hG]

theorem exists_eq_maxBangPerBuck [Nonempty G] (E : LinearExchangeMarket I G) (p : G → ℝ) (i : I) :
    ∃ g : G, E.utility i g / p g = E.maxBangPerBuck p i := by
  have hG : (Finset.univ : Finset G).Nonempty := Finset.univ_nonempty
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_sup' hG (fun g' => E.utility i g' / p g')
  exact ⟨g, by simpa only [maxBangPerBuck, hG, ↓reduceDIte] using hg.symm⟩

theorem maxBangPerBuck_le [Nonempty G] (E : LinearExchangeMarket I G) (p : G → ℝ) (i : I) {c : ℝ}
    (hc : ∀ g, E.utility i g / p g ≤ c) : E.maxBangPerBuck p i ≤ c := by
  have hG : (Finset.univ : Finset G).Nonempty := Finset.univ_nonempty
  simpa only [maxBangPerBuck, hG, ↓reduceDIte] using
    Finset.sup'_le hG (fun g => E.utility i g / p g) fun g _ => hc g

/-- Optimal bundle utility `income p i * max_g (u_{i g} / p_g)` achievable by trader `i` within her
budget at prices `p`. -/
noncomputable def optUtility (E : LinearExchangeMarket I G) (p : G → ℝ) (i : I) : ℝ :=
  E.toExchangeMarket.income p i * E.maxBangPerBuck p i

theorem optUtility_eq (E : LinearExchangeMarket I G) (p : G → ℝ) (i : I) :
    E.optUtility p i = E.toExchangeMarket.income p i * E.maxBangPerBuck p i := by rfl

theorem linearUtility_le_optUtility (E : LinearExchangeMarket I G) {p : G → ℝ} (hp : ∀ g, 0 < p g)
    {i : I} {b : G → ℝ}
    (hb : IsBudgetFeasible p (E.toExchangeMarket.income p i) b) :
    linearUtility (E.utility i) b ≤ E.optUtility p i := by
  have h1 : linearUtility (E.utility i) b ≤ expenditure p b * E.maxBangPerBuck p i := by
    rw [linearUtility_eq_sum, expenditure_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun g _ => ?_
    have hle : E.utility i g ≤ p g * E.maxBangPerBuck p i := by
      have h := E.div_price_le_maxBangPerBuck p i g
      rwa [div_le_iff₀ (hp g), mul_comm] at h
    calc E.utility i g * b g
        ≤ (p g * E.maxBangPerBuck p i) * b g := mul_le_mul_of_nonneg_right hle (hb.1 g)
      _ = p g * b g * E.maxBangPerBuck p i := by ring
  exact h1.trans (mul_le_mul_of_nonneg_right hb.2 (E.maxBangPerBuck_nonneg hp i))

theorem exists_isBudgetFeasible_eq_optUtility [Nonempty G]
    (E : LinearExchangeMarket I G) {p : G → ℝ} (hp : ∀ g, 0 < p g) (i : I) :
    ∃ b : G → ℝ, IsBudgetFeasible p (E.toExchangeMarket.income p i) b ∧
      linearUtility (E.utility i) b = E.optUtility p i := by
  classical
  obtain ⟨g₀, hg₀⟩ := E.exists_eq_maxBangPerBuck p i
  have hinc : 0 ≤ E.toExchangeMarket.income p i :=
    E.toExchangeMarket.income_nonneg (fun g => (hp g).le) i
  refine ⟨fun g => if g = g₀ then E.toExchangeMarket.income p i / p g₀ else 0, ⟨?_, ?_⟩, ?_⟩
  · intro g
    by_cases hg : g = g₀
    · simp only [hg, ↓reduceIte]; exact div_nonneg hinc (hp g₀).le
    · simp [hg]
  · rw [expenditure_eq_sum]
    simp [mul_div_cancel₀ _ (hp g₀).ne']
  · rw [linearUtility_eq_sum, optUtility, ← hg₀]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- **Approximate market equilibrium** of [Vazirani2007], Section 5.12, p. 122: strictly positive
prices `p` and a nonnegative market-clearing allocation `x` (`∑ i, x i g = totalSupply g`) such
that every agent obtains utility at least `(1 - ε)^2` times the utility of her optimal bundle at
prices `p`. -/
@[expose] def IsApproxEquilibrium [Fintype I] (E : LinearExchangeMarket I G) (ε : ℝ)
    (x : I → G → ℝ) (p : G → ℝ) : Prop :=
  (∀ g, 0 < p g) ∧
    (∀ i g, 0 ≤ x i g) ∧
    (∀ g, ∑ i : I, x i g = E.toExchangeMarket.totalSupply g) ∧
    (∀ i, (1 - ε) ^ 2 * E.optUtility p i ≤ linearUtility (E.utility i) (x i))

end ApproxEquilibrium

/-! ### Auction state, invariants, and single-agent operations -/

/-- State of the Garg–Kapoor `(1 + ε)`-auction algorithm ([Vazirani2007], Section 5.12, pp.
122–123): current base prices `price`, quantities `low` held at `price g`, quantities `high` held
at `(1 + ε) * price g`, and per-good price-raise counts `priceSteps`. -/
structure AuctionState (I G : Type*) where
  /-- Current base price `p_g` of good `g`. -/
  price : G → ℝ
  /-- Quantity of good `g` held by agent `i` at base price `p_g`. -/
  low : I → G → ℝ
  /-- Quantity of good `g` held by agent `i` at elevated price `(1 + ε) p_g`. -/
  high : I → G → ℝ
  /-- Number of `(1 + ε)` price raises executed on good `g` so far. -/
  priceSteps : G → ℕ

namespace AuctionState

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Initial auction state: unit prices `1`, zero allocations, zero price raises
([Vazirani2007], Section 5.12, p. 122). -/
def init : AuctionState I G where
  price _ := 1
  low _ _ := 0
  high _ _ := 0
  priceSteps _ := 0

/-- Unsold fraction `1 - ∑ i, (low i g + high i g)` of unit-supply good `g`. -/
def unsold (s : AuctionState I G) (g : G) : ℝ :=
  1 - ∑ i : I, (s.low i g + s.high i g)

/-- Money spent by agent `i` on current holdings at their respective purchase tiers `p_g` and
`(1 + ε) p_g`. -/
def spent (ε : ℝ) (s : AuctionState I G) (i : I) : ℝ :=
  ∑ g : G, (s.low i g * s.price g + s.high i g * ((1 + ε) * s.price g))

/-- Surplus (unspent) money of agent `i` relative to endowment value at current prices. -/
def surplus (E : LinearExchangeMarket I G) (ε : ℝ) (s : AuctionState I G) (i : I) : ℝ :=
  E.toExchangeMarket.income s.price i - s.spent ε i

/-- Total surplus (unspent) money across all agents. -/
def totalSurplus (E : LinearExchangeMarket I G) (ε : ℝ) (s : AuctionState I G) : ℝ :=
  ∑ i : I, s.surplus E ε i

/-- Total number of price-raising iterations executed across all goods. -/
def totalPriceSteps (s : AuctionState I G) : ℕ :=
  ∑ g : G, s.priceSteps g

/-- Clearing allocation obtained at termination by giving any remaining unsold goods to an
arbitrary designated agent `i₀` ([Vazirani2007], Section 5.12, p. 123). -/
def finalAllocation [DecidableEq I] (s : AuctionState I G) (i₀ : I) (i : I) (g : G) : ℝ :=
  s.low i g + s.high i g + if i = i₀ then s.unsold g else 0

/-- Exact conservation identity relating total agent surplus to unsold goods and `(1 + ε)`-tier
holdings in a unit-supply exchange market. -/
theorem totalSurplus_eq (E : LinearExchangeMarket I G)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1) (ε : ℝ) (s : AuctionState I G) :
    s.totalSurplus E ε =
      (∑ g : G, s.unsold g * s.price g) - ε * ∑ g : G, (∑ i : I, s.high i g) * s.price g := by
  have hinc : ∑ i : I, E.toExchangeMarket.income s.price i = ∑ g : G, s.price g := by
    rw [E.toExchangeMarket.sum_income s.price, expenditure_eq_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hunit g, mul_one]
  have hsp : ∑ i : I, s.spent ε i =
      (∑ g : G, (∑ i : I, (s.low i g + s.high i g)) * s.price g) +
        ε * ∑ g : G, (∑ i : I, s.high i g) * s.price g := by
    calc ∑ i : I, s.spent ε i
        = ∑ i : I, ∑ g : G, (s.low i g * s.price g + s.high i g * ((1 + ε) * s.price g)) := rfl
      _ = ∑ g : G, ∑ i : I, (s.low i g * s.price g + s.high i g * ((1 + ε) * s.price g)) :=
            Finset.sum_comm
      _ = ∑ g : G, ((∑ i : I, (s.low i g + s.high i g)) * s.price g +
            ε * ((∑ i : I, s.high i g) * s.price g)) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            have hL : (∑ i : I, (s.low i g + s.high i g)) * s.price g =
                (∑ i : I, s.low i g * s.price g) + ∑ i : I, s.high i g * s.price g := by
              rw [Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.sum_mul]
            have hR : ∑ i : I, (s.low i g * s.price g + s.high i g * ((1 + ε) * s.price g)) =
                (∑ i : I, s.low i g * s.price g) + (∑ i : I, s.high i g * s.price g) +
                  ε * ((∑ i : I, s.high i g) * s.price g) := by
              rw [Finset.sum_add_distrib, add_assoc]
              congr 1
              rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [hL, hR]
      _ = (∑ g : G, (∑ i : I, (s.low i g + s.high i g)) * s.price g) +
            ε * ∑ g : G, (∑ i : I, s.high i g) * s.price g := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [totalSurplus, show (∑ i : I, s.surplus E ε i) =
      (∑ i : I, E.toExchangeMarket.income s.price i) - ∑ i : I, s.spent ε i by
      simp [surplus, Finset.sum_sub_distrib], hinc, hsp]
  have hun : ∑ g : G, s.unsold g * s.price g =
      (∑ g : G, s.price g) - ∑ g : G, (∑ i : I, (s.low i g + s.high i g)) * s.price g := by
    simp only [unsold, sub_mul, one_mul, Finset.sum_sub_distrib]
  linarith

end AuctionState

/-- Core invariant maintained at every step of the Garg–Kapoor auction algorithm ([Vazirani2007],
Section 5.12, pp. 122–124). -/
structure AuctionInv {I G : Type*} [Fintype I] [Fintype G]
    (E : LinearExchangeMarket I G) (ε : ℝ) (s : AuctionState I G) : Prop where
  /-- Every price equals `(1 + ε) ^ priceSteps g`. -/
  price_eq_pow : ∀ g, s.price g = (1 + ε) ^ s.priceSteps g
  /-- Base-tier holdings are nonnegative. -/
  low_nonneg : ∀ i g, 0 ≤ s.low i g
  /-- Elevated-tier holdings are nonnegative. -/
  high_nonneg : ∀ i g, 0 ≤ s.high i g
  /-- Unsold quantities are nonnegative (`∑ i, (low i g + high i g) ≤ 1`). -/
  unsold_nonneg : ∀ g, 0 ≤ s.unsold g
  /-- Every good whose price has risen above `1` is completely sold. -/
  unsold_eq_zero_of_one_lt : ∀ g, 1 < s.price g → s.unsold g = 0
  /-- Every agent's surplus money is nonnegative. -/
  surplus_nonneg : ∀ i, 0 ≤ s.surplus E ε i
  /-- At least one good stays at unit price `1` whenever `G` is nonempty. -/
  exists_price_eq_one : Nonempty G → ∃ g, s.price g = 1
  /-- Every base-tier holding is within a `(1 + ε)` factor of optimal bang-per-buck. -/
  low_bpb : ∀ i g, 0 < s.low i g →
    ∀ g', E.utility i g' / s.price g' ≤ (1 + ε) * (E.utility i g / s.price g)
  /-- Every elevated-tier holding achieves exact optimal bang-per-buck at current base prices. -/
  high_bpb : ∀ i g, 0 < s.high i g →
    ∀ g', E.utility i g' / s.price g' ≤ E.utility i g / s.price g

namespace AuctionInv

variable {I G : Type*} [Fintype I] [Fintype G] {E : LinearExchangeMarket I G} {ε : ℝ}
  {s : AuctionState I G}

theorem one_le_price (hinv : AuctionInv E ε s) (hε : 0 < ε) (g : G) : 1 ≤ s.price g := by
  rw [hinv.price_eq_pow g]
  exact one_le_pow₀ (by linarith)

theorem price_pos (hinv : AuctionInv E ε s) (hε : 0 < ε) (g : G) : 0 < s.price g :=
  lt_of_lt_of_le zero_lt_one (hinv.one_le_price hε g)

theorem totalSurplus_nonneg (hinv : AuctionInv E ε s) : 0 ≤ s.totalSurplus E ε :=
  Finset.sum_nonneg fun i _ => hinv.surplus_nonneg i

theorem totalSurplus_le_sum_price (hinv : AuctionInv E ε s)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1) (hε : 0 < ε) :
    s.totalSurplus E ε ≤ ∑ g : G, s.price g := by
  rw [s.totalSurplus_eq E hunit ε]
  have h1 : ∑ g : G, s.unsold g * s.price g ≤ ∑ g : G, s.price g := by
    refine Finset.sum_le_sum fun g _ => ?_
    have hun_le : s.unsold g ≤ 1 := by
      rw [AuctionState.unsold]
      have hnn : 0 ≤ ∑ i : I, (s.low i g + s.high i g) :=
        Finset.sum_nonneg fun i _ => add_nonneg (hinv.low_nonneg i g) (hinv.high_nonneg i g)
      linarith
    nlinarith [hinv.price_pos hε g]
  have h2 : 0 ≤ ε * ∑ g : G, (∑ i : I, s.high i g) * s.price g :=
    mul_nonneg hε.le (Finset.sum_nonneg fun g _ =>
      mul_nonneg (Finset.sum_nonneg fun i _ => hinv.high_nonneg i g) (hinv.price_pos hε g).le)
  linarith

theorem totalSurplus_le_card_mul_pmax (hinv : AuctionInv E ε s)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1) (hε : 0 < ε) {pmax : ℝ}
    (hpmax : ∀ g, s.price g ≤ pmax) :
    s.totalSurplus E ε ≤ (Fintype.card G : ℝ) * pmax := by
  calc s.totalSurplus E ε
      ≤ ∑ g : G, s.price g := hinv.totalSurplus_le_sum_price hunit hε
    _ ≤ ∑ _g : G, pmax := Finset.sum_le_sum fun g _ => hpmax g
    _ = (Fintype.card G : ℝ) * pmax := by simp

/-- **Lemma 5.24** ([Vazirani2007], Section 5.12, p. 123): if every good's price is bounded above
by `pmax`, then the total number of `(1 + ε)` price raises across all goods is at most
`n · ⌊log pmax / log (1 + ε)⌋`. -/
theorem totalPriceSteps_le (hinv : AuctionInv E ε s) (hε : 0 < ε) {pmax : ℝ}
    (hpmax : ∀ g, s.price g ≤ pmax) :
    s.totalPriceSteps ≤ Fintype.card G * Nat.floor (Real.log pmax / Real.log (1 + ε)) := by
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hstep : ∀ g : G, s.priceSteps g ≤ Nat.floor (Real.log pmax / Real.log (1 + ε)) := by
    intro g
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlog_pos]
    have hpow : (1 + ε) ^ s.priceSteps g ≤ pmax := hinv.price_eq_pow g ▸ hpmax g
    have hpow_pos : 0 < (1 + ε) ^ s.priceSteps g := pow_pos (by linarith) _
    calc (s.priceSteps g : ℝ) * Real.log (1 + ε)
        = Real.log ((1 + ε) ^ s.priceSteps g) := (Real.log_pow (1 + ε) (s.priceSteps g)).symm
      _ ≤ Real.log pmax := Real.log_le_log hpow_pos hpow
  calc s.totalPriceSteps
      = ∑ g : G, s.priceSteps g := rfl
    _ ≤ ∑ _g : G, Nat.floor (Real.log pmax / Real.log (1 + ε)) :=
          Finset.sum_le_sum fun g _ => hstep g
    _ = Fintype.card G * Nat.floor (Real.log pmax / Real.log (1 + ε)) := by simp

/-- Elementary lower bound `ε / 2 ≤ log (1 + ε)` for `0 < ε ≤ 1`. -/
private theorem half_le_log_one_add {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + ε by linarith)
  have h2 : ε / 2 ≤ 1 - (1 + ε)⁻¹ := by
    have hpos : 0 < 1 + ε := by linarith
    rw [show (1 : ℝ) - (1 + ε)⁻¹ = ε / (1 + ε) by field_simp; ring]
    rw [div_le_div_iff₀ two_pos hpos]
    nlinarith
  exact h2.trans h1

/-- Elementary `(2 n / ε) log pmax` real bound from Lemma 5.24 when `0 < ε ≤ 1`. -/
theorem totalPriceSteps_le_real (hinv : AuctionInv E ε s) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {pmax : ℝ} (hpmax1 : 1 ≤ pmax) (hpmax : ∀ g, s.price g ≤ pmax) :
    (s.totalPriceSteps : ℝ) ≤ (2 * (Fintype.card G : ℝ) / ε) * Real.log pmax := by
  have hnat : (s.totalPriceSteps : ℝ) ≤
      (Fintype.card G : ℝ) * (Real.log pmax / Real.log (1 + ε)) := by
    have h := hinv.totalPriceSteps_le hε hpmax
    have hfloor_nn : 0 ≤ Real.log pmax / Real.log (1 + ε) :=
      div_nonneg (Real.log_nonneg hpmax1) (Real.log_pos (by linarith)).le
    calc (s.totalPriceSteps : ℝ)
        ≤ (Fintype.card G : ℝ) * (Nat.floor (Real.log pmax / Real.log (1 + ε)) : ℝ) := by
            exact_mod_cast h
      _ ≤ (Fintype.card G : ℝ) * (Real.log pmax / Real.log (1 + ε)) :=
            mul_le_mul_of_nonneg_left (Nat.floor_le hfloor_nn) (Nat.cast_nonneg _)
  have hlog_ge : ε / 2 ≤ Real.log (1 + ε) := half_le_log_one_add hε hε1
  have hdiv : Real.log pmax / Real.log (1 + ε) ≤ (2 / ε) * Real.log pmax := by
    have hlog_nn : 0 ≤ Real.log pmax := Real.log_nonneg hpmax1
    calc Real.log pmax / Real.log (1 + ε)
        ≤ Real.log pmax / (ε / 2) :=
            div_le_div_of_nonneg_left hlog_nn (by positivity) hlog_ge
      _ = (2 / ε) * Real.log pmax := by ring
  calc (s.totalPriceSteps : ℝ)
      ≤ (Fintype.card G : ℝ) * (Real.log pmax / Real.log (1 + ε)) := hnat
    _ ≤ (Fintype.card G : ℝ) * ((2 / ε) * Real.log pmax) :=
          mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
    _ = (2 * (Fintype.card G : ℝ) / ε) * Real.log pmax := by ring

/-- Pre-redistribution holdings `low + high` deliver utility at least
`(spent i / (1 + ε)) * maxBangPerBuck`. -/
theorem linearUtility_holdings_ge (hinv : AuctionInv E ε s) (hε : 0 < ε) (i : I) :
    (s.spent ε i / (1 + ε)) * E.maxBangPerBuck s.price i ≤
      linearUtility (E.utility i) (fun g => s.low i g + s.high i g) := by
  have h1ε : 0 < 1 + ε := by linarith
  rw [AuctionState.spent, Finset.sum_div, Finset.sum_mul, linearUtility_eq_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  have hpg : 0 < s.price g := hinv.price_pos hε g
  have hlow : s.low i g * s.price g / (1 + ε) * E.maxBangPerBuck s.price i ≤
      E.utility i g * s.low i g := by
    rcases (hinv.low_nonneg i g).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hle : E.maxBangPerBuck s.price i ≤ (1 + ε) * (E.utility i g / s.price g) := by
        by_cases hG : (Finset.univ : Finset G).Nonempty
        · simp only [maxBangPerBuck, hG, ↓reduceDIte]
          exact Finset.sup'_le hG _ fun g' _ => hinv.low_bpb i g hpos g'
        · exfalso
          exact hG ⟨g, Finset.mem_univ g⟩
      have hmul := mul_le_mul_of_nonneg_left hle
        (div_nonneg (mul_nonneg hpos.le hpg.le) h1ε.le)
      have hsimp : s.low i g * s.price g / (1 + ε) * ((1 + ε) * (E.utility i g / s.price g)) =
          E.utility i g * s.low i g := by
        field_simp [h1ε.ne', hpg.ne']
      linarith
  have hhigh : s.high i g * ((1 + ε) * s.price g) / (1 + ε) * E.maxBangPerBuck s.price i ≤
      E.utility i g * s.high i g := by
    rcases (hinv.high_nonneg i g).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hle : E.maxBangPerBuck s.price i ≤ E.utility i g / s.price g := by
        by_cases hG : (Finset.univ : Finset G).Nonempty
        · simp only [maxBangPerBuck, hG, ↓reduceDIte]
          exact Finset.sup'_le hG _ fun g' _ => hinv.high_bpb i g hpos g'
        · exfalso
          exact hG ⟨g, Finset.mem_univ g⟩
      have hmul := mul_le_mul_of_nonneg_left hle
        (div_nonneg (mul_nonneg hpos.le (mul_nonneg h1ε.le hpg.le)) h1ε.le)
      have hsimp : s.high i g * ((1 + ε) * s.price g) / (1 + ε) * (E.utility i g / s.price g) =
          E.utility i g * s.high i g := by
        field_simp [h1ε.ne', hpg.ne']
      linarith
  have hsplit : (s.low i g * s.price g + s.high i g * ((1 + ε) * s.price g)) / (1 + ε) *
      E.maxBangPerBuck s.price i =
      s.low i g * s.price g / (1 + ε) * E.maxBangPerBuck s.price i +
      s.high i g * ((1 + ε) * s.price g) / (1 + ε) * E.maxBangPerBuck s.price i := by
    ring
  rw [hsplit, mul_add]
  linarith

/-- **Lemma 5.25** ([Vazirani2007], Section 5.12, p. 124): once `totalSurplus ≤ ε * amin` (where
every agent's total endowment satisfies `amin ≤ ∑ g, E.endowment i g`), assigning any remaining
unsold goods to `i₀` produces an exact market-clearing `(1 - ε)^2`-approximate equilibrium
(`E.IsApproxEquilibrium ε (s.finalAllocation i₀) s.price`). -/
theorem isApproxEquilibrium_finalAllocation [DecidableEq I] (hinv : AuctionInv E ε s)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {amin : ℝ}
    (hamin : ∀ i, amin ≤ ∑ g : G, E.endowment i g)
    (hstop : s.totalSurplus E ε ≤ ε * amin) (i₀ : I) :
    E.IsApproxEquilibrium ε (s.finalAllocation i₀) s.price := by
  have h1ε : 0 < 1 + ε := by linarith
  refine ⟨hinv.price_pos hε, fun i g => ?_, fun g => ?_, fun i => ?_⟩
  · simp only [AuctionState.finalAllocation]
    split_ifs
    · exact add_nonneg (add_nonneg (hinv.low_nonneg i g) (hinv.high_nonneg i g))
        (hinv.unsold_nonneg g)
    · linarith [hinv.low_nonneg i g, hinv.high_nonneg i g]
  · rw [hunit g]
    simp only [AuctionState.finalAllocation, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, AuctionState.unsold]
    ring
  · have hinc_ge : amin ≤ E.toExchangeMarket.income s.price i := by
      rw [ExchangeMarket.income_eq, expenditure_eq_sum]
      simp only [LinearExchangeMarket.toExchangeMarket_endowment]
      calc amin
          ≤ ∑ g : G, E.endowment i g := hamin i
        _ = ∑ g : G, 1 * E.endowment i g := by simp
        _ ≤ ∑ g : G, s.price g * E.endowment i g :=
              Finset.sum_le_sum fun g _ =>
                mul_le_mul_of_nonneg_right (hinv.one_le_price hε g) (E.endowment_nonneg i g)
    have hsur_le : s.surplus E ε i ≤ ε * E.toExchangeMarket.income s.price i := by
      have hsingle : s.surplus E ε i ≤ s.totalSurplus E ε :=
        Finset.single_le_sum (fun j _ => hinv.surplus_nonneg j) (Finset.mem_univ i)
      exact hsingle.trans (hstop.trans (mul_le_mul_of_nonneg_left hinc_ge hε.le))
    have hsp_ge : (1 - ε) * E.toExchangeMarket.income s.price i ≤ s.spent ε i := by
      have hdef : s.surplus E ε i = E.toExchangeMarket.income s.price i - s.spent ε i := rfl
      linarith
    have hratio : (1 - ε) ^ 2 ≤ (1 - ε) / (1 + ε) := by
      rw [le_div_iff₀ h1ε]
      have hsq : 0 ≤ (1 - ε) * ε ^ 2 := mul_nonneg (by linarith) (sq_nonneg ε)
      nlinarith
    have hα_nn : 0 ≤ E.maxBangPerBuck s.price i := E.maxBangPerBuck_nonneg (hinv.price_pos hε) i
    have hinc_nn : 0 ≤ E.toExchangeMarket.income s.price i :=
      E.toExchangeMarket.income_nonneg (fun g => (hinv.price_pos hε g).le) i
    have hopt_nn : 0 ≤ E.optUtility s.price i := mul_nonneg hinc_nn hα_nn
    have h1 : (1 - ε) ^ 2 * E.optUtility s.price i ≤
        (s.spent ε i / (1 + ε)) * E.maxBangPerBuck s.price i := by
      calc (1 - ε) ^ 2 * E.optUtility s.price i
          ≤ ((1 - ε) / (1 + ε)) * E.optUtility s.price i :=
              mul_le_mul_of_nonneg_right hratio hopt_nn
        _ = ((1 - ε) * E.toExchangeMarket.income s.price i / (1 + ε)) *
              E.maxBangPerBuck s.price i := by
              rw [optUtility]; ring
        _ ≤ (s.spent ε i / (1 + ε)) * E.maxBangPerBuck s.price i :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsp_ge h1ε.le) hα_nn
    have h2 : linearUtility (E.utility i) (fun g => s.low i g + s.high i g) ≤
        linearUtility (E.utility i) (s.finalAllocation i₀ i) := by
      rw [linearUtility_eq_sum, linearUtility_eq_sum]
      refine Finset.sum_le_sum fun g _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (E.utility_nonneg i g)
      simp only [AuctionState.finalAllocation]
      split_ifs
      · linarith [hinv.unsold_nonneg g]
      · linarith
    exact (h1.trans (hinv.linearUtility_holdings_ge hε i)).trans h2

/-- Pre-redistribution holdings `low + high` are budget-feasible at current prices `s.price`. -/
theorem isBudgetFeasible_holdings (hinv : AuctionInv E ε s) (hε : 0 < ε) (i : I) :
    IsBudgetFeasible s.price (E.toExchangeMarket.income s.price i)
      (fun g => s.low i g + s.high i g) := by
  refine ⟨fun g => add_nonneg (hinv.low_nonneg i g) (hinv.high_nonneg i g), ?_⟩
  have hle : expenditure s.price (fun g => s.low i g + s.high i g) ≤ s.spent ε i := by
    rw [expenditure_eq_sum, AuctionState.spent]
    refine Finset.sum_le_sum fun g _ => ?_
    have h1 : 0 ≤ ε * s.high i g * s.price g :=
      mul_nonneg (mul_nonneg hε.le (hinv.high_nonneg i g)) (hinv.price_pos hε g).le
    nlinarith
  have hsur : 0 ≤ E.toExchangeMarket.income s.price i - s.spent ε i := hinv.surplus_nonneg i
  linarith

/-- Whenever every good with price `> 1` is fully sold and some good `g` has `∑ i, high i g = 1`
(hence `unsold g = 0`), there exists another good `g₀ ≠ g` with `s.price g₀ = 1` (so not all
goods can rise above `1`). -/
theorem exists_ne_price_eq_one_of_sum_high_eq_one (hinv : AuctionInv E ε s)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1) (hε : 0 < ε) {g : G}
    (hun0 : s.unsold g = 0) (hhigh : ∑ i : I, s.high i g = 1) :
    ∃ g₀ : G, g₀ ≠ g ∧ s.price g₀ = 1 := by
  have htot := hinv.totalSurplus_nonneg
  rw [s.totalSurplus_eq E hunit ε] at htot
  have hpos_high : 0 < ε * ∑ g' : G, (∑ i : I, s.high i g') * s.price g' := by
    refine mul_pos hε ?_
    have hterm : 0 < (∑ i : I, s.high i g) * s.price g := by
      rw [hhigh, one_mul]
      exact hinv.price_pos hε g
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun g' _ => mul_nonneg (Finset.sum_nonneg fun i _ => hinv.high_nonneg i g')
        (hinv.price_pos hε g').le)
      (Finset.mem_univ g))
  have hsum_un_pos : 0 < ∑ g' : G, s.unsold g' * s.price g' := by linarith
  have hex_pos : ∃ g₀ ∈ (Finset.univ : Finset G), 0 < s.unsold g₀ * s.price g₀ := by
    by_contra hall
    push Not at hall
    have hle : ∑ g' : G, s.unsold g' * s.price g' ≤ 0 :=
      Finset.sum_nonpos fun g' hg' => hall g' hg'
    linarith
  obtain ⟨g₀, _, hg₀_pos⟩ := hex_pos
  have hun_pos : 0 < s.unsold g₀ := pos_of_mul_pos_left hg₀_pos (hinv.price_pos hε g₀).le
  have hne : g₀ ≠ g := fun h => by rw [h, hun0] at hun_pos; exact lt_irrefl _ hun_pos
  refine ⟨g₀, hne, le_antisymm ?_ (hinv.one_le_price hε g₀)⟩
  by_contra hlt
  have h0 := hinv.unsold_eq_zero_of_one_lt g₀ (not_le.1 hlt)
  linarith

/-- Initial auction state satisfies `AuctionInv`. -/
theorem init_inv (E : LinearExchangeMarket I G) : AuctionInv E ε AuctionState.init where
  price_eq_pow _ := by simp [AuctionState.init]
  low_nonneg _ _ := le_rfl
  high_nonneg _ _ := le_rfl
  unsold_nonneg _ := by simp [AuctionState.unsold, AuctionState.init]
  unsold_eq_zero_of_one_lt _ h := by simp [AuctionState.init] at h
  surplus_nonneg i := by
    simp only [AuctionState.surplus, AuctionState.spent, AuctionState.init, zero_mul, add_zero,
      Finset.sum_const_zero, sub_zero]
    exact E.toExchangeMarket.income_nonneg (fun _ => zero_le_one) i
  exists_price_eq_one hG := by
    obtain ⟨g⟩ := hG
    exact ⟨g, rfl⟩
  low_bpb _ _ h := by simp [AuctionState.init] at h
  high_bpb _ _ h := by simp [AuctionState.init] at h

end AuctionInv

/-! ### Elementary transitions: buy unsold, upgrade own holding, outbid, raise price -/

section Transitions

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Deterministic choice of an optimal bang-per-buck good for agent `i` at prices `p`. -/
private noncomputable def bestGood [Nonempty G] (E : LinearExchangeMarket I G) (p : G → ℝ)
    (i : I) : G :=
  Classical.choose (E.exists_eq_maxBangPerBuck p i)

omit [Fintype I] in
private theorem bestGood_bpb [Nonempty G] (E : LinearExchangeMarket I G) (p : G → ℝ)
    (i : I) (g' : G) :
    E.utility i g' / p g' ≤ E.utility i (bestGood E p i) / p (bestGood E p i) := by
  have h : E.utility i (bestGood E p i) / p (bestGood E p i) = E.maxBangPerBuck p i :=
    Classical.choose_spec (E.exists_eq_maxBangPerBuck p i)
  rw [h]
  exact E.div_price_le_maxBangPerBuck p i g'

variable [DecidableEq I] [DecidableEq G]

/-- Stage 1 of agent `i`'s turn on optimal good `g`: buy as much of `s.unsold g` as possible at
base price `s.price g`. -/
private noncomputable def buyUnsold (E : LinearExchangeMarket I G) (ε : ℝ)
    (i : I) (g : G) (s : AuctionState I G) : AuctionState I G :=
  let q := min (s.unsold g) (s.surplus E ε i / s.price g)
  { s with low := fun i' g' => s.low i' g' + if i' = i ∧ g' = g then q else 0 }

private theorem buyUnsold_spec {E : LinearExchangeMarket I G} {ε : ℝ} {i : I} {g : G}
    {s : AuctionState I G} (hinv : AuctionInv E ε s) (hε : 0 < ε)
    (hopt : ∀ g', E.utility i g' / s.price g' ≤ E.utility i g / s.price g) :
    let s' := buyUnsold E ε i g s
    AuctionInv E ε s' ∧
    s'.price = s.price ∧
    s'.priceSteps = s.priceSteps ∧
    s'.surplus E ε i ≤ s.surplus E ε i ∧
    (∀ j, j ≠ i → s'.surplus E ε j = s.surplus E ε j) ∧
    (s.totalSurplus E ε - s'.totalSurplus E ε = s.surplus E ε i - s'.surplus E ε i) ∧
    (s'.surplus E ε i = 0 ∨ s'.unsold g = 0) := by
  intro s'
  have hpg : 0 < s.price g := hinv.price_pos hε g
  set q := min (s.unsold g) (s.surplus E ε i / s.price g)
  have hq_nn : 0 ≤ q := le_min (hinv.unsold_nonneg g) (div_nonneg (hinv.surplus_nonneg i) hpg.le)
  have hq_un : q ≤ s.unsold g := min_le_left _ _
  have hq_sur : q * s.price g ≤ s.surplus E ε i :=
    (le_div_iff₀ hpg).1 (min_le_right _ _)
  have hs'_def : s' =
      { s with low := fun i' g' => s.low i' g' + if i' = i ∧ g' = g then q else 0 } := rfl
  have hun : ∀ g', s'.unsold g' = s.unsold g' - if g' = g then q else 0 := by
    intro g'
    rw [hs'_def]
    by_cases hg : g' = g
    · subst hg
      simp only [AuctionState.unsold, ↓reduceIte, and_true]
      have hsum : ∑ i' : I, (s.low i' g' + (if i' = i then q else 0) + s.high i' g') =
          (∑ i' : I, (s.low i' g' + s.high i' g')) + q := by
        simp only [add_right_comm _ (if _ then _ else _), Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]; ring
    · simp [AuctionState.unsold, hg]
  have hsp : ∀ j, s'.spent ε j = s.spent ε j + if j = i then q * s.price g else 0 := by
    intro j
    rw [hs'_def]
    by_cases hj : j = i
    · subst hj
      simp only [AuctionState.spent, ↓reduceIte, true_and]
      have hterm : ∀ g' : G,
          (s.low j g' + if g' = g then q else 0) * s.price g' +
            s.high j g' * ((1 + ε) * s.price g') =
          (s.low j g' * s.price g' + s.high j g' * ((1 + ε) * s.price g')) +
            if g' = g then q * s.price g' else 0 := by
        intro g'
        by_cases hg : g' = g
        · simp [hg]; ring
        · simp [hg]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    · simp [AuctionState.spent, hj]
  have hsur : ∀ j, s'.surplus E ε j = s.surplus E ε j - if j = i then q * s.price g else 0 := by
    intro j
    simp only [AuctionState.surplus, hsp j]
    change E.toExchangeMarket.income s.price j -
        (s.spent ε j + if j = i then q * s.price g else 0) =
      E.toExchangeMarket.income s.price j - s.spent ε j -
        if j = i then q * s.price g else 0
    ring
  have hinv' : AuctionInv E ε s' :=
    { price_eq_pow := hinv.price_eq_pow
      low_nonneg := fun i' g' => by
        rw [hs'_def]
        simp only
        split_ifs
        · exact add_nonneg (hinv.low_nonneg i' g') hq_nn
        · linarith [hinv.low_nonneg i' g']
      high_nonneg := hinv.high_nonneg
      unsold_nonneg := fun g' => by
        rw [hun g']
        split_ifs
        · subst ‹g' = g›; linarith
        · linarith [hinv.unsold_nonneg g']
      unsold_eq_zero_of_one_lt := fun g' hlt => by
        rw [hun g']
        have h0 := hinv.unsold_eq_zero_of_one_lt g' hlt
        split_ifs with hg
        · subst hg
          have hq0 : q = 0 := le_antisymm (hq_un.trans h0.le) hq_nn
          linarith
        · linarith
      surplus_nonneg := fun j => by
        rw [hsur j]
        split_ifs
        · subst ‹j = i›; linarith
        · linarith [hinv.surplus_nonneg j]
      exists_price_eq_one := hinv.exists_price_eq_one
      low_bpb := fun i' g' hpos g'' => by
        change E.utility i' g'' / s.price g'' ≤ (1 + ε) * (E.utility i' g' / s.price g')
        by_cases hcase : i' = i ∧ g' = g
        · rcases hcase with ⟨rfl, rfl⟩
          have h1 : E.utility i' g'' / s.price g'' ≤ E.utility i' g' / s.price g' := hopt g''
          have hnn : 0 ≤ E.utility i' g' / s.price g' :=
            div_nonneg (E.utility_nonneg i' g') hpg.le
          nlinarith
        · rw [hs'_def] at hpos
          simp only [hcase, ↓reduceIte, add_zero] at hpos
          exact hinv.low_bpb i' g' hpos g''
      high_bpb := hinv.high_bpb }
  refine ⟨hinv', rfl, rfl, ?_, fun j hj => ?_, ?_, ?_⟩
  · rw [hsur i]; simp only [↓reduceIte]; nlinarith
  · rw [hsur j]; simp [hj]
  · simp only [AuctionState.totalSurplus, hsur, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  · rcases min_choice (s.unsold g) (s.surplus E ε i / s.price g) with hq1 | hq2
    · right
      rw [hun g]; simp [q, hq1]
    · left
      rw [hsur i]; simp only [↓reduceIte]
      have hmul : q * s.price g = s.surplus E ε i := by
        rw [show q = s.surplus E ε i / s.price g from hq2, div_mul_cancel₀ _ hpg.ne']
      linarith

/-- Stage 2 of agent `i`'s turn on optimal good `g`: upgrade agent `i`'s own `low i g` holdings
from base price `p_g` to `(1 + ε) p_g` at net cost `ε · p_g` per unit. -/
private noncomputable def upgradeOwn (E : LinearExchangeMarket I G) (ε : ℝ)
    (i : I) (g : G) (s : AuctionState I G) : AuctionState I G :=
  let q := min (s.low i g) (s.surplus E ε i / (ε * s.price g))
  { s with
    low := fun i' g' => s.low i' g' - if i' = i ∧ g' = g then q else 0
    high := fun i' g' => s.high i' g' + if i' = i ∧ g' = g then q else 0 }

private theorem upgradeOwn_spec {E : LinearExchangeMarket I G} {ε : ℝ} {i : I} {g : G}
    {s : AuctionState I G} (hinv : AuctionInv E ε s) (hε : 0 < ε)
    (hopt : ∀ g', E.utility i g' / s.price g' ≤ E.utility i g / s.price g) :
    let s' := upgradeOwn E ε i g s
    AuctionInv E ε s' ∧
    s'.price = s.price ∧
    s'.priceSteps = s.priceSteps ∧
    (∀ g', s'.unsold g' = s.unsold g') ∧
    s'.surplus E ε i ≤ s.surplus E ε i ∧
    (∀ j, j ≠ i → s'.surplus E ε j = s.surplus E ε j) ∧
    (s.totalSurplus E ε - s'.totalSurplus E ε = s.surplus E ε i - s'.surplus E ε i) ∧
    (s'.surplus E ε i = 0 ∨ s'.low i g = 0) := by
  intro s'
  have hpg : 0 < s.price g := hinv.price_pos hε g
  have hεp : 0 < ε * s.price g := mul_pos hε hpg
  set q := min (s.low i g) (s.surplus E ε i / (ε * s.price g))
  have hq_nn : 0 ≤ q := le_min (hinv.low_nonneg i g) (div_nonneg (hinv.surplus_nonneg i) hεp.le)
  have hq_low : q ≤ s.low i g := min_le_left _ _
  have hq_sur : q * (ε * s.price g) ≤ s.surplus E ε i :=
    (le_div_iff₀ hεp).1 (min_le_right _ _)
  have hs'_def : s' =
      { s with
        low := fun i' g' => s.low i' g' - if i' = i ∧ g' = g then q else 0
        high := fun i' g' => s.high i' g' + if i' = i ∧ g' = g then q else 0 } := rfl
  have hun : ∀ g', s'.unsold g' = s.unsold g' := by
    intro g'
    rw [hs'_def]
    simp only [AuctionState.unsold]
    congr 1
    refine Finset.sum_congr rfl fun i' _ => ?_
    ring
  have hsp : ∀ j, s'.spent ε j = s.spent ε j + if j = i then q * (ε * s.price g) else 0 := by
    intro j
    rw [hs'_def]
    by_cases hj : j = i
    · subst hj
      simp only [AuctionState.spent, ↓reduceIte, true_and]
      have hterm : ∀ g' : G,
          (s.low j g' - if g' = g then q else 0) * s.price g' +
            (s.high j g' + if g' = g then q else 0) * ((1 + ε) * s.price g') =
          (s.low j g' * s.price g' + s.high j g' * ((1 + ε) * s.price g')) +
            if g' = g then q * (ε * s.price g') else 0 := by
        intro g'
        by_cases hg : g' = g
        · subst hg; simp; ring
        · simp [hg]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    · simp [AuctionState.spent, hj]
  have hsur : ∀ j,
      s'.surplus E ε j = s.surplus E ε j - if j = i then q * (ε * s.price g) else 0 := by
    intro j
    simp only [AuctionState.surplus, hsp j]
    change E.toExchangeMarket.income s.price j -
        (s.spent ε j + if j = i then q * (ε * s.price g) else 0) =
      E.toExchangeMarket.income s.price j - s.spent ε j -
        if j = i then q * (ε * s.price g) else 0
    ring
  have hinv' : AuctionInv E ε s' :=
    { price_eq_pow := hinv.price_eq_pow
      low_nonneg := fun i' g' => by
        rw [hs'_def]
        simp only
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; linarith
        · linarith [hinv.low_nonneg i' g']
      high_nonneg := fun i' g' => by
        rw [hs'_def]
        simp only
        split_ifs
        · exact add_nonneg (hinv.high_nonneg i' g') hq_nn
        · linarith [hinv.high_nonneg i' g']
      unsold_nonneg := fun g' => hun g' ▸ hinv.unsold_nonneg g'
      unsold_eq_zero_of_one_lt := fun g' hlt => hun g' ▸ hinv.unsold_eq_zero_of_one_lt g' hlt
      surplus_nonneg := fun j => by
        rw [hsur j]
        split_ifs
        · subst ‹j = i›; linarith
        · linarith [hinv.surplus_nonneg j]
      exists_price_eq_one := hinv.exists_price_eq_one
      low_bpb := fun i' g' hpos g'' => by
        have hpos_old : 0 < s.low i' g' := by
          rw [hs'_def] at hpos
          simp only at hpos
          split_ifs at hpos <;> linarith
        exact hinv.low_bpb i' g' hpos_old g''
      high_bpb := fun i' g' hpos g'' => by
        by_cases hcase : i' = i ∧ g' = g
        · rcases hcase with ⟨rfl, rfl⟩
          exact hopt g''
        · rw [hs'_def] at hpos
          simp only [hcase, ↓reduceIte, add_zero] at hpos
          exact hinv.high_bpb i' g' hpos g'' }
  refine ⟨hinv', rfl, rfl, hun, ?_, fun j hj => ?_, ?_, ?_⟩
  · rw [hsur i]; simp only [↓reduceIte]; nlinarith
  · rw [hsur j]; simp [hj]
  · simp only [AuctionState.totalSurplus, hsur, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  · rcases min_choice (s.low i g) (s.surplus E ε i / (ε * s.price g)) with hq1 | hq2
    · right
      rw [hs'_def]
      simp only [↓reduceIte, and_self]
      rw [show q = s.low i g from hq1, sub_self]
    · left
      rw [hsur i]; simp only [↓reduceIte]
      have hmul : q * (ε * s.price g) = s.surplus E ε i := by
        rw [show q = s.surplus E ε i / (ε * s.price g) from hq2, div_mul_cancel₀ _ hεp.ne']
      linarith

/-- Elementary outbid transfer: agent `i` buys back good `g` from agent `k ≠ i` at base price
`p_g` and acquires it at elevated price `(1 + ε) p_g`. -/
private noncomputable def outbidOne (E : LinearExchangeMarket I G) (ε : ℝ)
    (i : I) (g : G) (s : AuctionState I G) (k : I) : AuctionState I G :=
  if k = i then s
  else
    let q := min (s.low k g) (s.surplus E ε i / ((1 + ε) * s.price g))
    { s with
      low := fun i' g' => s.low i' g' - if i' = k ∧ g' = g then q else 0
      high := fun i' g' => s.high i' g' + if i' = i ∧ g' = g then q else 0 }

private theorem outbidOne_spec {E : LinearExchangeMarket I G} {ε : ℝ} {i k : I} {g : G}
    {s : AuctionState I G} (hinv : AuctionInv E ε s) (hε : 0 < ε)
    (hopt : ∀ g', E.utility i g' / s.price g' ≤ E.utility i g / s.price g) :
    let s' := outbidOne E ε i g s k
    AuctionInv E ε s' ∧
    s'.price = s.price ∧
    s'.priceSteps = s.priceSteps ∧
    (∀ g', s'.unsold g' = s.unsold g') ∧
    (∀ j, s'.low j g ≤ s.low j g) ∧
    s'.surplus E ε i ≤ s.surplus E ε i ∧
    (∀ j, j ≠ i → s.surplus E ε j ≤ s'.surplus E ε j) ∧
    (s.totalSurplus E ε - s'.totalSurplus E ε =
      (ε / (1 + ε)) * (s.surplus E ε i - s'.surplus E ε i)) ∧
    (k ≠ i → s'.surplus E ε i = 0 ∨ s'.low k g = 0) := by
  intro s'
  by_cases hki : k = i
  · have hs' : s' = s := by simp [s', outbidOne, hki]
    rw [hs']
    exact ⟨hinv, rfl, rfl, fun _ => rfl, fun _ => le_rfl, le_rfl, fun _ _ => le_rfl,
      by ring, fun h => absurd hki h⟩
  · have hpg : 0 < s.price g := hinv.price_pos hε g
    have h1ε : 0 < 1 + ε := by linarith
    have h1εp : 0 < (1 + ε) * s.price g := mul_pos h1ε hpg
    set q := min (s.low k g) (s.surplus E ε i / ((1 + ε) * s.price g))
    have hq_nn : 0 ≤ q :=
      le_min (hinv.low_nonneg k g) (div_nonneg (hinv.surplus_nonneg i) h1εp.le)
    have hq_low : q ≤ s.low k g := min_le_left _ _
    have hq_sur : q * ((1 + ε) * s.price g) ≤ s.surplus E ε i :=
      (le_div_iff₀ h1εp).1 (min_le_right _ _)
    have hs'_def : s' =
        { s with
          low := fun i' g' => s.low i' g' - if i' = k ∧ g' = g then q else 0
          high := fun i' g' => s.high i' g' + if i' = i ∧ g' = g then q else 0 } := by
      simp [s', outbidOne, hki, q]
    have hun : ∀ g', s'.unsold g' = s.unsold g' := by
      intro g'
      rw [hs'_def]
      by_cases hg : g' = g
      · subst hg
        simp only [AuctionState.unsold, and_true]
        have hsum : ∑ i' : I, ((s.low i' g' - if i' = k then q else 0) +
            (s.high i' g' + if i' = i then q else 0)) =
            ∑ i' : I, (s.low i' g' + s.high i' g') := by
          have h1 : ∀ i' : I,
              (s.low i' g' - if i' = k then q else 0) + (s.high i' g' + if i' = i then q else 0) =
              (s.low i' g' + s.high i' g') +
                ((if i' = i then q else 0) - if i' = k then q else 0) := fun _ => by ring
          simp_rw [h1]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          simp
        rw [hsum]
      · simp [AuctionState.unsold, hg]
    have hsp : ∀ j, s'.spent ε j = s.spent ε j +
        (if j = i then q * ((1 + ε) * s.price g) else 0) -
        (if j = k then q * s.price g else 0) := by
      intro j
      rw [hs'_def]
      simp only [AuctionState.spent]
      have hterm : ∀ g' : G,
          (s.low j g' - if j = k ∧ g' = g then q else 0) * s.price g' +
            (s.high j g' + if j = i ∧ g' = g then q else 0) * ((1 + ε) * s.price g') =
          (s.low j g' * s.price g' + s.high j g' * ((1 + ε) * s.price g')) +
            (if g' = g then (if j = i then q * ((1 + ε) * s.price g) else 0) else 0) -
            (if g' = g then (if j = k then q * s.price g else 0) else 0) := by
        intro g'
        by_cases hg : g' = g
        · subst hg
          have hik : i ≠ k := Ne.symm hki
          by_cases hji : j = i
          · subst hji; simp [hik]; ring
          · by_cases hjk : j = k
            · subst hjk; simp [hki]; ring
            · simp [hji, hjk]
        · simp [hg]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp
    have hsur : ∀ j, s'.surplus E ε j = s.surplus E ε j -
        (if j = i then q * ((1 + ε) * s.price g) else 0) +
        (if j = k then q * s.price g else 0) := by
      intro j
      have hpr : s'.price = s.price := by rw [hs'_def]
      simp only [AuctionState.surplus, hpr, hsp j]
      ring
    have hinv' : AuctionInv E ε s' :=
      { price_eq_pow := by rw [hs'_def]; exact hinv.price_eq_pow
        low_nonneg := fun i' g' => by
          rw [hs'_def]
          simp only
          split_ifs with h
          · rcases h with ⟨rfl, rfl⟩; linarith
          · linarith [hinv.low_nonneg i' g']
        high_nonneg := fun i' g' => by
          rw [hs'_def]
          simp only
          split_ifs
          · exact add_nonneg (hinv.high_nonneg i' g') hq_nn
          · linarith [hinv.high_nonneg i' g']
        unsold_nonneg := fun g' => hun g' ▸ hinv.unsold_nonneg g'
        unsold_eq_zero_of_one_lt := fun g' hlt => by
          have hpr : s'.price = s.price := by rw [hs'_def]
          rw [hpr] at hlt
          exact hun g' ▸ hinv.unsold_eq_zero_of_one_lt g' hlt
        surplus_nonneg := fun j => by
          rw [hsur j]
          by_cases hji : j = i
          · subst hji
            have hjk : j ≠ k := Ne.symm hki
            simp only [↓reduceIte, hjk]
            linarith
          · by_cases hjk : j = k
            · subst hjk
              simp only [hji, ↓reduceIte, sub_zero]
              exact add_nonneg (hinv.surplus_nonneg j) (mul_nonneg hq_nn hpg.le)
            · simp only [hji, hjk, ↓reduceIte, sub_zero, add_zero]
              exact hinv.surplus_nonneg j
        exists_price_eq_one := by rw [hs'_def]; exact hinv.exists_price_eq_one
        low_bpb := fun i' g' hpos g'' => by
          have hpr : s'.price = s.price := by rw [hs'_def]
          rw [hpr]
          have hpos_old : 0 < s.low i' g' := by
            rw [hs'_def] at hpos
            simp only at hpos
            split_ifs at hpos <;> linarith
          exact hinv.low_bpb i' g' hpos_old g''
        high_bpb := fun i' g' hpos g'' => by
          have hpr : s'.price = s.price := by rw [hs'_def]
          rw [hpr]
          by_cases hcase : i' = i ∧ g' = g
          · rcases hcase with ⟨rfl, rfl⟩
            exact hopt g''
          · rw [hs'_def] at hpos
            simp only [hcase, ↓reduceIte, add_zero] at hpos
            exact hinv.high_bpb i' g' hpos g'' }
    refine ⟨hinv', by rw [hs'_def], by rw [hs'_def], hun, fun j => ?_, ?_, fun j hj => ?_, ?_,
      fun _ => ?_⟩
    · rw [hs'_def]
      simp only
      split_ifs <;> linarith
    · rw [hsur i]
      have hik : i ≠ k := Ne.symm hki
      simp only [↓reduceIte, hik, add_zero]
      nlinarith
    · rw [hsur j]
      simp only [hj, ↓reduceIte, sub_zero]
      split_ifs
      · linarith [mul_nonneg hq_nn hpg.le]
      · linarith
    · have htot' : s'.totalSurplus E ε = s.totalSurplus E ε - q * (ε * s.price g) := by
        simp only [AuctionState.totalSurplus, hsur, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hsi : s.surplus E ε i - s'.surplus E ε i = q * ((1 + ε) * s.price g) := by
        rw [hsur i]
        have hik : i ≠ k := Ne.symm hki
        simp only [↓reduceIte, hik, add_zero]
        ring
      rw [htot', hsi]
      field_simp [h1ε.ne']
      ring
    · rcases min_choice (s.low k g) (s.surplus E ε i / ((1 + ε) * s.price g)) with hq1 | hq2
      · right
        rw [hs'_def]; simp [q, hq1]
      · left
        rw [hsur i]
        have hik : i ≠ k := Ne.symm hki
        simp only [↓reduceIte, hik, add_zero]
        have hmul : q * ((1 + ε) * s.price g) = s.surplus E ε i := by
          rw [show q = s.surplus E ε i / ((1 + ε) * s.price g) from hq2,
            div_mul_cancel₀ _ h1εp.ne']
        linarith

/-- Outbid across a list `ks` of agents in sequence. -/
private noncomputable def outbidList (E : LinearExchangeMarket I G) (ε : ℝ)
    (i : I) (g : G) (s : AuctionState I G) (ks : List I) : AuctionState I G :=
  ks.foldl (outbidOne E ε i g) s

private theorem outbidList_spec {E : LinearExchangeMarket I G} {ε : ℝ} {i : I} {g : G}
    {s : AuctionState I G} (hinv : AuctionInv E ε s) (hε : 0 < ε)
    (hopt : ∀ g', E.utility i g' / s.price g' ≤ E.utility i g / s.price g) (ks : List I) :
    let s' := outbidList E ε i g s ks
    AuctionInv E ε s' ∧
    s'.price = s.price ∧
    s'.priceSteps = s.priceSteps ∧
    (∀ g', s'.unsold g' = s.unsold g') ∧
    (∀ j, s'.low j g ≤ s.low j g) ∧
    s'.surplus E ε i ≤ s.surplus E ε i ∧
    (∀ j, j ≠ i → s.surplus E ε j ≤ s'.surplus E ε j) ∧
    (s.totalSurplus E ε - s'.totalSurplus E ε =
      (ε / (1 + ε)) * (s.surplus E ε i - s'.surplus E ε i)) ∧
    (s'.surplus E ε i = 0 ∨ ∀ k ∈ ks, k ≠ i → s'.low k g = 0) := by
  induction ks generalizing s with
  | nil =>
    exact ⟨hinv, rfl, rfl, fun _ => rfl, fun _ => le_rfl, le_rfl, fun _ _ => le_rfl,
      by simp [outbidList], Or.inr fun _ hk => by simp at hk⟩
  | cons k ks ih =>
    simp only [outbidList, List.foldl_cons]
    obtain ⟨hinv1, hpr1, hst1, hun1, hlow1, hsi1, hsj1, htot1, hdone1⟩ :=
      outbidOne_spec (k := k) hinv hε hopt
    have hopt1 : ∀ g', E.utility i g' / (outbidOne E ε i g s k).price g' ≤
        E.utility i g / (outbidOne E ε i g s k).price g := by
      simpa [hpr1] using hopt
    obtain ⟨hinv2, hpr2, hst2, hun2, hlow2, hsi2, hsj2, htot2, hdone2⟩ := ih hinv1 hopt1
    refine ⟨hinv2, hpr2.trans hpr1, hst2.trans hst1, fun g' => (hun2 g').trans (hun1 g'),
      fun j => (hlow2 j).trans (hlow1 j), hsi2.trans hsi1,
      fun j hj => (hsj1 j hj).trans (hsj2 j hj), ?_, ?_⟩
    · change s.totalSurplus E ε - (outbidList E ε i g (outbidOne E ε i g s k) ks).totalSurplus E ε =
        (ε / (1 + ε)) *
          (s.surplus E ε i - (outbidList E ε i g (outbidOne E ε i g s k) ks).surplus E ε i)
      linarith
    · rcases hdone2 with hzero | hall
      · exact Or.inl hzero
      · by_cases hki : k = i
        · right
          intro k' hk' hk'i
          rcases List.mem_cons.1 hk' with rfl | hmem
          · exact absurd hki hk'i
          · exact hall k' hmem hk'i
        · rcases hdone1 hki with hzero1 | hlowk0
          · left
            exact le_antisymm (hsi2.trans hzero1.le) (hinv2.surplus_nonneg i)
          · right
            intro k' hk' hk'i
            rcases List.mem_cons.1 hk' with rfl | hmem
            · exact le_antisymm ((hlow2 k').trans hlowk0.le) (hinv2.low_nonneg k' g)
            · exact hall k' hmem hk'i

/-- Raise the price of good `g` by factor `(1 + ε)` once all units of `g` are held at the
`(1 + ε)` tier, shifting `high · g` down to `low · g` and incrementing `priceSteps g`. -/
private noncomputable def raisePrice (ε : ℝ) (g : G) (s : AuctionState I G) : AuctionState I G where
  price g' := if g' = g then (1 + ε) * s.price g else s.price g'
  low i g' := if g' = g then s.high i g else s.low i g'
  high i g' := if g' = g then 0 else s.high i g'
  priceSteps g' := if g' = g then s.priceSteps g + 1 else s.priceSteps g'

private theorem sum_high_eq_one_of_unsold_zero {I G : Type*} [Fintype I]
    {s : AuctionState I G} {g : G} (hun0 : s.unsold g = 0) (hlow0 : ∀ k, s.low k g = 0) :
    ∑ k : I, s.high k g = 1 := by
  have h0 := hun0
  rw [AuctionState.unsold] at h0
  have h1 : ∑ k : I, (s.low k g + s.high k g) = ∑ k : I, s.high k g :=
    Finset.sum_congr rfl fun k _ => by rw [hlow0 k, zero_add]
  linarith

omit [DecidableEq I] in
private theorem raisePrice_spec {E : LinearExchangeMarket I G} {ε : ℝ} {g : G}
    {s : AuctionState I G} (hinv : AuctionInv E ε s)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1) (hε : 0 < ε)
    (hun0 : s.unsold g = 0) (hlow0 : ∀ k, s.low k g = 0) :
    let s' := raisePrice ε g s
    AuctionInv E ε s' ∧
    s'.totalPriceSteps = s.totalPriceSteps + 1 ∧
    (∀ g', s.price g' ≤ s'.price g') ∧
    s'.price g = (1 + ε) * s.price g ∧
    (∀ g', g' ≠ g → s'.price g' = s.price g') := by
  intro s'
  have h1ε : 0 < 1 + ε := by linarith
  have hpg : 0 < s.price g := hinv.price_pos hε g
  have hsum_high : ∑ k : I, s.high k g = 1 := sum_high_eq_one_of_unsold_zero hun0 hlow0
  obtain ⟨g₀, hg₀_ne, hg₀_one⟩ :=
    hinv.exists_ne_price_eq_one_of_sum_high_eq_one hunit hε hun0 hsum_high
  have hpr_le : ∀ g', s.price g' ≤ s'.price g' := by
    intro g'
    simp only [s', raisePrice]
    split_ifs with h
    · subst h; nlinarith
    · exact le_rfl
  have hun : ∀ g', s'.unsold g' = s.unsold g' := by
    intro g'
    by_cases hg : g' = g
    · subst hg
      simp only [s', raisePrice, AuctionState.unsold, ↓reduceIte, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hlow0 k, zero_add]
    · simp [s', raisePrice, AuctionState.unsold, hg]
  have hsp : ∀ i, s'.spent ε i = s.spent ε i := by
    intro i
    simp only [s', raisePrice, AuctionState.spent]
    refine Finset.sum_congr rfl fun g' _ => ?_
    by_cases hg : g' = g
    · subst hg
      simp [hlow0 i]
    · simp [hg]
  have hinc_le :
      ∀ i, E.toExchangeMarket.income s.price i ≤ E.toExchangeMarket.income s'.price i := by
    intro i
    rw [ExchangeMarket.income_eq, ExchangeMarket.income_eq, expenditure_eq_sum, expenditure_eq_sum]
    simp only [LinearExchangeMarket.toExchangeMarket_endowment]
    exact Finset.sum_le_sum fun g' _ =>
      mul_le_mul_of_nonneg_right (hpr_le g') (E.endowment_nonneg i g')
  have hinv' : AuctionInv E ε s' :=
    { price_eq_pow := fun g' => by
        simp only [s', raisePrice]
        split_ifs with h
        · subst h; rw [hinv.price_eq_pow g', pow_succ']
        · exact hinv.price_eq_pow g'
      low_nonneg := fun i g' => by
        simp only [s', raisePrice]
        split_ifs
        · exact hinv.high_nonneg i g
        · exact hinv.low_nonneg i g'
      high_nonneg := fun i g' => by
        simp only [s', raisePrice]
        split_ifs
        · exact le_rfl
        · exact hinv.high_nonneg i g'
      unsold_nonneg := fun g' => hun g' ▸ hinv.unsold_nonneg g'
      unsold_eq_zero_of_one_lt := fun g' hlt => by
        rw [hun g']
        by_cases hg : g' = g
        · subst hg; exact hun0
        · simp only [s', raisePrice, hg, ↓reduceIte] at hlt
          exact hinv.unsold_eq_zero_of_one_lt g' hlt
      surplus_nonneg := fun i => by
        have h := hinv.surplus_nonneg i
        simp only [AuctionState.surplus, hsp i] at h ⊢
        linarith [hinc_le i]
      exists_price_eq_one := fun _ => ⟨g₀, by simp [s', raisePrice, hg₀_ne, hg₀_one]⟩
      low_bpb := fun i g' hpos g'' => by
        have hdiv_le : E.utility i g'' / s'.price g'' ≤ E.utility i g'' / s.price g'' :=
          div_le_div_of_nonneg_left (E.utility_nonneg i g'') (hinv.price_pos hε g'') (hpr_le g'')
        by_cases hg : g' = g
        · subst hg
          simp only [s', raisePrice, ↓reduceIte] at hpos ⊢
          have hhb := hinv.high_bpb i g' hpos g''
          have hcancel : (1 + ε) * (E.utility i g' / ((1 + ε) * s.price g')) =
              E.utility i g' / s.price g' := by
            field_simp [h1ε.ne', hpg.ne']
          rw [hcancel]
          exact hdiv_le.trans hhb
        · simp only [s', raisePrice, hg, ↓reduceIte] at hpos ⊢
          exact hdiv_le.trans (hinv.low_bpb i g' hpos g'')
      high_bpb := fun i g' hpos g'' => by
        by_cases hg : g' = g
        · subst hg
          simp [s', raisePrice] at hpos
        · simp only [s', raisePrice, hg, ↓reduceIte] at hpos ⊢
          have hdiv_le : E.utility i g'' / s'.price g'' ≤ E.utility i g'' / s.price g'' :=
            div_le_div_of_nonneg_left (E.utility_nonneg i g'') (hinv.price_pos hε g'') (hpr_le g'')
          exact hdiv_le.trans (hinv.high_bpb i g' hpos g'') }
  have hsteps : s'.totalPriceSteps = s.totalPriceSteps + 1 := by
    simp only [AuctionState.totalPriceSteps, s', raisePrice]
    have hterm : ∀ g' : G, (if g' = g then s.priceSteps g + 1 else s.priceSteps g') =
        s.priceSteps g' + if g' = g then 1 else 0 := fun g' => by
      by_cases hg : g' = g <;> simp [hg]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp
  refine ⟨hinv', hsteps, hpr_le, by simp [s', raisePrice],
    fun g' hg => by simp [s', raisePrice, hg]⟩

/-- One agent's turn in the Garg–Kapoor auction algorithm ([Vazirani2007], Section 5.12,
pp. 122–123): if agent `i` has positive surplus, she picks an optimal bang-per-buck good `g`,
buys unsold units, upgrades her own base-tier holdings, outbids other holders of `g` at `p_g`,
and raises `p_g` to `(1 + ε) p_g` if no units remain unsold or at `p_g`. Returns the updated state
and a boolean indicating whether a price raise occurred. -/
private noncomputable def agentTurn [Nonempty G] (E : LinearExchangeMarket I G) (ε : ℝ)
    (agents : List I) (s : AuctionState I G) (i : I) : AuctionState I G × Bool :=
  if s.surplus E ε i ≤ 0 then (s, false)
  else
    let g := bestGood E s.price i
    let s₁ := buyUnsold E ε i g s
    let s₂ := upgradeOwn E ε i g s₁
    let s₃ := outbidList E ε i g s₂ agents
    if s₃.unsold g = 0 ∧ ∀ k : I, s₃.low k g = 0 then
      (raisePrice ε g s₃, true)
    else
      (s₃, false)

private theorem agentTurn_spec [Nonempty G] {E : LinearExchangeMarket I G} {ε : ℝ}
    {agents : List I} (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    {s : AuctionState I G} (hinv : AuctionInv E ε s) (hε : 0 < ε)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hu_bounds : ∀ i g, vmin ≤ E.utility i g ∧ E.utility i g ≤ vmax)
    (hpmax : ∀ g, s.price g ≤ (1 + ε) * (vmax / vmin)) (i : I) :
    let res := agentTurn E ε agents s i
    AuctionInv E ε res.1 ∧
    (∀ g, res.1.price g ≤ (1 + ε) * (vmax / vmin)) ∧
    (res.2 = true → res.1.totalPriceSteps = s.totalPriceSteps + 1) ∧
    (res.2 = false →
      res.1.totalPriceSteps = s.totalPriceSteps ∧
      res.1.price = s.price ∧
      (∀ j, j ≠ i → s.surplus E ε j ≤ res.1.surplus E ε j) ∧
      (ε / (1 + ε)) * s.surplus E ε i ≤ s.totalSurplus E ε - res.1.totalSurplus E ε) := by
  intro res
  have h1ε : 0 < 1 + ε := by linarith
  by_cases hsur0 : s.surplus E ε i ≤ 0
  · have hres : res = (s, false) := by simp [res, agentTurn, hsur0]
    rw [hres]
    have hsi0 : s.surplus E ε i = 0 := le_antisymm hsur0 (hinv.surplus_nonneg i)
    refine ⟨hinv, hpmax, by simp, fun _ => ⟨rfl, rfl, fun _ _ => le_rfl, ?_⟩⟩
    rw [hsi0]; simp
  · set g := bestGood E s.price i
    have hopt : ∀ g', E.utility i g' / s.price g' ≤ E.utility i g / s.price g :=
      bestGood_bpb E s.price i
    set s₁ := buyUnsold E ε i g s
    obtain ⟨hinv1, hpr1, hst1, hsi1, hsj1, htot1, hdone1⟩ := buyUnsold_spec hinv hε hopt
    have hpr1' : s₁.price = s.price := hpr1
    have hopt1 : ∀ g', E.utility i g' / s₁.price g' ≤ E.utility i g / s₁.price g := by
      intro g'; rw [hpr1']; exact hopt g'
    set s₂ := upgradeOwn E ε i g s₁
    obtain ⟨hinv2, hpr2, hst2, hun2, hsi2, hsj2, htot2, hdone2⟩ := upgradeOwn_spec hinv1 hε hopt1
    have hpr2' : s₂.price = s₁.price := hpr2
    have hopt2 : ∀ g', E.utility i g' / s₂.price g' ≤ E.utility i g / s₂.price g := by
      intro g'; rw [hpr2']; exact hopt1 g'
    set s₃ := outbidList E ε i g s₂ agents
    obtain ⟨hinv3, hpr3, hst3, hun3, hlow3, hsi3, hsj3, htot3, hdone3⟩ :=
      outbidList_spec hinv2 hε hopt2 agents
    have hpr30 : s₃.price = s.price := hpr3.trans (hpr2.trans hpr1)
    have hst30 : s₃.totalPriceSteps = s.totalPriceSteps := by
      have hpeq : s₃.priceSteps = s.priceSteps := hst3.trans (hst2.trans hst1)
      simp only [AuctionState.totalPriceSteps, hpeq]
    by_cases hraise : s₃.unsold g = 0 ∧ ∀ k : I, s₃.low k g = 0
    · have hres : res = (raisePrice ε g s₃, true) := by
        simp [res, agentTurn, hsur0, g, s₁, s₂, s₃, hraise]
      rw [hres]
      obtain ⟨hinv4, hst4, _, hpg4, hpg4_ne⟩ := raisePrice_spec hinv3 hunit hε hraise.1 hraise.2
      have hsum_high : ∑ k : I, s₃.high k g = 1 :=
        sum_high_eq_one_of_unsold_zero hraise.1 hraise.2
      obtain ⟨g₀, _, hg₀⟩ :=
        hinv3.exists_ne_price_eq_one_of_sum_high_eq_one hunit hε hraise.1 hsum_high
      have hp_pre : s.price g ≤ vmax / vmin := by
        have hg₀_s : s.price g₀ = 1 := by
          have h3 : s₃.price g₀ = 1 := hg₀
          rwa [hpr30] at h3
        have hle := hopt g₀
        rw [hg₀_s, div_one] at hle
        have h1 : vmin ≤ E.utility i g₀ := (hu_bounds i g₀).1
        have h2 : E.utility i g ≤ vmax := (hu_bounds i g).2
        have h3 : vmin ≤ vmax / s.price g :=
          (h1.trans hle).trans (div_le_div_of_nonneg_right h2 (hinv.price_pos hε g).le)
        rw [le_div_iff₀ (hinv.price_pos hε g)] at h3
        rwa [le_div_iff₀ hvmin, mul_comm]
      have hpmax4 : ∀ g', (raisePrice ε g s₃).price g' ≤ (1 + ε) * (vmax / vmin) := by
        intro g'
        by_cases hg' : g' = g
        · subst hg'
          rw [hpg4, hpr30]
          exact mul_le_mul_of_nonneg_left hp_pre h1ε.le
        · rw [hpg4_ne g' hg', hpr30]
          exact hpmax g'
      exact ⟨hinv4, hpmax4, fun _ => by rw [hst4, hst30], by simp⟩
    · have hres : res = (s₃, false) := by
        simp [res, agentTurn, hsur0, g, s₁, s₂, s₃, hraise]
      rw [hres]
      have hs3_i_zero : s₃.surplus E ε i = 0 := by
        by_contra hne
        have hpos3 : 0 < s₃.surplus E ε i :=
          lt_of_le_of_ne (hinv3.surplus_nonneg i) (Ne.symm hne)
        have hpos2 : 0 < s₂.surplus E ε i := lt_of_lt_of_le hpos3 hsi3
        have hpos1 : 0 < s₁.surplus E ε i := lt_of_lt_of_le hpos2 hsi2
        have hun1_0 : s₁.unsold g = 0 := hdone1.resolve_left hpos1.ne'
        have hun3_0 : s₃.unsold g = 0 := (hun3 g).trans ((hun2 g).trans hun1_0)
        have hlow2_i : s₂.low i g = 0 := hdone2.resolve_left hpos2.ne'
        have hlow3_i : s₃.low i g = 0 :=
          le_antisymm ((hlow3 i).trans hlow2_i.le) (hinv3.low_nonneg i g)
        have hall_ne : ∀ k ∈ agents, k ≠ i → s₃.low k g = 0 := hdone3.resolve_left hpos3.ne'
        refine hraise ⟨hun3_0, fun k => ?_⟩
        by_cases hki : k = i
        · exact hki ▸ hlow3_i
        · exact hall_ne k (hmem k) hki
      have hfrac_le_one : ε / (1 + ε) ≤ 1 := by
        rw [div_le_one h1ε]; linarith
      have hd1 : (ε / (1 + ε)) * (s.surplus E ε i - s₁.surplus E ε i) ≤
          s.totalSurplus E ε - s₁.totalSurplus E ε := by
        have hnn : 0 ≤ s.surplus E ε i - s₁.surplus E ε i := sub_nonneg.2 hsi1
        have ht1 : s.totalSurplus E ε - s₁.totalSurplus E ε =
            s.surplus E ε i - s₁.surplus E ε i := htot1
        nlinarith
      have hd2 : (ε / (1 + ε)) * (s₁.surplus E ε i - s₂.surplus E ε i) ≤
          s₁.totalSurplus E ε - s₂.totalSurplus E ε := by
        have hnn : 0 ≤ s₁.surplus E ε i - s₂.surplus E ε i := sub_nonneg.2 hsi2
        have ht2 : s₁.totalSurplus E ε - s₂.totalSurplus E ε =
            s₁.surplus E ε i - s₂.surplus E ε i := htot2
        nlinarith
      have ht3 : s₂.totalSurplus E ε - s₃.totalSurplus E ε =
          (ε / (1 + ε)) * (s₂.surplus E ε i - s₃.surplus E ε i) := htot3
      have hdrop : (ε / (1 + ε)) * s.surplus E ε i ≤ s.totalSurplus E ε - s₃.totalSurplus E ε := by
        calc (ε / (1 + ε)) * s.surplus E ε i
            = (ε / (1 + ε)) * (s.surplus E ε i - s₁.surplus E ε i) +
              (ε / (1 + ε)) * (s₁.surplus E ε i - s₂.surplus E ε i) +
              (ε / (1 + ε)) * (s₂.surplus E ε i - s₃.surplus E ε i) := by
                rw [hs3_i_zero]; ring
          _ ≤ (s.totalSurplus E ε - s₁.totalSurplus E ε) +
              (s₁.totalSurplus E ε - s₂.totalSurplus E ε) +
              (s₂.totalSurplus E ε - s₃.totalSurplus E ε) := by linarith
          _ = s.totalSurplus E ε - s₃.totalSurplus E ε := by ring
      refine ⟨hinv3, fun g' => hpr30 ▸ hpmax g', by simp,
        fun _ => ⟨hst30, hpr30, fun j hj => ?_, hdrop⟩⟩
      rw [← hsj1 j hj, ← hsj2 j hj]
      exact hsj3 j hj

end Transitions

/-! ### Rounds, iterations, and full Garg–Kapoor algorithm (Lemmas 5.23–5.25, Theorem 5.26) -/

section Algorithm

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Minimum total endowment `a_min = min_i ∑_g e_{i g}` across all agents. -/
noncomputable def minEndowment [Nonempty I] (E : LinearExchangeMarket I G) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => ∑ g : G, E.endowment i g

theorem minEndowment_le [Nonempty I] (E : LinearExchangeMarket I G) (i : I) :
    E.minEndowment ≤ ∑ g : G, E.endowment i g :=
  Finset.inf'_le (fun i => ∑ g : G, E.endowment i g) (Finset.mem_univ i)

theorem minEndowment_pos [Nonempty I] {E : LinearExchangeMarket I G}
    (hpos : ∀ i, 0 < ∑ g : G, E.endowment i g) : 0 < E.minEndowment :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ => hpos i

/-- Minimum utility `u_min = min_{i, g} u_{i g}` across all agent–good pairs. -/
noncomputable def minUtility [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : I × G => E.utility p.1 p.2

/-- Maximum utility `u_max = max_{i, g} u_{i g}` across all agent–good pairs. -/
noncomputable def maxUtility [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : I × G => E.utility p.1 p.2

theorem minUtility_le [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) (i : I) (g : G) :
    E.minUtility ≤ E.utility i g :=
  Finset.inf'_le (fun p : I × G => E.utility p.1 p.2) (Finset.mem_univ (i, g))

theorem le_maxUtility [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) (i : I) (g : G) :
    E.utility i g ≤ E.maxUtility :=
  Finset.le_sup' (fun p : I × G => E.utility p.1 p.2) (Finset.mem_univ (i, g))

theorem le_minUtility [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) {c : ℝ}
    (hc : ∀ i g, c ≤ E.utility i g) : c ≤ E.minUtility := by
  exact Finset.le_inf' Finset.univ_nonempty (fun p : I × G => E.utility p.1 p.2)
    fun p _ => hc p.1 p.2

theorem maxUtility_le [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) {c : ℝ}
    (hc : ∀ i g, E.utility i g ≤ c) : E.maxUtility ≤ c := by
  exact Finset.sup'_le Finset.univ_nonempty (fun p : I × G => E.utility p.1 p.2)
    fun p _ => hc p.1 p.2

theorem minUtility_pos [Nonempty I] [Nonempty G] {E : LinearExchangeMarket I G}
    (hpos : ∀ i g, 0 < E.utility i g) : 0 < E.minUtility :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ => hpos p.1 p.2

theorem minUtility_le_maxUtility [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) :
    E.minUtility ≤ E.maxUtility := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨g⟩ := ‹Nonempty G›
  exact (E.minUtility_le i g).trans (E.le_maxUtility i g)

/-- Round fuel bound for a single iteration (`⌊log_{1+ε}(n · pmax / (ε · amin))⌋ + 1`;
[Vazirani2007], Lemma 5.23, p. 123). -/
noncomputable def auctionRoundBound (n : ℕ) (pmax ε amin : ℝ) : ℕ :=
  Nat.floor (Real.log ((n : ℝ) * pmax / (ε * amin)) / Real.log (1 + ε)) + 1

/-- Iteration fuel bound (`n · ⌊log_{1+ε} pmax⌋ + 1`; [Vazirani2007], Lemma 5.24, p. 123). -/
noncomputable def auctionIterBound (n : ℕ) (pmax ε : ℝ) : ℕ :=
  n * Nat.floor (Real.log pmax / Real.log (1 + ε)) + 1

/-- Result of a single iteration of the Garg–Kapoor auction algorithm: updated state, whether a
price raise occurred, number of rounds executed, and number of agent turns executed. -/
structure AuctionIterResult (I G : Type*) where
  /-- Auction state at the end of the iteration. -/
  state : AuctionState I G
  /-- Whether a good's price was raised by `(1 + ε)` during this iteration. -/
  raised : Bool
  /-- Number of rounds executed during this iteration. -/
  rounds : ℕ
  /-- Number of single-agent turns executed during this iteration. -/
  turns : ℕ

/-- Execution statistics recorded by the Garg–Kapoor auction algorithm. -/
structure AuctionStats where
  /-- Number of iterations executed (each non-final one raises a good's price by `1 + ε`). -/
  iterations : ℕ
  /-- Total number of rounds executed across all iterations. -/
  rounds : ℕ
  /-- Total number of single-agent turns executed across all rounds. -/
  agentTurns : ℕ

variable [DecidableEq I] [DecidableEq G]

/-- Result of a single round: updated state, price-raise flag, and agent turns used. -/
private structure RoundResult (I G : Type*) where
  state : AuctionState I G
  raised : Bool
  turns : ℕ

/-- Execute one round over a list of agents `ks`, stopping immediately if a price raise occurs. -/
private noncomputable def runRoundAux [Nonempty G] (E : LinearExchangeMarket I G) (ε : ℝ)
    (agents : List I) (s : AuctionState I G) : List I → RoundResult I G
  | [] => ⟨s, false, 0⟩
  | i :: rest =>
      let res := agentTurn E ε agents s i
      if res.2 then ⟨res.1, true, 1⟩
      else
        let r := runRoundAux E ε agents res.1 rest
        ⟨r.state, r.raised, r.turns + 1⟩

private theorem runRoundAux_spec [Nonempty G] {E : LinearExchangeMarket I G} {ε : ℝ}
    {agents : List I} (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hu_bounds : ∀ i g, vmin ≤ E.utility i g ∧ E.utility i g ≤ vmax)
    (hε : 0 < ε) :
    ∀ (ks : List I) (_hnodup : ks.Nodup) (s : AuctionState I G)
      (_hinv : AuctionInv E ε s)
      (_hpmax : ∀ g, s.price g ≤ (1 + ε) * (vmax / vmin)),
      let r := runRoundAux E ε agents s ks
      AuctionInv E ε r.state ∧
      (∀ g, r.state.price g ≤ (1 + ε) * (vmax / vmin)) ∧
      r.turns ≤ ks.length ∧
      (r.raised = true → r.state.totalPriceSteps = s.totalPriceSteps + 1) ∧
      (r.raised = false →
        r.state.totalPriceSteps = s.totalPriceSteps ∧
        r.state.price = s.price ∧
        (∀ j, j ∉ ks → s.surplus E ε j ≤ r.state.surplus E ε j) ∧
        (ε / (1 + ε)) * (ks.map (s.surplus E ε)).sum ≤
          s.totalSurplus E ε - r.state.totalSurplus E ε) := by
  intro ks
  induction ks with
  | nil =>
    intro _ s hinv hpmax
    refine ⟨hinv, hpmax, le_rfl, by simp [runRoundAux],
      fun _ => ⟨rfl, rfl, fun _ _ => le_rfl, ?_⟩⟩
    simp [runRoundAux]
  | cons i rest ih =>
    intro hnodup s hinv hpmax
    rw [List.nodup_cons] at hnodup
    obtain ⟨hi_not_mem, hrest_nodup⟩ := hnodup
    obtain ⟨hinv1, hpmax1, hraise1, hno1⟩ :=
      agentTurn_spec hmem hunit hinv hε hvmin hu_bounds hpmax i
    dsimp only [runRoundAux]
    cases hflag : (agentTurn E ε agents s i).2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hst1, hpr1, hsj1, hdrop1⟩ := hno1 hflag
      obtain ⟨hinv2, hpmax2, hturns2, hraise2, hno2⟩ :=
        ih hrest_nodup (agentTurn E ε agents s i).1 hinv1 hpmax1
      refine ⟨hinv2, hpmax2, by simp; omega, fun hr => ?_, fun hnr => ?_⟩
      · rw [hraise2 hr, hst1]
      · obtain ⟨hst2, hpr2, hsj2, hdrop2⟩ := hno2 hnr
        refine ⟨hst2.trans hst1, hpr2.trans hpr1, fun j hj => ?_, ?_⟩
        · have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self ..)
          have hjrest : j ∉ rest := fun h => hj (List.mem_cons_of_mem _ h)
          exact (hsj1 j hji).trans (hsj2 j hjrest)
        · have hsum_le : (rest.map (s.surplus E ε)).sum ≤
              (rest.map ((agentTurn E ε agents s i).1.surplus E ε)).sum := by
            have hle : ∀ j ∈ rest, s.surplus E ε j ≤ (agentTurn E ε agents s i).1.surplus E ε j :=
              fun j hj => hsj1 j (fun h => hi_not_mem (h ▸ hj))
            suffices ∀ (l : List I),
                (∀ j ∈ l, s.surplus E ε j ≤ (agentTurn E ε agents s i).1.surplus E ε j) →
                (l.map (s.surplus E ε)).sum ≤
                  (l.map ((agentTurn E ε agents s i).1.surplus E ε)).sum from
              this rest hle
            intro l hl
            induction l with
            | nil => simp
            | cons a l ihl =>
              simp only [List.map_cons, List.sum_cons]
              exact add_le_add (hl a (List.mem_cons_self ..))
                (ihl fun j hj => hl j (List.mem_cons_of_mem _ hj))
          have h1ε : 0 < 1 + ε := by linarith
          have hmul : (ε / (1 + ε)) * (rest.map (s.surplus E ε)).sum ≤
              (ε / (1 + ε)) * (rest.map ((agentTurn E ε agents s i).1.surplus E ε)).sum :=
            mul_le_mul_of_nonneg_left hsum_le (div_nonneg hε.le h1ε.le)
          simp only [List.map_cons, List.sum_cons, mul_add]
          linarith
    · simp only [↓reduceIte]
      exact ⟨hinv1, hpmax1, by simp, fun _ => hraise1 hflag, by simp⟩

/-- **Single completed round surplus contraction** (core step of Lemma 5.23, [Vazirani2007],
p. 123): if a round over all agents completes without a price raise, total surplus drops by at
least a factor of `1 + ε`. -/
private theorem runRound_spec [Nonempty G] {E : LinearExchangeMarket I G} {ε : ℝ}
    {agents : List I} (hnodup : agents.Nodup) (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hu_bounds : ∀ i g, vmin ≤ E.utility i g ∧ E.utility i g ≤ vmax)
    (hε : 0 < ε) {s : AuctionState I G} (hinv : AuctionInv E ε s)
    (hpmax : ∀ g, s.price g ≤ (1 + ε) * (vmax / vmin)) :
    let r := runRoundAux E ε agents s agents
    AuctionInv E ε r.state ∧
    (∀ g, r.state.price g ≤ (1 + ε) * (vmax / vmin)) ∧
    r.turns ≤ Fintype.card I ∧
    (r.raised = true → r.state.totalPriceSteps = s.totalPriceSteps + 1) ∧
    (r.raised = false →
      r.state.totalPriceSteps = s.totalPriceSteps ∧
      r.state.price = s.price ∧
      r.state.totalSurplus E ε ≤ s.totalSurplus E ε / (1 + ε)) := by
  intro r
  obtain ⟨hinv', hpmax', hturns, hraise, hno⟩ :=
    runRoundAux_spec hmem hunit hvmin hu_bounds hε agents hnodup s hinv hpmax
  have hlen : agents.length = Fintype.card I := by
    have htoFinset : agents.toFinset = Finset.univ := by
      ext k; simp [hmem k]
    rw [← List.toFinset_card_of_nodup hnodup, htoFinset, Finset.card_univ]
  have hsum_eq : (agents.map (s.surplus E ε)).sum = s.totalSurplus E ε := by
    have htoFinset : agents.toFinset = Finset.univ := by
      ext k; simp [hmem k]
    rw [AuctionState.totalSurplus, ← htoFinset, List.sum_toFinset _ hnodup]
  refine ⟨hinv', hpmax', hlen ▸ hturns, hraise, fun hnr => ?_⟩
  obtain ⟨hst, hpr, _, hdrop⟩ := hno hnr
  rw [hsum_eq] at hdrop
  have h1ε : 0 < 1 + ε := by linarith
  refine ⟨hst, hpr, ?_⟩
  rw [le_div_iff₀ h1ε]
  have hmul : ε * s.totalSurplus E ε ≤
      (1 + ε) * (s.totalSurplus E ε - r.state.totalSurplus E ε) := by
    have h := mul_le_mul_of_nonneg_left hdrop h1ε.le
    rwa [← mul_assoc, mul_div_cancel₀ _ h1ε.ne'] at h
  linarith

/-- Execute a single iteration of the Garg–Kapoor auction algorithm, running up to `fuel` rounds
until either `totalSurplus ≤ threshold` or a good's price is raised by `(1 + ε)`. -/
noncomputable def auctionIteration [Nonempty G] (E : LinearExchangeMarket I G) (ε : ℝ)
    (agents : List I) (threshold : ℝ) : ℕ → AuctionState I G → AuctionIterResult I G
  | 0, s => ⟨s, false, 0, 0⟩
  | fuel + 1, s =>
      if s.totalSurplus E ε ≤ threshold then ⟨s, false, 0, 0⟩
      else
        let r := runRoundAux E ε agents s agents
        if r.raised then ⟨r.state, true, 1, r.turns⟩
        else
          let rest := auctionIteration E ε agents threshold fuel r.state
          ⟨rest.state, rest.raised, rest.rounds + 1, rest.turns + r.turns⟩

private theorem auctionIteration_aux_spec [Nonempty G] {E : LinearExchangeMarket I G} {ε : ℝ}
    {agents : List I} (hnodup : agents.Nodup) (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hu_bounds : ∀ i g, vmin ≤ E.utility i g ∧ E.utility i g ≤ vmax)
    (hε : 0 < ε) (threshold : ℝ) :
    ∀ (fuel : ℕ) (s : AuctionState I G)
      (_hinv : AuctionInv E ε s)
      (_hpmax : ∀ g, s.price g ≤ (1 + ε) * (vmax / vmin)),
      let res := auctionIteration E ε agents threshold fuel s
      AuctionInv E ε res.state ∧
      (∀ g, res.state.price g ≤ (1 + ε) * (vmax / vmin)) ∧
      res.rounds ≤ fuel ∧
      res.turns ≤ Fintype.card I * res.rounds ∧
      (res.raised = true → res.state.totalPriceSteps = s.totalPriceSteps + 1) ∧
      (res.raised = false →
        res.state.totalPriceSteps = s.totalPriceSteps ∧
        (res.state.totalSurplus E ε ≤ threshold ∨
          (res.rounds = fuel ∧
            res.state.totalSurplus E ε ≤ s.totalSurplus E ε / (1 + ε) ^ fuel))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hinv hpmax
    refine ⟨hinv, hpmax, le_rfl, by simp [auctionIteration], by simp [auctionIteration],
      fun _ => ⟨rfl, Or.inr ⟨rfl, by simp [auctionIteration]⟩⟩⟩
  | succ fuel ih =>
    intro s hinv hpmax
    by_cases hstop : s.totalSurplus E ε ≤ threshold
    · have hres : auctionIteration E ε agents threshold (fuel + 1) s = ⟨s, false, 0, 0⟩ := by
        simp [auctionIteration, hstop]
      rw [hres]
      exact ⟨hinv, hpmax, Nat.zero_le _, by simp, by simp, fun _ => ⟨rfl, Or.inl hstop⟩⟩
    · obtain ⟨hinv1, hpmax1, hturns1, hraise1, hno1⟩ :=
        runRound_spec hnodup hmem hunit hvmin hu_bounds hε hinv hpmax
      set r := runRoundAux E ε agents s agents
      cases hr1 : r.raised
      · have hres : auctionIteration E ε agents threshold (fuel + 1) s =
            let rest := auctionIteration E ε agents threshold fuel r.state
            ⟨rest.state, rest.raised, rest.rounds + 1, rest.turns + r.turns⟩ := by
          simp [auctionIteration, hstop, r, hr1]
        rw [hres]
        obtain ⟨hst1, _, hsur1⟩ := hno1 hr1
        obtain ⟨hinv2, hpmax2, hrounds2, hturns2, hraise2, hno2⟩ := ih r.state hinv1 hpmax1
        refine ⟨hinv2, hpmax2, Nat.succ_le_succ hrounds2, ?_, fun hr => ?_, fun hnr => ?_⟩
        · dsimp only
          calc (auctionIteration E ε agents threshold fuel r.state).turns + r.turns
              ≤ Fintype.card I * (auctionIteration E ε agents threshold fuel r.state).rounds +
                  Fintype.card I := add_le_add hturns2 hturns1
            _ = Fintype.card I *
                  ((auctionIteration E ε agents threshold fuel r.state).rounds + 1) := by ring
        · rw [hraise2 hr, hst1]
        · obtain ⟨hst2, hdone2⟩ := hno2 hnr
          refine ⟨hst2.trans hst1, ?_⟩
          rcases hdone2 with hle | ⟨hreq, hpow2⟩
          · exact Or.inl hle
          · right
            refine ⟨by dsimp only; omega, ?_⟩
            have h1ε : 0 < 1 + ε := by linarith
            calc (auctionIteration E ε agents threshold fuel r.state).state.totalSurplus E ε
                ≤ r.state.totalSurplus E ε / (1 + ε) ^ fuel := hpow2
              _ ≤ (s.totalSurplus E ε / (1 + ε)) / (1 + ε) ^ fuel :=
                    div_le_div_of_nonneg_right hsur1 (pow_pos h1ε fuel).le
              _ = s.totalSurplus E ε / (1 + ε) ^ (fuel + 1) := by
                    rw [div_div, pow_succ']
      · have hres : auctionIteration E ε agents threshold (fuel + 1) s =
            ⟨r.state, true, 1, r.turns⟩ := by
          simp [auctionIteration, hstop, r, hr1]
        rw [hres]
        exact ⟨hinv1, hpmax1, Nat.succ_le_succ (Nat.zero_le _), by simpa using hturns1,
          fun _ => hraise1 hr1, by simp⟩

/-- **Lemma 5.23** ([Vazirani2007], Section 5.12, p. 123): starting from any valid auction state
with prices bounded by `pmax = (1 + ε) * (vmax / vmin)`, running an iteration with fuel
`auctionRoundBound (Fintype.card G) pmax ε amin` terminates in at most
`⌊log_{1+ε}(n · pmax / (ε · amin))⌋ + 1` rounds, either raising some good's price by `1 + ε` or
reaching total surplus `≤ ε · amin`. -/
theorem auctionIteration_spec [Nonempty G] {E : LinearExchangeMarket I G} {ε : ℝ}
    {agents : List I} (hnodup : agents.Nodup) (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    {vmin vmax amin : ℝ} (hvmin : 0 < vmin) (hamin : 0 < amin)
    (hu_bounds : ∀ i g, vmin ≤ E.utility i g ∧ E.utility i g ≤ vmax)
    (hε : 0 < ε) {s : AuctionState I G} (hinv : AuctionInv E ε s)
    (hpmax : ∀ g, s.price g ≤ (1 + ε) * (vmax / vmin)) :
    let pmax := (1 + ε) * (vmax / vmin)
    let fuel := auctionRoundBound (Fintype.card G) pmax ε amin
    let res := auctionIteration E ε agents (ε * amin) fuel s
    AuctionInv E ε res.state ∧
    (∀ g, res.state.price g ≤ pmax) ∧
    res.rounds ≤ fuel ∧
    res.turns ≤ Fintype.card I * res.rounds ∧
    (res.raised = true → res.state.totalPriceSteps = s.totalPriceSteps + 1) ∧
    (res.raised = false →
      res.state.totalPriceSteps = s.totalPriceSteps ∧
      res.state.totalSurplus E ε ≤ ε * amin) := by
  intro pmax fuel res
  obtain ⟨hinv', hpmax', hrounds, hturns, hraise, hno⟩ :=
    auctionIteration_aux_spec hnodup hmem hunit hvmin hu_bounds hε (ε * amin) fuel s hinv hpmax
  refine ⟨hinv', hpmax', hrounds, hturns, hraise, fun hnr => ?_⟩
  obtain ⟨hst, hdone⟩ := hno hnr
  refine ⟨hst, ?_⟩
  rcases hdone with hle | ⟨_, hpow⟩
  · exact hle
  · have h1ε : 0 < 1 + ε := by linarith
    have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    have hεa : 0 < ε * amin := mul_pos hε hamin
    have htot_le : s.totalSurplus E ε ≤ (Fintype.card G : ℝ) * pmax :=
      hinv.totalSurplus_le_card_mul_pmax hunit hε hpmax
    have hratio_le : (Fintype.card G : ℝ) * pmax / (ε * amin) ≤ (1 + ε) ^ fuel := by
      have hgt : Real.log ((Fintype.card G : ℝ) * pmax / (ε * amin)) / Real.log (1 + ε) <
          (fuel : ℝ) := by
        simpa [fuel, auctionRoundBound] using
          Nat.lt_floor_add_one
            (Real.log ((Fintype.card G : ℝ) * pmax / (ε * amin)) / Real.log (1 + ε))
      have hlog_lt : Real.log ((Fintype.card G : ℝ) * pmax / (ε * amin)) <
          Real.log ((1 + ε) ^ fuel) := by
        rw [Real.log_pow]
        exact (div_lt_iff₀ hlog_pos).1 hgt
      have harg_pos : 0 < (Fintype.card G : ℝ) * pmax / (ε * amin) := by
        have hpmax_pos : 0 < pmax := by
          obtain ⟨g⟩ := ‹Nonempty G›
          exact lt_of_lt_of_le (hinv.price_pos hε g) (hpmax g)
        have hcard_pos : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.2 Fintype.card_pos
        exact div_pos (mul_pos hcard_pos hpmax_pos) hεa
      exact (Real.log_lt_log_iff harg_pos (pow_pos h1ε fuel)).1 hlog_lt |>.le
    calc res.state.totalSurplus E ε
        ≤ s.totalSurplus E ε / (1 + ε) ^ fuel := hpow
      _ ≤ ((Fintype.card G : ℝ) * pmax) / (1 + ε) ^ fuel :=
            div_le_div_of_nonneg_right htot_le (pow_pos h1ε fuel).le
      _ ≤ ε * amin := by
            rw [div_le_iff₀ (pow_pos h1ε fuel)]
            have h := (div_le_iff₀ hεa).1 hratio_le
            linarith

/-- Outer loop of the Garg–Kapoor auction algorithm running up to `iterFuel` iterations. -/
private noncomputable def runAuctionAux [Nonempty G] (E : LinearExchangeMarket I G) (ε : ℝ)
    (agents : List I) (threshold : ℝ) (roundFuel : ℕ) :
    ℕ → AuctionState I G → AuctionState I G × AuctionStats
  | 0, s => (s, ⟨0, 0, 0⟩)
  | iterFuel + 1, s =>
      if s.totalSurplus E ε ≤ threshold then (s, ⟨0, 0, 0⟩)
      else
        let ir := auctionIteration E ε agents threshold roundFuel s
        if ir.raised then
          let (sf, st) := runAuctionAux E ε agents threshold roundFuel iterFuel ir.state
          (sf, ⟨st.iterations + 1, st.rounds + ir.rounds, st.agentTurns + ir.turns⟩)
        else
          (ir.state, ⟨1, ir.rounds, ir.turns⟩)

private theorem runAuctionAux_spec [Nonempty G] {E : LinearExchangeMarket I G} {ε : ℝ}
    {agents : List I} (hnodup : agents.Nodup) (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    {vmin vmax amin : ℝ} (hvmin : 0 < vmin) (hamin : 0 < amin)
    (hu_bounds : ∀ i g, vmin ≤ E.utility i g ∧ E.utility i g ≤ vmax)
    (hε : 0 < ε) :
    let pmax := (1 + ε) * (vmax / vmin)
    let roundFuel := auctionRoundBound (Fintype.card G) pmax ε amin
    ∀ (iterFuel : ℕ) (s : AuctionState I G)
      (_hinv : AuctionInv E ε s)
      (_hpmax : ∀ g, s.price g ≤ pmax),
      let res := runAuctionAux E ε agents (ε * amin) roundFuel iterFuel s
      AuctionInv E ε res.1 ∧
      (∀ g, res.1.price g ≤ pmax) ∧
      res.2.iterations ≤ iterFuel ∧
      res.2.rounds ≤ res.2.iterations * roundFuel ∧
      res.2.agentTurns ≤ Fintype.card I * res.2.rounds ∧
      (res.1.totalSurplus E ε ≤ ε * amin ∨
        res.1.totalPriceSteps = s.totalPriceSteps + iterFuel) := by
  intro pmax roundFuel iterFuel
  induction iterFuel with
  | zero =>
    intro s hinv hpmax
    refine ⟨hinv, hpmax, le_rfl, by simp [runAuctionAux], by simp [runAuctionAux],
      Or.inr (by simp [runAuctionAux])⟩
  | succ iterFuel ih =>
    intro s hinv hpmax
    by_cases hstop : s.totalSurplus E ε ≤ ε * amin
    · have hres : runAuctionAux E ε agents (ε * amin) roundFuel (iterFuel + 1) s =
          (s, ⟨0, 0, 0⟩) := by
        simp [runAuctionAux, hstop]
      rw [hres]
      exact ⟨hinv, hpmax, Nat.zero_le _, by simp, by simp, Or.inl hstop⟩
    · obtain ⟨hinv1, hpmax1, hrounds1, hturns1, hraise1, hno1⟩ :=
        auctionIteration_spec hnodup hmem hunit hvmin hamin hu_bounds hε hinv hpmax
      set ir := auctionIteration E ε agents (ε * amin) roundFuel s
      cases hr1 : ir.raised
      · have hres : runAuctionAux E ε agents (ε * amin) roundFuel (iterFuel + 1) s =
            (ir.state, ⟨1, ir.rounds, ir.turns⟩) := by
          simp [runAuctionAux, hstop, ir, hr1]
        rw [hres]
        obtain ⟨_, hstop1⟩ := hno1 hr1
        exact ⟨hinv1, hpmax1, Nat.succ_le_succ (Nat.zero_le _), by simpa using hrounds1,
          hturns1, Or.inl hstop1⟩
      · have hres : runAuctionAux E ε agents (ε * amin) roundFuel (iterFuel + 1) s =
            let p := runAuctionAux E ε agents (ε * amin) roundFuel iterFuel ir.state
            (p.1, ⟨p.2.iterations + 1, p.2.rounds + ir.rounds, p.2.agentTurns + ir.turns⟩) := by
          simp [runAuctionAux, hstop, ir, hr1]
        rw [hres]
        have hst1 := hraise1 hr1
        obtain ⟨hinv2, hpmax2, hiters2, hrounds2, hturns2, hdone2⟩ := ih ir.state hinv1 hpmax1
        refine ⟨hinv2, hpmax2, Nat.succ_le_succ hiters2, ?_, ?_, ?_⟩
        · dsimp only
          calc (runAuctionAux E ε agents (ε * amin) roundFuel iterFuel ir.state).2.rounds +
                ir.rounds
              ≤ (runAuctionAux E ε agents (ε * amin) roundFuel iterFuel ir.state).2.iterations *
                  roundFuel + roundFuel := add_le_add hrounds2 hrounds1
            _ = ((runAuctionAux E ε agents (ε * amin) roundFuel iterFuel ir.state).2.iterations +
                  1) * roundFuel := by ring
        · dsimp only
          calc (runAuctionAux E ε agents (ε * amin) roundFuel iterFuel ir.state).2.agentTurns +
                ir.turns
              ≤ Fintype.card I *
                  (runAuctionAux E ε agents (ε * amin) roundFuel iterFuel ir.state).2.rounds +
                Fintype.card I * ir.rounds := add_le_add hturns2 hturns1
            _ = Fintype.card I *
                  ((runAuctionAux E ε agents (ε * amin) roundFuel iterFuel ir.state).2.rounds +
                    ir.rounds) := by ring
        · rcases hdone2 with hstop2 | hsteps2
          · exact Or.inl hstop2
          · right; dsimp only; omega

/-- Full output of the Garg–Kapoor auction algorithm ([Vazirani2007], Section 5.12, pp. 122–124). -/
structure AuctionOutput (I G : Type*) where
  /-- Terminating market-clearing allocation (with unsold remainder assigned to `i₀`). -/
  allocation : I → G → ℝ
  /-- Terminating positive price vector. -/
  price : G → ℝ
  /-- Exact pre-redistribution budget-feasible holdings `low + high`. -/
  preAllocation : I → G → ℝ
  /-- Combinatorial execution counters (iterations, rounds, and agent turns). -/
  stats : AuctionStats

/-- **The Garg–Kapoor `(1 + ε)`-auction algorithm** ([Vazirani2007], Section 5.12, pp. 122–124)
for linear Arrow–Debreu exchange markets, parameterized by accuracy `ε`, fixed round order
`agents`, and an arbitrary recipient `i₀` for terminating unsold remainder. -/
noncomputable def auctionAlgorithm [Nonempty I] [Nonempty G]
    (E : LinearExchangeMarket I G) (ε : ℝ) (agents : List I) (i₀ : I) : AuctionOutput I G :=
  let pmax := (1 + ε) * (E.maxUtility / E.minUtility)
  let roundFuel := auctionRoundBound (Fintype.card G) pmax ε E.minEndowment
  let iterFuel := auctionIterBound (Fintype.card G) pmax ε
  let (sf, st) := runAuctionAux E ε agents (ε * E.minEndowment) roundFuel iterFuel AuctionState.init
  { allocation := sf.finalAllocation i₀
    price := sf.price
    preAllocation := fun i g => sf.low i g + sf.high i g
    stats := st }

/-- **Theorem 5.26** ([Vazirani2007], Section 5.12, p. 124): on any unit-supply linear
Arrow–Debreu exchange market with positive agent endowments (`0 < ∑_g e_{i g}`) and positive
utilities (`0 < u_{i g}`), for every `0 < ε ≤ 1`, `auctionAlgorithm E ε agents i₀` outputs a
`(1 - ε)^2`-approximate market equilibrium `(x, p)` such that:

1. `E.IsApproxEquilibrium ε x p` (exact market clearing and `(1 - ε)^2`-optimal utility for every
   agent; Lemma 5.25);
2. pre-redistribution holdings `preAllocation` are budget-feasible and already deliver at least
   `(1 - ε)^2` of optimal utility for every agent;
3. every price lies in `[1, p_max]` with `p_max = (1 + ε) * (u_max / u_min)`, and at least one
   good has price `1` at termination;
4. iterations are bounded by `n · ⌊log_{1+ε} p_max⌋ + 1` (Lemma 5.24), rounds are bounded by
   `iterations · (⌊log_{1+ε}(n · p_max / (ε · a_min))⌋ + 1)` (Lemma 5.23), and agent turns are
   bounded by `m · rounds`.

This theorem certifies the exact combinatorial iteration, round, and agent-turn bounds matching
`O((m n / ε^2) log(u_max / u_min) log(n u_max / (ε a_min u_min)))`; it is not a Word-RAM or
Turing-machine bit-complexity theorem. -/
theorem auctionAlgorithm_spec [Nonempty I] [Nonempty G] {E : LinearExchangeMarket I G}
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {agents : List I} (hnodup : agents.Nodup) (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    (hend_pos : ∀ i, 0 < ∑ g : G, E.endowment i g)
    (hu_pos : ∀ i g, 0 < E.utility i g) (i₀ : I) :
    let out := E.auctionAlgorithm ε agents i₀
    let pmax := (1 + ε) * (E.maxUtility / E.minUtility)
    let roundFuel := auctionRoundBound (Fintype.card G) pmax ε E.minEndowment
    let iterFuel := auctionIterBound (Fintype.card G) pmax ε
    E.IsApproxEquilibrium ε out.allocation out.price ∧
    (∀ i, IsBudgetFeasible out.price (E.toExchangeMarket.income out.price i)
      (out.preAllocation i)) ∧
    (∀ g, 1 ≤ out.price g ∧ out.price g ≤ pmax) ∧
    (∃ g, out.price g = 1) ∧
    out.stats.iterations ≤ iterFuel ∧
    out.stats.rounds ≤ out.stats.iterations * roundFuel ∧
    out.stats.agentTurns ≤ Fintype.card I * out.stats.rounds := by
  intro out pmax roundFuel iterFuel
  have hvmin : 0 < E.minUtility := E.minUtility_pos hu_pos
  have hamin : 0 < E.minEndowment := E.minEndowment_pos hend_pos
  have hu_bounds : ∀ i g, E.minUtility ≤ E.utility i g ∧ E.utility i g ≤ E.maxUtility :=
    fun i g => ⟨E.minUtility_le i g, E.le_maxUtility i g⟩
  have hpmax1 : 1 ≤ pmax := by
    have hle : 1 ≤ E.maxUtility / E.minUtility :=
      (one_le_div hvmin).2 E.minUtility_le_maxUtility
    nlinarith
  have hinit_pmax : ∀ g : G, (AuctionState.init : AuctionState I G).price g ≤ pmax :=
    fun _ => hpmax1
  set res := runAuctionAux E ε agents (ε * E.minEndowment) roundFuel iterFuel AuctionState.init
  obtain ⟨hinv, hpmax_f, hiters, hrounds, hturns, hdone⟩ :=
    runAuctionAux_spec hnodup hmem hunit hvmin hamin hu_bounds hε iterFuel
      AuctionState.init (AuctionInv.init_inv E) hinit_pmax
  have hstop : res.1.totalSurplus E ε ≤ ε * E.minEndowment := by
    rcases hdone with hle | hsteps
    · exact hle
    · exfalso
      have hbd := hinv.totalPriceSteps_le hε hpmax_f
      have hinit0 : (AuctionState.init : AuctionState I G).totalPriceSteps = 0 := by
        simp [AuctionState.totalPriceSteps, AuctionState.init]
      rw [hinit0, zero_add] at hsteps
      have hcontra : iterFuel ≤ Fintype.card G * Nat.floor (Real.log pmax / Real.log (1 + ε)) :=
        hsteps ▸ hbd
      simp only [iterFuel, auctionIterBound] at hcontra
      omega
  have happrox : E.IsApproxEquilibrium ε (res.1.finalAllocation i₀) res.1.price :=
    hinv.isApproxEquilibrium_finalAllocation hunit hε hε1 E.minEndowment_le hstop i₀
  exact ⟨happrox, fun i => hinv.isBudgetFeasible_holdings hε i,
    fun g => ⟨hinv.one_le_price hε g, hpmax_f g⟩, hinv.exists_price_eq_one ‹Nonempty G›,
    hiters, hrounds, hturns⟩

/-- Real-valued `O((m n / ε^2) log(pmax) log(n pmax / (ε amin)))` agent-turn corollary of
**Theorem 5.26** ([Vazirani2007], Section 5.12, p. 124) for `0 < ε ≤ 1`. -/
theorem auctionAlgorithm_turns_le_real [Nonempty I] [Nonempty G] {E : LinearExchangeMarket I G}
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {agents : List I} (hnodup : agents.Nodup) (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    (hend_pos : ∀ i, 0 < ∑ g : G, E.endowment i g)
    (hu_pos : ∀ i g, 0 < E.utility i g) (i₀ : I) :
    let out := E.auctionAlgorithm ε agents i₀
    let pmax := (1 + ε) * (E.maxUtility / E.minUtility)
    (out.stats.agentTurns : ℝ) ≤
      (Fintype.card I : ℝ) *
        ((2 * (Fintype.card G : ℝ) / ε) * Real.log pmax + 1) *
        ((2 / ε) * max 0 (Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment))) + 1) := by
  intro out pmax
  obtain ⟨-, -, -, -, hiters, hrounds, hturns⟩ :=
    auctionAlgorithm_spec hε hε1 hnodup hmem hunit hend_pos hu_pos i₀
  have hlog_ge : ε / 2 ≤ Real.log (1 + ε) := AuctionInv.half_le_log_one_add hε hε1
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hvmin : 0 < E.minUtility := E.minUtility_pos hu_pos
  have hpmax1 : 1 ≤ pmax := by
    have hle : 1 ≤ E.maxUtility / E.minUtility :=
      (one_le_div hvmin).2 E.minUtility_le_maxUtility
    nlinarith
  have hiter_real : (out.stats.iterations : ℝ) ≤
      (2 * (Fintype.card G : ℝ) / ε) * Real.log pmax + 1 := by
    have h1 : (out.stats.iterations : ℝ) ≤
        (Fintype.card G : ℝ) * (Nat.floor (Real.log pmax / Real.log (1 + ε)) : ℝ) + 1 := by
      exact_mod_cast hiters
    have hfloor : (Nat.floor (Real.log pmax / Real.log (1 + ε)) : ℝ) ≤
        Real.log pmax / Real.log (1 + ε) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hpmax1) hlog_pos.le)
    have hdiv : Real.log pmax / Real.log (1 + ε) ≤ (2 / ε) * Real.log pmax := by
      calc Real.log pmax / Real.log (1 + ε)
          ≤ Real.log pmax / (ε / 2) :=
              div_le_div_of_nonneg_left (Real.log_nonneg hpmax1) (by positivity) hlog_ge
        _ = (2 / ε) * Real.log pmax := by ring
    calc (out.stats.iterations : ℝ)
        ≤ (Fintype.card G : ℝ) * (Real.log pmax / Real.log (1 + ε)) + 1 := by
            nlinarith [show (0 : ℝ) ≤ Fintype.card G from Nat.cast_nonneg _]
      _ ≤ (Fintype.card G : ℝ) * ((2 / ε) * Real.log pmax) + 1 := by
            nlinarith [show (0 : ℝ) ≤ Fintype.card G from Nat.cast_nonneg _]
      _ = (2 * (Fintype.card G : ℝ) / ε) * Real.log pmax + 1 := by ring
  have hround_real : (auctionRoundBound (Fintype.card G) pmax ε E.minEndowment : ℝ) ≤
      (2 / ε) * max 0 (Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment))) + 1 := by
    simp only [auctionRoundBound, Nat.cast_add, Nat.cast_one]
    have hfloor : (Nat.floor (Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment)) /
        Real.log (1 + ε)) : ℝ) ≤
        max 0 (Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment))) /
          Real.log (1 + ε) := by
      by_cases hneg : Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment)) /
          Real.log (1 + ε) < 0
      · rw [Nat.floor_eq_zero.2 (by linarith)]
        simp only [Nat.cast_zero]
        exact div_nonneg (le_max_left _ _) hlog_pos.le
      · push Not at hneg
        have hfl := Nat.floor_le hneg
        exact hfl.trans (div_le_div_of_nonneg_right (le_max_right _ _) hlog_pos.le)
    have hdiv : max 0 (Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment))) /
        Real.log (1 + ε) ≤
        (2 / ε) * max 0 (Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment))) := by
      calc max 0 (Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment))) / Real.log (1 + ε)
          ≤ max 0 (Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment))) / (ε / 2) :=
              div_le_div_of_nonneg_left (le_max_left _ _) (by positivity) hlog_ge
        _ = (2 / ε) * max 0 (Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment))) := by
              ring
    linarith
  have hcomb : (out.stats.agentTurns : ℝ) ≤
      (Fintype.card I : ℝ) * (out.stats.iterations : ℝ) *
        (auctionRoundBound (Fintype.card G) pmax ε E.minEndowment : ℝ) := by
    have h1 : (out.stats.agentTurns : ℝ) ≤ (Fintype.card I : ℝ) * (out.stats.rounds : ℝ) := by
      exact_mod_cast hturns
    have h2 : (out.stats.rounds : ℝ) ≤ (out.stats.iterations : ℝ) *
        (auctionRoundBound (Fintype.card G) pmax ε E.minEndowment : ℝ) := by
      exact_mod_cast hrounds
    calc (out.stats.agentTurns : ℝ)
        ≤ (Fintype.card I : ℝ) * (out.stats.rounds : ℝ) := h1
      _ ≤ (Fintype.card I : ℝ) * ((out.stats.iterations : ℝ) *
            (auctionRoundBound (Fintype.card G) pmax ε E.minEndowment : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = (Fintype.card I : ℝ) * (out.stats.iterations : ℝ) *
            (auctionRoundBound (Fintype.card G) pmax ε E.minEndowment : ℝ) := by ring
  have hiter_nn : 0 ≤ (2 * (Fintype.card G : ℝ) / ε) * Real.log pmax + 1 := by
    have h1 : 0 ≤ (2 * (Fintype.card G : ℝ) / ε) * Real.log pmax :=
      mul_nonneg (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hε.le)
        (Real.log_nonneg hpmax1)
    linarith
  have hround_nn : 0 ≤ (auctionRoundBound (Fintype.card G) pmax ε E.minEndowment : ℝ) :=
    Nat.cast_nonneg _
  calc (out.stats.agentTurns : ℝ)
      ≤ (Fintype.card I : ℝ) * (out.stats.iterations : ℝ) *
          (auctionRoundBound (Fintype.card G) pmax ε E.minEndowment : ℝ) := hcomb
    _ ≤ (Fintype.card I : ℝ) * ((2 * (Fintype.card G : ℝ) / ε) * Real.log pmax + 1) *
          (auctionRoundBound (Fintype.card G) pmax ε E.minEndowment : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hiter_real (Nat.cast_nonneg _)) hround_nn
    _ ≤ (Fintype.card I : ℝ) * ((2 * (Fintype.card G : ℝ) / ε) * Real.log pmax + 1) *
          ((2 / ε) * max 0 (Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment))) + 1) :=
        mul_le_mul_of_nonneg_left hround_real (mul_nonneg (Nat.cast_nonneg _) hiter_nn)

end Algorithm

end LinearExchangeMarket

end Cslib.GameTheory.Market
