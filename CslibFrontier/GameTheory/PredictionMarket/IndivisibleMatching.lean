/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
public import CslibFrontier.GameTheory.PredictionMarket.OrderMatching
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Complexity.CookLevin.Correctness
import CslibFrontier.Computability.Complexity.CookLevin.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Foundations.Data.Nat.Radix.Unique
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Indivisible Compound Order Matching (`NP`-Complete and `Σ₂ᵖ`-Complete) and `O(log n)`-Event Bounds

This module completes the computational complexity classification of compound prediction market
order matching from [PennockSami2007, §26.3.1, pp. 659–661]:

* **Example 26.4** ([PennockSami2007, p. 660]): concrete 2-event indivisible matching witness
  (`exampleTwoEventOrders`, `exampleTwoEventOrders_mem_IndivisibleOrderMatching`).
* **Theorem 26.7(i)** ([PennockSami2007, p. 661]): indivisible compound order matching restricted
  to `O(log n)` base events (`2 ^ |E| ≤ C * (n + 1) ^ c` on the general `encOrderList` encoding) is
  natively **`NP`-complete** for every nontrivial parameter pair `2 ≤ C * 2 ^ c`
  (`LogBoundedIndivisibleOrderMatching_npComplete`), proved by enumerating the `≤ C * (n + 1) ^ c`
  distinct-variable truth assignments for membership and reducing `SubsetSum` using a single base
  event `X₀` for hardness.
* **Theorem 26.7(ii)** ([PennockSami2007, p. 661]): general indivisible compound order matching with
  unlimited base events is natively **`Σ₂ᵖ`-complete**
  (`IndivisibleOrderMatching_sigmaPComplete_two`, in `SigmaP 2 encOrderList`). Membership checks
  integer-scaled auctioneer surplus over the existential acceptance mask and universal variable
  assignment; hardness reduces an arbitrary `Σ₂ᵖ` language directly via the Cook–Levin CNF tableau
  of the negated verifier and a base-3 unconditional order-book gadget forcing unique acceptance of
  the checker, master, and one literal order per existential certificate bit.
* **Theorem 26.6(i) reduction and `NP ∩ coNP` membership** ([PennockSami2007, pp. 660–661]):
  divisible compound order matching with `O(log n)` base events (`LogBoundedDivisibleOrderMatching`)
  reduces unconditionally in polynomial time to `LPFeasibility`
  (`polyTimeReducible_LogBoundedDivisibleOrderMatching_LPFeasibility`), placing it unconditionally
  in `NP ∩ coNP` (`LogBoundedDivisibleOrderMatching_mem_NP_inter_coNP`). Because polynomial-time LP
  solving (`LPFeasibility ∈ P`) is not yet formalized in this library (open under `#7789`), the
  consequent `P`-membership (`LogBoundedDivisibleOrderMatching_mem_P_of_LPFeasibility_mem_P`) is
  provided as a named conditional step rather than an unconditional headline.

## Main definitions

* `Cslib.GameTheory.PredictionMarket.IndivisibleOrderMatching`: indivisible compound order matching
  decision problem [PennockSami2007, Definition 26.3, p. 659].
* `Cslib.GameTheory.PredictionMarket.distinctOrderVars`: the deduplicated list of base events
  occurring in an order book.
* `Cslib.GameTheory.PredictionMarket.LogBoundedEvents`,
  `Cslib.GameTheory.PredictionMarket.LogBoundedIndivisibleOrderMatching`,
  `Cslib.GameTheory.PredictionMarket.LogBoundedDivisibleOrderMatching`: the `O(log n)` base-event
  restrictions (`2 ^ |E| ≤ C * (|encOrderList O| + 1) ^ c`) on the general order-list encoding.
* `Cslib.GameTheory.PredictionMarket.exampleTwoEventOrders`: the two-order, two-event book of
  [PennockSami2007, Example 26.4, p. 660].

## Main results

* `Cslib.GameTheory.PredictionMarket.exampleTwoEventOrders_mem_IndivisibleOrderMatching`,
  `Cslib.GameTheory.PredictionMarket.exampleTwoEventOrders_mem_LogBoundedIndivisibleOrderMatching`:
  [PennockSami2007, Example 26.4, p. 660].
* `polyTimeReducible_LogBoundedDivisibleOrderMatching_LPFeasibility`,
  `LogBoundedDivisibleOrderMatching_mem_NP_inter_coNP`,
  `LogBoundedDivisibleOrderMatching_mem_P_of_LPFeasibility_mem_P`: polynomial-time LP reduction,
  unconditional `NP ∩ coNP` membership, and conditional `P` step for
  [PennockSami2007, Theorem 26.6(i), pp. 660–661].
* `LogBoundedIndivisibleOrderMatching_mem_NP`,
  `polyTimeReducible_SubsetSum_LogBoundedIndivisibleOrderMatching`,
  `LogBoundedIndivisibleOrderMatching_npHard`,
  `LogBoundedIndivisibleOrderMatching_npComplete`: native `NP`-completeness for `O(log n)` base
  events [PennockSami2007, Theorem 26.7(i), p. 661].
* `Cslib.GameTheory.PredictionMarket.IndivisibleOrderMatching_mem_SigmaP_two`,
  `Cslib.GameTheory.PredictionMarket.IndivisibleOrderMatching_sigmaPHard_two`,
  `Cslib.GameTheory.PredictionMarket.IndivisibleOrderMatching_sigmaPComplete_two`: native
  `Σ₂ᵖ`-completeness for unlimited base events [PennockSami2007, Theorem 26.7(ii), p. 661].

## References

* [D. M. Pennock, R. Sami, *Computational Aspects of Prediction Markets*, Chapter 26 of
  *Algorithmic Game Theory*, §26.3.1, pp. 659–661][PennockSami2007]
-/

public section

open Cslib.ForMathlib.Nat (eq_of_sum_mul_pow_eq)

open Finset Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped List

namespace Cslib.GameTheory.PredictionMarket

/-! ### Decision problems, distinct base events, and `O(log n)` restriction -/

/-- Decision problem **Indivisible Compound Order Matching**
[PennockSami2007, Definition 26.3 & Theorem 26.7, pp. 659, 661]: lists of compound orders admitting
an indivisible match (`α ∈ {0, 1}^m` trading a positive quantity on at least one order,
`∃ i, 0 < α i * |O[i].quantity|`, with nonnegative auctioneer surplus in every state). -/
@[expose] def IndivisibleOrderMatching : Set (List CompoundOrder) :=
  {O | HasIndivisibleMatch O}

/-- The deduplicated list of distinct base events occurring across all event and conditioning
formulas of `O`, ordered by first occurrence. -/
@[expose] def distinctOrderVars (O : List CompoundOrder) : List ℕ :=
  CNF.distinctVars (O.flatMap fun o => o.event ++ o.condition : CNF ℕ)

/-- Polynomial-state-space (`O(log n)` base-event) restriction on the general encoding
`encOrderList`: the `|E| = (distinctOrderVars O).length` distinct base events yield at most
`C * (|encOrderList O| + 1) ^ c` truth-value states [PennockSami2007, §26.3.1.3, p. 660]. -/
@[expose] def LogBoundedEvents (C c : ℕ) (O : List CompoundOrder) : Prop :=
  2 ^ (distinctOrderVars O).length ≤ C * ((encOrderList O).length + 1) ^ c

/-- Indivisible compound order matching restricted to `O(log n)` base events on the general
`encOrderList` encoding [PennockSami2007, Theorem 26.7(i), p. 661]. -/
@[expose] def LogBoundedIndivisibleOrderMatching (C c : ℕ) : Set (List CompoundOrder) :=
  {O | O ∈ IndivisibleOrderMatching ∧ LogBoundedEvents C c O}

/-- Divisible compound order matching restricted to `O(log n)` base events on the general
`encOrderList` encoding [PennockSami2007, Theorem 26.6(i), pp. 660–661]. -/
@[expose] def LogBoundedDivisibleOrderMatching (C c : ℕ) : Set (List CompoundOrder) :=
  {O | O ∈ DivisibleOrderMatching ∧ LogBoundedEvents C c O}

private theorem vars_orderCNF (O : List CompoundOrder) :
    CNF.vars (O.flatMap fun o => o.event ++ o.condition : CNF ℕ) = orderVars O := by
  simp [CNF.vars, orderVars, List.flatMap_def, List.map_flatten, List.flatten_flatten,
    Function.comp_def]

theorem mem_distinctOrderVars {O : List CompoundOrder} {v : ℕ} :
    v ∈ distinctOrderVars O ↔ v ∈ orderVars O := by
  rw [distinctOrderVars, CNF.mem_distinctVars, vars_orderCNF]

theorem nodup_distinctOrderVars (O : List CompoundOrder) : (distinctOrderVars O).Nodup :=
  CNF.nodup_distinctVars (O.flatMap fun (o : CompoundOrder) => o.event ++ o.condition : CNF ℕ)

theorem length_distinctOrderVars_le (O : List CompoundOrder) :
    (distinctOrderVars O).length ≤ (encOrderList O).length := by
  let φ : CNF ℕ := O.flatMap fun o => o.event ++ o.condition
  calc (distinctOrderVars O).length
      = φ.numVars := CNF.length_distinctVars φ
    _ ≤ φ.vars.length := CNF.numVars_le_length_vars φ
    _ = (orderVars O).length := congrArg List.length (vars_orderCNF O)
    _ ≤ (encOrderList O).length := length_orderVars_le O

/-- Assignment on `ℕ` decoding bitmask `s : ℕ` along `distinctOrderVars O`, reusing
`Cslib.Logic.PL.bitsAssignment`. -/
private abbrev distinctState (O : List CompoundOrder) (s : ℕ) : ℕ → Bool :=
  bitsAssignment (distinctOrderVars O) s

private theorem exists_distinctState_eq_orderPayoff (O : List CompoundOrder) (ω : ℕ → Bool) :
    ∃ s < 2 ^ (distinctOrderVars O).length,
      ∀ o ∈ O, orderPayoff o (distinctState O s) = orderPayoff o ω := by
  obtain ⟨s, hs, hseq⟩ := exists_lt_two_pow_bitsAssignment_eq (vs := distinctOrderVars O) ω
  refine ⟨s, hs, fun o ho => orderPayoff_congr fun v hv => ?_⟩
  exact hseq v (mem_distinctOrderVars.mpr (List.mem_flatMap.mpr ⟨o, ho, hv⟩))

private theorem auctioneerPayoff_nil (α : Fin ([] : List CompoundOrder).length → ℝ) (ω : ℕ → Bool) :
    auctioneerPayoff [] α ω = 0 :=
  Finset.sum_empty

private theorem auctioneerPayoff_cons (o : CompoundOrder) (O : List CompoundOrder)
    (α : Fin (o :: O).length → ℝ) (ω : ℕ → Bool) :
    auctioneerPayoff (o :: O) α ω =
      -(α 0) * orderPayoff o ω + auctioneerPayoff O (α ∘ Fin.succ) ω :=
  Fin.sum_univ_succ _

private theorem auctioneerPayoff_congr_orderPayoff {O : List CompoundOrder}
    {α : Fin O.length → ℝ} {ω₁ ω₂ : ℕ → Bool}
    (h : ∀ o ∈ O, orderPayoff o ω₁ = orderPayoff o ω₂) :
    auctioneerPayoff O α ω₁ = auctioneerPayoff O α ω₂ :=
  Finset.sum_congr rfl fun i _ => by rw [h O[i] (List.getElem_mem i.isLt)]

private theorem orderPayoff_half (q : ℚ) (φ : CNF ℕ) (ω : ℕ → Bool) :
    orderPayoff ⟨q, 1 / 2, φ, []⟩ ω =
      (if φ.eval ω then (1 : ℝ) else -1) * ((q : ℝ) / 2) := by
  simp only [orderPayoff, CNF.eval_nil, ↓reduceIte, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cases φ.eval ω <;> (simp only [↓reduceIte, Bool.false_eq_true]; ring)

/-- Reindexing an indivisible match along `e : ι ≃ Fin O.length` and replacing `{0, 1}` weights
with a Boolean acceptance indicator `b : ι → Bool`. -/
private theorem hasIndivisibleMatch_iff_exists_bool {O : List CompoundOrder} {ι : Type*}
    [Fintype ι] (e : ι ≃ Fin O.length) :
    HasIndivisibleMatch O ↔
      ∃ b : ι → Bool, (∃ i, b i = true ∧ O[e i].quantity ≠ 0) ∧
        ∀ ω : ℕ → Bool, 0 ≤ ∑ i : ι, if b i then -orderPayoff O[e i] ω else 0 := by
  constructor
  · rintro ⟨α, h01, ⟨i₀, hi₀⟩, hpay⟩
    have hα₀ : α i₀ = 1 := by
      rcases h01 i₀ with h0 | h1
      · simp [h0] at hi₀
      · exact h1
    have hq₀ : O[i₀].quantity ≠ 0 := by
      intro hq
      simp only [Fin.getElem_fin] at hq
      simp [hq] at hi₀
    refine ⟨fun i => decide (α (e i) = 1),
      ⟨e.symm i₀, by simp [hα₀], by simpa using hq₀⟩, fun ω => ?_⟩
    have hsum : ∑ i : ι, (if decide (α (e i) = 1) then -orderPayoff O[e i] ω else 0) =
        auctioneerPayoff O α ω := by
      rw [auctioneerPayoff, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases h01 (e i) with h | h <;> simp [h]
    rw [hsum]
    exact hpay ω
  · rintro ⟨b, ⟨i₀, hi₀, hq₀⟩, hpay⟩
    refine ⟨fun j => if b (e.symm j) then 1 else 0, fun j => by dsimp only; split_ifs <;> simp,
      ⟨e i₀, by simpa [hi₀] using abs_pos.2 (Rat.cast_ne_zero (α := ℝ).2 hq₀)⟩, fun ω => ?_⟩
    have hsum : auctioneerPayoff O (fun j => if b (e.symm j) then 1 else 0) ω =
        ∑ i : ι, if b i then -orderPayoff O[e i] ω else 0 := by
      rw [auctioneerPayoff, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => by simp; split_ifs <;> ring
    rw [hsum]
    exact hpay ω

/-! ### Example 26.4 ([PennockSami2007, p. 660]) -/

/-- The concrete 2-event, 2-order book of [PennockSami2007, Example 26.4, p. 660]:
buy 1 unit of `S_{X₀ ∧ X₁}` at `0.4 = 2/5`, and sell 1 unit of `S_{X₀}` at `0.3 = 3/10`. -/
@[expose] def exampleTwoEventOrders : List CompoundOrder :=
  [⟨1, 2 / 5, [[(0, true)], [(1, true)]], []⟩,
   ⟨-1, 3 / 10, [[(0, true)]], []⟩]

/-- **Example 26.4** ([PennockSami2007, p. 660]): the two orders match indivisibly (`α = (1, 1)`),
yielding nonnegative auctioneer surplus `ϒ_auc = (0.1, 1.1, 0.1, 0.1)` across all 4 states. -/
theorem exampleTwoEventOrders_mem_IndivisibleOrderMatching :
    exampleTwoEventOrders ∈ IndivisibleOrderMatching := by
  refine ⟨fun _ => 1, fun _ => Or.inr rfl, ⟨⟨0, by decide⟩, by simp [exampleTwoEventOrders]⟩,
    fun ω => ?_⟩
  simp only [exampleTwoEventOrders, auctioneerPayoff_cons, auctioneerPayoff_nil,
    Function.comp_apply, orderPayoff, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
    Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true, ↓reduceIte, add_zero]
  cases ω 0 <;> cases ω 1 <;> norm_num

/-- Example 26.4 also lies in `LogBoundedIndivisibleOrderMatching 1 1` (`|E| = 2`, `2 ^ 2 = 4`). -/
theorem exampleTwoEventOrders_mem_LogBoundedIndivisibleOrderMatching :
    exampleTwoEventOrders ∈ LogBoundedIndivisibleOrderMatching 1 1 := by
  refine ⟨exampleTwoEventOrders_mem_IndivisibleOrderMatching, ?_⟩
  have hvars : (distinctOrderVars exampleTwoEventOrders).length = 2 := by
    rw [distinctOrderVars, CNF.length_distinctVars, CNF.numVars, vars_orderCNF]
    decide
  have hlen : 3 ≤ (encOrderList exampleTwoEventOrders).length := by
    have h := length_le_encList_of_mem encCompoundOrder
      (show (⟨1, 2 / 5, [[(0, true)], [(1, true)]], []⟩ : CompoundOrder) ∈ exampleTwoEventOrders by
        simp [exampleTwoEventOrders])
    enc_len [encOrderList, encCompoundOrder_apply] at h ⊢
  simp only [LogBoundedEvents, hvars, pow_one, one_mul]
  omega

/-! ### Shared integer-scaled auctioneer payoff and polynomial-time helpers -/

/-- Product of all `(quantity.den * price.den)` denominators across `O`, used to clear denominators
for exact integer verification of indivisible acceptance masks. -/
private def commonDen (O : List CompoundOrder) : ℕ :=
  ((O.map fun o => ((o.quantity.den * o.price.den : ℕ) : ℤ)).prod).toNat

private theorem commonDen_prod_pos (O : List CompoundOrder) :
    0 < (O.map fun o => ((o.quantity.den * o.price.den : ℕ) : ℤ)).prod :=
  List.prod_pos fun _ h => by
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp h
    exact Nat.cast_pos.mpr (Nat.mul_pos o.quantity.pos o.price.pos)

private theorem commonDen_pos (O : List CompoundOrder) : 0 < commonDen O :=
  Int.lt_toNat.mpr (commonDen_prod_pos O)

private theorem commonDen_cast_eq (O : List CompoundOrder) :
    (commonDen O : ℤ) = (O.map fun o => ((o.quantity.den * o.price.den : ℕ) : ℤ)).prod :=
  Int.toNat_of_nonneg (commonDen_prod_pos O).le

private theorem den_dvd_commonDen {O : List CompoundOrder} {o : CompoundOrder} (ho : o ∈ O) :
    o.quantity.den * o.price.den ∣ commonDen O := by
  have hprod : ((o.quantity.den * o.price.den : ℕ) : ℤ) ∣
      (O.map fun o => ((o.quantity.den * o.price.den : ℕ) : ℤ)).prod :=
    List.dvd_prod (List.mem_map_of_mem ho)
  rw [← commonDen_cast_eq] at hprod
  exact Int.ofNat_dvd.mp hprod

/-- Integer-scaled auctioneer surplus `(commonDen O) * auctioneerPayoff O mask ω` for an
acceptance bitmask `mask : List Bool`. -/
private def scaledAuctioneerPayoff (O : List CompoundOrder) (mask : List Bool)
    (ω : ℕ → Bool) : ℤ :=
  ((maskSelect O mask).map fun o =>
    -(((commonDen O / (o.quantity.den * o.price.den) : ℕ) : ℤ) * intOrderPayoff o ω)).sum

private theorem scaledOrderPayoff_cast_eq {O : List CompoundOrder} {o : CompoundOrder}
    (ho : o ∈ O) (ω : ℕ → Bool) :
    ((((commonDen O / (o.quantity.den * o.price.den) : ℕ) : ℤ) * intOrderPayoff o ω : ℤ) : ℝ) =
      (commonDen O : ℝ) * orderPayoff o ω := by
  have hdvd := den_dvd_commonDen ho
  have hmul : (commonDen O / (o.quantity.den * o.price.den)) * (o.quantity.den * o.price.den) =
      commonDen O := Nat.div_mul_cancel hdvd
  have hmulR : ((commonDen O / (o.quantity.den * o.price.den) : ℕ) : ℝ) *
      ((o.quantity.den : ℝ) * (o.price.den : ℝ)) = (commonDen O : ℝ) := by
    exact_mod_cast hmul
  rw [Int.cast_mul, Int.cast_natCast, intOrderPayoff_cast_eq, ← mul_assoc, hmulR]

private theorem sum_maskSelect_map_eq {α M : Type*} [AddCommMonoid M] (l : List α)
    (mask : List Bool) (f : α → M) :
    ((maskSelect l mask).map f).sum =
      ∑ i : Fin l.length, if mask.getD i.val false then f l[i] else 0 := by
  induction l generalizing mask with
  | nil => simp
  | cons a l ih =>
    rw [maskSelect_cons, List.map_append, List.sum_append, ih]
    change _ = ∑ i : Fin (l.length + 1), if mask.getD i.val false then f (a :: l)[i] else 0
    rw [Fin.sum_univ_succ]
    cases mask with
    | nil => simp
    | cons b bs =>
      cases b <;> simp

private theorem scaledAuctioneerPayoff_cast_eq (O : List CompoundOrder) (mask : List Bool)
    (ω : ℕ → Bool) :
    (scaledAuctioneerPayoff O mask ω : ℝ) =
      (commonDen O : ℝ) *
        auctioneerPayoff O (fun i => if mask.getD i.val false then 1 else 0) ω := by
  have h1 : (scaledAuctioneerPayoff O mask ω : ℝ) =
      ((maskSelect O mask).map fun o =>
        -((((commonDen O / (o.quantity.den * o.price.den) : ℕ) : ℤ) * intOrderPayoff o ω : ℤ) :
          ℝ)).sum := by
    simp only [scaledAuctioneerPayoff, Int.cast_list_sum, List.map_map, Function.comp_def,
      Int.cast_neg]
  rw [h1, sum_maskSelect_map_eq, auctioneerPayoff, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hsc := scaledOrderPayoff_cast_eq (O := O) (List.getElem_mem i.isLt) ω
  simp only [Fin.getElem_fin]
  rw [hsc]
  split_ifs <;> ring

private theorem scaledAuctioneerPayoff_nonneg_iff (O : List CompoundOrder) (mask : List Bool)
    (ω : ℕ → Bool) :
    0 ≤ scaledAuctioneerPayoff O mask ω ↔
      0 ≤ auctioneerPayoff O (fun i => if mask.getD i.val false then 1 else 0) ω := by
  have hD : (0 : ℝ) < (commonDen O : ℝ) := Nat.cast_pos.mpr (commonDen_pos O)
  have hcast : (0 : ℝ) ≤ (scaledAuctioneerPayoff O mask ω : ℝ) ↔
      0 ≤ scaledAuctioneerPayoff O mask ω := by exact_mod_cast Iff.rfl
  rw [← hcast, scaledAuctioneerPayoff_cast_eq]
  exact mul_nonneg_iff_of_pos_left hD

private theorem any_maskSelect_iff {α : Type*} (l : List α) (mask : List Bool) (p : α → Bool) :
    (maskSelect l mask).any p = true ↔
      ∃ i : Fin l.length, mask.getD i.val false = true ∧ p l[i] = true := by
  induction l generalizing mask with
  | nil => simp
  | cons a l ih =>
    rw [maskSelect_cons, List.any_append, Bool.or_eq_true, ih]
    change _ ↔ ∃ i : Fin (l.length + 1), mask.getD i.val false = true ∧ p (a :: l)[i] = true
    rw [Fin.exists_fin_succ]
    cases mask with
    | nil => simp
    | cons b bs =>
      cases b <;> simp

private theorem hasOneAccepted_iff (O : List CompoundOrder) (mask : List Bool) :
    (maskSelect O mask).any (fun o => decide (o.quantity.num ≠ 0)) = true ↔
      ∃ i : Fin O.length,
        0 < (if mask.getD i.val false then (1 : ℝ) else 0) * |(O[i].quantity : ℝ)| := by
  rw [any_maskSelect_iff]
  refine exists_congr fun i => ?_
  cases hb : mask.getD i.val false
  · simp
  · simp only [↓reduceIte, one_mul, true_and, decide_eq_true_eq, abs_pos, ne_eq,
      Rat.cast_eq_zero, Rat.num_eq_zero]

@[local fun_prop]
private theorem computableInPolyTime_distinctOrderVars :
    ComputableInPolyTime distinctOrderVars encOrderList (encList encNat) := by
  fun_prop [distinctOrderVars]

@[local fun_prop]
private theorem computableInPolyTime_commonDen :
    ComputableInPolyTime commonDen encOrderList encNat := by
  polytime [commonDen]

private def stateBound (C c : ℕ) (O : List CompoundOrder) : ℕ :=
  C * ((encOrderList O).length + 1) ^ c

private def logBoundedCheck (C c : ℕ) (O : List CompoundOrder) : Bool :=
  decide (2 ^ (distinctOrderVars O).length ≤ stateBound C c O)

private theorem logBoundedCheck_eq_true_iff (C c : ℕ) (O : List CompoundOrder) :
    logBoundedCheck C c O = true ↔ LogBoundedEvents C c O :=
  decide_eq_true_iff

@[local fun_prop]
private theorem computableInPolyTime_stateBound (C c : ℕ) :
    ComputableInPolyTime (stateBound C c) encOrderList encUnary := by
  let poly : Polynomial ℕ := Polynomial.C C * (Polynomial.X + 1) ^ c
  exact ((unary_eval poly).comp (encoding_length encOrderList)).of_enc_eq fun O =>
    congrArg encUnary (by simp [poly, stateBound])

@[local fun_prop]
private theorem computableInPolyTime_logBoundedCheck (C c : ℕ) :
    ComputableInPolyTime (logBoundedCheck C c) encOrderList encBool := by
  unfold logBoundedCheck
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_stateCount (C c : ℕ) :
    ComputableInPolyTime
      (fun O : List CompoundOrder => min (stateBound C c O) (2 ^ (distinctOrderVars O).length))
      encOrderList encUnary := by
  polytime

@[local fun_prop]
private theorem computableInPolyTime_intOrderPayoff_distinctState :
    ComputableInPolyTime
      (fun p : (List CompoundOrder × ℕ) × CompoundOrder =>
        intOrderPayoff p.2 (distinctState p.1.1 p.1.2))
      (encProd (encProd encOrderList encNat) encCompoundOrder) encIntBin := by
  have := CNF.computableInPolyTime_eval_bitsAssignment encNat
  unfold intOrderPayoff distinctState
  realize_ppt

private theorem computableInPolyTime_scaledAuctioneerPayoff_of_payoff {β : Type}
    {encB : β ↪ List Bool} {assign : List CompoundOrder × β → ℕ → Bool}
    (hpay : ComputableInPolyTime
      (fun p : (List CompoundOrder × β) × CompoundOrder => intOrderPayoff p.2 (assign p.1))
      (encProd (encProd encOrderList encB) encCompoundOrder) encIntBin) :
    ComputableInPolyTime
      (fun p : (List CompoundOrder × List Bool) × β =>
        scaledAuctioneerPayoff p.1.1 p.1.2 (assign (p.1.1, p.2)))
      (encProd (encProd encOrderList encBits) encB) encIntBin := by
  have := intBin_natCast
  unfold scaledAuctioneerPayoff
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_scaledAuctioneerPayoff_distinctState :
    ComputableInPolyTime
      (fun p : (List CompoundOrder × List Bool) × ℕ =>
        scaledAuctioneerPayoff p.1.1 p.1.2 (distinctState p.1.1 p.2))
      (encProd (encProd encOrderList encBits) encNat) encIntBin :=
  computableInPolyTime_scaledAuctioneerPayoff_of_payoff (assign := fun p => distinctState p.1 p.2)
    computableInPolyTime_intOrderPayoff_distinctState

@[local fun_prop]
private theorem computableInPolyTime_scaledAuctioneerPayoff_orderAssignment :
    ComputableInPolyTime
      (fun p : (List CompoundOrder × List Bool) × List Bool =>
        scaledAuctioneerPayoff p.1.1 p.1.2 (orderAssignment p.1.1 p.2))
      (encProd (encProd encOrderList encBits) encBits) encIntBin :=
  computableInPolyTime_scaledAuctioneerPayoff_of_payoff (assign := fun p => orderAssignment p.1 p.2)
    computableInPolyTime_intOrderPayoff

private theorem exists_mask_of_zero_one (O : List CompoundOrder) (α : Fin O.length → ℝ)
    (h01 : ∀ i, α i = 0 ∨ α i = 1) :
    ∃ mask : List Bool, mask.length = (encOrderList O).length ∧
      ∀ i : Fin O.length, (if mask.getD i.val false then (1 : ℝ) else 0) = α i := by
  have hm_le : O.length ≤ (encOrderList O).length := length_le_length_encList encCompoundOrder O
  let pref : List Bool := (List.range O.length).map fun i =>
    if h : i < O.length then decide (α ⟨i, h⟩ = 1) else false
  let mask : List Bool := pref ++ List.replicate ((encOrderList O).length - O.length) false
  have hpref_len : pref.length = O.length := by simp [pref]
  refine ⟨mask, by simp [mask, hpref_len]; omega, fun i => ?_⟩
  have hget : mask.getD i.val false = decide (α i = 1) := by
    rw [List.getD_eq_getElem?_getD, show mask = pref ++ _ from rfl,
      List.getElem?_append_left (by omega)]
    simp [pref, i.isLt]
  rw [hget]
  rcases h01 i with h | h <;> simp [h]

/-- Equivalence between `HasIndivisibleMatch O` and a length-`|encOrderList O|` acceptance bitmask
having at least one accepted nonzero-quantity order and nonnegative integer-scaled surplus in every
state. -/
private theorem hasIndivisibleMatch_iff_exists_mask (O : List CompoundOrder) :
    HasIndivisibleMatch O ↔
      ∃ mask : List Bool, mask.length = (encOrderList O).length ∧
        (maskSelect O mask).any (fun o => decide (o.quantity.num ≠ 0)) = true ∧
        ∀ ω : ℕ → Bool, 0 ≤ scaledAuctioneerPayoff O mask ω := by
  constructor
  · rintro ⟨α, h01, ⟨i₀, hi₀⟩, hpay⟩
    obtain ⟨mask, hlen, hget⟩ := exists_mask_of_zero_one O α h01
    refine ⟨mask, hlen, (hasOneAccepted_iff O mask).mpr ⟨i₀, (hget i₀).symm ▸ hi₀⟩,
      fun ω => ?_⟩
    rw [scaledAuctioneerPayoff_nonneg_iff, funext hget]
    exact hpay ω
  · rintro ⟨mask, -, hone, hpay⟩
    refine ⟨fun i => if mask.getD i.val false then 1 else 0, fun i => ?_,
      (hasOneAccepted_iff O mask).mp hone,
      fun ω => (scaledAuctioneerPayoff_nonneg_iff O mask ω).mp (hpay ω)⟩
    dsimp only
    split_ifs <;> simp

/-! ### Theorem 26.6(i): `O(log n)`-event divisible matching reduces to `LPFeasibility` -/

/-- Explicit integer linear program encoding `LogBoundedDivisibleOrderMatching C c`:
if `LogBoundedEvents C c O` fails, outputs the trivially infeasible inequality `0 ≤ -1`; otherwise
outputs `β_i ≥ 0` (`-β_i ≤ 0`), `∑_{q_i ≠ 0} β_i ≥ 1` (`-∑_{q_i ≠ 0} β_i ≤ -1`), and for every state
`s < 2 ^ |E|` the denominator-cleared surplus inequality
`∑_i intOrderPayoff O[i] (distinctState O s) * β_i ≤ 0`,
corresponding to `α_i = (q_i.den * p_i.den) * β_i`. -/
private def logBoundedDivisibleToLP (C c : ℕ) (O : List CompoundOrder) : List LinearInequality :=
  if logBoundedCheck C c O then
    let nonnegRows : List LinearInequality :=
      (List.range O.length).map fun i =>
        ⟨(List.range O.length).map fun j => if j = i then (-1 : ℤ) else 0, 0⟩
    let sumRow : LinearInequality :=
      ⟨O.map fun o => if o.quantity.num = 0 then (0 : ℤ) else -1, -1⟩
    let stateRows : List LinearInequality :=
      (List.range (min (stateBound C c O) (2 ^ (distinctOrderVars O).length))).map fun s =>
        ⟨O.map fun o => intOrderPayoff o (distinctState O s), 0⟩
    sumRow :: (nonnegRows ++ stateRows)
  else
    [⟨[], -1⟩]

/-- Divisible matching with denominators cleared: writing `α_i = (q_i.den * p_i.den) * x_i` and
normalising, `O` has a divisible match iff some `x ≥ 0` with `∑_{q_i ≠ 0} x i ≥ 1` makes every
integer-scaled trader payoff `∑ i, intOrderPayoff O[i] ω * x i` nonpositive. -/
private theorem hasDivisibleMatch_iff_exists_intOrderPayoff (O : List CompoundOrder) :
    HasDivisibleMatch O ↔ ∃ x : Fin O.length → ℝ,
      1 ≤ ∑ i, (if O[i].quantity.num = 0 then (0 : ℝ) else x i) ∧ (∀ i, 0 ≤ x i) ∧
      ∀ ω : ℕ → Bool, ∑ i, (intOrderPayoff O[i] ω : ℝ) * x i ≤ 0 := by
  let d (i : Fin O.length) : ℝ := (O[i].quantity.den : ℝ) * O[i].price.den
  have hd (i : Fin O.length) : 1 ≤ d i := one_le_den_mul_den O[i]
  have hd₀ (i : Fin O.length) : 0 < d i := zero_lt_one.trans_le (hd i)
  have hint_zero (i : Fin O.length) (hq : O[i].quantity.num = 0) (ω : ℕ → Bool) :
      intOrderPayoff O[i] ω = 0 := by
    simp only [intOrderPayoff, hq, zero_mul, ite_self]
  -- Under `α = d * y` the auctioneer surplus is the negated integer-scaled trader payoff.
  have hpay (y : Fin O.length → ℝ) (ω : ℕ → Bool) :
      auctioneerPayoff O (fun i => d i * y i) ω = -∑ i, (intOrderPayoff O[i] ω : ℝ) * y i := by
    sum_ring [auctioneerPayoff, intOrderPayoff_cast_eq]
  constructor
  · rintro ⟨α, hα, ⟨i₀, hi₀⟩, hαpay⟩
    have hα₀ : 0 < α i₀ := pos_of_mul_pos_left hi₀ (abs_nonneg _)
    have hq₀ : O[i₀].quantity.num ≠ 0 := by
      intro hq
      have hq' : O[i₀].quantity = 0 := Rat.num_eq_zero.1 hq
      simp only [Fin.getElem_fin] at hq'
      simp [hq'] at hi₀
    have hαβ : α = fun i => d i * (α i / d i) :=
      funext fun i => (mul_div_cancel₀ _ (hd₀ i).ne').symm
    have hβ (i) : 0 ≤ α i / d i := div_nonneg (hα i).1 (hd₀ i).le
    set t : ℝ := ∑ i, if O[i].quantity.num = 0 then (0 : ℝ) else α i / d i
    have ht : 0 < t :=
      sum_pos' (fun i _ => by
          split_ifs
          · exact le_rfl
          · exact hβ i)
        ⟨i₀, mem_univ _, by
          rw [ite_eq_right hq₀]
          exact div_pos hα₀ (hd₀ i₀)⟩
    refine ⟨fun i => α i / d i / t, ?_, fun i => div_nonneg (hβ i) ht.le, fun ω => ?_⟩
    · have hsum : ∑ i, (if O[i].quantity.num = 0 then (0 : ℝ) else α i / d i / t) = t / t := by
        rw [sum_div]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [hsum, div_self ht.ne']
    · have h := hαpay ω
      rw [hαβ, hpay] at h
      simp only [mul_div_assoc', ← sum_div] at h ⊢
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
  · rintro ⟨x, hsum, hx, hxpay⟩
    let y (i : Fin O.length) : ℝ := if O[i].quantity.num = 0 then 0 else d i * x i
    have hy (i : Fin O.length) : 0 ≤ y i := by
      dsimp only [y]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hd₀ i).le (hx i)
    set T : ℝ := ∑ i, y i
    have hT : 0 < T := zero_lt_one.trans_le (hsum.trans (sum_le_sum fun i _ => by
      dsimp only [y]
      split_ifs
      · exact le_rfl
      · exact le_mul_of_one_le_left (hx i) (hd i)))
    obtain ⟨i₀, -, hi₀⟩ := (sum_pos_iff_of_nonneg fun i _ => hy i).mp hT
    have hq₀ : O[i₀].quantity ≠ 0 := by
      intro hq
      have hnum : O[i₀].quantity.num = 0 := Rat.num_eq_zero.2 hq
      dsimp only [y] at hi₀
      rw [ite_eq_left hnum] at hi₀
      exact lt_irrefl 0 hi₀
    refine ⟨fun i => y i / T,
      fun i => ⟨div_nonneg (hy i) hT.le,
        (div_le_one hT).2 (single_le_sum (fun j _ => hy j) (mem_univ i))⟩,
      ⟨i₀, mul_pos (div_pos hi₀ hT) (abs_pos.2 (Rat.cast_ne_zero.2 hq₀))⟩, fun ω => ?_⟩
    have hsum_eq : auctioneerPayoff O (fun i => y i / T) ω =
        -(∑ i, (intOrderPayoff O[i] ω : ℝ) * x i) / T := by
      have hterm (i : Fin O.length) :
          -(y i / T) * orderPayoff O[i] ω = -((intOrderPayoff O[i] ω : ℝ) * x i) / T := by
        dsimp only [y]
        split_ifs with hq
        · rw [hint_zero i hq]
          simp
        · have hcast := intOrderPayoff_cast_eq O[i] ω
          dsimp only [d]
          rw [hcast]
          ring
      simp only [auctioneerPayoff, hterm, ← sum_div, sum_neg_distrib]
    rw [hsum_eq]
    exact div_nonneg (neg_nonneg.2 (hxpay ω)) hT.le

private theorem logBoundedDivisibleToLP_mem_iff (C c : ℕ) (O : List CompoundOrder) :
    O ∈ LogBoundedDivisibleOrderMatching C c ↔ logBoundedDivisibleToLP C c O ∈ LPFeasibility := by
  by_cases hlog : LogBoundedEvents C c O
  · have hchk : logBoundedCheck C c O = true := (logBoundedCheck_eq_true_iff C c O).mpr hlog
    have hmin : min (stateBound C c O) (2 ^ (distinctOrderVars O).length) =
        2 ^ (distinctOrderVars O).length := min_eq_right hlog
    simp only [LogBoundedDivisibleOrderMatching, Set.mem_ofPred_eq, hlog, and_true,
      logBoundedDivisibleToLP, hchk, ↓reduceIte, hmin, DivisibleOrderMatching,
      hasDivisibleMatch_iff_exists_intOrderPayoff]
    rw [LPFeasibility.mem_iff_exists_forall_sum_le (K := ℝ) (n := O.length)
      (by simp [or_imp, forall_and])]
    refine exists_congr fun x => ?_
    simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_range,
      List.getD_eq_getElem?_getD, List.length_map, List.length_range,
      Fin.is_lt, getElem?_pos, Option.getD_some, List.getElem_map,
      List.getElem_range, Fin.getElem_fin, Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ite,
      Int.cast_zero, ite_mul, neg_mul, one_mul, zero_mul]
    have hsumRow :
        (∑ i : Fin O.length, (if O[i].quantity.num = 0 then (0 : ℝ) else -x i)) ≤ -1 ↔
          1 ≤ ∑ i : Fin O.length, (if O[i].quantity.num = 0 then (0 : ℝ) else x i) := by
      have hneg : ∑ i : Fin O.length, (if O[i].quantity.num = 0 then (0 : ℝ) else -x i) =
          -(∑ i : Fin O.length, (if O[i].quantity.num = 0 then (0 : ℝ) else x i)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [hneg]
      constructor <;> intro h <;> linarith
    simp only [Fin.getElem_fin] at hsumRow
    rw [hsumRow]
    refine and_congr_right fun _ => and_congr ?_ ⟨fun h s _ => h _, fun h ω => ?_⟩
    · -- the unit rows `-x j ≤ 0`
      rw [Fin.forall_iff]
      refine forall₂_congr fun j hj => ?_
      have hval (i : Fin O.length) : (i : ℕ) = j ↔ i = ⟨j, hj⟩ := (Fin.ext_iff (b := ⟨j, hj⟩)).symm
      simp [hval]
    · -- a state `ω` agrees on every order with one of the enumerated states `distinctState O s`
      obtain ⟨s, hs, hseq⟩ := exists_distinctState_eq_orderPayoff O ω
      simpa only [intOrderPayoff_cast_eq, hseq _ (List.getElem_mem _)] using h s hs
  · have hchk : logBoundedCheck C c O = false :=
      Bool.eq_false_iff.mpr fun h => hlog ((logBoundedCheck_eq_true_iff C c O).mp h)
    simp only [LogBoundedDivisibleOrderMatching, Set.mem_ofPred_eq, hlog, and_false,
      logBoundedDivisibleToLP, hchk, Bool.false_eq_true, ↓reduceIte, false_iff]
    rintro ⟨x, hx⟩
    have h0 := hx ⟨[], -1⟩ List.mem_cons_self
    norm_num at h0

private theorem computableInPolyTime_logBoundedDivisibleToLP (C c : ℕ) :
    ComputableInPolyTime (logBoundedDivisibleToLP C c) encOrderList LPFeasibility.encSystem := by
  unfold logBoundedDivisibleToLP LPFeasibility.encSystem
  realize_ppt

/-- **Polynomial-time reduction from `O(log n)`-event divisible matching to `LPFeasibility`**
[PennockSami2007, Theorem 26.6(i) proof, pp. 660–661]: for every fixed `C, c : ℕ`,
`LogBoundedDivisibleOrderMatching C c` reduces in polynomial time to rational LP feasibility. -/
theorem polyTimeReducible_LogBoundedDivisibleOrderMatching_LPFeasibility (C c : ℕ) :
    PolyTimeReducible encOrderList LPFeasibility.encSystem
      (LogBoundedDivisibleOrderMatching C c) LPFeasibility :=
  ⟨logBoundedDivisibleToLP C c, computableInPolyTime_logBoundedDivisibleToLP C c,
    logBoundedDivisibleToLP_mem_iff C c⟩

/-- **Unconditional `NP ∩ coNP` membership for `O(log n)`-event divisible matching**
(step toward [PennockSami2007, Theorem 26.6(i), pp. 660–661]): follows immediately from
`polyTimeReducible_LogBoundedDivisibleOrderMatching_LPFeasibility` and
`LPFeasibility.mem_NP_inter_coNP`. -/
theorem LogBoundedDivisibleOrderMatching_mem_NP_inter_coNP (C c : ℕ) :
    LogBoundedDivisibleOrderMatching C c ∈ NP encOrderList ∩ coNP encOrderList :=
  ⟨(polyTimeReducible_LogBoundedDivisibleOrderMatching_LPFeasibility C c).mem_NP
      LPFeasibility.mem_NP,
    (polyTimeReducible_LogBoundedDivisibleOrderMatching_LPFeasibility C c).mem_coNP
      LPFeasibility.mem_coNP⟩

/-- Conditional `P`-membership step (not an unconditional proof of [PennockSami2007, Theorem
26.6(i), pp. 660–661], which remains open under `#7789` until `LPFeasibility ∈ P` is formalized):
assuming `LPFeasibility ∈ P LPFeasibility.encSystem`, divisible matching with `O(log n)` base events
belongs to `P encOrderList`. -/
theorem LogBoundedDivisibleOrderMatching_mem_P_of_LPFeasibility_mem_P {C c : ℕ}
    (hLP : LPFeasibility ∈ P LPFeasibility.encSystem) :
    LogBoundedDivisibleOrderMatching C c ∈ P encOrderList :=
  (polyTimeReducible_LogBoundedDivisibleOrderMatching_LPFeasibility C c).mem_P hLP

/-! ### Theorem 26.7(i): `O(log n)`-event indivisible matching is `NP`-complete -/

/-- The `NP` verifier for `LogBoundedIndivisibleOrderMatching C c`: checks the `O(log n)` event
bound, that the acceptance mask selects at least one nonzero-quantity order, and that every
distinct-variable state yields nonnegative integer-scaled auctioneer surplus. -/
private def logBoundedIndivVerifier (C c : ℕ) : List CompoundOrder × List Bool → Bool
  | (O, mask) =>
    logBoundedCheck C c O &&
      (maskSelect O mask).any (fun o => decide (o.quantity.num ≠ 0)) &&
        (List.range (min (stateBound C c O) (2 ^ (distinctOrderVars O).length))).all fun s =>
          decide (0 ≤ scaledAuctioneerPayoff O mask (distinctState O s))

private theorem computableInPolyTime_logBoundedIndivVerifier (C c : ℕ) :
    ComputableInPolyTime (logBoundedIndivVerifier C c) (encProd encOrderList encBits) encBool := by
  unfold logBoundedIndivVerifier
  realize_ppt

/-- **`O(log n)`-event indivisible matching belongs to `NP`** [PennockSami2007, Theorem 26.7(i),
p. 661]: an acceptance bitmask of length `|encOrderList O|` is verified in polynomial time across
all `2 ^ |E| ≤ C * (|encOrderList O| + 1) ^ c` states. -/
theorem LogBoundedIndivisibleOrderMatching_mem_NP (C c : ℕ) :
    LogBoundedIndivisibleOrderMatching C c ∈ NP encOrderList := by
  refine Complexity.mem_NP.2 ⟨Polynomial.X, logBoundedIndivVerifier C c,
    computableInPolyTime_logBoundedIndivVerifier C c, fun O => ?_⟩
  simp only [LogBoundedIndivisibleOrderMatching, IndivisibleOrderMatching, Set.mem_ofPred_eq,
    Polynomial.eval_X, logBoundedIndivVerifier, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, logBoundedCheck_eq_true_iff,
    hasIndivisibleMatch_iff_exists_mask]
  constructor
  · rintro ⟨⟨mask, hlen, hone, hpay⟩, hlog⟩
    exact ⟨mask, hlen, ⟨hlog, hone⟩, fun s _ => hpay (distinctState O s)⟩
  · rintro ⟨mask, hlen, ⟨hlog, hone⟩, hall⟩
    rw [min_eq_right (show 2 ^ (distinctOrderVars O).length ≤ stateBound C c O from hlog)] at hall
    refine ⟨⟨mask, hlen, hone, fun ω => ?_⟩, hlog⟩
    obtain ⟨s, hs, hseq⟩ := exists_distinctState_eq_orderPayoff O ω
    rw [scaledAuctioneerPayoff_nonneg_iff, ← auctioneerPayoff_congr_orderPayoff hseq,
      ← scaledAuctioneerPayoff_nonneg_iff]
    exact hall s hs

/-- Single-event (`X₀`) polynomial-time reduction from `SubsetSum` to `IndivisibleOrderMatching`
(and `LogBoundedIndivisibleOrderMatching C c` for all `2 ≤ C * 2 ^ c`):
* if `x.target = 0`, outputs two canceling orders on `X₀` at price `1/2`;
* if `x.target > 0`, outputs one buy order of `x.target` shares of `S_{X₀}` at `1/2` and one sell
  order of `a` shares of `S_{X₀}` at `1/2` for each positive entry `a` of `x.numbers`. -/
private def subsetSumToOrders (x : SubsetSumInstance) : List CompoundOrder :=
  if x.target = 0 then
    [⟨1, 1 / 2, [[(0, true)]], []⟩, ⟨-1, 1 / 2, [[(0, true)]], []⟩]
  else
    ⟨(x.target : ℚ), 1 / 2, [[(0, true)]], []⟩ ::
      (x.numbers.filter fun a => decide (0 < a)).map fun (a : ℕ) =>
        ⟨-((a : ℚ)), 1 / 2, [[(0, true)]], []⟩

private theorem length_distinctOrderVars_subsetSumToOrders (x : SubsetSumInstance) :
    (distinctOrderVars (subsetSumToOrders x)).length = 1 := by
  rw [← List.toFinset_card_of_nodup (nodup_distinctOrderVars _)]
  have h : (distinctOrderVars (subsetSumToOrders x)).toFinset = {0} := by
    ext v
    simp only [List.mem_toFinset, mem_distinctOrderVars, orderVars, List.mem_flatMap,
      Finset.mem_singleton, subsetSumToOrders]
    split_ifs <;> simp [CNF.vars]
  rw [h, Finset.card_singleton]

private theorem logBoundedEvents_subsetSumToOrders {C c : ℕ} (hCc : 2 ≤ C * 2 ^ c)
    (x : SubsetSumInstance) :
    LogBoundedEvents C c (subsetSumToOrders x) := by
  rw [LogBoundedEvents, length_distinctOrderVars_subsetSumToOrders]
  have hne : 1 ≤ (subsetSumToOrders x).length := by
    unfold subsetSumToOrders
    split_ifs <;> simp
  have hlen : 1 ≤ (encOrderList (subsetSumToOrders x)).length :=
    hne.trans (length_le_length_encList encCompoundOrder _)
  calc 2 ^ 1 = 2 := by norm_num
    _ ≤ C * 2 ^ c := hCc
    _ ≤ C * ((encOrderList (subsetSumToOrders x)).length + 1) ^ c :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) c)

private theorem subsetSumToOrders_mem_iff {C c : ℕ} (hCc : 2 ≤ C * 2 ^ c)
    (x : SubsetSumInstance) :
    x ∈ SubsetSum ↔ subsetSumToOrders x ∈ LogBoundedIndivisibleOrderMatching C c := by
  have hlog := logBoundedEvents_subsetSumToOrders hCc x
  simp only [LogBoundedIndivisibleOrderMatching, IndivisibleOrderMatching, Set.mem_ofPred_eq, hlog,
    and_true]
  by_cases ht : x.target = 0
  · simp only [subsetSumToOrders, ht, ↓reduceIte]
    refine iff_of_true ⟨0, Multiset.zero_le _, by simp [ht]⟩
      ⟨fun _ => 1, fun _ => Or.inr rfl, ⟨⟨0, by decide⟩, by simp⟩, fun ω => ?_⟩
    simp only [auctioneerPayoff_cons, auctioneerPayoff_nil, Function.comp_apply,
      orderPayoff_half, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true, Rat.cast_neg, Rat.cast_one, add_zero]
    linarith
  · simp only [subsetSumToOrders, ht, ↓reduceIte]
    set pos := x.numbers.filter fun a => decide (0 < a)
    set O : List CompoundOrder :=
      ⟨(x.target : ℚ), 1 / 2, [[(0, true)]], []⟩ ::
        pos.map fun (a : ℕ) => ⟨-((a : ℚ)), 1 / 2, [[(0, true)]], []⟩
    let e : Option (Fin pos.length) ≃ Fin O.length :=
      (finSuccEquiv pos.length).symm.trans (finCongr (by simp [O]))
    rw [hasIndivisibleMatch_iff_exists_bool e]
    have hpay (b : Option (Fin pos.length) → Bool) (ω : ℕ → Bool) :
        (∑ i : Option (Fin pos.length), if b i then -orderPayoff O[e i] ω else 0) =
          (if ω 0 then (1 : ℝ) else -1) / 2 *
            ((∑ i : Fin pos.length, if b (some i) then (pos[i] : ℝ) else 0) -
              if b none then (x.target : ℝ) else 0) := by
      have hev0 : CNF.eval ω [[(0, true)]] = ω 0 := by simp
      have h0 : (if b none then -orderPayoff O[e none] ω else 0) =
          -((if ω 0 then (1 : ℝ) else -1) / 2 * (if b none then (x.target : ℝ) else 0)) := by
        simp only [O, e, Equiv.trans_apply, finSuccEquiv_symm_none, finCongr_apply,
          Fin.getElem_fin, Fin.val_cast, Fin.val_zero, List.getElem_cons_zero, orderPayoff_half,
          hev0, Rat.cast_natCast]
        cases b none <;> (simp only [↓reduceIte, Bool.false_eq_true]; ring)
      have htail (i : Fin pos.length) :
          (if b (some i) then -orderPayoff O[e (some i)] ω else 0) =
            (if ω 0 then (1 : ℝ) else -1) / 2 * (if b (some i) then (pos[i] : ℝ) else 0) := by
        simp only [O, e, Equiv.trans_apply, finSuccEquiv_symm_some, finCongr_apply,
          Fin.getElem_fin, Fin.val_cast, Fin.val_succ, List.getElem_cons_succ, List.getElem_map,
          orderPayoff_half, hev0, Rat.cast_neg, Rat.cast_natCast]
        cases b (some i) <;> (simp only [↓reduceIte, Bool.false_eq_true]; ring)
      sum_ring [Fintype.sum_option, h0, htail]
    have hcond (b : Option (Fin pos.length) → Bool) :
        (∀ ω : ℕ → Bool,
            0 ≤ ∑ i : Option (Fin pos.length), if b i then -orderPayoff O[e i] ω else 0) ↔
          (∑ i : Fin pos.length, if b (some i) then pos[i] else 0) =
            if b none then x.target else 0 := by
      have hcast (p : Bool) (n : ℕ) :
          (if p then (n : ℝ) else 0) = ((if p then n else 0 : ℕ) : ℝ) := by
        cases p <;> simp
      have hR_iff : (∑ i : Fin pos.length, if b (some i) then (pos[i] : ℝ) else 0) =
          (if b none then (x.target : ℝ) else 0) ↔
          (∑ i : Fin pos.length, if b (some i) then pos[i] else 0) =
            if b none then x.target else 0 := by
        simp_rw [hcast, ← Nat.cast_sum]
        exact_mod_cast Iff.rfl
      rw [← hR_iff]
      refine ⟨fun h => ?_, fun heq ω => by rw [hpay, heq, sub_self, mul_zero]⟩
      have hT := h (fun _ => true)
      have hF := h (fun _ => false)
      rw [hpay] at hT hF
      simp only [↓reduceIte, Bool.false_eq_true] at hT hF
      linarith
    simp_rw [hcond, mem_SubsetSum_iff_sublist]
    constructor
    · rintro ⟨s, hs_sub, hs_sum⟩
      have hpos_sum : (s.filter fun a => decide (0 < a)).sum = x.target := by
        rw [← hs_sum]
        clear hs_sub hs_sum
        induction s with
        | nil => simp
        | cons a s ih =>
          by_cases ha : 0 < a
          · simp [ha, ih]
          · simp [show a = 0 by omega, ih]
      obtain ⟨w, -, hw_sel⟩ := exists_maskSelect_eq (hs_sub.filter fun a => decide (0 < a))
      refine ⟨fun | none => true | some i => w.getD i.val false,
        ⟨none, rfl, by
          simp only [O, e, Equiv.trans_apply, finSuccEquiv_symm_none, finCongr_apply,
            Fin.getElem_fin, Fin.val_cast, Fin.val_zero, List.getElem_cons_zero]
          exact_mod_cast ht⟩, ?_⟩
      have hms := sum_maskSelect_map_eq pos w id
      simp only [List.map_id, id_eq] at hms
      rw [← hms, hw_sel, hpos_sum]
      rfl
    · rintro ⟨b, ⟨i₀, hi₀, -⟩, heq⟩
      have hb0 : b none = true := by
        by_contra h0
        simp only [Bool.not_eq_true] at h0
        simp only [h0, Bool.false_eq_true, ↓reduceIte, Finset.sum_eq_zero_iff] at heq
        cases i₀ with
        | none => simp [h0] at hi₀
        | some i =>
          have hpos_i : 0 < pos[i] :=
            of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
          have hzi := heq i (mem_univ i)
          simp only [hi₀, ↓reduceIte] at hzi
          omega
      simp only [hb0, ↓reduceIte] at heq
      let mask : List Bool := List.ofFn (b ∘ some)
      refine ⟨maskSelect pos mask, (maskSelect_sublist pos mask).trans List.filter_sublist, ?_⟩
      have hms := sum_maskSelect_map_eq pos mask id
      simp only [List.map_id, id_eq, mask, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        Fin.is_lt, ↓reduceDIte, Option.getD_some, Function.comp_apply, Fin.eta] at hms
      exact hms.trans heq

private theorem computableInPolyTime_subsetSumToOrders :
    ComputableInPolyTime subsetSumToOrders encSubsetSum encOrderList := by
  polytime [subsetSumToOrders]

/-- Polynomial-time many-one reduction `SubsetSum ≤ₚ LogBoundedIndivisibleOrderMatching C c`
using a single base event `X₀`, valid for every nontrivial bound `2 ≤ C * 2 ^ c`
[PennockSami2007, Theorem 26.7(i), p. 661]. -/
theorem polyTimeReducible_SubsetSum_LogBoundedIndivisibleOrderMatching {C c : ℕ}
    (hCc : 2 ≤ C * 2 ^ c) :
    PolyTimeReducible encSubsetSum encOrderList SubsetSum
      (LogBoundedIndivisibleOrderMatching C c) :=
  ⟨subsetSumToOrders, computableInPolyTime_subsetSumToOrders, subsetSumToOrders_mem_iff hCc⟩

/-- **`O(log n)`-event indivisible matching is `NP`-hard** for every `2 ≤ C * 2 ^ c`
[PennockSami2007, Theorem 26.7(i), p. 661]. -/
theorem LogBoundedIndivisibleOrderMatching_npHard {C c : ℕ} (hCc : 2 ≤ C * 2 ^ c) :
    NPHard encOrderList (LogBoundedIndivisibleOrderMatching C c) :=
  SubsetSum_npHard.trans (polyTimeReducible_SubsetSum_LogBoundedIndivisibleOrderMatching hCc)

/-- **Theorem 26.7(i)** ([PennockSami2007, p. 661]): indivisible compound order matching with
`O(log n)` base events (`2 ^ |E| ≤ C * (|encOrderList O| + 1) ^ c` for any `2 ≤ C * 2 ^ c`, e.g.
`C = 1, c ≥ 1` or constant `C = 2, c = 0`) is **`NP`-complete**. -/
theorem LogBoundedIndivisibleOrderMatching_npComplete {C c : ℕ} (hCc : 2 ≤ C * 2 ^ c) :
    NPComplete encOrderList (LogBoundedIndivisibleOrderMatching C c) :=
  ⟨LogBoundedIndivisibleOrderMatching_mem_NP C c, LogBoundedIndivisibleOrderMatching_npHard hCc⟩

/-! ### Theorem 26.7(ii): general indivisible matching is `Σ₂ᵖ`-complete -/

/-- Alternating `Σ₂ᵖ` verifier for `IndivisibleOrderMatching`: splits the concatenated certificate
into an acceptance mask `w₁` and variable-assignment bits `w₂`, each of length `|encOrderList O|`,
checking that at least one nonzero-quantity order is accepted and
`0 ≤ scaledAuctioneerPayoff O w₁ (orderAssignment O w₂)`. -/
private def sigmaTwoVerifier (x : List CompoundOrder × List Bool) : Bool :=
  let L := (encOrderList x.1).length
  let w₁ := x.2.take L
  let w₂ := x.2.drop L
  (maskSelect x.1 w₁).any (fun o => decide (o.quantity.num ≠ 0)) &&
    decide (0 ≤ scaledAuctioneerPayoff x.1 w₁ (orderAssignment x.1 w₂))

private theorem computableInPolyTime_sigmaTwoVerifier :
    ComputableInPolyTime sigmaTwoVerifier (encProd encOrderList encBits) encBool := by
  have := encoding_length encOrderList
  unfold sigmaTwoVerifier
  realize_ppt

/-- **General indivisible compound order matching belongs to `Σ₂ᵖ`**
[PennockSami2007, Theorem 26.7(ii), p. 661]. -/
theorem IndivisibleOrderMatching_mem_SigmaP_two :
    IndivisibleOrderMatching ∈ SigmaP 2 encOrderList := by
  refine ⟨[Polynomial.X, Polynomial.X], sigmaTwoVerifier, rfl,
    computableInPolyTime_sigmaTwoVerifier, fun O => ?_⟩
  set L := (encOrderList O).length
  simp only [IndivisibleOrderMatching, Set.mem_ofPred_eq, List.map_cons, List.map_nil,
    Polynomial.eval_X, alternation_true_cons, alternation_false_cons, alternation_nil,
    List.append_nil, hasIndivisibleMatch_iff_exists_mask]
  have hv (w₁ w₂ : List Bool) (hw₁ : w₁.length = L) :
      sigmaTwoVerifier (O, w₁ ++ w₂) = true ↔
        (maskSelect O w₁).any (fun o => decide (o.quantity.num ≠ 0)) = true ∧
          0 ≤ scaledAuctioneerPayoff O w₁ (orderAssignment O w₂) := by
    have htake : (w₁ ++ w₂).take (encOrderList O).length = w₁ := List.take_left' hw₁
    have hdrop : (w₁ ++ w₂).drop (encOrderList O).length = w₂ := List.drop_left' hw₁
    simp only [sigmaTwoVerifier, htake, hdrop, Bool.and_eq_true, decide_eq_true_eq]
  refine exists_congr fun w₁ => and_congr_right fun hw₁_len => ?_
  constructor
  · rintro ⟨hone, hpay⟩ w₂ _
    exact (hv w₁ w₂ hw₁_len).mpr ⟨hone, hpay (orderAssignment O w₂)⟩
  · intro hall
    refine ⟨((hv w₁ (List.replicate L false) hw₁_len).mp
      (hall (List.replicate L false) List.length_replicate)).1, fun ω => ?_⟩
    have hvars_le : (orderVars O).length ≤ L := length_orderVars_le O
    let w₂ : List Bool := (orderVars O).map ω ++ List.replicate (L - (orderVars O).length) false
    have hw₂_len : w₂.length = L := by simp [w₂]; omega
    have hpay_w₂ := ((hv w₁ w₂ hw₁_len).mp (hall w₂ hw₂_len)).2
    rw [scaledAuctioneerPayoff_nonneg_iff,
      auctioneerPayoff_congr_orderPayoff (ω₂ := orderAssignment O w₂),
      ← scaledAuctioneerPayoff_nonneg_iff]
    · exact hpay_w₂
    · intro o ho
      refine orderPayoff_congr fun v hv => ?_
      have hvO : v ∈ orderVars O := List.mem_flatMap.mpr ⟨o, ho, hv⟩
      have hidx : (orderVars O).idxOf v < (orderVars O).length := List.idxOf_lt_length_iff.mpr hvO
      rw [← orderAssignment_vars_map O ω hvO, orderAssignment, orderAssignment,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        show w₂ = (orderVars O).map ω ++ _ from rfl, List.getElem?_append_left (by simp [hidx])]

/-! #### Base-3 Cook–Levin reduction for `Σ₂ᵖ`-hardness (Theorem 26.7(ii)) -/

/-- Fresh mode-switch variable (`Nat.pair 2 0`), disjoint from all Cook–Levin `Var.index` values
(`Nat.pair 0 _` and `Nat.pair 1 _`). -/
private def modeVar : ℕ := Nat.pair 2 0

/-- Fresh sign-flip variable (`Nat.pair 2 1`), disjoint from all Cook–Levin `Var.index` values. -/
private def signVar : ℕ := Nat.pair 2 1

private def sigmaOrderM (m : ℕ) : CompoundOrder :=
  ⟨((3 ^ (m + 1) - 5 : ℕ) : ℚ), 1 / 2, [[(modeVar, false)], [(signVar, true)]], []⟩

private def sigmaOrderC (φ : CNF ℕ) : CompoundOrder :=
  ⟨2, 1 / 2, [(modeVar, true), (signVar, true)] :: φ.map ((modeVar, false) :: ·), []⟩

private def sigmaLitOrder (j : ℕ) (p : Bool) : CompoundOrder :=
  ⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
    [[(modeVar, false), (Nat.pair 1 j, p)], [(modeVar, true), (signVar, true)]], []⟩

/-- Unconditional base-3 order book gadget for `∃ u ∈ {0,1}^m, ∀ ω, (ω|_{x} = u → φ(ω) = false)`
where `x_j = Nat.pair 1 j`, assuming `1 ≤ m` and `modeVar ∉ φ.vars`. All orders have price `1/2`
and empty conditioning formula. -/
private def sigmaTwoOrders (m : ℕ) (φ : CNF ℕ) : List CompoundOrder :=
  sigmaOrderM m :: sigmaOrderC φ ::
    (List.range m).flatMap fun j => [sigmaLitOrder j false, sigmaLitOrder j true]

private theorem eval_orderC_event (φ : CNF ℕ) (ω : ℕ → Bool) :
    CNF.eval ω (sigmaOrderC φ).event = if ω modeVar then φ.eval ω else ω signVar := by
  have hmap : CNF.eval ω (φ.map ((modeVar, false) :: ·)) =
      if ω modeVar then φ.eval ω else true := by
    induction φ with
    | nil => simp
    | cons cl φ ih =>
      rw [List.map_cons, CNF.eval_cons, CNF.eval_cons, Clause.eval_cons, Literal.eval_mk, ih]
      cases ω modeVar <;> simp
  simp only [sigmaOrderC, CNF.eval_cons, hmap, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  cases ω modeVar <;> simp

private theorem orderPayoff_sigmaLitOrder (j : ℕ) (p : Bool) (ω : ℕ → Bool) :
    orderPayoff (sigmaLitOrder j p) ω =
      -(if (if ω modeVar then (ω (Nat.pair 1 j) == p) else ω signVar) then (1 : ℝ) else -1) *
        (3 ^ (j + 1) : ℝ) := by
  have hev :
      CNF.eval ω [[(modeVar, false), (Nat.pair 1 j, p)], [(modeVar, true), (signVar, true)]] =
        if ω modeVar then (ω (Nat.pair 1 j) == p) else ω signVar := by
    cases hm : ω modeVar <;> cases p <;> simp [hm]
  rw [sigmaLitOrder, orderPayoff_half, hev]
  push_cast
  ring

private theorem sigmaTwoOrders_length (m : ℕ) (φ : CNF ℕ) :
    (sigmaTwoOrders m φ).length = 2 + 2 * m := by
  simp [sigmaTwoOrders, List.length_flatMap]
  omega

/-- Structured index equivalence `Bool ⊕ (Fin m × Bool) ≃ Fin (2 + 2 * m)` pairing `.inl false`
with `orderM`, `.inl true` with `orderC`, and `.inr (j, p)` with `sigmaLitOrder j p`. -/
private def sigmaIdxEquiv (m : ℕ) : (Bool ⊕ (Fin m × Bool)) ≃ Fin (2 + 2 * m) where
  toFun
    | .inl false => ⟨0, by omega⟩
    | .inl true => ⟨1, by omega⟩
    | .inr (j, p) =>
      ⟨2 + 2 * j.val + p.toNat, by
        cases p <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩
  invFun i :=
    if h0 : i.val = 0 then .inl false
    else if h1 : i.val = 1 then .inl true
    else .inr (⟨(i.val - 2) / 2, by omega⟩, decide ((i.val - 2) % 2 = 1))
  left_inv
    | .inl false => rfl
    | .inl true => rfl
    | .inr (j, p) => by cases p <;> (simp [Fin.ext_iff]; omega)
  right_inv i := by
    ext
    dsimp only
    split_ifs with h0 h1
    · exact h0.symm
    · exact h1.symm
    · dsimp only
      cases hp : decide ((i.val - 2) % 2 = 1) <;> simp only [decide_eq_false_iff_not,
        decide_eq_true_eq] at hp <;> simp [Bool.toNat] <;> omega

private abbrev sigmaEquiv (m : ℕ) (φ : CNF ℕ) :
    (Bool ⊕ (Fin m × Bool)) ≃ Fin (sigmaTwoOrders m φ).length :=
  (sigmaIdxEquiv m).trans (finCongr (sigmaTwoOrders_length m φ).symm)

private theorem sigmaTwoOrders_getElem_equiv (m : ℕ) (φ : CNF ℕ) (x : Bool ⊕ (Fin m × Bool)) :
    (sigmaTwoOrders m φ)[sigmaEquiv m φ x] =
      match x with
      | .inl false => sigmaOrderM m
      | .inl true => sigmaOrderC φ
      | .inr (j, p) => sigmaLitOrder j p := by
  rcases x with (_ | _) | ⟨j, p⟩
  · rfl
  · rfl
  · apply Option.some.inj
    rw [Fin.getElem_fin, ← List.getElem?_eq_getElem]
    have hidx : (sigmaEquiv m φ (.inr (j, p)) : ℕ) = (2 * j.val + p.toNat) + 1 + 1 := by
      simp only [sigmaEquiv, sigmaIdxEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply,
        Fin.val_cast]
      omega
    rw [hidx, sigmaTwoOrders, List.getElem?_cons_succ, List.getElem?_cons_succ]
    clear hidx
    obtain ⟨j, hj⟩ := j
    dsimp only
    induction m with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen :
          ((List.range m).flatMap fun i => [sigmaLitOrder i false, sigmaLitOrder i true]).length =
            2 * m := by
        simp [List.length_flatMap]; omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
      · rw [List.getElem?_append_left (by
          rw [hlen]; cases p <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega)]
        exact ih hjm
      · rw [List.getElem?_append_right (by omega), hlen]
        cases p <;> simp [show 2 * j + 1 - 2 * j = 1 by omega]

private theorem sigmaTwoOrders_S_eq {m : ℕ} (hm : 1 ≤ m) :
    ((3 ^ (m + 1) - 5 : ℕ) : ℝ) / 2 = (∑ j : Fin m, (3 ^ (j.val + 1) : ℝ)) - 1 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h5 : 5 ≤ 3 ^ (m + 1) := by
      calc 5 ≤ 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hstep : 3 ^ (m + 1 + 1) - 5 = (3 ^ (m + 1) - 5) + 2 * 3 ^ (m + 1) := by
      have : 3 ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) := by rw [Nat.pow_succ]; ring
      omega
    rw [hstep, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    cast_linarith

/-- Canonical acceptance indicator for bit vector `u : Fin m → Bool`: accepts `orderM`, `orderC`,
and for each `j` the literal order `sigmaLitOrder j !(u j)` (i.e., `p ≠ u j`). -/
private def sigmaAccept {m : ℕ} (u : Fin m → Bool) : Bool ⊕ (Fin m × Bool) → Bool
  | .inl _ => true
  | .inr (j, p) => u j != p

private theorem sigmaTwoOrders_payoff_modeFalse {m : ℕ} (hm : 1 ≤ m) (φ : CNF ℕ)
    (b : Bool ⊕ (Fin m × Bool) → Bool) (ω : ℕ → Bool) (hg : ω modeVar = false) :
    (∑ x : Bool ⊕ (Fin m × Bool),
        if b x then -orderPayoff (sigmaTwoOrders m φ)[sigmaEquiv m φ x] ω else 0) =
      (if ω signVar then (1 : ℝ) else -1) *
        ((∑ j : Fin m, (((b (.inr (j, false))).toNat + (b (.inr (j, true))).toNat : ℕ) : ℝ) *
            (3 ^ (j.val + 1) : ℝ)) -
          ((b (.inl false)).toNat : ℝ) * ((∑ j : Fin m, (3 ^ (j.val + 1) : ℝ)) - 1) -
          ((b (.inl true)).toNat : ℝ)) := by
  have hS := sigmaTwoOrders_S_eq hm
  have hite (p : Bool) (c : ℝ) : (if p then c else 0) = (p.toNat : ℝ) * c := by cases p <;> simp
  have hM : -orderPayoff (sigmaOrderM m) ω =
      -(if ω signVar then (1 : ℝ) else -1) * ((∑ j : Fin m, (3 ^ (j.val + 1) : ℝ)) - 1) := by
    rw [sigmaOrderM, orderPayoff_half, show CNF.eval ω [[(modeVar, false)], [(signVar, true)]] =
      ω signVar by simp [hg], Rat.cast_natCast, hS]
    ring
  have hC : -orderPayoff (sigmaOrderC φ) ω = -(if ω signVar then (1 : ℝ) else -1) := by
    have hevC := eval_orderC_event φ ω
    simp only [sigmaOrderC, hg, Bool.false_eq_true, ↓reduceIte] at hevC
    rw [sigmaOrderC, orderPayoff_half, hevC]
    norm_num
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type,
    sigmaTwoOrders_getElem_equiv, hM, hC, orderPayoff_sigmaLitOrder, hg, Bool.false_eq_true,
    ↓reduceIte, neg_mul, neg_neg, hite]
  have htail (j : Fin m) :
      ((b (.inr (j, true))).toNat : ℝ) *
          ((if ω signVar then (1 : ℝ) else -1) * (3 ^ (j.val + 1) : ℝ)) +
        ((b (.inr (j, false))).toNat : ℝ) *
          ((if ω signVar then (1 : ℝ) else -1) * (3 ^ (j.val + 1) : ℝ)) =
      (if ω signVar then (1 : ℝ) else -1) *
        ((((b (.inr (j, false))).toNat + (b (.inr (j, true))).toNat : ℕ) : ℝ) *
          (3 ^ (j.val + 1) : ℝ)) := by
    push_cast; ring
  sum_ring [htail, neg_mul, mul_neg]

private theorem sigmaTwoOrders_payoff_modeTrue {m : ℕ} (hm : 1 ≤ m) (φ : CNF ℕ)
    (u : Fin m → Bool) (ω : ℕ → Bool) (hg : ω modeVar = true) :
    (∑ x : Bool ⊕ (Fin m × Bool),
        if sigmaAccept u x then -orderPayoff (sigmaTwoOrders m φ)[sigmaEquiv m φ x] ω else 0) =
      (2 * ∑ j : Fin m, if ω (Nat.pair 1 j.val) ≠ u j then (3 ^ (j.val + 1) : ℝ) else 0) +
        (if φ.eval ω then (-2 : ℝ) else 0) := by
  have hS := sigmaTwoOrders_S_eq hm
  have hM : -orderPayoff (sigmaOrderM m) ω = (∑ j : Fin m, (3 ^ (j.val + 1) : ℝ)) - 1 := by
    rw [sigmaOrderM, orderPayoff_half, show CNF.eval ω [[(modeVar, false)], [(signVar, true)]] =
      false by simp [hg], Rat.cast_natCast, hS]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  have hC : -orderPayoff (sigmaOrderC φ) ω = if φ.eval ω then (-1 : ℝ) else 1 := by
    have hevC := eval_orderC_event φ ω
    simp only [sigmaOrderC, hg, ↓reduceIte] at hevC
    rw [sigmaOrderC, orderPayoff_half, hevC]
    cases φ.eval ω <;> norm_num
  have hpair (j : Fin m) :
      (if u j != true then -orderPayoff (sigmaLitOrder j true) ω else 0) +
        (if u j != false then -orderPayoff (sigmaLitOrder j false) ω else 0) =
      -(3 ^ (j.val + 1) : ℝ) +
        2 * (if ω (Nat.pair 1 j.val) ≠ u j then (3 ^ (j.val + 1) : ℝ) else 0) := by
    simp only [orderPayoff_sigmaLitOrder, hg, ↓reduceIte, neg_mul, neg_neg]
    cases u j <;> cases ω (Nat.pair 1 j.val) <;>
      (simp only [bne_self_eq_false, bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true,
        not_true_eq_false, Bool.true_eq_false, beq_self_eq_true, beq_iff_eq, ↓reduceIte]; ring)
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type, sigmaAccept, ↓reduceIte,
    sigmaTwoOrders_getElem_equiv]
  rw [hM, hC]
  simp_rw [hpair]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  cases φ.eval ω <;> (simp only [↓reduceIte, Bool.false_eq_true]; ring)

private theorem sigmaTwoOrders_mem_iff {m : ℕ} (hm : 1 ≤ m) {φ : CNF ℕ}
    (hg_fresh : modeVar ∉ φ.vars) :
    sigmaTwoOrders m φ ∈ IndivisibleOrderMatching ↔
      ∃ u : List Bool, u.length = m ∧
        ∀ ω : ℕ → Bool, (∀ j < m, ω (Nat.pair 1 j) = u.getD j false) → φ.eval ω = false := by
  rw [IndivisibleOrderMatching, Set.mem_ofPred_eq,
    hasIndivisibleMatch_iff_exists_bool (sigmaEquiv m φ)]
  constructor
  · rintro ⟨b, ⟨x₀, hx₀, -⟩, hpay⟩
    -- Mode A (`ω modeVar = false`, `ω signVar = true` and `false`) forces the base-3 equation.
    have hModeT := hpay (fun v => decide (v = signVar))
    have hModeF := hpay (fun _ => false)
    rw [sigmaTwoOrders_payoff_modeFalse hm φ b _
      (by simp only [modeVar, signVar, decide_eq_false_iff_not, Nat.pair_eq_pair]; omega)] at hModeT
    rw [sigmaTwoOrders_payoff_modeFalse hm φ b _ rfl] at hModeF
    simp only [decide_true, ↓reduceIte, Bool.false_eq_true] at hModeT hModeF
    let d : Fin (m + 1) → ℕ := Fin.cases (b (.inl false)).toNat
      fun j => (b (.inr (j, false))).toNat + (b (.inr (j, true))).toNat
    let d' : Fin (m + 1) → ℕ := Fin.cases (b (.inl true)).toNat fun _ => (b (.inl false)).toNat
    have heqN : ∑ k : Fin (m + 1), d k * 3 ^ k.val = ∑ k : Fin (m + 1), d' k * 3 ^ k.val := by
      have hR : ((∑ k : Fin (m + 1), d k * 3 ^ k.val : ℕ) : ℝ) =
          ((∑ k : Fin (m + 1), d' k * 3 ^ k.val : ℕ) : ℝ) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [d, d', Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ, pow_zero,
          mul_one]
        push_cast at hModeT hModeF ⊢
        rw [← Finset.mul_sum]
        linarith
      exact_mod_cast hR
    have hlt2 (p : Bool) : p.toNat < 2 := by cases p <;> decide
    have hdigits (k : Fin (m + 1)) : d k = d' k :=
      eq_of_sum_mul_pow_eq (B := 3) (e := Fin.val) Fin.val_injective.injOn
        (fun i _ => by
          cases i using Fin.cases with
          | zero => exact (hlt2 _).trans (by decide)
          | succ j =>
            have := hlt2 (b (.inr (j, false))); have := hlt2 (b (.inr (j, true))); dsimp [d]; omega)
        (fun i _ => by cases i using Fin.cases <;> exact (hlt2 _).trans (by decide))
        heqN k (mem_univ k)
    have hMC : b (.inl false) = b (.inl true) := by
      have h0 := hdigits 0
      cases h1 : b (.inl false) <;> cases h2 : b (.inl true) <;> simp [d, d', h1, h2] at h0 ⊢
    have hbM : b (.inl false) = true := by
      cases h0 : b (.inl false)
      · exfalso
        have hall0 : ∀ x, b x = false := by
          rintro ((_ | _) | ⟨j, _ | _⟩)
          · exact h0
          · exact hMC.symm.trans h0
          · exact (by simpa [d, d', h0] using hdigits j.succ : _ ∧ _).1
          · exact (by simpa [d, d', h0] using hdigits j.succ : _ ∧ _).2
        simp [hall0 x₀] at hx₀
      · rfl
    let uFn : Fin m → Bool := fun j => b (.inr (j, false))
    have hb_eq : b = sigmaAccept uFn := by
      funext x
      rcases x with (_ | _) | ⟨j, _ | _⟩
      · exact hbM
      · exact hMC.symm.trans hbM
      · simp [sigmaAccept, uFn]
      · have hsum := hdigits j.succ
        cases h1 : b (.inr (j, false)) <;> cases h2 : b (.inr (j, true)) <;>
          simp [sigmaAccept, uFn, d, d', hbM, h1, h2] at hsum ⊢
    rw [hb_eq] at hpay
    refine ⟨List.ofFn uFn, List.length_ofFn, fun ω hω => ?_⟩
    let ω' : ℕ → Bool := Function.update ω modeVar true
    have hModeB := hpay ω'
    rw [sigmaTwoOrders_payoff_modeTrue hm φ uFn ω' (by simp [ω']),
      Finset.sum_eq_zero fun j _ => by
        have hne : Nat.pair 1 j.val ≠ modeVar := by
          simp only [modeVar, ne_eq, Nat.pair_eq_pair]; omega
        have hval : ω' (Nat.pair 1 j.val) = uFn j := by
          simpa [ω', Function.update_of_ne hne, List.getD_eq_getElem?_getD, j.isLt] using
            hω j.val j.isLt
        simp [hval],
      CNF.eval_congr (τ := ω) fun v hv => by
        simp [ω', Function.update_of_ne (show v ≠ modeVar from fun h => hg_fresh (h ▸ hv))]]
      at hModeB
    cases h : φ.eval ω <;> simp [h] at hModeB ⊢
    linarith
  · rintro ⟨u, -, hall⟩
    let uFn : Fin m → Bool := fun j => u.getD j.val false
    have hM_nz : ((sigmaTwoOrders m φ)[sigmaEquiv m φ (.inl false)]).quantity ≠ 0 := by
      rw [sigmaTwoOrders_getElem_equiv, sigmaOrderM]
      dsimp only
      have h9 : 9 ≤ 3 ^ (m + 1) := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast (show 3 ^ (m + 1) - 5 ≠ 0 by omega)
    refine ⟨sigmaAccept uFn, ⟨.inl false, rfl, hM_nz⟩, fun ω => ?_⟩
    cases hg : ω modeVar
    · rw [sigmaTwoOrders_payoff_modeFalse hm φ _ ω hg]
      have hpair (j : Fin m) : (uFn j != false).toNat + (uFn j != true).toNat = 1 := by
        cases uFn j <;> decide
      simp only [sigmaAccept, hpair, Bool.toNat_true, Nat.cast_one, one_mul]
      ring_nf; norm_num
    · rw [sigmaTwoOrders_payoff_modeTrue hm φ uFn ω hg]
      by_cases hagree : ∀ j : Fin m, ω (Nat.pair 1 j.val) = uFn j
      · rw [Finset.sum_eq_zero fun j _ => by simp [hagree j],
          hall ω fun j hj => hagree ⟨j, hj⟩]
        norm_num
      · push Not at hagree
        obtain ⟨j₀, hj₀⟩ := hagree
        have hle := Finset.single_le_sum
          (f := fun j : Fin m =>
            if ω (Nat.pair 1 j.val) ≠ uFn j then (3 ^ (j.val + 1) : ℝ) else 0)
          (fun j _ => by split_ifs <;> positivity) (mem_univ j₀)
        simp only [hj₀, ne_eq, not_false_eq_true, ↓reduceIte] at hle
        cases φ.eval ω <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          cast_linarith [Nat.pow_le_pow_right (n := 3) (by decide) (show 1 ≤ j₀.val + 1 by omega)]

@[local fun_prop]
private theorem computableInPolyTime_sigmaTwoOrders :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ => sigmaTwoOrders p.1 p.2)
      (encProd encUnary encCNF) encOrderList := by
  have := ComputableInPolyTime.unary_pair
  have := ComputableInPolyTime.rat_natCast
  have := ComputableInPolyTime.rat_neg
  unfold sigmaTwoOrders sigmaOrderM sigmaOrderC sigmaLitOrder
  realize_ppt

/-- **General indivisible compound order matching is `Σ₂ᵖ`-hard**
[PennockSami2007, Theorem 26.7(ii), p. 661]: every language `A ∈ SigmaP 2 enc` reduces to
`IndivisibleOrderMatching` in polynomial time via the Cook–Levin CNF tableau of the negated
verifier and the base-3 order-book gadget `sigmaTwoOrders`. -/
theorem IndivisibleOrderMatching_sigmaPHard_two :
    SigmaPHard 2 encOrderList IndivisibleOrderMatching := by
  intro α enc A hA
  obtain ⟨p₀, V₀, hV₀, hAV₀⟩ := exists_replicate_of_mem_SigmaP hA
  -- Pad both blocks to length `p(n) = p₀(n) + 1 ≥ 1`.
  let p : Polynomial ℕ := p₀ + 1
  let trim (x : α × List Bool) : List Bool :=
    trimUniformBlocks (List.replicate 2 p₀) (enc x.1).length (p.eval (enc x.1).length) x.2
  let W (x : α × List Bool) : Bool := !(V₀ (x.1, trim x))
  have hlen_x : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
      (encProd enc encBits) encUnary := (encoding_length enc).comp (fst _ _)
  have htrim_poly : ComputableInPolyTime trim (encProd enc encBits) encBits :=
    computableInPolyTime_trimUniformBlocks (List.replicate 2 p₀) hlen_x
      ((unary_eval p).comp hlen_x) (snd _ _)
  have hW : ComputableInPolyTime W (encProd enc encBits) encBool := by
    unfold W
    realize_ppt
  have hAW (a : α) :
      a ∈ A ↔ ∃ u : List Bool, u.length = p.eval (enc a).length ∧
        ∀ v : List Bool, v.length = p.eval (enc a).length → W (a, u ++ v) = false := by
    have htrim := (alternation_trimUniformBlocks (q := true) (ps := List.replicate 2 p₀)
      (n := (enc a).length) (M := p.eval (enc a).length)
      (P := fun w => V₀ (a, w) = true) fun q hq => by
        obtain rfl := List.eq_of_mem_replicate hq; simp [p]).symm
    rw [hAV₀ a, htrim, List.length_replicate]
    simp only [List.replicate_succ, List.replicate_zero, alternation_true_cons,
      alternation_false_cons, alternation_nil, List.append_nil, W, trim, Bool.not_eq_false']
  obtain ⟨t, s, ht, -, k, State, hfin, tm, htm⟩ := hW
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp ht
  have := Fintype.ofFinite State
  classical
  let m (a : α) : ℕ := p.eval (enc a).length
  let time (a : α) : ℕ := c * (2 * (enc a).length + 2 * m a + 2) ^ d
  let tab (a : α) : CNF (CookLevin.Var k State) :=
    CookLevin.tableau tm (delimit (enc a)) (2 * m a) (time a)
  let φ (a : α) : CNF ℕ := CNF.relabel CookLevin.Var.index (tab a)
  have hred : ComputableInPolyTime (fun a => sigmaTwoOrders (m a) (φ a)) enc encOrderList := by
    have hlen := encoding_length enc
    have hm_poly : ComputableInPolyTime m enc encUnary := (unary_eval p).comp hlen
    have := bitsFrame enc
    have := CookLevin.computableInPolyTime_tableau tm
    have := CookLevin.computableInPolyTime_relabel (k := k) (State := State)
    unfold φ tab time
    realize_ppt
  refine ⟨fun a => sigmaTwoOrders (m a) (φ a), hred, fun a => ?_⟩
  have hg_fresh : modeVar ∉ (φ a).vars := by
    simp only [φ, CNF.vars_relabel, List.mem_map, not_exists, not_and]
    rintro (_ | _) _ h <;> simp [CookLevin.Var.index, modeVar, Nat.pair_eq_pair] at h
  rw [hAW a, sigmaTwoOrders_mem_iff (by simp [m, p]) hg_fresh]
  refine exists_congr fun u => and_congr_right fun hu => ?_
  have hu' : u.length = m a := hu
  -- Negate both sides and match existential witnesses through the Cook–Levin tableau.
  have hW_iff (v : List Bool) (hv : v.length = m a) :
      W (a, u ++ v) = true ↔
        ∃ τ : CookLevin.Var k State → Bool,
          CookLevin.certWord τ (2 * m a) = u ++ v ∧ (tab a).eval τ = true := by
    have hlen_z : (u ++ v).length = 2 * m a := by simp [hu', hv, two_mul]
    have hrun := (htm (a, u ++ v)).runFrom_of_le (hcd _)
    have hlen_enc : (encProd enc encBits (a, u ++ v)).length =
        2 * (enc a).length + 2 * m a + 1 := by
      enc_len [hlen_z]
    rw [hlen_enc, encProd_apply, encBits_apply] at hrun
    dsimp only [tab]
    rw [← hlen_z, CookLevin.exists_eval_tableau_iff,
      show time a = c * (2 * (enc a).length + 2 * m a + 1 + 1) ^ d from rfl, hrun.2]
    simpa only [encBool_apply, List.cons.injEq, and_true] using (and_iff_right hrun.1).symm
  suffices hneg : (∃ v : List Bool, v.length = m a ∧ W (a, u ++ v) = true) ↔
      ∃ ω : ℕ → Bool, (∀ j < m a, ω (Nat.pair 1 j) = u.getD j false) ∧ (φ a).eval ω = true by
    simpa only [not_exists, not_and, Bool.not_eq_true] using not_congr hneg
  constructor
  · rintro ⟨v, hv, hWt⟩
    obtain ⟨τ, hcert, hτ⟩ := (hW_iff v hv).mp hWt
    let ω : ℕ → Bool := Function.extend CookLevin.Var.index τ (fun _ => false)
    have hω_idx (x : CookLevin.Var k State) : ω (CookLevin.Var.index x) = τ x :=
      CookLevin.Var.index_injective.extend_apply τ (fun _ => false) x
    refine ⟨ω, fun j hj => ?_, by
      simpa only [φ, CNF.eval_relabel, show ω ∘ CookLevin.Var.index = τ from funext hω_idx]
        using hτ⟩
    have h2 := congrArg (fun l : List Bool => l.getD j false) hcert
    simpa only [CookLevin.certWord, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show j < 2 * m a by omega), Option.map_some, Option.getD_some,
      List.getElem?_append_left (hu' ▸ hj), ← hω_idx (.cert j), CookLevin.Var.index] using h2
  · rintro ⟨ω, hω, hφ⟩
    let v : List Bool := (List.range (m a)).map fun j => ω (Nat.pair 1 (m a + j))
    refine ⟨v, by simp [v], (hW_iff v (by simp [v])).mpr ⟨ω ∘ CookLevin.Var.index, ?_,
      by simpa only [φ, CNF.eval_relabel] using hφ⟩⟩
    refine List.ext_getElem (by simp [v, hu', two_mul]) fun j hj _ => ?_
    simp only [CookLevin.certWord, List.getElem_map, List.getElem_range, Function.comp_apply,
      CookLevin.Var.index]
    by_cases hjm : j < m a
    · rw [List.getElem_append_left (by omega)]
      simpa [List.getD_eq_getElem?_getD, hu', hjm] using hω j hjm
    · rw [List.getElem_append_right (by omega)]
      simp only [v, List.getElem_map, List.getElem_range, hu', Nat.add_sub_cancel' (not_lt.mp hjm)]

/-- **Theorem 26.7(ii)** ([PennockSami2007, p. 661]): the indivisible order-matching problem for
compound conditional securities with unlimited base events is **`Σ₂ᵖ`-complete**. -/
theorem IndivisibleOrderMatching_sigmaPComplete_two :
    SigmaPComplete 2 encOrderList IndivisibleOrderMatching :=
  ⟨IndivisibleOrderMatching_mem_SigmaP_two, IndivisibleOrderMatching_sigmaPHard_two⟩

end Cslib.GameTheory.PredictionMarket
