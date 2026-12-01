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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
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

open Finset Matrix Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped List

namespace Cslib.GameTheory.PredictionMarket

/-! ### Decision problems, distinct base events, and `O(log n)` restriction -/

/-- Decision problem **Indivisible Compound Order Matching**
[PennockSami2007, Definition 26.3 & Theorem 26.7, pp. 659, 661]: lists of compound orders admitting
an indivisible match (`α ∈ {0, 1}^m \ {0}` with nonnegative auctioneer surplus in every state). -/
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
  induction O with
  | nil => rfl
  | cons o O ih =>
    simp only [List.flatMap_cons, orderVars]
    have hvars_app : ∀ φ ψ : CNF ℕ, CNF.vars (φ ++ ψ) = CNF.vars φ ++ CNF.vars ψ := fun φ ψ => by
      simp [CNF.vars]
    rw [hvars_app, hvars_app]
    exact congrArg (o.event.vars ++ o.condition.vars ++ ·) ih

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
  refine ⟨fun _ => 1, fun _ => Or.inr rfl, ⟨⟨0, by decide⟩, rfl⟩, fun ω => ?_⟩
  have hsum : auctioneerPayoff exampleTwoEventOrders (fun _ => 1) ω =
      -(1 : ℝ) * orderPayoff ⟨1, 2 / 5, [[(0, true)], [(1, true)]], []⟩ ω +
        -(1 : ℝ) * orderPayoff ⟨-1, 3 / 10, [[(0, true)]], []⟩ ω := by
    change ∑ i : Fin 2, -(1 : ℝ) * orderPayoff exampleTwoEventOrders[i] ω = _
    rw [Fin.sum_univ_two]
    rfl
  rw [hsum]
  simp only [orderPayoff, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.or_false, Bool.and_true, ↓reduceIte]
  cases ω 0 <;> cases ω 1 <;> norm_num

/-- Example 26.4 also lies in `LogBoundedIndivisibleOrderMatching 1 1` (`|E| = 2`, `2 ^ 2 = 4`). -/
theorem exampleTwoEventOrders_mem_LogBoundedIndivisibleOrderMatching :
    exampleTwoEventOrders ∈ LogBoundedIndivisibleOrderMatching 1 1 := by
  refine ⟨exampleTwoEventOrders_mem_IndivisibleOrderMatching, ?_⟩
  have hvars : (distinctOrderVars exampleTwoEventOrders).length = 2 := by
    let φ : CNF ℕ := exampleTwoEventOrders.flatMap fun o => o.event ++ o.condition
    have hto : φ.vars.toFinset = ({0, 1} : Finset ℕ) := by
      rw [vars_orderCNF]
      decide
    rw [distinctOrderVars, CNF.length_distinctVars φ, CNF.numVars, hto]
    decide
  have hlen : 3 ≤ (encOrderList exampleTwoEventOrders).length := by
    have h : (encCompoundOrder ⟨1, 2 / 5, [[(0, true)], [(1, true)]], []⟩).length ≤
        (encOrderList exampleTwoEventOrders).length :=
      length_le_encList_of_mem encCompoundOrder
        (show (⟨1, 2 / 5, [[(0, true)], [(1, true)]], []⟩ : CompoundOrder) ∈
            exampleTwoEventOrders by simp [exampleTwoEventOrders])
    have hord : 3 ≤ (encCompoundOrder ⟨1, 2 / 5, [[(0, true)], [(1, true)]], []⟩).length := by
      simp only [encCompoundOrder_apply, length_encPair]
      omega
    omega
  simp only [LogBoundedEvents, hvars, pow_one, one_mul]
  omega

/-! ### Shared integer-scaled auctioneer payoff and polynomial-time helpers -/

/-- Product of all `(quantity.den * price.den)` denominators across `O`, used to clear denominators
for exact integer verification of indivisible acceptance masks. -/
private def commonDen (O : List CompoundOrder) : ℕ :=
  ((O.map fun o => ((o.quantity.den * o.price.den : ℕ) : ℤ)).prod).toNat

private theorem commonDen_pos (O : List CompoundOrder) : 0 < commonDen O := by
  suffices h : 0 < (O.map fun o => ((o.quantity.den * o.price.den : ℕ) : ℤ)).prod by
    simp only [commonDen]
    omega
  induction O with
  | nil => simp
  | cons o O ih =>
    simp only [List.map_cons, List.prod_cons]
    have ho : (0 : ℤ) < ((o.quantity.den * o.price.den : ℕ) : ℤ) :=
      Nat.cast_pos.mpr (Nat.mul_pos o.quantity.pos o.price.pos)
    exact mul_pos ho ih

private theorem commonDen_cast_eq (O : List CompoundOrder) :
    (commonDen O : ℤ) = (O.map fun o => ((o.quantity.den * o.price.den : ℕ) : ℤ)).prod := by
  have h : 0 ≤ (O.map fun o => ((o.quantity.den * o.price.den : ℕ) : ℤ)).prod := by
    induction O with
    | nil => simp
    | cons o O ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_nonneg (Nat.cast_nonneg _) ih
  exact Int.toNat_of_nonneg h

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

private theorem sum_maskSelect_map_eq {α : Type*} (l : List α) (mask : List Bool) (f : α → ℝ) :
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

private theorem hasOneAccepted_iff (O : List CompoundOrder) (mask : List Bool) :
    (List.range O.length).any (fun i => mask.getD i false) = true ↔
      ∃ i : Fin O.length, (if mask.getD i.val false then (1 : ℝ) else 0) = 1 := by
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, hi, hbit⟩
    exact ⟨⟨i, hi⟩, by simp only [hbit, ↓reduceIte]⟩
  · rintro ⟨⟨i, hi⟩, hbit⟩
    refine ⟨i, hi, ?_⟩
    by_cases h : mask.getD i false = true
    · exact h
    · exfalso
      simp only [h] at hbit
      norm_num at hbit

@[local fun_prop]
private theorem computableInPolyTime_distinctOrderVars :
    ComputableInPolyTime distinctOrderVars encOrderList (encList encNat) := by
  have hcnf : ComputableInPolyTime
      (fun O : List CompoundOrder => (O.flatMap fun o => o.event ++ o.condition : CNF ℕ))
      encOrderList encCNF := by
    have hbody : ComputableInPolyTime (fun o : CompoundOrder => o.event ++ o.condition)
        encCompoundOrder encCNF := by fun_prop
    exact (flatMapWith (hbody.comp (snd encOrderList encCompoundOrder)) id' id').of_enc_eq
      fun _ => rfl
  exact ((CNF.computableInPolyTime_distinctVars encNat).comp hcnf).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_commonDen :
    ComputableInPolyTime commonDen encOrderList encNat := by
  have hmap : ComputableInPolyTime
      (fun O : List CompoundOrder => O.map fun o => ((o.quantity.den * o.price.den : ℕ) : ℤ))
      encOrderList (encList encIntBin) := by
    apply mapWithInput id'
    have hq : ComputableInPolyTime
        (fun p : List CompoundOrder × CompoundOrder => p.2.quantity.den)
        (encPair encOrderList encCompoundOrder) encNat := by fun_prop
    have hp : ComputableInPolyTime
        (fun p : List CompoundOrder × CompoundOrder => p.2.price.den)
        (encPair encOrderList encCompoundOrder) encNat := by fun_prop
    exact intBin_natCast.comp (binary_mul' hq hp)
  exact intBin_toNat.comp (intBin_prod.comp hmap)

private def stateBound (C c : ℕ) (O : List CompoundOrder) : ℕ :=
  C * ((encOrderList O).length + 1) ^ c

private def logBoundedCheck (C c : ℕ) (O : List CompoundOrder) : Bool :=
  decide (2 ^ (distinctOrderVars O).length ≤ stateBound C c O)

private theorem logBoundedCheck_eq_true_iff (C c : ℕ) (O : List CompoundOrder) :
    logBoundedCheck C c O = true ↔ LogBoundedEvents C c O :=
  decide_eq_true_iff

private theorem computableInPolyTime_stateBound (C c : ℕ) :
    ComputableInPolyTime (stateBound C c) encOrderList encUnary := by
  let poly : Polynomial ℕ := Polynomial.C C * (Polynomial.X + 1) ^ c
  have h := (unary_eval poly).comp (encoding_length encOrderList)
  exact h.of_enc_eq fun O => congrArg encUnary (by simp [poly, stateBound])

private theorem computableInPolyTime_logBoundedCheck (C c : ℕ) :
    ComputableInPolyTime (logBoundedCheck C c) encOrderList encBool := by
  have hpow : ComputableInPolyTime (fun O : List CompoundOrder => 2 ^ (distinctOrderVars O).length)
      encOrderList encNat :=
    binary_two_pow.comp ((length_list encNat).comp computableInPolyTime_distinctOrderVars)
  have hB : ComputableInPolyTime (fun O : List CompoundOrder => stateBound C c O)
      encOrderList encNat :=
    unary_to_binary.comp (computableInPolyTime_stateBound C c)
  exact (binary_le' hpow hB).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_stateCount (C c : ℕ) :
    ComputableInPolyTime
      (fun O : List CompoundOrder => min (stateBound C c O) (2 ^ (distinctOrderVars O).length))
      encOrderList encUnary :=
  binary_min_unary' (computableInPolyTime_stateBound C c)
    (binary_two_pow.comp ((length_list encNat).comp computableInPolyTime_distinctOrderVars))

@[local fun_prop]
private theorem computableInPolyTime_distinctState :
    ComputableInPolyTime
      (fun p : (List CompoundOrder × ℕ) × ℕ => distinctState p.1.1 p.1.2 p.2)
      (encPair (encPair encOrderList encNat) encNat) encBool := by
  have hvars : ComputableInPolyTime
      (fun p : (List CompoundOrder × ℕ) × ℕ => distinctOrderVars p.1.1)
      (encPair (encPair encOrderList encNat) encNat) (encList encNat) := by fun_prop
  have hidx : ComputableInPolyTime
      (fun p : (List CompoundOrder × ℕ) × ℕ => (distinctOrderVars p.1.1).idxOf p.2)
      (encPair (encPair encOrderList encNat) encNat) encUnary :=
    idxOfWithInput hvars (snd _ _)
  have hs : ComputableInPolyTime (fun p : (List CompoundOrder × ℕ) × ℕ => p.1.2)
      (encPair (encPair encOrderList encNat) encNat) encNat := by fun_prop
  exact (binary_testBit hs hidx).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_intOrderPayoff_distinctState :
    ComputableInPolyTime
      (fun p : (List CompoundOrder × ℕ) × CompoundOrder =>
        intOrderPayoff p.2 (distinctState p.1.1 p.1.2))
      (encPair (encPair encOrderList encNat) encCompoundOrder) encIntBin := by
  have hassign : ComputableInPolyTime
      (fun q : ((List CompoundOrder × ℕ) × CompoundOrder) × ℕ =>
        distinctState q.1.1.1 q.1.1.2 q.2)
      (encPair (encPair (encPair encOrderList encNat) encCompoundOrder) encNat) encBool :=
    computableInPolyTime_distinctState.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : ((List CompoundOrder × ℕ) × CompoundOrder) × ℕ => (q.1.1, q.2))
        (encPair (encPair (encPair encOrderList encNat) encCompoundOrder) encNat)
        (encPair (encPair encOrderList encNat) encNat))
  have heval (sel : CompoundOrder → CNF ℕ)
      (hsel : ComputableInPolyTime
        (fun p : (List CompoundOrder × ℕ) × CompoundOrder => sel p.2)
        (encPair (encPair encOrderList encNat) encCompoundOrder) encCNF) :
      ComputableInPolyTime
        (fun p : (List CompoundOrder × ℕ) × CompoundOrder =>
          (sel p.2).eval (distinctState p.1.1 p.1.2))
        (encPair (encPair encOrderList encNat) encCompoundOrder) encBool :=
    CNF.computableInPolyTime_eval (encV := encNat) hsel hassign
  have heval_cond := heval CompoundOrder.condition (by fun_prop)
  have heval_event := heval CompoundOrder.event (by fun_prop)
  have hqnum : ComputableInPolyTime
      (fun p : (List CompoundOrder × ℕ) × CompoundOrder => p.2.quantity.num)
      (encPair (encPair encOrderList encNat) encCompoundOrder) encIntBin := by fun_prop
  have hpden : ComputableInPolyTime
      (fun p : (List CompoundOrder × ℕ) × CompoundOrder => (p.2.price.den : ℤ))
      (encPair (encPair encOrderList encNat) encCompoundOrder) encIntBin := by fun_prop
  have hpnum : ComputableInPolyTime
      (fun p : (List CompoundOrder × ℕ) × CompoundOrder => p.2.price.num)
      (encPair (encPair encOrderList encNat) encCompoundOrder) encIntBin := by fun_prop
  have hinner := intBin_mul' hqnum (intBin_sub' (ite' heval_event hpden (const 0)) hpnum)
  exact (ite' heval_cond hinner (const 0)).of_enc_eq fun _ => congrArg encIntBin (by
    simp only [intOrderPayoff])

private theorem computableInPolyTime_scaledAuctioneerPayoff_of_payoff {β : Type}
    {encB : β ↪ List Bool} {assign : List CompoundOrder × β → ℕ → Bool}
    (hpay : ComputableInPolyTime
      (fun p : (List CompoundOrder × β) × CompoundOrder => intOrderPayoff p.2 (assign p.1))
      (encPair (encPair encOrderList encB) encCompoundOrder) encIntBin) :
    ComputableInPolyTime
      (fun p : (List CompoundOrder × List Bool) × β =>
        scaledAuctioneerPayoff p.1.1 p.1.2 (assign (p.1.1, p.2)))
      (encPair (encPair encOrderList encBits) encB) encIntBin := by
  have hsel : ComputableInPolyTime
      (fun p : (List CompoundOrder × List Bool) × β => maskSelect p.1.1 p.1.2)
      (encPair (encPair encOrderList encBits) encB) encOrderList := by fun_prop
  have hmap : ComputableInPolyTime
      (fun p : (List CompoundOrder × List Bool) × β =>
        (maskSelect p.1.1 p.1.2).map fun o =>
          -(((commonDen p.1.1 / (o.quantity.den * o.price.den) : ℕ) : ℤ) *
            intOrderPayoff o (assign (p.1.1, p.2))))
      (encPair (encPair encOrderList encBits) encB) (encList encIntBin) := by
    apply mapWithInput hsel
    have hD : ComputableInPolyTime
        (fun q : ((List CompoundOrder × List Bool) × β) × CompoundOrder => commonDen q.1.1.1)
        (encPair (encPair (encPair encOrderList encBits) encB) encCompoundOrder) encNat := by
      fun_prop
    have hq : ComputableInPolyTime
        (fun q : ((List CompoundOrder × List Bool) × β) × CompoundOrder => q.2.quantity.den)
        (encPair (encPair (encPair encOrderList encBits) encB) encCompoundOrder) encNat := by
      fun_prop
    have hp : ComputableInPolyTime
        (fun q : ((List CompoundOrder × List Bool) × β) × CompoundOrder => q.2.price.den)
        (encPair (encPair (encPair encOrderList encBits) encB) encCompoundOrder) encNat := by
      fun_prop
    have hquot : ComputableInPolyTime
        (fun q : ((List CompoundOrder × List Bool) × β) × CompoundOrder =>
          ((commonDen q.1.1.1 / (q.2.quantity.den * q.2.price.den) : ℕ) : ℤ))
        (encPair (encPair (encPair encOrderList encBits) encB) encCompoundOrder) encIntBin :=
      intBin_natCast.comp (binary_div' hD (binary_mul' hq hp))
    have harg : ComputableInPolyTime
        (fun q : ((List CompoundOrder × List Bool) × β) × CompoundOrder =>
          ((q.1.1.1, q.1.2), q.2))
        (encPair (encPair (encPair encOrderList encBits) encB) encCompoundOrder)
        (encPair (encPair encOrderList encB) encCompoundOrder) := by fun_prop
    exact intBin_neg.comp (intBin_mul' hquot (hpay.comp harg))
  exact (intBin_sum.comp hmap).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_scaledAuctioneerPayoff_distinctState :
    ComputableInPolyTime
      (fun p : (List CompoundOrder × List Bool) × ℕ =>
        scaledAuctioneerPayoff p.1.1 p.1.2 (distinctState p.1.1 p.2))
      (encPair (encPair encOrderList encBits) encNat) encIntBin :=
  computableInPolyTime_scaledAuctioneerPayoff_of_payoff (assign := fun p => distinctState p.1 p.2)
    computableInPolyTime_intOrderPayoff_distinctState

private theorem computableInPolyTime_scaledAuctioneerPayoff_orderAssignment :
    ComputableInPolyTime
      (fun p : (List CompoundOrder × List Bool) × List Bool =>
        scaledAuctioneerPayoff p.1.1 p.1.2 (orderAssignment p.1.1 p.2))
      (encPair (encPair encOrderList encBits) encBits) encIntBin :=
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

/-! ### Theorem 26.6(i): `O(log n)`-event divisible matching reduces to `LPFeasibility` -/

/-- Explicit integer linear program encoding `LogBoundedDivisibleOrderMatching C c`:
if `LogBoundedEvents C c O` fails, outputs the trivially infeasible inequality `0 ≤ -1`; otherwise
outputs `β_i ≥ 0` (`-β_i ≤ 0`), `∑ β_i ≥ 1` (`-∑ β_i ≤ -1`), and for every state `s < 2 ^ |E|`
the denominator-cleared surplus inequality `∑_i intOrderPayoff O[i] (distinctState O s) * β_i ≤ 0`,
corresponding to `α_i = (q_i.den * p_i.den) * β_i`. -/
private def logBoundedDivisibleToLP (C c : ℕ) (O : List CompoundOrder) : List LinearInequality :=
  if logBoundedCheck C c O then
    let nonnegRows : List LinearInequality :=
      (List.range O.length).map fun i =>
        ⟨(List.range O.length).map fun j => if j = i then (-1 : ℤ) else 0, 0⟩
    let sumRow : LinearInequality := ⟨List.replicate O.length (-1 : ℤ), -1⟩
    let stateRows : List LinearInequality :=
      (List.range (min (stateBound C c O) (2 ^ (distinctOrderVars O).length))).map fun s =>
        ⟨O.map fun o => intOrderPayoff o (distinctState O s), 0⟩
    sumRow :: (nonnegRows ++ stateRows)
  else
    [⟨[], -1⟩]

private theorem logBoundedDivisibleToLP_mem_iff (C c : ℕ) (O : List CompoundOrder) :
    O ∈ LogBoundedDivisibleOrderMatching C c ↔ logBoundedDivisibleToLP C c O ∈ LPFeasibility := by
  by_cases hlog : LogBoundedEvents C c O
  · have hchk : logBoundedCheck C c O = true := (logBoundedCheck_eq_true_iff C c O).mpr hlog
    have hmin : min (stateBound C c O) (2 ^ (distinctOrderVars O).length) =
        2 ^ (distinctOrderVars O).length := min_eq_right hlog
    simp only [LogBoundedDivisibleOrderMatching, Set.mem_ofPred_eq, hlog, and_true,
      logBoundedDivisibleToLP, hchk, ↓reduceIte, hmin]
    set S := 2 ^ (distinctOrderVars O).length
    set LP : List LinearInequality :=
      ⟨List.replicate O.length (-1 : ℤ), -1⟩ ::
        (((List.range O.length).map fun i =>
            ⟨(List.range O.length).map fun j => if j = i then (-1 : ℤ) else 0, 0⟩) ++
          ((List.range S).map fun s => ⟨O.map fun o => intOrderPayoff o (distinctState O s), 0⟩))
    have hLP_len : ∀ row ∈ LP, row.coeffs.length ≤ O.length := by
      intro row hrow
      simp only [LP, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hrow
      rcases hrow with rfl | ⟨i, _, rfl⟩ | ⟨s, _, rfl⟩ <;> simp
    have hLP_iff : ∀ x : ℕ → ℚ,
        (∀ row ∈ LP, ∑ j ∈ range row.coeffs.length, (row.coeffs.getD j 0 : ℚ) * x j ≤ row.bound) ↔
          (1 ≤ ∑ j ∈ range O.length, x j) ∧
          (∀ i < O.length, 0 ≤ x i) ∧
          (∀ s < S, ∑ j ∈ range O.length,
            (intOrderPayoff (O.getD j ⟨0, 0, [], []⟩) (distinctState O s) : ℚ) * x j ≤ 0) := by
      intro x
      simp only [LP, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
        List.mem_range, List.length_replicate, List.length_map, List.length_range, Int.cast_neg,
        Int.cast_one, Int.cast_zero]
      have hsum_eq : ∑ j ∈ range O.length,
          ((List.replicate O.length (-1 : ℤ)).getD j 0 : ℚ) * x j =
          -(∑ j ∈ range O.length, x j) := by
        rw [← Finset.sum_neg_distrib]
        exact sum_congr rfl fun j hj => by simp [List.getD_eq_getElem?_getD, mem_range.mp hj]
      have hunit_eq (i : ℕ) (hi : i < O.length) : ∑ j ∈ range O.length,
          (((List.range O.length).map fun j => if j = i then (-1 : ℤ) else 0).getD j 0 : ℚ) *
            x j = -x i := by
        rw [Finset.sum_eq_single i]
        · simp [List.getD_eq_getElem?_getD, hi]
        · intro j hj hji
          simp [List.getD_eq_getElem?_getD, mem_range.mp hj, hji]
        · intro hnot; exact absurd (mem_range.mpr hi) hnot
      have hstate_eq (s : ℕ) : ∑ j ∈ range O.length,
          ((O.map fun o => intOrderPayoff o (distinctState O s)).getD j 0 : ℚ) * x j =
          ∑ j ∈ range O.length,
            (intOrderPayoff (O.getD j ⟨0, 0, [], []⟩) (distinctState O s) : ℚ) * x j :=
        sum_congr rfl fun j hj => by simp [List.getD_eq_getElem?_getD, mem_range.mp hj]
      constructor
      · rintro ⟨hsum, hnn, hst⟩
        refine ⟨by rw [hsum_eq] at hsum; linarith,
          fun i hi => by have := hnn i hi; rw [hunit_eq i hi] at this; linarith,
          fun s hs => by rw [← hstate_eq s]; exact hst s hs⟩
      · rintro ⟨hsum, hnn, hst⟩
        refine ⟨by rw [hsum_eq]; linarith,
          fun i hi => by rw [hunit_eq i hi]; linarith [hnn i hi],
          fun s hs => by rw [hstate_eq s]; exact hst s hs⟩
    constructor
    · intro hdiv
      rw [DivisibleOrderMatching, Set.mem_ofPred_eq, hasDivisibleMatch_iff_exists_unit_sum] at hdiv
      obtain ⟨α, hα_nn, hα_sum, hα_pay⟩ := hdiv
      let d : Fin O.length → ℝ := fun i => (O[i].quantity.den : ℝ) * (O[i].price.den : ℝ)
      have hd_pos (i : Fin O.length) : 0 < d i :=
        mul_pos (Nat.cast_pos.mpr O[i].quantity.pos) (Nat.cast_pos.mpr O[i].price.pos)
      let β₀ : Fin O.length → ℝ := fun i => α i / d i
      have hβ₀_nn (i : Fin O.length) : 0 ≤ β₀ i := div_nonneg (hα_nn i) (hd_pos i).le
      have hβ₀_pos : 0 < ∑ i : Fin O.length, β₀ i := by
        have hpos_ex : ∃ i₀ : Fin O.length, 0 < α i₀ := by
          by_contra hall
          push Not at hall
          have h0 : ∑ i : Fin O.length, α i = 0 :=
            Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hα_nn i)
          linarith
        obtain ⟨i₀, hi₀⟩ := hpos_ex
        exact Finset.sum_pos' (fun i _ => hβ₀_nn i) ⟨i₀, mem_univ i₀, div_pos hi₀ (hd_pos i₀)⟩
      let β : Fin O.length → ℝ := fun i => β₀ i / ∑ j : Fin O.length, β₀ j
      have hβ_nn (i : Fin O.length) : 0 ≤ β i := div_nonneg (hβ₀_nn i) hβ₀_pos.le
      have hβ_sum : ∑ i : Fin O.length, β i = 1 := by
        simp only [β, ← Finset.sum_div, div_self hβ₀_pos.ne']
      have hβ_real : (LPFeasibility.matrix LP O.length).map (Int.cast : ℤ → ℝ) *ᵥ β ≤
          fun r => (LPFeasibility.rhs LP r : ℝ) := by
        intro r
        have hr_mem : LP[r.val] ∈ LP := List.getElem_mem r.isLt
        simp only [LPFeasibility.matrix, LPFeasibility.rhs, mulVec, dotProduct, Matrix.map_apply,
          Matrix.of_apply]
        have hr_cases :
            LP[r.val] = ⟨List.replicate O.length (-1 : ℤ), -1⟩ ∨
            (∃ i < O.length,
              LP[r.val] = ⟨(List.range O.length).map fun j => if j = i then (-1 : ℤ) else 0, 0⟩) ∨
            (∃ s < S, LP[r.val] = ⟨O.map fun o => intOrderPayoff o (distinctState O s), 0⟩) := by
          simp only [LP, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hr_mem
          rcases hr_mem with h | ⟨i, hi, h⟩ | ⟨s, hs, h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨i, hi, h.symm⟩)
          · exact Or.inr (Or.inr ⟨s, hs, h.symm⟩)
        rcases hr_cases with hrow | ⟨i, hi, hrow⟩ | ⟨s, _, hrow⟩
        · rw [hrow]
          have hsum_eq : ∑ j : Fin O.length,
              (((List.replicate O.length (-1 : ℤ)).getD j.val 0 : ℤ) : ℝ) * β j =
              -(∑ j : Fin O.length, β j) := by
            rw [← Finset.sum_neg_distrib]
            refine sum_congr rfl fun j _ => ?_
            simp [List.getD_eq_getElem?_getD, j.isLt]
          rw [hsum_eq, hβ_sum]
          norm_num
        · rw [hrow]
          have hterm : ∑ j : Fin O.length,
              ((((List.range O.length).map fun j => if j = i then (-1 : ℤ) else 0).getD j.val 0 :
                ℤ) : ℝ) * β j = -β ⟨i, hi⟩ := by
            rw [Finset.sum_eq_single ⟨i, hi⟩]
            · simp [List.getD_eq_getElem?_getD, hi]
            · intro j _ hji
              have hne : j.val ≠ i := fun h => hji (Fin.ext h)
              simp [List.getD_eq_getElem?_getD, j.isLt, hne]
            · intro h; exact absurd (mem_univ _) h
          rw [hterm]
          simpa using neg_nonpos.mpr (hβ_nn ⟨i, hi⟩)
        · rw [hrow]
          have hpay : ∑ j : Fin O.length,
              (((O.map fun o => intOrderPayoff o (distinctState O s)).getD j.val 0 : ℤ) : ℝ) *
                β j = -(auctioneerPayoff O α (distinctState O s)) / ∑ k, β₀ k := by
            simp only [auctioneerPayoff, β, β₀, neg_div, ← Finset.sum_neg_distrib, Finset.sum_div]
            refine sum_congr rfl fun j _ => ?_
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some,
              intOrderPayoff_cast_eq, Fin.getElem_fin]
            have hdj : (O[j.val].quantity.den : ℝ) * (O[j.val].price.den : ℝ) ≠ 0 := by
              have h := (hd_pos j).ne'
              dsimp only [d] at h
              simpa only [Fin.getElem_fin] using h
            dsimp only [d]
            simp only [Fin.getElem_fin]
            field_simp [hdj, hβ₀_pos.ne']
          rw [hpay]
          simpa using div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (hα_pay (distinctState O s))) hβ₀_pos.le
      -- Extract a rational solution via `Matrix.exists_int_mulVec_le`.
      let A := LPFeasibility.matrix LP O.length
      let b := LPFeasibility.rhs LP
      let B : ℕ :=
        (Finset.univ.sup fun r : Fin LP.length =>
          max (b r).natAbs (Finset.univ.sup fun j : Fin O.length => (A r j).natAbs))
      have hA_le : ∀ r j, |A r j| ≤ (B : ℤ) := fun r j => by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast (Finset.le_sup (f := fun j => (A r j).natAbs) (mem_univ j)).trans
          ((le_max_right _ _).trans (Finset.le_sup (f := fun r =>
            max (b r).natAbs (Finset.univ.sup fun j : Fin O.length => (A r j).natAbs))
            (mem_univ r)))
      have hb_le : ∀ r, |b r| ≤ (B : ℤ) := fun r => by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast (le_max_left _ _).trans (Finset.le_sup (f := fun r =>
          max (b r).natAbs (Finset.univ.sup fun j : Fin O.length => (A r j).natAbs)) (mem_univ r))
      obtain ⟨denom, p, hdenom_pos, hAp, -, -⟩ :=
        Matrix.exists_int_mulVec_le hA_le hb_le hβ_real
      rw [LPFeasibility.mem_iff_exists_mulVec_le hLP_len]
      refine ⟨fun j => (p j : ℚ) / (denom : ℚ), fun r => ?_⟩
      have hdQ : (0 : ℚ) < (denom : ℚ) := by exact_mod_cast hdenom_pos
      have hrow := hAp r
      simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow ⊢
      have hmul_eq : (∑ j : Fin O.length, (A r j : ℚ) * ((p j : ℚ) / (denom : ℚ))) * (denom : ℚ) =
          ((∑ j : Fin O.length, A r j * p j : ℤ) : ℚ) := by
        rw [Finset.sum_mul]
        push_cast
        exact sum_congr rfl fun j _ => by rw [mul_assoc, div_mul_cancel₀ _ hdQ.ne']
      have hle : ((∑ j : Fin O.length, A r j * p j : ℤ) : ℚ) ≤ (b r : ℚ) * (denom : ℚ) := by
        rw [mul_comm]
        exact_mod_cast hrow
      exact le_of_mul_le_mul_right (hmul_eq ▸ hle) hdQ
    · rintro ⟨x, hx⟩
      obtain ⟨hsum, hnn, hst⟩ := (hLP_iff x).mp hx
      let α' : Fin O.length → ℝ :=
        fun i => ((O[i].quantity.den : ℝ) * (O[i].price.den : ℝ)) * (x i.val : ℝ)
      have hα'_nn (i : Fin O.length) : 0 ≤ α' i :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (by exact_mod_cast hnn i.val i.isLt)
      have hα'_pos : 0 < ∑ i : Fin O.length, α' i := by
        have hge : ∑ i : Fin O.length, (x i.val : ℝ) ≤ ∑ i : Fin O.length, α' i := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : (1 : ℝ) ≤ (O[i].quantity.den : ℝ) * (O[i].price.den : ℝ) := by
            have hq : (1 : ℝ) ≤ O[i].quantity.den := by exact_mod_cast O[i].quantity.pos
            have hp : (1 : ℝ) ≤ O[i].price.den := by exact_mod_cast O[i].price.pos
            nlinarith
          have hx_nn : (0 : ℝ) ≤ (x i.val : ℝ) := by exact_mod_cast hnn i.val i.isLt
          dsimp only [α']
          nlinarith
        have hsumR : (1 : ℝ) ≤ ∑ i : Fin O.length, (x i.val : ℝ) := by
          rw [Fin.sum_univ_eq_sum_range (fun j => (x j : ℝ))]
          exact_mod_cast hsum
        linarith
      rw [DivisibleOrderMatching, Set.mem_ofPred_eq, hasDivisibleMatch_iff_exists_unit_sum]
      refine ⟨fun i => α' i / ∑ j, α' j, fun i => div_nonneg (hα'_nn i) hα'_pos.le,
        by rw [← Finset.sum_div, div_self hα'_pos.ne'], fun ω => ?_⟩
      obtain ⟨s, hs, hseq⟩ := exists_distinctState_eq_orderPayoff O ω
      have hstR : ((∑ j ∈ range O.length,
            (intOrderPayoff (O.getD j ⟨0, 0, [], []⟩) (distinctState O s) : ℚ) * x j : ℚ) :
          ℝ) ≤ 0 := by exact_mod_cast hst s hs
      have hpay_eq : auctioneerPayoff O (fun i => α' i / ∑ j, α' j) ω =
          -(((∑ j ∈ range O.length,
              (intOrderPayoff (O.getD j ⟨0, 0, [], []⟩) (distinctState O s) : ℚ) * x j : ℚ) :
            ℝ)) / ∑ j, α' j := by
        simp only [auctioneerPayoff, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
          neg_div, ← Finset.sum_neg_distrib, Finset.sum_div]
        rw [← Fin.sum_univ_eq_sum_range fun j =>
          -((intOrderPayoff (O.getD j ⟨0, 0, [], []⟩) (distinctState O s) : ℝ) * (x j : ℝ) /
            ∑ k, α' k)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some,
          Fin.getElem_fin]
        rw [← hseq O[i.val] (List.getElem_mem i.isLt), intOrderPayoff_cast_eq]
        dsimp only [α']
        simp only [Fin.getElem_fin]
        ring
      rw [hpay_eq]
      exact div_nonneg (neg_nonneg.mpr hstR) hα'_pos.le
  · have hchk : logBoundedCheck C c O = false :=
      Bool.eq_false_iff.mpr fun h => hlog ((logBoundedCheck_eq_true_iff C c O).mp h)
    simp only [LogBoundedDivisibleOrderMatching, Set.mem_ofPred_eq, hlog, and_false,
      logBoundedDivisibleToLP, hchk, Bool.false_eq_true, ↓reduceIte, false_iff]
    rintro ⟨x, hx⟩
    have h0 := hx ⟨[], -1⟩ List.mem_cons_self
    norm_num at h0

private theorem computableInPolyTime_logBoundedDivisibleToLP (C c : ℕ) :
    ComputableInPolyTime (logBoundedDivisibleToLP C c) encOrderList LPFeasibility.encSystem := by
  have hnonneg : ComputableInPolyTime
      (fun O : List CompoundOrder =>
        (List.range O.length).map fun i =>
          (⟨(List.range O.length).map fun j => if j = i then (-1 : ℤ) else 0, 0⟩ :
            LinearInequality))
      encOrderList LPFeasibility.encSystem := by
    apply mapWithInput (range.comp (length_list encCompoundOrder))
    have hcoeffs : ComputableInPolyTime
        (fun p : List CompoundOrder × ℕ =>
          (List.range p.1.length).map fun j => if j = p.2 then (-1 : ℤ) else 0)
        (encPair encOrderList encUnary) (encList encIntBin) := by
      apply mapWithInput (range.comp ((length_list encCompoundOrder).comp (fst _ _)))
      have heq : ComputableInPolyTime
          (fun q : (List CompoundOrder × ℕ) × ℕ => decide (q.2 = q.1.2))
          (encPair (encPair encOrderList encUnary) encUnary) encBool := by fun_prop
      exact (ite' heq (const (encOut := encIntBin) (-1 : ℤ))
        (const (encOut := encIntBin) (0 : ℤ))).of_enc_eq fun _ => by simp
    exact encLinearInequality_mk_polyTime hcoeffs (const (encOut := encIntBin) (0 : ℤ))
  have hsum : ComputableInPolyTime
      (fun O : List CompoundOrder => (⟨List.replicate O.length (-1 : ℤ), -1⟩ : LinearInequality))
      encOrderList encLinearInequality :=
    encLinearInequality_mk_polyTime
      (replicate (length_list encCompoundOrder) (const (encOut := encIntBin) (-1 : ℤ)))
      (const (encOut := encIntBin) (-1 : ℤ))
  have hstates : ComputableInPolyTime
      (fun O : List CompoundOrder =>
        (List.range (min (stateBound C c O) (2 ^ (distinctOrderVars O).length))).map fun s =>
          (⟨O.map fun o => intOrderPayoff o (distinctState O s), 0⟩ : LinearInequality))
      encOrderList LPFeasibility.encSystem := by
    apply mapWithInput (range.comp (computableInPolyTime_stateCount C c))
    have hcoeffs : ComputableInPolyTime
        (fun p : List CompoundOrder × ℕ =>
          p.1.map fun o => intOrderPayoff o (distinctState p.1 p.2))
        (encPair encOrderList encUnary) (encList encIntBin) := by
      apply mapWithInput (fst _ _)
      have harg : ComputableInPolyTime
          (fun q : (List CompoundOrder × ℕ) × CompoundOrder => ((q.1.1, q.1.2), q.2))
          (encPair (encPair encOrderList encUnary) encCompoundOrder)
          (encPair (encPair encOrderList encNat) encCompoundOrder) := by
        have h1 : ComputableInPolyTime
            (fun q : (List CompoundOrder × ℕ) × CompoundOrder => q.1.1)
            (encPair (encPair encOrderList encUnary) encCompoundOrder) encOrderList := by fun_prop
        have h2 : ComputableInPolyTime
            (fun q : (List CompoundOrder × ℕ) × CompoundOrder => q.1.2)
            (encPair (encPair encOrderList encUnary) encCompoundOrder) encNat :=
          unary_to_binary.comp (by fun_prop)
        exact (h1.prod h2).prod (snd _ _)
      exact computableInPolyTime_intOrderPayoff_distinctState.comp harg
    exact encLinearInequality_mk_polyTime hcoeffs (const (encOut := encIntBin) (0 : ℤ))
  have hthen : ComputableInPolyTime
      (fun O : List CompoundOrder =>
        (⟨List.replicate O.length (-1 : ℤ), -1⟩ : LinearInequality) ::
          (((List.range O.length).map fun i =>
              ⟨(List.range O.length).map fun j => if j = i then (-1 : ℤ) else 0, 0⟩) ++
            ((List.range (min (stateBound C c O) (2 ^ (distinctOrderVars O).length))).map fun s =>
              ⟨O.map fun o => intOrderPayoff o (distinctState O s), 0⟩)))
      encOrderList LPFeasibility.encSystem :=
    (ComputableInPolyTime.cons encLinearInequality).comp
      (hsum.prod ((listAppend encLinearInequality).comp (hnonneg.prod hstates)))
  exact (ite' (computableInPolyTime_logBoundedCheck C c) hthen (const [⟨[], -1⟩])).of_enc_eq
    fun _ => rfl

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
bound, that the acceptance mask selects at least one order, and that every distinct-variable state
yields nonnegative integer-scaled auctioneer surplus. -/
private def logBoundedIndivVerifier (C c : ℕ) : List CompoundOrder × List Bool → Bool
  | (O, mask) =>
    logBoundedCheck C c O &&
      (List.range O.length).any (fun i => mask.getD i false) &&
        (List.range (min (stateBound C c O) (2 ^ (distinctOrderVars O).length))).all fun s =>
          decide (0 ≤ scaledAuctioneerPayoff O mask (distinctState O s))

private theorem computableInPolyTime_logBoundedIndivVerifier (C c : ℕ) :
    ComputableInPolyTime (logBoundedIndivVerifier C c) (encPair encOrderList encBits) encBool := by
  have hdef : logBoundedIndivVerifier C c = fun x =>
      logBoundedCheck C c x.1 &&
        (List.range x.1.length).any (fun i => x.2.getD i false) &&
          (List.range (min (stateBound C c x.1) (2 ^ (distinctOrderVars x.1).length))).all fun s =>
            decide (0 ≤ scaledAuctioneerPayoff x.1 x.2 (distinctState x.1 s)) := rfl
  rw [hdef]
  apply bool_and'
  · apply bool_and' ((computableInPolyTime_logBoundedCheck C c).comp (fst _ _))
    apply anyWithInput (range.comp ((length_list encCompoundOrder).comp (fst _ _)))
    exact bitsGetDWithInput (by fun_prop) (snd _ _) false
  · apply allWithInput (range.comp ((computableInPolyTime_stateCount C c).comp (fst _ _)))
    have harg : ComputableInPolyTime
        (fun q : (List CompoundOrder × List Bool) × ℕ => (q.1, q.2))
        (encPair (encPair encOrderList encBits) encUnary)
        (encPair (encPair encOrderList encBits) encNat) :=
      (fst _ _).prod (unary_to_binary.comp (snd _ _))
    exact intBin_le' (const 0) (computableInPolyTime_scaledAuctioneerPayoff_distinctState.comp harg)

/-- **`O(log n)`-event indivisible matching belongs to `NP`** [PennockSami2007, Theorem 26.7(i),
p. 661]: an acceptance bitmask of length `|encOrderList O|` is verified in polynomial time across
all `2 ^ |E| ≤ C * (|encOrderList O| + 1) ^ c` states. -/
theorem LogBoundedIndivisibleOrderMatching_mem_NP (C c : ℕ) :
    LogBoundedIndivisibleOrderMatching C c ∈ NP encOrderList := by
  refine ⟨Polynomial.X, logBoundedIndivVerifier C c,
    computableInPolyTime_logBoundedIndivVerifier C c, fun O => ?_⟩
  simp only [LogBoundedIndivisibleOrderMatching, IndivisibleOrderMatching, Set.mem_ofPred_eq,
    Polynomial.eval_X, logBoundedIndivVerifier, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, logBoundedCheck_eq_true_iff]
  constructor
  · rintro ⟨⟨α, h01, ⟨i₀, hi₀⟩, hpay⟩, hlog⟩
    obtain ⟨mask, hmask_len, hmask_get⟩ := exists_mask_of_zero_one O α h01
    refine ⟨mask, hmask_len, ⟨hlog, ?_⟩, fun s _ => ?_⟩
    · rw [hasOneAccepted_iff]
      exact ⟨i₀, by rw [hmask_get i₀, hi₀]⟩
    · rw [scaledAuctioneerPayoff_nonneg_iff, funext hmask_get]
      exact hpay (distinctState O s)
  · rintro ⟨mask, -, ⟨hlog, hone⟩, hall⟩
    have hmin : min (stateBound C c O) (2 ^ (distinctOrderVars O).length) =
        2 ^ (distinctOrderVars O).length := min_eq_right hlog
    rw [hmin] at hall
    refine ⟨⟨fun i => if mask.getD i.val false then 1 else 0,
      fun i => by dsimp only; split_ifs <;> simp, (hasOneAccepted_iff O mask).mp hone, fun ω => ?_⟩,
      hlog⟩
    obtain ⟨s, hs, hseq⟩ := exists_distinctState_eq_orderPayoff O ω
    have hpay_s := (scaledAuctioneerPayoff_nonneg_iff O mask (distinctState O s)).mp (hall s hs)
    have heq : auctioneerPayoff O (fun i => if mask.getD i.val false then 1 else 0) ω =
        auctioneerPayoff O (fun i => if mask.getD i.val false then 1 else 0) (distinctState O s) :=
      Finset.sum_congr rfl fun i _ => by rw [hseq O[i] (List.getElem_mem i.isLt)]
    rwa [heq]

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

private theorem distinctOrderVars_subsetSumToOrders (x : SubsetSumInstance) :
    distinctOrderVars (subsetSumToOrders x) = [0] := by
  have h1 : ∀ (q : ℚ) (l : List ℕ),
      distinctOrderVars (⟨q, 1 / 2, [[(0, true)]], []⟩ ::
        l.map fun (a : ℕ) => ⟨-((a : ℚ)), 1 / 2, [[(0, true)]], []⟩) = [0] := by
    intro q l
    set O : List CompoundOrder :=
      ⟨q, 1 / 2, [[(0, true)]], []⟩ ::
        l.map fun (a : ℕ) => ⟨-((a : ℚ)), 1 / 2, [[(0, true)]], []⟩
    have hsub : ∀ v ∈ distinctOrderVars O, v = 0 := by
      intro v hv
      rw [mem_distinctOrderVars, orderVars, List.mem_flatMap] at hv
      obtain ⟨o, ho, hvo⟩ := hv
      simp only [O, List.mem_cons, List.mem_map] at ho
      rcases ho with rfl | ⟨a, _, rfl⟩ <;>
        exact by simpa [CNF.vars] using hvo
    have h0mem : 0 ∈ distinctOrderVars O := by
      rw [mem_distinctOrderVars, orderVars, List.mem_flatMap]
      exact ⟨⟨q, 1 / 2, [[(0, true)]], []⟩, List.mem_cons_self, by simp [CNF.vars]⟩
    have hnodup := nodup_distinctOrderVars O
    cases h : distinctOrderVars O with
    | nil => rw [h] at h0mem; simp at h0mem
    | cons a tl =>
      rw [h] at hsub hnodup
      have ha : a = 0 := hsub a List.mem_cons_self
      subst ha
      cases tl with
      | nil => rfl
      | cons b tl' =>
        have hb : b = 0 := hsub b (List.mem_cons_of_mem _ List.mem_cons_self)
        subst hb
        simp [List.nodup_cons] at hnodup
  unfold subsetSumToOrders
  split_ifs
  · exact h1 1 [1]
  · exact h1 (x.target : ℚ) (x.numbers.filter fun a => decide (0 < a))

private theorem logBoundedEvents_subsetSumToOrders {C c : ℕ} (hCc : 2 ≤ C * 2 ^ c)
    (x : SubsetSumInstance) :
    LogBoundedEvents C c (subsetSumToOrders x) := by
  rw [LogBoundedEvents, distinctOrderVars_subsetSumToOrders]
  have hne : 1 ≤ (subsetSumToOrders x).length := by
    unfold subsetSumToOrders
    split_ifs <;> simp
  have hlen : 1 ≤ (encOrderList (subsetSumToOrders x)).length :=
    hne.trans (length_le_length_encList encCompoundOrder _)
  have hpow : 2 ^ c ≤ ((encOrderList (subsetSumToOrders x)).length + 1) ^ c :=
    Nat.pow_le_pow_left (by omega) c
  calc 2 ^ [0].length = 2 := by simp
    _ ≤ C * 2 ^ c := hCc
    _ ≤ C * ((encOrderList (subsetSumToOrders x)).length + 1) ^ c := Nat.mul_le_mul_left C hpow

private theorem subsetSumToOrders_mem_iff {C c : ℕ} (hCc : 2 ≤ C * 2 ^ c)
    (x : SubsetSumInstance) :
    x ∈ SubsetSum ↔ subsetSumToOrders x ∈ LogBoundedIndivisibleOrderMatching C c := by
  have hlog := logBoundedEvents_subsetSumToOrders hCc x
  simp only [LogBoundedIndivisibleOrderMatching, IndivisibleOrderMatching, Set.mem_ofPred_eq, hlog,
    and_true]
  by_cases ht : x.target = 0
  · simp only [subsetSumToOrders, ht, ↓reduceIte]
    have hx_mem : x ∈ SubsetSum := ⟨0, Multiset.zero_le _, by simp [ht]⟩
    refine iff_of_true hx_mem ⟨fun _ => 1, fun _ => Or.inr rfl, ⟨⟨0, by decide⟩, rfl⟩, fun ω => ?_⟩
    have hsum : auctioneerPayoff
        [⟨1, 1 / 2, [[(0, true)]], []⟩, ⟨-1, 1 / 2, [[(0, true)]], []⟩] (fun _ => 1) ω =
        -(1 : ℝ) * orderPayoff ⟨1, 1 / 2, [[(0, true)]], []⟩ ω +
          -(1 : ℝ) * orderPayoff ⟨-1, 1 / 2, [[(0, true)]], []⟩ ω := by
      change ∑ i : Fin 2, -(1 : ℝ) *
        orderPayoff ([⟨1, 1 / 2, [[(0, true)]], []⟩, ⟨-1, 1 / 2, [[(0, true)]], []⟩])[i] ω = _
      rw [Fin.sum_univ_two]
      rfl
    rw [hsum]
    simp only [orderPayoff, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true, ↓reduceIte]
    cases ω 0 <;> norm_num
  · simp only [subsetSumToOrders, ht, ↓reduceIte]
    set pos := x.numbers.filter fun a => decide (0 < a)
    set O : List CompoundOrder :=
      ⟨(x.target : ℚ), 1 / 2, [[(0, true)]], []⟩ ::
        pos.map fun (a : ℕ) => ⟨-((a : ℚ)), 1 / 2, [[(0, true)]], []⟩
    have hpos_gt : ∀ i : Fin pos.length, 0 < pos[i] := fun i => by
      have hmem := List.getElem_mem i.isLt
      simp only [pos, List.mem_filter, decide_eq_true_eq] at hmem
      exact hmem.2
    have hO_len : O.length = pos.length + 1 := by simp [O]
    have hpay_eval (α : Fin O.length → ℝ) (b : Bool) :
        auctioneerPayoff O α (fun _ => b) =
          (if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
            ((∑ i : Fin pos.length, α ⟨i.val + 1, by omega⟩ * (pos[i] : ℝ)) -
              α ⟨0, by omega⟩ * (x.target : ℝ)) := by
      have hcast_eq : auctioneerPayoff O α (fun _ => b) =
          ∑ i : Fin (pos.length + 1),
            -(α (i.cast hO_len.symm)) * orderPayoff O[(i.cast hO_len.symm)] (fun _ => b) := by
        rw [auctioneerPayoff]
        exact (Equiv.sum_comp (Fin.castOrderIso hO_len.symm).toEquiv _).symm
      rw [hcast_eq, Fin.sum_univ_succ]
      have h0 : orderPayoff O[(0 : Fin (pos.length + 1)).cast hO_len.symm] (fun _ => b) =
          (x.target : ℝ) * ((if b then (1 : ℝ) else 0) - 1 / 2) := by
        simp [O, orderPayoff]
      have hsucc (i : Fin pos.length) :
          orderPayoff O[(i.succ).cast hO_len.symm] (fun _ => b) =
            -((pos[i] : ℝ)) * ((if b then (1 : ℝ) else 0) - 1 / 2) := by
        simp [O, orderPayoff]
      have hcast0 : (0 : Fin (pos.length + 1)).cast hO_len.symm = ⟨0, by omega⟩ := rfl
      rw [h0, hcast0]
      simp_rw [hsucc]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub]
        have htail : ∑ i : Fin pos.length,
            -(α (i.succ.cast hO_len.symm)) * (-(pos[i] : ℝ) * -(1 / 2 : ℝ)) =
            ∑ i : Fin pos.length, -(1 / 2 : ℝ) * (α ⟨i.val + 1, by omega⟩ * (pos[i] : ℝ)) :=
          Finset.sum_congr rfl fun i _ => by simp [Fin.succ]; ring
        rw [htail, ← Finset.mul_sum]
        ring
      · simp only [↓reduceIte]
        have htail : ∑ i : Fin pos.length,
            -(α (i.succ.cast hO_len.symm)) * (-(pos[i] : ℝ) * (1 - 1 / 2 : ℝ)) =
            ∑ i : Fin pos.length, (1 / 2 : ℝ) * (α ⟨i.val + 1, by omega⟩ * (pos[i] : ℝ)) :=
          Finset.sum_congr rfl fun i _ => by simp [Fin.succ]; ring
        rw [htail, ← Finset.mul_sum]
        ring
    constructor
    · rw [mem_SubsetSum_iff_sublist]
      rintro ⟨s, hs_sub, hs_sum⟩
      have hpos_sub : s.filter (fun a => decide (0 < a)) <+ pos := hs_sub.filter _
      have hpos_sum : (s.filter fun a => decide (0 < a)).sum = x.target := by
        rw [← hs_sum]
        clear hs_sub hs_sum hpos_sub
        induction s with
        | nil => simp
        | cons a s ih =>
          by_cases ha : 0 < a
          · simp [ha, ih]
          · have ha0 : a = 0 := by omega
            simp [ha0, ih]
      obtain ⟨w, hw_len, hw_sel⟩ := exists_maskSelect_eq hpos_sub
      let α : Fin O.length → ℝ := fun idx =>
        if h0 : idx.val = 0 then 1
        else if w.getD (idx.val - 1) false then 1 else 0
      refine ⟨α, fun idx => by dsimp only [α]; split_ifs <;> simp,
        ⟨⟨0, by omega⟩, by simp [α]⟩, fun ω => ?_⟩
      have hcongr : auctioneerPayoff O α ω = auctioneerPayoff O α (fun _ => ω 0) :=
        Finset.sum_congr rfl fun i _ => by
          congr 1
          refine orderPayoff_congr fun v hv => ?_
          have hvO : v ∈ distinctOrderVars O :=
            mem_distinctOrderVars.mpr (List.mem_flatMap.mpr ⟨O[i], List.getElem_mem i.isLt, hv⟩)
          have hE : distinctOrderVars O = [0] := by
            simpa [subsetSumToOrders, ht, pos, O] using distinctOrderVars_subsetSumToOrders x
          rw [hE, List.mem_singleton] at hvO
          subst hvO; rfl
      rw [hcongr, hpay_eval α (ω 0)]
      have hsum_eq : ∑ i : Fin pos.length, α ⟨i.val + 1, by omega⟩ * (pos[i] : ℝ) =
          (x.target : ℝ) := by
        have hms : ((maskSelect pos w).sum : ℝ) = (x.target : ℝ) := by
          rw [hw_sel, hpos_sum]
        rw [← hms]
        have hcast : ((maskSelect pos w).sum : ℝ) =
            ((maskSelect pos w).map (Nat.cast : ℕ → ℝ)).sum := by simp
        rw [hcast, sum_maskSelect_map_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [α, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
        split_ifs <;> ring
      have hα0 : α ⟨0, by omega⟩ = 1 := by simp [α]
      rw [hsum_eq, hα0, one_mul, sub_self, mul_zero]
    · rintro ⟨α, h01, ⟨i₀, hi₀⟩, hpay⟩
      have hT := hpay (fun _ => true)
      have hF := hpay (fun _ => false)
      rw [hpay_eval α true] at hT
      rw [hpay_eval α false] at hF
      simp only [↓reduceIte, Bool.false_eq_true] at hT hF
      have heq : ∑ i : Fin pos.length, α ⟨i.val + 1, by omega⟩ * (pos[i] : ℝ) =
          α ⟨0, by omega⟩ * (x.target : ℝ) := by linarith
      have hα0_one : α ⟨0, by omega⟩ = 1 := by
        rcases h01 ⟨0, by omega⟩ with h0 | h1
        · exfalso
          rw [h0, zero_mul] at heq
          have hall0 : ∀ i : Fin pos.length, α ⟨i.val + 1, by omega⟩ = 0 := fun i => by
            rcases h01 ⟨i.val + 1, by omega⟩ with hi | hi
            · exact hi
            · exfalso
              have hle : α ⟨i.val + 1, by omega⟩ * (pos[i] : ℝ) ≤
                  ∑ j : Fin pos.length, α ⟨j.val + 1, by omega⟩ * (pos[j] : ℝ) :=
                Finset.single_le_sum
                  (f := fun j : Fin pos.length => α ⟨j.val + 1, by omega⟩ * (pos[j] : ℝ))
                  (fun j _ => mul_nonneg
                    (by rcases h01 ⟨j.val + 1, by omega⟩ with h | h <;> linarith)
                    (Nat.cast_nonneg _)) (mem_univ i)
              have hposR : (0 : ℝ) < (pos[i] : ℝ) := Nat.cast_pos.mpr (hpos_gt i)
              rw [hi, one_mul] at hle
              linarith
          rcases Nat.eq_zero_or_pos i₀.val with hzero | hpos_i0
          · have : i₀ = ⟨0, by omega⟩ := Fin.ext hzero
            rw [this] at hi₀; linarith
          · have := hall0 ⟨i₀.val - 1, by omega⟩
            have hidx : (⟨i₀.val - 1 + 1, by omega⟩ : Fin O.length) = i₀ :=
              Fin.ext (show i₀.val - 1 + 1 = i₀.val by omega)
            rw [hidx] at this; linarith
        · exact h1
      rw [hα0_one, one_mul] at heq
      rw [mem_SubsetSum_iff_sublist]
      let mask : List Bool := (List.range pos.length).map fun i =>
        if h : i < pos.length then decide (α ⟨i + 1, by omega⟩ = 1) else false
      refine ⟨maskSelect pos mask, (maskSelect_sublist pos mask).trans (List.filter_sublist), ?_⟩
      have hsumR : ((maskSelect pos mask).sum : ℝ) = (x.target : ℝ) := by
        rw [← heq]
        have hcast : ((maskSelect pos mask).sum : ℝ) =
            ((maskSelect pos mask).map (Nat.cast : ℕ → ℝ)).sum := by simp
        rw [hcast, sum_maskSelect_map_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hget : mask.getD i.val false = decide (α ⟨i.val + 1, by omega⟩ = 1) := by
          simp [mask, List.getD_eq_getElem?_getD, i.isLt]
        rw [hget]
        rcases h01 ⟨i.val + 1, by omega⟩ with h | h <;> simp [h]
      exact_mod_cast hsumR

private theorem computableInPolyTime_subsetSumToOrders :
    ComputableInPolyTime subsetSumToOrders encSubsetSum encOrderList := by
  have hzero : ComputableInPolyTime (fun x : SubsetSumInstance => decide (x.target = 0))
      encSubsetSum encBool :=
    (bool_not.comp (binary_pos.comp (encSubsetSum_target_polyTime id'))).of_enc_eq fun x =>
      congrArg encBool (by by_cases h : x.target = 0 <;> simp [h, Nat.pos_iff_ne_zero])
  have hhead : ComputableInPolyTime
      (fun x : SubsetSumInstance => (⟨(x.target : ℚ), 1 / 2, [[(0, true)]], []⟩ : CompoundOrder))
      encSubsetSum encCompoundOrder :=
    encCompoundOrder_mk_polyTime (rat_natCast.comp (encSubsetSum_target_polyTime id'))
      (const (1 / 2 : ℚ)) (const [[(0, true)]]) (const [])
  have hpos : ComputableInPolyTime
      (fun x : SubsetSumInstance => x.numbers.filter fun a => decide (0 < a))
      encSubsetSum (encList encNat) :=
    filterWithInput (encSubsetSum_numbers_polyTime id') (binary_pos.comp (snd _ _))
  have htail : ComputableInPolyTime
      (fun x : SubsetSumInstance =>
        (x.numbers.filter fun a => decide (0 < a)).map fun (a : ℕ) =>
          (⟨-((a : ℚ)), 1 / 2, [[(0, true)]], []⟩ : CompoundOrder))
      encSubsetSum encOrderList := by
    apply mapWithInput hpos
    exact encCompoundOrder_mk_polyTime (rat_neg.comp (rat_natCast.comp (snd _ _)))
      (const (1 / 2 : ℚ)) (const [[(0, true)]]) (const [])
  have helse : ComputableInPolyTime
      (fun x : SubsetSumInstance =>
        ⟨(x.target : ℚ), 1 / 2, [[(0, true)]], []⟩ ::
          (x.numbers.filter fun a => decide (0 < a)).map fun (a : ℕ) =>
            ⟨-((a : ℚ)), 1 / 2, [[(0, true)]], []⟩)
      encSubsetSum encOrderList :=
    (ComputableInPolyTime.cons encCompoundOrder).comp (hhead.prod htail)
  exact (ite' hzero
      (const [⟨1, 1 / 2, [[(0, true)]], []⟩, ⟨-1, 1 / 2, [[(0, true)]], []⟩]) helse).of_enc_eq
    fun x => by simp [subsetSumToOrders]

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
checking that at least one order is accepted and
`0 ≤ scaledAuctioneerPayoff O w₁ (orderAssignment O w₂)`. -/
private def sigmaTwoVerifier (x : List CompoundOrder × List Bool) : Bool :=
  let L := (encOrderList x.1).length
  let w₁ := x.2.take L
  let w₂ := x.2.drop L
  (List.range x.1.length).any (fun i => w₁.getD i false) &&
    decide (0 ≤ scaledAuctioneerPayoff x.1 w₁ (orderAssignment x.1 w₂))

private theorem computableInPolyTime_sigmaTwoVerifier :
    ComputableInPolyTime sigmaTwoVerifier (encPair encOrderList encBits) encBool := by
  have hL : ComputableInPolyTime
      (fun x : List CompoundOrder × List Bool => (encOrderList x.1).length)
      (encPair encOrderList encBits) encUnary :=
    (encoding_length encOrderList).comp (fst _ _)
  have hw₁ : ComputableInPolyTime
      (fun x : List CompoundOrder × List Bool => x.2.take (encOrderList x.1).length)
      (encPair encOrderList encBits) encBits :=
    bitsTakeWithInput (snd _ _) hL
  have hw₂ : ComputableInPolyTime
      (fun x : List CompoundOrder × List Bool => x.2.drop (encOrderList x.1).length)
      (encPair encOrderList encBits) encBits :=
    bitsDropWithInput (snd _ _) hL
  have hdef : sigmaTwoVerifier = fun x =>
      (List.range x.1.length).any (fun i => (x.2.take (encOrderList x.1).length).getD i false) &&
        decide (0 ≤ scaledAuctioneerPayoff x.1 (x.2.take (encOrderList x.1).length)
          (orderAssignment x.1 (x.2.drop (encOrderList x.1).length))) := rfl
  rw [hdef]
  apply bool_and'
  · apply anyWithInput (range.comp ((length_list encCompoundOrder).comp (fst _ _)))
    exact bitsGetDWithInput (hw₁.comp (fst _ _)) (snd _ _) false
  · exact intBin_le' (const 0)
      (computableInPolyTime_scaledAuctioneerPayoff_orderAssignment.comp
        (((fst _ _).prod hw₁).prod hw₂))

/-- **General indivisible compound order matching belongs to `Σ₂ᵖ`**
[PennockSami2007, Theorem 26.7(ii), p. 661]. -/
theorem IndivisibleOrderMatching_mem_SigmaP_two :
    IndivisibleOrderMatching ∈ SigmaP 2 encOrderList := by
  refine ⟨[Polynomial.X, Polynomial.X], sigmaTwoVerifier, rfl,
    computableInPolyTime_sigmaTwoVerifier, fun O => ?_⟩
  set L := (encOrderList O).length
  simp only [IndivisibleOrderMatching, Set.mem_ofPred_eq, List.map_cons, List.map_nil,
    Polynomial.eval_X, alternation_true_cons, alternation_false_cons, alternation_nil,
    List.append_nil]
  have hv (w₁ w₂ : List Bool) (hw₁ : w₁.length = L) :
      sigmaTwoVerifier (O, w₁ ++ w₂) = true ↔
        (List.range O.length).any (fun i => w₁.getD i false) = true ∧
          0 ≤ scaledAuctioneerPayoff O w₁ (orderAssignment O w₂) := by
    have htake : (w₁ ++ w₂).take (encOrderList O).length = w₁ := List.take_left' hw₁
    have hdrop : (w₁ ++ w₂).drop (encOrderList O).length = w₂ := List.drop_left' hw₁
    simp only [sigmaTwoVerifier, htake, hdrop, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨α, h01, ⟨i₀, hi₀⟩, hpay⟩
    obtain ⟨w₁, hw₁_len, hw₁_get⟩ := exists_mask_of_zero_one O α h01
    refine ⟨w₁, hw₁_len, fun w₂ _ => (hv w₁ w₂ hw₁_len).mpr ⟨?_, ?_⟩⟩
    · rw [hasOneAccepted_iff]
      exact ⟨i₀, by rw [hw₁_get i₀, hi₀]⟩
    · rw [scaledAuctioneerPayoff_nonneg_iff, funext hw₁_get]
      exact hpay (orderAssignment O w₂)
  · rintro ⟨w₁, hw₁_len, hall⟩
    have hrep := (hv w₁ (List.replicate L false) hw₁_len).mp
      (hall (List.replicate L false) List.length_replicate)
    refine ⟨fun i => if w₁.getD i.val false then 1 else 0,
      fun i => by dsimp only; split_ifs <;> simp, (hasOneAccepted_iff O w₁).mp hrep.1, fun ω => ?_⟩
    have hvars_le : (orderVars O).length ≤ L := length_orderVars_le O
    let w₂ : List Bool := (orderVars O).map ω ++ List.replicate (L - (orderVars O).length) false
    have hw₂_len : w₂.length = L := by simp [w₂]; omega
    have hpay_w₂ := (scaledAuctioneerPayoff_nonneg_iff O w₁ (orderAssignment O w₂)).mp
      ((hv w₁ w₂ hw₁_len).mp (hall w₂ hw₂_len)).2
    have heq : auctioneerPayoff O (fun i => if w₁.getD i.val false then 1 else 0) ω =
        auctioneerPayoff O (fun i => if w₁.getD i.val false then 1 else 0)
          (orderAssignment O w₂) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      refine orderPayoff_congr fun v hv => ?_
      have hvO : v ∈ orderVars O := List.mem_flatMap.mpr ⟨O[i], List.getElem_mem i.isLt, hv⟩
      have hidx : (orderVars O).idxOf v < (orderVars O).length :=
        List.idxOf_lt_length_iff.mpr hvO
      have hget : orderAssignment O w₂ v = orderAssignment O ((orderVars O).map ω) v := by
        rw [orderAssignment, orderAssignment, List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, show w₂ = (orderVars O).map ω ++ _ from rfl,
          List.getElem?_append_left (by simp [hidx])]
      rw [hget, orderAssignment_vars_map O ω hvO]
    rwa [heq]

/-! #### Base-3 Cook–Levin reduction for `Σ₂ᵖ`-hardness (Theorem 26.7(ii)) -/

/-- Fresh mode-switch variable (`Nat.pair 2 0`), disjoint from all Cook–Levin `Var.index` values
(`Nat.pair 0 _` and `Nat.pair 1 _`). -/
private def modeVar : ℕ := Nat.pair 2 0

/-- Fresh sign-flip variable (`Nat.pair 2 1`), disjoint from all Cook–Levin `Var.index` values. -/
private def signVar : ℕ := Nat.pair 2 1

/-- Base-3 digit uniqueness for digits in `{0, 1, 2}`. -/
private theorem base3_unique {m : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ j < m, a j ≤ 2) (hb : ∀ j < m, b j ≤ 2)
    (heq : ∑ j ∈ range m, a j * 3 ^ j = ∑ j ∈ range m, b j * 3 ^ j) :
    ∀ j < m, a j = b j := by
  induction m generalizing a b with
  | zero => intro j hj; omega
  | succ m ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq
    have hmul : ∀ f : ℕ → ℕ, ∑ k ∈ range m, f (k + 1) * 3 ^ (k + 1) =
        3 * ∑ k ∈ range m, f (k + 1) * 3 ^ k := fun f => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Nat.pow_succ]; ring
    rw [hmul a, hmul b, pow_zero, mul_one, mul_one] at heq
    have ha0 : a 0 ≤ 2 := ha 0 (Nat.zero_lt_succ m)
    have hb0 : b 0 ≤ 2 := hb 0 (Nat.zero_lt_succ m)
    have h0 : a 0 = b 0 := by omega
    have hrest : ∑ k ∈ range m, a (k + 1) * 3 ^ k = ∑ k ∈ range m, b (k + 1) * 3 ^ k := by omega
    have htail := ih (fun k hk => ha (k + 1) (by omega)) (fun k hk => hb (k + 1) (by omega)) hrest
    intro j hj
    cases j with
    | zero => exact h0
    | succ k => exact htail k (by omega)

/-- Geometric series identity `2 * ∑_{j < m} 3 ^ (j + 1) = 3 ^ (m + 1) - 3`. -/
private theorem two_mul_sum_pow_three (m : ℕ) :
    2 * ∑ j ∈ range m, 3 ^ (j + 1) = 3 ^ (m + 1) - 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    have hge : 3 ≤ 3 ^ (m + 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 3 ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) := by rw [Nat.pow_succ]; ring
    omega

/-- Unconditional base-3 order book gadget for `∃ u ∈ {0,1}^m, ∀ ω, (ω|_{x} = u → φ(ω) = false)`
where `x_j = Nat.pair 1 j`, assuming `1 ≤ m` and `modeVar ∉ φ.vars`. All orders have price `1/2`
and empty conditioning formula. -/
private def sigmaTwoOrders (m : ℕ) (φ : CNF ℕ) : List CompoundOrder :=
  let orderM : CompoundOrder :=
    ⟨((3 ^ (m + 1) - 5 : ℕ) : ℚ), 1 / 2, [[(modeVar, false)], [(signVar, true)]], []⟩
  let orderC : CompoundOrder :=
    ⟨2, 1 / 2, [(modeVar, true), (signVar, true)] :: φ.map ((modeVar, false) :: ·), []⟩
  let litOrders : List CompoundOrder :=
    (List.range m).flatMap fun j =>
      [⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
          [[(modeVar, false), (Nat.pair 1 j, false)], [(modeVar, true), (signVar, true)]], []⟩,
       ⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
          [[(modeVar, false), (Nat.pair 1 j, true)], [(modeVar, true), (signVar, true)]], []⟩]
  orderM :: orderC :: litOrders

private theorem eval_orderC_event (φ : CNF ℕ) (ω : ℕ → Bool) :
    CNF.eval ω ([(modeVar, true), (signVar, true)] :: φ.map ((modeVar, false) :: ·)) =
      if ω modeVar then φ.eval ω else ω signVar := by
  have hmap : CNF.eval ω (φ.map ((modeVar, false) :: ·)) =
      if ω modeVar then φ.eval ω else true := by
    induction φ with
    | nil => simp
    | cons cl φ ih =>
      rw [List.map_cons, CNF.eval_cons, CNF.eval_cons, Clause.eval_cons, Literal.eval_mk, ih]
      cases ω modeVar <;> simp
  rw [CNF.eval_cons, hmap, Clause.eval_cons, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Literal.eval_mk]
  cases ω modeVar <;> simp

private theorem sigmaTwoOrders_length (m : ℕ) (φ : CNF ℕ) :
    (sigmaTwoOrders m φ).length = 2 + 2 * m := by
  simp [sigmaTwoOrders, List.length_flatMap]
  omega

private theorem sigmaTwoOrders_getElem (m : ℕ) (φ : CNF ℕ) :
    (∀ h0 : 0 < (sigmaTwoOrders m φ).length,
      (sigmaTwoOrders m φ)[0]'h0 =
        ⟨((3 ^ (m + 1) - 5 : ℕ) : ℚ), 1 / 2, [[(modeVar, false)], [(signVar, true)]], []⟩) ∧
    (∀ h1 : 1 < (sigmaTwoOrders m φ).length,
      (sigmaTwoOrders m φ)[1]'h1 =
        ⟨2, 1 / 2, [(modeVar, true), (signVar, true)] :: φ.map ((modeVar, false) :: ·), []⟩) ∧
    (∀ j (_ : j < m) (hT : 2 + 2 * j < (sigmaTwoOrders m φ).length),
      (sigmaTwoOrders m φ)[2 + 2 * j]'hT =
        ⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
          [[(modeVar, false), (Nat.pair 1 j, false)], [(modeVar, true), (signVar, true)]], []⟩) ∧
    (∀ j (_ : j < m) (hF : 2 + 2 * j + 1 < (sigmaTwoOrders m φ).length),
      (sigmaTwoOrders m φ)[2 + 2 * j + 1]'hF =
        ⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
          [[(modeVar, false), (Nat.pair 1 j, true)], [(modeVar, true), (signVar, true)]], []⟩) := by
  have hflat : ∀ (k : ℕ) (j : ℕ) (hj : j < k),
      let L : List CompoundOrder := (List.range k).flatMap fun j =>
        [⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
            [[(modeVar, false), (Nat.pair 1 j, false)], [(modeVar, true), (signVar, true)]], []⟩,
         ⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
            [[(modeVar, false), (Nat.pair 1 j, true)], [(modeVar, true), (signVar, true)]], []⟩]
      L[2 * j]? = some ⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
          [[(modeVar, false), (Nat.pair 1 j, false)], [(modeVar, true), (signVar, true)]], []⟩ ∧
      L[2 * j + 1]? = some ⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
          [[(modeVar, false), (Nat.pair 1 j, true)], [(modeVar, true), (signVar, true)]], []⟩ := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      dsimp only
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      set pref := (List.range k).flatMap fun j =>
        [(⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
            [[(modeVar, false), (Nat.pair 1 j, false)], [(modeVar, true), (signVar, true)]], []⟩ :
            CompoundOrder),
         ⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
            [[(modeVar, false), (Nat.pair 1 j, true)], [(modeVar, true), (signVar, true)]], []⟩]
      have hpref_len : pref.length = 2 * k := by simp [pref, List.length_flatMap]; omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        exact ih j hjk
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hpref_len]
        simp [show 2 * j + 1 - 2 * j = 1 by omega]
  let litList : List CompoundOrder := (List.range m).flatMap fun j =>
    [⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
        [[(modeVar, false), (Nat.pair 1 j, false)], [(modeVar, true), (signVar, true)]], []⟩,
     ⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
        [[(modeVar, false), (Nat.pair 1 j, true)], [(modeVar, true), (signVar, true)]], []⟩]
  refine ⟨fun _ => rfl, fun _ => rfl, fun j hj hT => ?_, fun j hj hF => ?_⟩
  · have h1 := (hflat m j hj).1
    have h2 : (sigmaTwoOrders m φ)[2 + 2 * j]? = some ((sigmaTwoOrders m φ)[2 + 2 * j]'hT) :=
      List.getElem?_eq_getElem hT
    have hidx : (sigmaTwoOrders m φ)[2 + 2 * j]? = litList[2 * j]? := by
      simp only [sigmaTwoOrders, litList, show 2 + 2 * j = (2 * j + 1) + 1 by omega,
        List.getElem?_cons_succ]
    exact Option.some.inj (h2.symm.trans (hidx.trans h1))
  · have h1 := (hflat m j hj).2
    have h2 : (sigmaTwoOrders m φ)[2 + 2 * j + 1]? =
        some ((sigmaTwoOrders m φ)[2 + 2 * j + 1]'hF) := List.getElem?_eq_getElem hF
    have hidx : (sigmaTwoOrders m φ)[2 + 2 * j + 1]? = litList[2 * j + 1]? := by
      simp only [sigmaTwoOrders, litList, show 2 + 2 * j + 1 = ((2 * j + 1) + 1) + 1 by omega,
        List.getElem?_cons_succ]
    exact Option.some.inj (h2.symm.trans (hidx.trans h1))

private theorem sum_fin_two_add_two_mul {m : ℕ} (f : Fin (2 + 2 * m) → ℝ) :
    ∑ i : Fin (2 + 2 * m), f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
        ∑ j : Fin m, (f ⟨2 + 2 * j.val, by omega⟩ + f ⟨2 + 2 * j.val + 1, by omega⟩) := by
  induction m with
  | zero =>
    simp [Fin.sum_univ_two]
  | succ m ih =>
    have hsplit : ∑ i : Fin (2 + 2 * (m + 1)), f i =
        (∑ i : Fin (2 + 2 * m), f ⟨i.val, by omega⟩) +
          f ⟨2 + 2 * m, by omega⟩ + f ⟨2 + 2 * m + 1, by omega⟩ := by
      let e : Fin (2 + 2 * m + 1 + 1) ≃ Fin (2 + 2 * (m + 1)) :=
        (Fin.castOrderIso (by omega)).toEquiv
      rw [← Equiv.sum_comp e f, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    rw [hsplit, ih (fun i => f ⟨i.val, by omega⟩), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

private theorem sigmaTwoOrders_S_eq {m : ℕ} (hm : 1 ≤ m) :
    ((3 ^ (m + 1) - 5 : ℕ) : ℝ) / 2 = (∑ j : Fin m, (3 ^ (j.val + 1) : ℝ)) - 1 := by
  have hgeo := two_mul_sum_pow_three m
  have h3 : 5 ≤ 3 ^ (m + 1) := by
    calc 5 ≤ 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hS_cast : (∑ j : Fin m, (3 ^ (j.val + 1) : ℝ)) =
      ((∑ j ∈ range m, 3 ^ (j + 1) : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (3 : ℝ) ^ (j + 1))]
    push_cast
    rfl
  have hgeoR : (2 : ℝ) * (∑ j : Fin m, (3 ^ (j.val + 1) : ℝ)) = (3 ^ (m + 1) : ℝ) - 3 := by
    rw [hS_cast]
    have h3' : 3 ≤ 3 ^ (m + 1) := by omega
    have : ((2 * ∑ j ∈ range m, 3 ^ (j + 1) : ℕ) : ℝ) = ((3 ^ (m + 1) - 3 : ℕ) : ℝ) := by
      exact_mod_cast hgeo
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h3'] at this
    simpa using this
  rw [Nat.cast_sub h3]
  push_cast
  linarith

private theorem sigmaTwoOrders_payoff_decomp (m : ℕ) (φ : CNF ℕ)
    (α : Fin (sigmaTwoOrders m φ).length → ℝ) (ω : ℕ → Bool) :
    let hlen := sigmaTwoOrders_length m φ
    auctioneerPayoff (sigmaTwoOrders m φ) α ω =
      -(α ⟨0, by omega⟩) * orderPayoff ((sigmaTwoOrders m φ)[0]'(by omega)) ω +
        -(α ⟨1, by omega⟩) * orderPayoff ((sigmaTwoOrders m φ)[1]'(by omega)) ω +
        ∑ j : Fin m,
          (-(α ⟨2 + 2 * j.val, by omega⟩) *
              orderPayoff ((sigmaTwoOrders m φ)[2 + 2 * j.val]'(by omega)) ω +
            -(α ⟨2 + 2 * j.val + 1, by omega⟩) *
              orderPayoff ((sigmaTwoOrders m φ)[2 + 2 * j.val + 1]'(by omega)) ω) := by
  intro hlen
  have hsum : auctioneerPayoff (sigmaTwoOrders m φ) α ω =
      ∑ i : Fin (2 + 2 * m),
        -(α (i.cast hlen.symm)) * orderPayoff (sigmaTwoOrders m φ)[(i.cast hlen.symm)] ω := by
    rw [auctioneerPayoff]
    exact (Equiv.sum_comp (Fin.castOrderIso hlen.symm).toEquiv _).symm
  rw [hsum, sum_fin_two_add_two_mul]
  simp only [Fin.cast_mk, Fin.getElem_fin]

private theorem sigmaTwoOrders_payoff_modeFalse {m : ℕ} (hm : 1 ≤ m) (φ : CNF ℕ)
    (α : Fin (sigmaTwoOrders m φ).length → ℝ) (ω : ℕ → Bool) (hg : ω modeVar = false) :
    let hlen := sigmaTwoOrders_length m φ
    let S : ℝ := ∑ j : Fin m, (3 ^ (j.val + 1) : ℝ)
    auctioneerPayoff (sigmaTwoOrders m φ) α ω =
      (if ω signVar then (1 : ℝ) else -1) *
        ((∑ j : Fin m, (α ⟨2 + 2 * j.val, by omega⟩ + α ⟨2 + 2 * j.val + 1, by omega⟩) *
            (3 ^ (j.val + 1) : ℝ)) -
          α ⟨0, by omega⟩ * (S - 1) - α ⟨1, by omega⟩) := by
  intro hlen S
  have hS_eq : ((3 ^ (m + 1) - 5 : ℕ) : ℝ) / 2 = S - 1 := sigmaTwoOrders_S_eq hm
  have hget := sigmaTwoOrders_getElem m φ
  rw [sigmaTwoOrders_payoff_decomp]
  have hM : -(α ⟨0, by omega⟩) * orderPayoff ((sigmaTwoOrders m φ)[0]'(by omega)) ω =
      -(if ω signVar then (1 : ℝ) else -1) * (α ⟨0, by omega⟩ * (S - 1)) := by
    rw [hget.1 (by omega)]
    have hev : CNF.eval ω [[(modeVar, false)], [(signVar, true)]] = ω signVar := by
      simp [hg]
    simp only [orderPayoff, CNF.eval_nil, ↓reduceIte, hev, Rat.cast_natCast, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat]
    rw [← hS_eq]
    cases ω signVar <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
  have hC : -(α ⟨1, by omega⟩) * orderPayoff ((sigmaTwoOrders m φ)[1]'(by omega)) ω =
      -(if ω signVar then (1 : ℝ) else -1) * α ⟨1, by omega⟩ := by
    rw [hget.2.1 (by omega)]
    simp only [orderPayoff, CNF.eval_nil, ↓reduceIte, eval_orderC_event, hg, Bool.false_eq_true,
      Rat.cast_ofNat, Rat.cast_div, Rat.cast_one]
    cases ω signVar <;> (simp only [↓reduceIte, Bool.false_eq_true]; ring)
  have hTF (j : Fin m) :
      -(α ⟨2 + 2 * j.val, by omega⟩) *
          orderPayoff ((sigmaTwoOrders m φ)[2 + 2 * j.val]'(by omega)) ω +
        -(α ⟨2 + 2 * j.val + 1, by omega⟩) *
          orderPayoff ((sigmaTwoOrders m φ)[2 + 2 * j.val + 1]'(by omega)) ω =
        (if ω signVar then (1 : ℝ) else -1) *
          ((α ⟨2 + 2 * j.val, by omega⟩ + α ⟨2 + 2 * j.val + 1, by omega⟩) *
            (3 ^ (j.val + 1) : ℝ)) := by
    rw [hget.2.2.1 j.val j.isLt (by omega), hget.2.2.2 j.val j.isLt (by omega)]
    have hevT : CNF.eval ω [[(modeVar, false), (Nat.pair 1 j.val, false)],
        [(modeVar, true), (signVar, true)]] = ω signVar := by
      simp [hg]
    have hevF : CNF.eval ω [[(modeVar, false), (Nat.pair 1 j.val, true)],
        [(modeVar, true), (signVar, true)]] = ω signVar := by
      simp [hg]
    simp only [orderPayoff, CNF.eval_nil, ↓reduceIte, hevT, hevF, Rat.cast_neg,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Rat.cast_div, Rat.cast_one]
    cases ω signVar <;> (simp only [↓reduceIte, Bool.false_eq_true]; push_cast; ring)
  rw [hM, hC]
  simp_rw [hTF]
  rw [← Finset.mul_sum]
  ring

private theorem sigmaTwoOrders_payoff_modeTrue {m : ℕ} (hm : 1 ≤ m) (φ : CNF ℕ)
    (α : Fin (sigmaTwoOrders m φ).length → ℝ) (ω : ℕ → Bool) (hg : ω modeVar = true)
    (hM1 : α ⟨0, by rw [sigmaTwoOrders_length]; omega⟩ = 1)
    (hC1 : α ⟨1, by rw [sigmaTwoOrders_length]; omega⟩ = 1)
    (u : Fin m → Bool)
    (hT_eq : ∀ j : Fin m, α ⟨2 + 2 * j.val, by rw [sigmaTwoOrders_length]; omega⟩ =
      if u j then 1 else 0)
    (hF_eq : ∀ j : Fin m, α ⟨2 + 2 * j.val + 1, by rw [sigmaTwoOrders_length]; omega⟩ =
      if u j then 0 else 1) :
    auctioneerPayoff (sigmaTwoOrders m φ) α ω =
      (2 * ∑ j : Fin m, if ω (Nat.pair 1 j.val) ≠ u j then (3 ^ (j.val + 1) : ℝ) else 0) +
        (if φ.eval ω then (-2 : ℝ) else 0) := by
  have hlen := sigmaTwoOrders_length m φ
  set S : ℝ := ∑ j : Fin m, (3 ^ (j.val + 1) : ℝ)
  have hS_eq : ((3 ^ (m + 1) - 5 : ℕ) : ℝ) / 2 = S - 1 := sigmaTwoOrders_S_eq hm
  have hget := sigmaTwoOrders_getElem m φ
  rw [sigmaTwoOrders_payoff_decomp]
  have hM : -(α ⟨0, by omega⟩) * orderPayoff ((sigmaTwoOrders m φ)[0]'(by omega)) ω = S - 1 := by
    rw [hM1, hget.1 (by omega)]
    have hev : CNF.eval ω [[(modeVar, false)], [(signVar, true)]] = false := by
      simp [hg]
    simp only [orderPayoff, CNF.eval_nil, ↓reduceIte, hev, Bool.false_eq_true, Rat.cast_natCast,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    linarith [hS_eq]
  have hC : -(α ⟨1, by omega⟩) * orderPayoff ((sigmaTwoOrders m φ)[1]'(by omega)) ω =
      if φ.eval ω then (-1 : ℝ) else 1 := by
    rw [hC1, hget.2.1 (by omega)]
    simp only [orderPayoff, CNF.eval_nil, ↓reduceIte, eval_orderC_event, hg,
      Rat.cast_ofNat, Rat.cast_div, Rat.cast_one]
    cases φ.eval ω <;> (simp only [↓reduceIte, Bool.false_eq_true]; norm_num)
  have hTF (j : Fin m) :
      -(α ⟨2 + 2 * j.val, by omega⟩) *
          orderPayoff ((sigmaTwoOrders m φ)[2 + 2 * j.val]'(by omega)) ω +
        -(α ⟨2 + 2 * j.val + 1, by omega⟩) *
          orderPayoff ((sigmaTwoOrders m φ)[2 + 2 * j.val + 1]'(by omega)) ω =
        -(3 ^ (j.val + 1) : ℝ) +
          2 * (if ω (Nat.pair 1 j.val) ≠ u j then (3 ^ (j.val + 1) : ℝ) else 0) := by
    rw [hT_eq j, hF_eq j, hget.2.2.1 j.val j.isLt (by omega), hget.2.2.2 j.val j.isLt (by omega)]
    have hevT : CNF.eval ω [[(modeVar, false), (Nat.pair 1 j.val, false)],
        [(modeVar, true), (signVar, true)]] = !(ω (Nat.pair 1 j.val)) := by
      simp [hg]
    have hevF : CNF.eval ω [[(modeVar, false), (Nat.pair 1 j.val, true)],
        [(modeVar, true), (signVar, true)]] = ω (Nat.pair 1 j.val) := by
      simp [hg]
    simp only [orderPayoff, CNF.eval_nil, ↓reduceIte, hevT, hevF, Rat.cast_neg,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Rat.cast_div, Rat.cast_one]
    cases u j <;> cases ω (Nat.pair 1 j.val) <;>
      (simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, ne_eq,
        not_true_eq_false, not_false_eq_true, Bool.true_eq_false]; push_cast; ring)
  rw [hM, hC]
  simp_rw [hTF]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  change (S - 1) + (if φ.eval ω then (-1 : ℝ) else 1) +
      (-S + 2 * ∑ j : Fin m, if ω (Nat.pair 1 j.val) ≠ u j then (3 ^ (j.val + 1) : ℝ) else 0) = _
  cases φ.eval ω <;> (simp only [↓reduceIte, Bool.false_eq_true]; ring)

private theorem sigmaTwoOrders_mem_iff {m : ℕ} (hm : 1 ≤ m) {φ : CNF ℕ}
    (hg_fresh : modeVar ∉ φ.vars) :
    sigmaTwoOrders m φ ∈ IndivisibleOrderMatching ↔
      ∃ u : List Bool, u.length = m ∧
        ∀ ω : ℕ → Bool, (∀ j < m, ω (Nat.pair 1 j) = u.getD j false) → φ.eval ω = false := by
  have hlen := sigmaTwoOrders_length m φ
  rw [IndivisibleOrderMatching, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, h01, ⟨i₀, hi₀⟩, hpay⟩
    -- Mode A (`ω modeVar = false`, `ω signVar = true` and `false`) forces the base-3 equation.
    have hModeT := hpay (fun v => decide (v = signVar))
    have hModeF := hpay (fun _ => false)
    have hne_ms : modeVar ≠ signVar := by
      simp only [modeVar, signVar, ne_eq, Nat.pair_eq_pair]
      omega
    rw [sigmaTwoOrders_payoff_modeFalse hm φ α _ (by simp [hne_ms])] at hModeT
    rw [sigmaTwoOrders_payoff_modeFalse hm φ α _ rfl] at hModeF
    simp only [decide_true, ↓reduceIte, Bool.false_eq_true] at hModeT hModeF
    set S : ℝ := ∑ j : Fin m, (3 ^ (j.val + 1) : ℝ)
    have heqR : (∑ j : Fin m, (α ⟨2 + 2 * j.val, by omega⟩ + α ⟨2 + 2 * j.val + 1, by omega⟩) *
          (3 ^ (j.val + 1) : ℝ)) = α ⟨0, by omega⟩ * (S - 1) + α ⟨1, by omega⟩ := by linarith
    -- Convert to natural numbers via `0/1` indicators.
    let aM : ℕ := if α ⟨0, by omega⟩ = 1 then 1 else 0
    let aC : ℕ := if α ⟨1, by omega⟩ = 1 then 1 else 0
    let aT : ℕ → ℕ := fun j => if h : j < m then if α ⟨2 + 2 * j, by omega⟩ = 1 then 1 else 0 else 0
    let aF : ℕ → ℕ := fun j =>
      if h : j < m then if α ⟨2 + 2 * j + 1, by omega⟩ = 1 then 1 else 0 else 0
    have hαM_cast : α ⟨0, by omega⟩ = (aM : ℝ) := by
      rcases h01 ⟨0, by omega⟩ with h | h <;> simp [aM, h]
    have hαC_cast : α ⟨1, by omega⟩ = (aC : ℝ) := by
      rcases h01 ⟨1, by omega⟩ with h | h <;> simp [aC, h]
    have hαT_cast (j : Fin m) : α ⟨2 + 2 * j.val, by omega⟩ = (aT j.val : ℝ) := by
      rcases h01 ⟨2 + 2 * j.val, by omega⟩ with h | h <;> simp [aT, j.isLt, h]
    have hαF_cast (j : Fin m) : α ⟨2 + 2 * j.val + 1, by omega⟩ = (aF j.val : ℝ) := by
      rcases h01 ⟨2 + 2 * j.val + 1, by omega⟩ with h | h <;> simp [aF, j.isLt, h]
    have heqN : aM + ∑ j ∈ range m, (aT j + aF j) * 3 ^ (j + 1) =
        aC + aM * ∑ j ∈ range m, 3 ^ (j + 1) := by
      have hR : ((aM + ∑ j ∈ range m, (aT j + aF j) * 3 ^ (j + 1) : ℕ) : ℝ) =
          ((aC + aM * ∑ j ∈ range m, 3 ^ (j + 1) : ℕ) : ℝ) := by
        push_cast
        have hLHS : ∑ j ∈ range m, ((aT j : ℝ) + (aF j : ℝ)) * (3 : ℝ) ^ (j + 1) =
            ∑ j : Fin m, (α ⟨2 + 2 * j.val, by omega⟩ + α ⟨2 + 2 * j.val + 1, by omega⟩) *
              (3 ^ (j.val + 1) : ℝ) := by
          rw [← Fin.sum_univ_eq_sum_range (fun j => ((aT j : ℝ) + (aF j : ℝ)) * (3 : ℝ) ^ (j + 1))]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hαT_cast j, hαF_cast j]
        have hS_eq' : ∑ j ∈ range m, (3 : ℝ) ^ (j + 1) = S :=
          (Fin.sum_univ_eq_sum_range (fun j => (3 : ℝ) ^ (j + 1)) m).symm
        rw [hLHS, hS_eq', ← hαM_cast, ← hαC_cast]
        linarith
      exact_mod_cast hR
    have haM_le : aM ≤ 1 := by dsimp [aM]; split_ifs <;> omega
    have haC_le : aC ≤ 1 := by dsimp [aC]; split_ifs <;> omega
    have hdiv3 : ∀ f : ℕ → ℕ, ∑ j ∈ range m, f j * 3 ^ (j + 1) =
        3 * ∑ j ∈ range m, f j * 3 ^ j := fun f => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.pow_succ]; ring
    have hS3 : ∑ j ∈ range m, 3 ^ (j + 1) = 3 * ∑ j ∈ range m, 3 ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.pow_succ]; ring
    rw [hdiv3, hS3] at heqN
    have hmul3 : aM * (3 * ∑ j ∈ range m, 3 ^ j) = 3 * (aM * ∑ j ∈ range m, 3 ^ j) := by ring
    rw [hmul3] at heqN
    have haMC : aM = aC := by omega
    have hsum_eqN : ∑ j ∈ range m, (aT j + aF j) * 3 ^ j = ∑ j ∈ range m, aM * 3 ^ j := by
      rw [← Finset.mul_sum]; omega
    have hdigits : ∀ j < m, aT j + aF j = aM :=
      base3_unique
        (fun j hj => by dsimp [aT, aF]; split_ifs <;> omega)
        (fun _ _ => by omega)
        hsum_eqN
    -- Cannot have `aM = 0`, because at least one order `i₀` is accepted.
    have haM_one : aM = 1 := by
      by_contra hne
      have haM0 : aM = 0 := by omega
      have haC0 : aC = 0 := by omega
      have hα0 : ∀ i : Fin (sigmaTwoOrders m φ).length, α i = 0 := fun i => by
        rcases lt_or_ge i.val 2 with hlt | hge
        · have : i.val = 0 ∨ i.val = 1 := by omega
          rcases this with h0 | h1
          · have : i = ⟨0, by omega⟩ := Fin.ext h0
            rw [this, hαM_cast, haM0]; simp
          · have : i = ⟨1, by omega⟩ := Fin.ext h1
            rw [this, hαC_cast, haC0]; simp
        · set j := (i.val - 2) / 2
          have hj : j < m := by omega
          have hdj : aT j + aF j = 0 := by rw [hdigits j hj, haM0]
          rcases Nat.even_or_odd (i.val - 2) with ⟨k, hk⟩ | ⟨k, hk⟩
          · have hi_val : i.val = 2 + 2 * j := by omega
            have hi_eq : i = ⟨2 + 2 * j, by omega⟩ := Fin.ext hi_val
            rw [hi_eq, hαT_cast ⟨j, hj⟩]
            have : aT j = 0 := by omega
            simp [this]
          · have hi_val : i.val = 2 + 2 * j + 1 := by omega
            have hi_eq : i = ⟨2 + 2 * j + 1, by omega⟩ := Fin.ext hi_val
            rw [hi_eq, hαF_cast ⟨j, hj⟩]
            have : aF j = 0 := by omega
            simp [this]
      linarith [hα0 i₀]
    have haC_one : aC = 1 := by omega
    have hM1 : α ⟨0, by omega⟩ = 1 := by rw [hαM_cast, haM_one]; simp
    have hC1 : α ⟨1, by omega⟩ = 1 := by rw [hαC_cast, haC_one]; simp
    let uFn : Fin m → Bool := fun j => decide (aT j.val = 1)
    have hT_eq (j : Fin m) : α ⟨2 + 2 * j.val, by omega⟩ = if uFn j then 1 else 0 := by
      rw [hαT_cast j]
      have hle : aT j.val ≤ 1 := by dsimp [aT]; split_ifs <;> omega
      dsimp only [uFn]
      by_cases h1 : aT j.val = 1
      · simp [h1]
      · have h0 : aT j.val = 0 := by omega
        simp [h0]
    have hF_eq (j : Fin m) : α ⟨2 + 2 * j.val + 1, by omega⟩ = if uFn j then 0 else 1 := by
      rw [hαF_cast j]
      have hsum1 : aT j.val + aF j.val = 1 := by rw [hdigits j.val j.isLt, haM_one]
      have hle : aT j.val ≤ 1 := by dsimp [aT]; split_ifs <;> omega
      dsimp only [uFn]
      by_cases h1 : aT j.val = 1
      · have h0 : aF j.val = 0 := by omega
        simp [h1, h0]
      · have h0 : aT j.val = 0 := by omega
        have hF1 : aF j.val = 1 := by omega
        simp [h1, hF1]
    refine ⟨List.ofFn uFn, List.length_ofFn, fun ω hω => ?_⟩
    -- Test `ω' = Function.update ω modeVar true` in Mode B.
    let ω' : ℕ → Bool := Function.update ω modeVar true
    have hModeB := hpay ω'
    rw [sigmaTwoOrders_payoff_modeTrue hm φ α ω' (by simp [ω']) hM1 hC1 uFn hT_eq hF_eq] at hModeB
    have hdis_zero :
        ∑ j : Fin m, (if ω' (Nat.pair 1 j.val) ≠ uFn j then (3 ^ (j.val + 1) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne_g : Nat.pair 1 j.val ≠ modeVar := by
        simp only [modeVar, ne_eq, Nat.pair_eq_pair]; omega
      have hval : ω' (Nat.pair 1 j.val) = uFn j := by
        simp only [ω', Function.update_of_ne hne_g]
        have hj := hω j.val j.isLt
        simpa [List.getD_eq_getElem?_getD, j.isLt] using hj
      simp [hval]
    have hφ_eq : φ.eval ω' = φ.eval ω :=
      CNF.eval_congr fun v hv => by
        have hne : v ≠ modeVar := fun h => hg_fresh (h ▸ hv)
        simp [ω', Function.update_of_ne hne]
    rw [hdis_zero, hφ_eq] at hModeB
    cases h : φ.eval ω
    · rfl
    · simp [h] at hModeB; linarith
  · rintro ⟨u, hu_len, hall⟩
    let uFn : Fin m → Bool := fun j => u.getD j.val false
    let α : Fin (sigmaTwoOrders m φ).length → ℝ := fun i =>
      if i.val = 0 then 1
      else if i.val = 1 then 1
      else if (i.val - 2) % 2 = 0 then
        if h : (i.val - 2) / 2 < m then if uFn ⟨(i.val - 2) / 2, h⟩ then 1 else 0 else 0
      else
        if h : (i.val - 2) / 2 < m then if uFn ⟨(i.val - 2) / 2, h⟩ then 0 else 1 else 0
    have hM1 : α ⟨0, by omega⟩ = 1 := by simp [α]
    have hC1 : α ⟨1, by omega⟩ = 1 := by simp [α]
    have hT_eq (j : Fin m) : α ⟨2 + 2 * j.val, by omega⟩ = if uFn j then 1 else 0 := by
      dsimp only [α]
      have h0 : ¬(2 + 2 * j.val = 0) := by omega
      have h1 : ¬(2 + 2 * j.val = 1) := by omega
      have h2 : (2 + 2 * j.val - 2) % 2 = 0 := by omega
      have h3 : (2 + 2 * j.val - 2) / 2 < m := by omega
      simp only [h0, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      have hdiv : (⟨(2 + 2 * j.val - 2) / 2, h3⟩ : Fin m) = j :=
        Fin.ext (show (2 + 2 * j.val - 2) / 2 = j.val by omega)
      rw [hdiv]
    have hF_eq (j : Fin m) : α ⟨2 + 2 * j.val + 1, by omega⟩ = if uFn j then 0 else 1 := by
      dsimp only [α]
      have h0 : ¬(2 + 2 * j.val + 1 = 0) := by omega
      have h1 : ¬(2 + 2 * j.val + 1 = 1) := by omega
      have h2 : ¬((2 + 2 * j.val + 1 - 2) % 2 = 0) := by omega
      have h3 : (2 + 2 * j.val + 1 - 2) / 2 < m := by omega
      simp only [h0, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      have hdiv : (⟨(2 + 2 * j.val + 1 - 2) / 2, h3⟩ : Fin m) = j :=
        Fin.ext (show (2 + 2 * j.val + 1 - 2) / 2 = j.val by omega)
      rw [hdiv]
    refine ⟨α, fun i => by dsimp only [α]; split_ifs <;> simp, ⟨⟨0, by omega⟩, hM1⟩, fun ω => ?_⟩
    cases hg : ω modeVar
    · rw [sigmaTwoOrders_payoff_modeFalse hm φ α ω hg, hM1, hC1]
      have hpair (j : Fin m) :
          (α ⟨2 + 2 * j.val, by omega⟩ + α ⟨2 + 2 * j.val + 1, by omega⟩) *
            (3 ^ (j.val + 1) : ℝ) = (3 ^ (j.val + 1) : ℝ) := by
        rw [hT_eq j, hF_eq j]
        cases uFn j <;> simp
      simp_rw [hpair]
      ring_nf; norm_num
    · rw [sigmaTwoOrders_payoff_modeTrue hm φ α ω hg hM1 hC1 uFn hT_eq hF_eq]
      by_cases hagree : ∀ j : Fin m, ω (Nat.pair 1 j.val) = uFn j
      · have hφ0 : φ.eval ω = false := hall ω fun j hj => hagree ⟨j, hj⟩
        have h0 : ∑ j : Fin m,
            (if ω (Nat.pair 1 j.val) ≠ uFn j then (3 ^ (j.val + 1) : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hagree j]
        rw [h0, hφ0]; norm_num
      · push Not at hagree
        obtain ⟨j₀, hj₀⟩ := hagree
        have hge3 : (3 : ℝ) ≤
            ∑ j : Fin m, if ω (Nat.pair 1 j.val) ≠ uFn j then (3 ^ (j.val + 1) : ℝ) else 0 := by
          have hle := Finset.single_le_sum
            (f := fun j : Fin m =>
              if ω (Nat.pair 1 j.val) ≠ uFn j then (3 ^ (j.val + 1) : ℝ) else 0)
            (fun j _ => by split_ifs <;> positivity) (mem_univ j₀)
          simp only [hj₀, ne_eq, not_false_eq_true, ↓reduceIte] at hle
          have h3pow : (3 : ℝ) ≤ (3 ^ (j₀.val + 1) : ℝ) := by
            have : 3 ≤ 3 ^ (j₀.val + 1) := by
              calc 3 = 3 ^ 1 := by norm_num
                _ ≤ 3 ^ (j₀.val + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            exact_mod_cast this
          linarith
        cases φ.eval ω <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

private theorem computableInPolyTime_sigmaTwoOrders :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ => sigmaTwoOrders p.1 p.2)
      (encPair encUnary encCNF) encOrderList := by
  have hM : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ =>
        (⟨((3 ^ (p.1 + 1) - 5 : ℕ) : ℚ), 1 / 2, [[(modeVar, false)], [(signVar, true)]], []⟩ :
          CompoundOrder))
      (encPair encUnary encCNF) encCompoundOrder := by
    have hpow : ComputableInPolyTime (fun p : ℕ × CNF ℕ => 3 ^ (p.1 + 1))
        (encPair encUnary encCNF) encNat :=
      binary_pow' (const 3) (unary_add.comp ((fst _ _).prod (const 1)))
    have hq : ComputableInPolyTime (fun p : ℕ × CNF ℕ => ((3 ^ (p.1 + 1) - 5 : ℕ) : ℚ))
        (encPair encUnary encCNF) encRat :=
      rat_natCast.comp (binary_sub' hpow (const 5))
    exact encCompoundOrder_mk_polyTime hq (const (1 / 2 : ℚ))
      (const [[(modeVar, false)], [(signVar, true)]]) (const [])
  have hC : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ =>
        (⟨2, 1 / 2, [(modeVar, true), (signVar, true)] :: p.2.map ((modeVar, false) :: ·), []⟩ :
          CompoundOrder))
      (encPair encUnary encCNF) encCompoundOrder := by
    have hmap : ComputableInPolyTime
        (fun p : ℕ × CNF ℕ => p.2.map ((modeVar, false) :: ·))
        (encPair encUnary encCNF) encCNF := by
      apply mapWithInput (snd _ _)
      exact (ComputableInPolyTime.cons (encPair encNat encBool)).comp
        ((const (modeVar, false)).prod (snd _ _))
    have hev : ComputableInPolyTime
        (fun p : ℕ × CNF ℕ => [(modeVar, true), (signVar, true)] :: p.2.map ((modeVar, false) :: ·))
        (encPair encUnary encCNF) encCNF :=
      (ComputableInPolyTime.cons (encClause encNat)).comp
        ((const [(modeVar, true), (signVar, true)]).prod hmap)
    exact encCompoundOrder_mk_polyTime (const (2 : ℚ)) (const (1 / 2 : ℚ)) hev (const [])
  have hlit : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ =>
        (List.range p.1).flatMap fun j =>
          [(⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
              [[(modeVar, false), (Nat.pair 1 j, false)], [(modeVar, true), (signVar, true)]], []⟩ :
              CompoundOrder),
           ⟨-((2 * 3 ^ (j + 1) : ℕ) : ℚ), 1 / 2,
              [[(modeVar, false), (Nat.pair 1 j, true)], [(modeVar, true), (signVar, true)]], []⟩])
      (encPair encUnary encCNF) encOrderList := by
    apply flatMapWithInput (range.comp (fst _ _))
    have hqty : ComputableInPolyTime
        (fun q : (ℕ × CNF ℕ) × ℕ => -((2 * 3 ^ (q.2 + 1) : ℕ) : ℚ))
        (encPair (encPair encUnary encCNF) encUnary) encRat :=
      rat_neg.comp (rat_natCast.comp
        (binary_mul' (const 2) (binary_pow' (const 3) (unary_add.comp ((snd _ _).prod (const 1))))))
    have hxvar : ComputableInPolyTime
        (fun q : (ℕ × CNF ℕ) × ℕ => Nat.pair 1 q.2)
        (encPair (encPair encUnary encCNF) encUnary) encNat :=
      unary_to_binary.comp (unary_pair.comp ((const 1).prod (snd _ _)))
    have hmkPair (b : Bool) : ComputableInPolyTime
        (fun q : (ℕ × CNF ℕ) × ℕ =>
          (⟨-((2 * 3 ^ (q.2 + 1) : ℕ) : ℚ), 1 / 2,
              [[(modeVar, false), (Nat.pair 1 q.2, b)], [(modeVar, true), (signVar, true)]], []⟩ :
            CompoundOrder))
        (encPair (encPair encUnary encCNF) encUnary) encCompoundOrder := by
      have hcl : ComputableInPolyTime
          (fun q : (ℕ × CNF ℕ) × ℕ => ([(modeVar, false), (Nat.pair 1 q.2, b)] : Clause ℕ))
          (encPair (encPair encUnary encCNF) encUnary) (encClause encNat) :=
        (ComputableInPolyTime.cons (encPair encNat encBool)).comp
          ((const (modeVar, false)).prod
            ((ComputableInPolyTime.cons (encPair encNat encBool)).comp
              ((hxvar.prod (const b)).prod (const []))))
      have hev : ComputableInPolyTime
          (fun q : (ℕ × CNF ℕ) × ℕ =>
            ([[(modeVar, false), (Nat.pair 1 q.2, b)], [(modeVar, true), (signVar, true)]] : CNF ℕ))
          (encPair (encPair encUnary encCNF) encUnary) encCNF :=
        (ComputableInPolyTime.cons (encClause encNat)).comp
          (hcl.prod (const [[(modeVar, true), (signVar, true)]]))
      exact encCompoundOrder_mk_polyTime hqty (const (1 / 2 : ℚ)) hev (const [])
    exact (ComputableInPolyTime.cons encCompoundOrder).comp
      ((hmkPair false).prod
        ((ComputableInPolyTime.cons encCompoundOrder).comp ((hmkPair true).prod (const []))))
  exact ((ComputableInPolyTime.cons encCompoundOrder).comp
    (hM.prod ((ComputableInPolyTime.cons encCompoundOrder).comp (hC.prod hlit)))).of_enc_eq
      fun _ => rfl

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
      (encPair enc encBits) encUnary := (encoding_length enc).comp (fst _ _)
  have hW : ComputableInPolyTime W (encPair enc encBits) encBool :=
    bool_not.comp (hV₀.comp ((fst _ _).prod
      (computableInPolyTime_trimUniformBlocks (List.replicate 2 p₀) hlen_x
        ((unary_eval p).comp hlen_x) (snd _ _))))
  have hAW (a : α) :
      a ∈ A ↔ ∃ u : List Bool, u.length = p.eval (enc a).length ∧
        ∀ v : List Bool, v.length = p.eval (enc a).length → W (a, u ++ v) = false := by
    have h1 := hAV₀ a
    have htrim := (alternation_trimUniformBlocks (q := true) (ps := List.replicate 2 p₀)
      (n := (enc a).length) (M := p.eval (enc a).length)
      (P := fun w => V₀ (a, w) = true) fun q hq => by
        obtain rfl := List.eq_of_mem_replicate hq
        simp [p]).symm
    rw [h1, htrim, List.length_replicate]
    simp only [List.replicate_succ, List.replicate_zero, alternation_true_cons,
      alternation_false_cons, alternation_nil, List.append_nil, W, trim, Bool.not_eq_false']
  obtain ⟨c, d, k, State, hfin, tm, htm⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.polyTime hW
  have := Fintype.ofFinite State
  classical
  let m (a : α) : ℕ := p.eval (enc a).length
  let time (a : α) : ℕ := c * (2 * (enc a).length + 2 * m a + 2) ^ d
  let tab (a : α) : CNF (CookLevin.Var k State) :=
    CookLevin.tableau tm (frame (enc a)) (2 * m a) (time a)
  let φ (a : α) : CNF ℕ := CNF.relabel CookLevin.Var.index (tab a)
  let reduce (a : α) : List CompoundOrder := sigmaTwoOrders (m a) (φ a)
  have hm_poly : ComputableInPolyTime m enc encUnary :=
    (unary_eval p).comp (encoding_length enc)
  have htab_poly : ComputableInPolyTime tab enc
      (encList (encList (encPair CookLevin.encVar encBool))) := by
    have hc := CookLevin.computableInPolyTime_tableau tm
    have hframe := bitsFrame enc
    unfold tab time
    fun_prop
  have hφ_poly : ComputableInPolyTime φ enc encCNF :=
    CookLevin.computableInPolyTime_relabel.comp htab_poly
  refine ⟨reduce, computableInPolyTime_sigmaTwoOrders.comp (hm_poly.prod hφ_poly), fun a => ?_⟩
  have hm_pos : 1 ≤ m a := by simp [m, p]
  have hg_fresh : modeVar ∉ (φ a).vars := by
    intro hmem
    rw [show (φ a).vars = (tab a).vars.map CookLevin.Var.index from CNF.vars_relabel _ _,
      List.mem_map] at hmem
    obtain ⟨v, -, hv⟩ := hmem
    cases v with
    | holds t f =>
      simp only [CookLevin.Var.index, modeVar, Nat.pair_eq_pair] at hv
      omega
    | cert j =>
      simp only [CookLevin.Var.index, modeVar, Nat.pair_eq_pair] at hv
      omega
  rw [hAW a, sigmaTwoOrders_mem_iff hm_pos hg_fresh]
  refine exists_congr fun u => and_congr_right fun hu => ?_
  have hu' : u.length = m a := hu
  -- Connect `∀ v, W (a, u ++ v) = false` with `∀ ω, (ω|_x = u → (φ a).eval ω = false)`.
  have hW_iff (v : List Bool) (hv : v.length = m a) :
      W (a, u ++ v) = true ↔
        ∃ τ : CookLevin.Var k State → Bool,
          CookLevin.certWord τ (2 * m a) = u ++ v ∧ (tab a).eval τ = true := by
    have hlen_z : (u ++ v).length = 2 * m a := by simp [hu', hv, two_mul]
    have hrun := (htm (a, u ++ v)).runFrom_initCfg
    have hlen_enc : (encPair enc encBits (a, u ++ v)).length =
        2 * (enc a).length + 2 * m a + 1 := by
      simp only [length_encPair, encBits_apply, hlen_z]; omega
    rw [hlen_enc, encPair_apply, encBits_apply] at hrun
    have htab_iff := CookLevin.exists_eval_tableau_iff (tm := tm) (u := frame (enc a))
      (T := time a) (z := u ++ v)
    change W (a, u ++ v) = true ↔
      ∃ τ, CookLevin.certWord τ (2 * m a) = u ++ v ∧
        (CookLevin.tableau tm (frame (enc a)) (2 * m a) (time a)).eval τ = true
    rw [← hlen_z, htab_iff, show time a = c * (2 * (enc a).length + 2 * m a + 1 + 1) ^ d from rfl,
      hrun.2]
    simpa only [encBool_apply, List.cons.injEq, and_true] using (and_iff_right hrun.1).symm
  constructor
  · intro hallV ω hω
    by_contra htrue
    have hev : (φ a).eval ω = true := Bool.eq_true_of_not_eq_false htrue
    let τ : CookLevin.Var k State → Bool := ω ∘ CookLevin.Var.index
    have hτ : (tab a).eval τ = true := by
      simpa only [φ, CNF.eval_relabel, τ] using hev
    let v : List Bool := (List.range (m a)).map fun j => ω (Nat.pair 1 (m a + j))
    have hv_len : v.length = m a := by simp [v]
    have hcert : CookLevin.certWord τ (2 * m a) = u ++ v := by
      apply List.ext_getElem (by simp [hu', hv_len, two_mul])
      intro j hj _
      have hj_lt : j < 2 * m a := by simpa using hj
      simp only [CookLevin.certWord, List.getElem_map, List.getElem_range, τ, Function.comp_apply,
        CookLevin.Var.index]
      by_cases hjm : j < m a
      · rw [List.getElem_append_left (by omega)]
        simpa [List.getD_eq_getElem?_getD, hu', hjm] using hω j hjm
      · rw [List.getElem_append_right (by omega)]
        simp only [v, List.getElem_map, List.getElem_range, hu']
        congr 1; congr 1; omega
    have hWt : W (a, u ++ v) = true := (hW_iff v hv_len).mpr ⟨τ, hcert, hτ⟩
    rw [hallV v hv_len] at hWt
    exact Bool.false_ne_true hWt
  · intro hallω v hv
    have hv' : v.length = m a := hv
    by_contra hfalse
    have hWt : W (a, u ++ v) = true := Bool.eq_true_of_not_eq_false hfalse
    obtain ⟨τ, hcert, hτ⟩ := (hW_iff v hv').mp hWt
    let ω : ℕ → Bool := fun n =>
      if h : ∃ x : CookLevin.Var k State, CookLevin.Var.index x = n then τ h.choose else false
    have hω_idx (x : CookLevin.Var k State) : ω (CookLevin.Var.index x) = τ x := by
      have hex : ∃ y : CookLevin.Var k State, CookLevin.Var.index y = CookLevin.Var.index x :=
        ⟨x, rfl⟩
      simp only [ω, hex, ↓reduceDIte]
      exact congrArg τ (CookLevin.Var.index_injective hex.choose_spec)
    have hω_u : ∀ j < m a, ω (Nat.pair 1 j) = u.getD j false := fun j hj => by
      have h1 : ω (Nat.pair 1 j) = τ (.cert j) := hω_idx (.cert j)
      have h2 : (CookLevin.certWord τ (2 * m a))[j]'(by simp; omega) =
          (u ++ v)[j]'(by simp [hu', hv']; omega) := by simp [hcert]
      simp only [CookLevin.certWord, List.getElem_map, List.getElem_range] at h2
      rw [List.getElem_append_left (by omega : j < u.length)] at h2
      rw [h1, h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < u.length),
        Option.getD_some]
    have hφ_false := hallω ω hω_u
    have hφ_true : (φ a).eval ω = true := by
      rw [show (φ a).eval ω = (tab a).eval (fun x => ω (CookLevin.Var.index x)) from
        CNF.eval_relabel _ _ _]
      simpa only [hω_idx] using hτ
    rw [hφ_false] at hφ_true
    exact Bool.false_ne_true hφ_true

/-- **Theorem 26.7(ii)** ([PennockSami2007, p. 661]): the indivisible order-matching problem for
compound conditional securities with unlimited base events is **`Σ₂ᵖ`-complete**. -/
theorem IndivisibleOrderMatching_sigmaPComplete_two :
    SigmaPComplete 2 encOrderList IndivisibleOrderMatching :=
  ⟨IndivisibleOrderMatching_mem_SigmaP_two, IndivisibleOrderMatching_sigmaPHard_two⟩

end Cslib.GameTheory.PredictionMarket
