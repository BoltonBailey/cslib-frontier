/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.PredictionMarket.IndivisibleMatching
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checked witnesses for indivisible compound order matching and `O(log n)`-event bounds

Ordinary `module` client exercising `IndivisibleMatching.lean` across the export boundary:

* **Example 26.4** ([PennockSami2007, p. 660]): membership in `IndivisibleOrderMatching` and
  `LogBoundedIndivisibleOrderMatching 1 1`, plus exact `distinctOrderVars` cardinality `2`.
* **Model boundaries**:
  - the empty order book `[]` has no indivisible or divisible match (`∃ i, α i = 1` fails);
  - `LogBoundedEvents 1 0` fails on a single-event order book while `LogBoundedEvents 2 0` holds;
  - buy 2 units / sell 1 unit of `S_{X₀}` at `1/2` lies in `LogBoundedDivisibleOrderMatching 1 1`
    and NOT in `IndivisibleOrderMatching`;
  - concrete `SubsetSum` yes/no analogues as 1-event indivisible matching books (`3 + 5 = 8` matches
    while `{3, 5}` cannot match target `4`).
* **Client access to Theorems 26.6(i) and 26.7(i, ii)**:
  - `polyTimeReducible_LogBoundedDivisibleOrderMatching_LPFeasibility`,
    `LogBoundedDivisibleOrderMatching_mem_NP_inter_coNP`,
    `LogBoundedDivisibleOrderMatching_mem_P_of_LPFeasibility_mem_P`;
  - `LogBoundedIndivisibleOrderMatching_npComplete` for both `C = 1, c = 1` (`|E| ≤ log₂(n + 1)`)
    and `C = 2, c = 0` (`|E| ≤ 1`);
  - `IndivisibleOrderMatching_sigmaPComplete_two`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.IndivisibleMatching

open Finset Cslib.Complexity Cslib.GameTheory.PredictionMarket Cslib.Logic.PL

private theorem auctioneerPayoff_pair (o₁ o₂ : CompoundOrder) (α : Fin [o₁, o₂].length → ℝ)
    (ω : ℕ → Bool) :
    auctioneerPayoff [o₁, o₂] α ω =
      -(α ⟨0, by simp⟩) * orderPayoff o₁ ω + -(α ⟨1, by simp⟩) * orderPayoff o₂ ω := by
  change ∑ i : Fin 2, -(α i) * orderPayoff [o₁, o₂][i] ω = _
  rw [Fin.sum_univ_two]
  rfl

private theorem auctioneerPayoff_triple (o₁ o₂ o₃ : CompoundOrder)
    (α : Fin [o₁, o₂, o₃].length → ℝ) (ω : ℕ → Bool) :
    auctioneerPayoff [o₁, o₂, o₃] α ω =
      -(α ⟨0, by simp⟩) * orderPayoff o₁ ω + -(α ⟨1, by simp⟩) * orderPayoff o₂ ω +
        -(α ⟨2, by simp⟩) * orderPayoff o₃ ω := by
  change ∑ i : Fin 3, -(α i) * orderPayoff [o₁, o₂, o₃][i] ω = _
  rw [Fin.sum_univ_three]
  rfl

/-- Example 26.4 witness ([PennockSami2007, p. 660]): membership in `IndivisibleOrderMatching` and
`LogBoundedIndivisibleOrderMatching 1 1`, with `2` distinct base events. -/
example :
    exampleTwoEventOrders ∈ IndivisibleOrderMatching ∧
    exampleTwoEventOrders ∈ LogBoundedIndivisibleOrderMatching 1 1 ∧
    (distinctOrderVars exampleTwoEventOrders).length = 2 := by
  refine ⟨exampleTwoEventOrders_mem_IndivisibleOrderMatching,
    exampleTwoEventOrders_mem_LogBoundedIndivisibleOrderMatching, ?_⟩
  have hmem : ∀ v, v ∈ distinctOrderVars exampleTwoEventOrders ↔ v = 0 ∨ v = 1 := fun v => by
    rw [mem_distinctOrderVars]
    simp [orderVars, exampleTwoEventOrders, CNF.vars]
    tauto
  have hnodup := nodup_distinctOrderVars exampleTwoEventOrders
  have hto : (distinctOrderVars exampleTwoEventOrders).toFinset = {0, 1} := by
    ext v; simp [hmem]
  rw [← List.toFinset_card_of_nodup hnodup, hto]
  decide

/-- Boundary witness: the empty order book has no indivisible match (since `∃ i, α i = 1` is
unsatisfiable on `Fin 0`), though `LogBoundedEvents 1 0 []` holds (`2 ^ 0 ≤ 1`). -/
example :
    ([] : List CompoundOrder) ∉ IndivisibleOrderMatching ∧
    LogBoundedEvents 1 0 [] := by
  constructor
  · rintro ⟨_, _, ⟨i, _⟩, _⟩
    exact Fin.elim0 i
  · have hnil : distinctOrderVars [] = [] := by
      cases h : distinctOrderVars [] with
      | nil => rfl
      | cons a tl =>
        have ha : a ∈ distinctOrderVars [] := by rw [h]; exact List.mem_cons_self
        rw [mem_distinctOrderVars] at ha
        simp [orderVars] at ha
    simp [LogBoundedEvents, hnil]

/-- Boundary witness for `LogBoundedEvents`: a single-event order fails `LogBoundedEvents 1 0`
(`2 ^ 1 = 2 > 1`) and satisfies `LogBoundedEvents 2 0`. -/
example :
    let o : CompoundOrder := ⟨1, 1 / 2, [[(0, true)]], []⟩
    ¬ LogBoundedEvents 1 0 [o] ∧ LogBoundedEvents 2 0 [o] := by
  intro o
  have hvars : (distinctOrderVars [o]).length = 1 := by
    have hmem : ∀ v, v ∈ distinctOrderVars [o] ↔ v = 0 := fun v => by
      rw [mem_distinctOrderVars]
      simp [orderVars, o, CNF.vars]
    have hto : (distinctOrderVars [o]).toFinset = {0} := by ext v; simp [hmem]
    rw [← List.toFinset_card_of_nodup (nodup_distinctOrderVars [o]), hto]
    decide
  simp [LogBoundedEvents, hvars]

/-- Separation witness: buy `2` units of `S_{X₀}` at `1/2` and sell `1` unit of `S_{X₀}` at `1/2`
lies in `LogBoundedDivisibleOrderMatching 1 1`, yet NOT in `IndivisibleOrderMatching`. -/
example :
    let o₁ : CompoundOrder := ⟨2, 1 / 2, [[(0, true)]], []⟩
    let o₂ : CompoundOrder := ⟨-1, 1 / 2, [[(0, true)]], []⟩
    [o₁, o₂] ∈ LogBoundedDivisibleOrderMatching 1 1 ∧
    [o₁, o₂] ∉ IndivisibleOrderMatching := by
  intro o₁ o₂
  constructor
  · refine ⟨⟨fun i => if i.val = 0 then 1 / 2 else 1,
      fun i => by dsimp only; split_ifs <;> norm_num,
      ⟨⟨1, by simp⟩, by norm_num⟩, fun ω => ?_⟩, ?_⟩
    · rw [auctioneerPayoff_pair]
      simp only [orderPayoff, o₁, o₂, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
        Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true, ↓reduceIte]
      cases ω 0 <;> norm_num
    · have hvars : (distinctOrderVars [o₁, o₂]).length = 1 := by
        have hmem : ∀ v, v ∈ distinctOrderVars [o₁, o₂] ↔ v = 0 := fun v => by
          rw [mem_distinctOrderVars]
          simp [orderVars, o₁, o₂, CNF.vars]
        have hto : (distinctOrderVars [o₁, o₂]).toFinset = {0} := by ext v; simp [hmem]
        rw [← List.toFinset_card_of_nodup (nodup_distinctOrderVars [o₁, o₂]), hto]
        decide
      have hlen : 1 ≤ (encOrderList [o₁, o₂]).length :=
        hvars ▸ length_distinctOrderVars_le [o₁, o₂]
      simp only [LogBoundedEvents, hvars, pow_one, one_mul]
      omega
  · rintro ⟨α, h01, ⟨⟨k, hk⟩, hi₀⟩, hpay⟩
    have hT := hpay (fun _ => true)
    have hF := hpay (fun _ => false)
    rw [auctioneerPayoff_pair] at hT hF
    simp only [orderPayoff, o₁, o₂, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
      Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true, ↓reduceIte] at hT hF
    norm_num at hT hF
    have h0 := h01 0
    have h1 := h01 1
    simp only [List.length_cons, List.length_nil] at hk
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · change α 0 = 1 at hi₀; linarith
      · change α 1 = 1 at hi₀; linarith
    · linarith
    · linarith
    · linarith

/-- Concrete 1-event SubsetSum-gadget witnesses: `{3, 5}` matches target `8` indivisibly, while
`{3, 5}` cannot match target `4`. -/
example :
    let yesBook : List CompoundOrder :=
      [⟨8, 1 / 2, [[(0, true)]], []⟩, ⟨-3, 1 / 2, [[(0, true)]], []⟩,
       ⟨-5, 1 / 2, [[(0, true)]], []⟩]
    let noBook : List CompoundOrder :=
      [⟨4, 1 / 2, [[(0, true)]], []⟩, ⟨-3, 1 / 2, [[(0, true)]], []⟩,
       ⟨-5, 1 / 2, [[(0, true)]], []⟩]
    yesBook ∈ IndivisibleOrderMatching ∧ noBook ∉ IndivisibleOrderMatching := by
  intro yesBook noBook
  constructor
  · refine ⟨fun _ => 1, fun _ => Or.inr rfl, ⟨⟨0, by decide⟩, rfl⟩, fun ω => ?_⟩
    rw [auctioneerPayoff_triple]
    simp only [orderPayoff, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true, ↓reduceIte]
    cases ω 0 <;> norm_num
  · rintro ⟨α, h01, ⟨i₀, hi₀⟩, hpay⟩
    have hT := hpay (fun _ => true)
    have hF := hpay (fun _ => false)
    rw [auctioneerPayoff_triple] at hT hF
    simp only [orderPayoff, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true, ↓reduceIte] at hT hF
    norm_num at hT hF
    have h0 := h01 0
    have h1 := h01 1
    have h2 := h01 ⟨2, by decide⟩
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · fin_cases i₀ <;> simp only [Fin.zero_eta, Fin.mk_one] at hi₀ <;> linarith
    all_goals linarith

/-- Ordinary `module` client access to Theorem 26.6(i) LP reduction, `NP ∩ coNP` membership, and
conditional `P` step. -/
theorem client_theorem26_6_i :
    PolyTimeReducible encOrderList LPFeasibility.encSystem
      (LogBoundedDivisibleOrderMatching 1 1) LPFeasibility ∧
    LogBoundedDivisibleOrderMatching 1 1 ∈ NP encOrderList ∩ coNP encOrderList ∧
    (LPFeasibility ∈ P LPFeasibility.encSystem →
      LogBoundedDivisibleOrderMatching 1 1 ∈ P encOrderList) :=
  ⟨polyTimeReducible_LogBoundedDivisibleOrderMatching_LPFeasibility 1 1,
    LogBoundedDivisibleOrderMatching_mem_NP_inter_coNP 1 1,
    LogBoundedDivisibleOrderMatching_mem_P_of_LPFeasibility_mem_P⟩

/-- Ordinary `module` client access to Theorem 26.7(i) (`NP`-completeness for both
`|E| ≤ log₂(n + 1)` and single-event `|E| ≤ 1`). -/
theorem client_theorem26_7_i :
    NPComplete encOrderList (LogBoundedIndivisibleOrderMatching 1 1) ∧
    NPComplete encOrderList (LogBoundedIndivisibleOrderMatching 2 0) :=
  ⟨LogBoundedIndivisibleOrderMatching_npComplete (by decide),
    LogBoundedIndivisibleOrderMatching_npComplete (by decide)⟩

/-- Ordinary `module` client access to Theorem 26.7(ii) (`Σ₂ᵖ`-completeness for unlimited
events). -/
theorem client_theorem26_7_ii :
    SigmaPComplete 2 encOrderList IndivisibleOrderMatching :=
  IndivisibleOrderMatching_sigmaPComplete_two

end CslibFrontierTests.GameTheory.IndivisibleMatching
