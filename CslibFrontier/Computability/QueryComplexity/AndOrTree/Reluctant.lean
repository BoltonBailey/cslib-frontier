/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.AndOrTree
public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lazy bottom-up simulation and weighted query cost for NAND trees

This module provides the core one-step reduction underlying the tight randomized query complexity
lower bounds of Saks–Wigderson (1986) (zero-error `R₀`) and Santha (1995) (bounded-error `R_ε`)
for the complete binary NAND tree `QueryComplexity.nandTree d` [SaksWigderson1986, Santha1995].

## Method

Each leaf `p : Fin (d + 1) → Bool` of `nandTree (d + 1)` belongs to a bottom sibling pair indexed
by `q = Fin.init p : Fin d → Bool`, with sibling side `s = p (Fin.last d) : Bool`. Given an input
`y : (Fin d → Bool) → Bool` to `nandTree d` and a uniform random coin vector
`r : (Fin d → Bool) → Bool`, the lifted input `liftInput y r` assigns `(true, true)` to every pair
with `y q = false` and assigns a uniformly random choice of `(true, false)` or `(false, true)` to
every pair with `y q = true`, so `nandTree (d + 1) (liftInput y r) = nandTree d y` identically
(`nandTree_liftInput`).

For any deterministic decision tree `A` on `Fin (d + 1) → Bool`, the lazy simulation `simTree A r`
computes `A.eval (liftInput y r)` (`eval_simTree`) while delaying the query to `y q` whenever
`A`'s first query `(q, s)` in pair `q` lands on the `true` side `r q = s`. Weighting queries to
`false` leaves by `a ≥ 0` and queries to `true` leaves by `b ≥ 0` (`weightedCost a b`), a two-value
potential (`b / 2` on pending `y q = true` pairs, `0` otherwise) proves the exact average-cost
contraction (`expect_weightedCost_simTree_le`):

`𝔼 r, weightedCost (2 * b) (a + b / 2) (simTree A r) y ≤ 𝔼 r, weightedCost a b A (liftInput y r)`.

Lifting to randomized decision trees (`simRand μ`) preserves any worst-case error bound `ε`
(`errorProb_simRand`, `computes_simRand`) and contracts worst-case weighted expected cost
(`weightedExpectedCost_simRand_le_of_forall`) down to the single-bit base case `d = 0`
(`one_sub_two_mul_le_weightedExpectedCost_zero`).

## Main definitions

* `Cslib.QueryComplexity.NandTree.weightedCost`: weighted query cost charging `a` on `false`
  answers and `b` on `true` answers.
* `Cslib.QueryComplexity.NandTree.weightedExpectedCost`: expected weighted query cost of a
  randomized decision tree.
* `Cslib.QueryComplexity.NandTree.liftInput`: reluctant one-level lifting of an input from
  `nandTree d` to `nandTree (d + 1)`.
* `Cslib.QueryComplexity.NandTree.simTree`, `Cslib.QueryComplexity.NandTree.simRand`: lazy
  bottom-up simulation of deterministic and randomized decision trees.

## Main results

* `Cslib.QueryComplexity.NandTree.nandTree_liftInput`: `liftInput` preserves `nandTree`.
* `Cslib.QueryComplexity.NandTree.eval_simTree`: `simTree A r` evaluates `A` on `liftInput y r`.
* `Cslib.QueryComplexity.NandTree.expect_weightedCost_simTree_le`: exact one-step weighted-cost
  contraction `weightedCost (2 * b) (a + b / 2) ≤ weightedCost a b`.
* `Cslib.QueryComplexity.NandTree.computes_simRand`,
  `Cslib.QueryComplexity.NandTree.weightedExpectedCost_simRand_le_of_forall`: error-preserving
  weighted-cost contraction on randomized decision trees.
* `Cslib.QueryComplexity.NandTree.one_sub_two_mul_le_weightedExpectedCost_zero`: base-case lower
  bound at `d = 0`.

## References

* [M. Saks, A. Wigderson, *Probabilistic Boolean decision trees and the complexity of evaluating
  game trees*][SaksWigderson1986]
* [M. Santha, *On the Monte Carlo Boolean decision tree complexity of read-once
  formulae*][Santha1995]
-/

public section

namespace Cslib.QueryComplexity.NandTree

open DecisionTree RandomizedDecisionTree Finset
open scoped BigOperators

/-! ### Weighted query cost -/

/-- The weighted query cost of a deterministic decision tree `t` on input `x`, charging `a` for
each query whose bit is `false` and `b` for each query whose bit is `true`. -/
@[expose] def weightedCost {ι β : Type*} (a b : ℝ) : DecisionTree ι β → (ι → Bool) → ℝ
  | .leaf _, _ => 0
  | .node i t₀ t₁, x =>
    if x i then b + weightedCost a b t₁ x else a + weightedCost a b t₀ x

/-- A leaf has weighted query cost `0`. -/
@[simp] theorem weightedCost_leaf {ι β : Type*} (a b : ℝ) (c : β) (x : ι → Bool) :
    weightedCost a b (.leaf c : DecisionTree ι β) x = 0 :=
  rfl

/-- Unfolding `weightedCost` at an internal node. -/
@[simp] theorem weightedCost_node {ι β : Type*} (a b : ℝ) (i : ι)
    (t₀ t₁ : DecisionTree ι β) (x : ι → Bool) :
    weightedCost a b (.node i t₀ t₁) x =
      if x i then b + weightedCost a b t₁ x else a + weightedCost a b t₀ x :=
  rfl

/-- With unit weights `a = 1` and `b = 1`, `weightedCost` equals the standard query count `cost`. -/
theorem weightedCost_one_one {ι β : Type*} (t : DecisionTree ι β) (x : ι → Bool) :
    weightedCost 1 1 t x = (t.cost x : ℝ) := by
  induction t with
  | leaf c => simp only [weightedCost_leaf, cost_leaf, Nat.cast_zero]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases h : x i <;>
      simp only [weightedCost_node, cost_node, h, Bool.false_eq_true, ↓reduceIte,
        Bool.cond_false, Bool.cond_true, Nat.cast_add, Nat.cast_one, ih₀, ih₁] <;>
      ring

/-- Weighted query cost is nonnegative whenever both weights are nonnegative. -/
theorem weightedCost_nonneg {ι β : Type*} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (t : DecisionTree ι β) (x : ι → Bool) : 0 ≤ weightedCost a b t x := by
  induction t with
  | leaf _ => exact le_refl 0
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [weightedCost_node]
    split_ifs <;> linarith

/-- The expected weighted query cost of a randomized decision tree `μ` on input `x`. -/
@[expose] noncomputable def weightedExpectedCost {ι β : Type*} (a b : ℝ)
    (μ : RandomizedDecisionTree ι β) (x : ι → Bool) : ℝ :=
  μ.weights.sum fun t w => w * weightedCost a b t x

/-- With unit weights, `weightedExpectedCost` equals `RandomizedDecisionTree.expectedCost`. -/
theorem weightedExpectedCost_one_one {ι β : Type*} (μ : RandomizedDecisionTree ι β)
    (x : ι → Bool) :
    weightedExpectedCost 1 1 μ x = μ.expectedCost x := by
  rw [weightedExpectedCost, expectedCost_eq_sum, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [weightedCost_one_one]

/-- Expected weighted query cost is nonnegative whenever both weights are nonnegative. -/
theorem weightedExpectedCost_nonneg {ι β : Type*} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (μ : RandomizedDecisionTree ι β) (x : ι → Bool) :
    0 ≤ weightedExpectedCost a b μ x :=
  Finset.sum_nonneg fun t _ => mul_nonneg (μ.weights_nonneg t) (weightedCost_nonneg ha hb t x)

/-! ### Bottom-up input lifting for `nandTree` -/

/-- Lift an input `y : (Fin d → Bool) → Bool` to an input of `nandTree (d + 1)` using coin vector
`r : (Fin d → Bool) → Bool`: pairs with `y q = false` become `(true, true)`, and pairs with
`y q = true` become `(false, true)` or `(true, false)` according to `r q`. -/
@[expose] def liftInput {d : ℕ} (y r : (Fin d → Bool) → Bool) (p : Fin (d + 1) → Bool) : Bool :=
  if y (Fin.init p) then (p (Fin.last d) == r (Fin.init p)) else true

private theorem fin_init_cons {d : ℕ} (b : Bool) (p : Fin (d + 1) → Bool) :
    Fin.init (Fin.cons b p : Fin (d + 2) → Bool) =
      (Fin.cons b (Fin.init p) : Fin (d + 1) → Bool) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.init, Fin.castSucc_zero, Fin.cons_zero]
  · simp only [Fin.init, Fin.castSucc_succ, Fin.cons_succ]

private theorem fin_cons_last {d : ℕ} (b : Bool) (p : Fin (d + 1) → Bool) :
    (Fin.cons b p : Fin (d + 2) → Bool) (Fin.last (d + 1)) = p (Fin.last d) := by
  rw [← Fin.succ_last, Fin.cons_succ]

/-- `liftInput y r` preserves the value of `nandTree` for every input `y` and coin vector `r`. -/
theorem nandTree_liftInput {d : ℕ} (y r : (Fin d → Bool) → Bool) :
    nandTree (d + 1) (liftInput y r) = nandTree d y := by
  induction d with
  | zero =>
    rw [nandTree_succ, nandTree_zero, nandTree_zero, nandTree_zero]
    have h0 : Fin.init (Fin.cons false Fin.elim0 : Fin 1 → Bool) = Fin.elim0 :=
      Subsingleton.elim _ _
    have h1 : Fin.init (Fin.cons true Fin.elim0 : Fin 1 → Bool) = Fin.elim0 :=
      Subsingleton.elim _ _
    have hl0 : (Fin.cons false Fin.elim0 : Fin 1 → Bool) (Fin.last 0) = false := rfl
    have hl1 : (Fin.cons true Fin.elim0 : Fin 1 → Bool) (Fin.last 0) = true := rfl
    simp only [liftInput, h0, h1, hl0, hl1]
    cases y Fin.elim0 <;> cases r Fin.elim0 <;> rfl
  | succ d ih =>
    conv_lhs => rw [nandTree_succ]
    conv_rhs => rw [nandTree_succ]
    have hsub (b : Bool) : (fun p : Fin (d + 1) → Bool => liftInput y r (Fin.cons b p)) =
        liftInput (fun q => y (Fin.cons b q)) (fun q => r (Fin.cons b q)) := by
      funext p
      simp only [liftInput, fin_init_cons, fin_cons_last]
    rw [hsub false, hsub true, ih, ih]

/-! ### Lazy bottom-up decision-tree simulation -/

/-- Tracker for the query history of each bottom pair `q : Fin d → Bool`:
* `unseen`: neither leaf of pair `q` has been queried yet.
* `seenFirst s₀`: leaf `(q, s₀)` has been queried and answered `true` (so either `r q = s₀`, or
  `r q ≠ s₀` and `y q = false` was already learned).
* `seenBoth yVal`: `y q = yVal` has already been queried and resolved. -/
private inductive PairState where
  | unseen
  | seenFirst (s₀ : Bool)
  | seenBoth (yVal : Bool)
  deriving DecidableEq

/-- Auxiliary recursive lazy simulator tracking `seen : (Fin d → Bool) → PairState`. -/
private def simTreeAux {d : ℕ} (r : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) :
    DecisionTree (Fin (d + 1) → Bool) Bool → DecisionTree (Fin d → Bool) Bool
  | .leaf c => .leaf c
  | .node p t₀ t₁ =>
    let q := Fin.init p
    let s := p (Fin.last d)
    match seen q with
    | .unseen =>
      if r q = s then
        simTreeAux r (Function.update seen q (.seenFirst s)) t₁
      else
        .node q
          (simTreeAux r (Function.update seen q (.seenFirst s)) t₁)
          (simTreeAux r (Function.update seen q (.seenBoth true)) t₀)
    | .seenFirst s₀ =>
      if s = s₀ then
        simTreeAux r seen t₁
      else if r q = s₀ then
        .node q
          (simTreeAux r (Function.update seen q (.seenBoth false)) t₁)
          (simTreeAux r (Function.update seen q (.seenBoth true)) t₀)
      else
        simTreeAux r (Function.update seen q (.seenBoth false)) t₁
    | .seenBoth yVal =>
      if (if yVal then (s == r q) else true) then
        simTreeAux r seen t₁
      else
        simTreeAux r seen t₀

/-- Lazy one-step bottom-up simulation of a deterministic decision tree `A` on `Fin (d + 1) → Bool`
by a deterministic decision tree on `Fin d → Bool` parameterized by coin vector `r`. -/
def simTree {d : ℕ} (A : DecisionTree (Fin (d + 1) → Bool) Bool)
    (r : (Fin d → Bool) → Bool) : DecisionTree (Fin d → Bool) Bool :=
  simTreeAux r (fun _ => .unseen) A

/-- Consistency invariant between `(y, r)` and the pair tracker `seen`:
1. If `seen q = .seenFirst s₀` and `y q = true`, then `r q = s₀`.
2. If `seen q = .seenBoth yVal`, then `yVal = y q`. -/
private def StateOk {d : ℕ} (y r : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) : Prop :=
  (∀ q s₀, seen q = .seenFirst s₀ → y q = true → r q = s₀) ∧
  (∀ q yVal, seen q = .seenBoth yVal → yVal = y q)

private theorem stateOk_unseen {d : ℕ} (y r : (Fin d → Bool) → Bool) :
    StateOk y r (fun _ => .unseen) :=
  ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

private theorem stateOk_update_seenFirst {d : ℕ} {y r : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r seen)
    (q : Fin d → Bool) (s : Bool) (h : y q = true → r q = s) :
    StateOk y r (Function.update seen q (.seenFirst s)) := by
  refine ⟨fun q' s₀ hq' hy' => ?_, fun q' yVal hq' => ?_⟩
  · by_cases heq : q' = q
    · subst heq
      rw [Function.update_self] at hq'
      injection hq' with hs
      exact hs ▸ h hy'
    · rw [Function.update_of_ne heq] at hq'
      exact hok.1 q' s₀ hq' hy'
  · by_cases heq : q' = q
    · subst heq
      rw [Function.update_self] at hq'
      cases hq'
    · rw [Function.update_of_ne heq] at hq'
      exact hok.2 q' yVal hq'

private theorem stateOk_update_seenBoth {d : ℕ} {y r : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r seen)
    (q : Fin d → Bool) (yVal : Bool) (h : yVal = y q) :
    StateOk y r (Function.update seen q (.seenBoth yVal)) := by
  refine ⟨fun q' s₀ hq' hy' => ?_, fun q' yVal' hq' => ?_⟩
  · by_cases heq : q' = q
    · subst heq
      rw [Function.update_self] at hq'
      cases hq'
    · rw [Function.update_of_ne heq] at hq'
      exact hok.1 q' s₀ hq' hy'
  · by_cases heq : q' = q
    · subst heq
      rw [Function.update_self] at hq'
      injection hq' with hy
      exact hy ▸ h
    · rw [Function.update_of_ne heq] at hq'
      exact hok.2 q' yVal' hq'

private theorem stateOk_update_coin_of_unseen {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen)
    {q : Fin d → Bool} (hsq : seen q = .unseen) (v : Bool) :
    StateOk y (Function.update r₀ q v) seen := by
  refine ⟨fun q' s₀ hq' hy' => ?_, hok.2⟩
  have hne : q' ≠ q := fun heq => by
    subst heq
    rw [hsq] at hq'
    cases hq'
  rw [Function.update_of_ne hne]
  exact hok.1 q' s₀ hq' hy'

private theorem eval_simTreeAux_unseen {d : ℕ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r seen) (hsq : seen (Fin.init p) = .unseen)
    (ih₀ : ∀ seen', StateOk y r seen' → (simTreeAux r seen' t₀).eval y = t₀.eval (liftInput y r))
    (ih₁ : ∀ seen', StateOk y r seen' → (simTreeAux r seen' t₁).eval y = t₁.eval (liftInput y r)) :
    (simTreeAux r seen (.node p t₀ t₁)).eval y =
      (DecisionTree.node p t₀ t₁).eval (liftInput y r) := by
  dsimp only [simTreeAux]
  rw [hsq]
  by_cases hrs : r (Fin.init p) = p (Fin.last d)
  · simp only [hrs, ↓reduceIte]
    rw [ih₁ _ (stateOk_update_seenFirst hok (Fin.init p) (p (Fin.last d)) fun _ => hrs)]
    have hbit : liftInput y r p = true := by
      simp only [liftInput]
      cases y (Fin.init p) <;>
        simp only [hrs, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    simp only [eval_node, hbit, Bool.cond_true]
  · simp only [hrs, ↓reduceIte, eval_node]
    cases hyq : y (Fin.init p) with
    | false =>
      simp only [Bool.cond_false]
      rw [ih₁ _ (stateOk_update_seenFirst hok (Fin.init p) (p (Fin.last d)) fun h => by
        rw [hyq] at h
        cases h)]
      have hbit : liftInput y r p = true := by
        simp only [liftInput, hyq, Bool.false_eq_true, ↓reduceIte]
      simp only [hbit, Bool.cond_true]
    | true =>
      simp only [Bool.cond_true]
      rw [ih₀ _ (stateOk_update_seenBoth hok (Fin.init p) true hyq.symm)]
      have hbit : liftInput y r p = false := by
        simp only [liftInput, hyq, ↓reduceIte]
        exact beq_eq_false_iff_ne.2 (Ne.symm hrs)
      simp only [hbit, Bool.cond_false]

private theorem eval_simTreeAux_seenFirst {d : ℕ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r seen) {s₀ : Bool}
    (hsq : seen (Fin.init p) = .seenFirst s₀)
    (ih₀ : ∀ seen', StateOk y r seen' → (simTreeAux r seen' t₀).eval y = t₀.eval (liftInput y r))
    (ih₁ : ∀ seen', StateOk y r seen' → (simTreeAux r seen' t₁).eval y = t₁.eval (liftInput y r)) :
    (simTreeAux r seen (.node p t₀ t₁)).eval y =
      (DecisionTree.node p t₀ t₁).eval (liftInput y r) := by
  dsimp only [simTreeAux]
  rw [hsq]
  by_cases hss₀ : p (Fin.last d) = s₀
  · simp only [hss₀, ↓reduceIte]
    rw [ih₁ _ hok]
    have hbit : liftInput y r p = true := by
      simp only [liftInput]
      cases hyq : y (Fin.init p) with
      | false => rfl
      | true =>
        have hr : r (Fin.init p) = s₀ := hok.1 (Fin.init p) s₀ hsq hyq
        simp only [↓reduceIte, hss₀, hr, beq_self_eq_true]
    simp only [eval_node, hbit, Bool.cond_true]
  · by_cases hrs₀ : r (Fin.init p) = s₀
    · simp only [hss₀, hrs₀, ↓reduceIte, eval_node]
      cases hyq : y (Fin.init p) with
      | false =>
        simp only [Bool.cond_false]
        rw [ih₁ _ (stateOk_update_seenBoth hok (Fin.init p) false hyq.symm)]
        have hbit : liftInput y r p = true := by
          simp only [liftInput, hyq, Bool.false_eq_true, ↓reduceIte]
        simp only [hbit, Bool.cond_true]
      | true =>
        simp only [Bool.cond_true]
        rw [ih₀ _ (stateOk_update_seenBoth hok (Fin.init p) true hyq.symm)]
        have hbit : liftInput y r p = false := by
          simp only [liftInput, hyq, ↓reduceIte, hrs₀]
          exact beq_eq_false_iff_ne.2 hss₀
        simp only [hbit, Bool.cond_false]
    · simp only [hss₀, hrs₀, ↓reduceIte]
      have hyq : y (Fin.init p) = false := by
        cases hy : y (Fin.init p) with
        | false => rfl
        | true => exact absurd (hok.1 (Fin.init p) s₀ hsq hy) hrs₀
      rw [ih₁ _ (stateOk_update_seenBoth hok (Fin.init p) false hyq.symm)]
      have hbit : liftInput y r p = true := by
        simp only [liftInput, hyq, Bool.false_eq_true, ↓reduceIte]
      simp only [eval_node, hbit, Bool.cond_true]

private theorem eval_simTreeAux_seenBoth {d : ℕ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r seen) {yVal : Bool}
    (hsq : seen (Fin.init p) = .seenBoth yVal)
    (ih₀ : ∀ seen', StateOk y r seen' → (simTreeAux r seen' t₀).eval y = t₀.eval (liftInput y r))
    (ih₁ : ∀ seen', StateOk y r seen' → (simTreeAux r seen' t₁).eval y = t₁.eval (liftInput y r)) :
    (simTreeAux r seen (.node p t₀ t₁)).eval y =
      (DecisionTree.node p t₀ t₁).eval (liftInput y r) := by
  dsimp only [simTreeAux]
  rw [hsq, hok.2 (Fin.init p) yVal hsq]
  cases hval : liftInput y r p with
  | false =>
    have hif : (if y (Fin.init p) = true then p (Fin.last d) == r (Fin.init p) else true) =
        false := hval
    simp only [hif, Bool.false_eq_true, ↓reduceIte, eval_node, hval, Bool.cond_false]
    exact ih₀ _ hok
  | true =>
    have hif : (if y (Fin.init p) = true then p (Fin.last d) == r (Fin.init p) else true) =
        true := hval
    simp only [hif, ↓reduceIte, eval_node, hval, Bool.cond_true]
    exact ih₁ _ hok

private theorem eval_simTreeAux {d : ℕ} (A : DecisionTree (Fin (d + 1) → Bool) Bool)
    (y r : (Fin d → Bool) → Bool) (seen : (Fin d → Bool) → PairState) (hok : StateOk y r seen) :
    (simTreeAux r seen A).eval y = A.eval (liftInput y r) := by
  induction A generalizing seen with
  | leaf c => rfl
  | node p t₀ t₁ ih₀ ih₁ =>
    cases hsq : seen (Fin.init p) with
    | unseen => exact eval_simTreeAux_unseen hok hsq ih₀ ih₁
    | seenFirst s₀ => exact eval_simTreeAux_seenFirst hok hsq ih₀ ih₁
    | seenBoth yVal => exact eval_simTreeAux_seenBoth hok hsq ih₀ ih₁

/-- `simTree A r` evaluates identically to `A` on the lifted input `liftInput y r`. -/
theorem eval_simTree {d : ℕ} (A : DecisionTree (Fin (d + 1) → Bool) Bool)
    (y r : (Fin d → Bool) → Bool) :
    (simTree A r).eval y = A.eval (liftInput y r) :=
  eval_simTreeAux A y r (fun _ => .unseen) (stateOk_unseen y r)

/-! ### Exact two-value potential proof of the one-step weighted-cost contraction -/

/-- Coins `r` agreeing with `r₀` on every `y q = true` pair that has already been touched.
Pairs with `y q = false` or `seen q = .unseen` remain unconstrained (uniformly averaged). -/
private def agreeSet {d : ℕ} (y : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) (r₀ : (Fin d → Bool) → Bool) :
    Finset ((Fin d → Bool) → Bool) :=
  univ.filter fun r => ∀ q, y q = true → seen q ≠ .unseen → r q = r₀ q

private theorem agreeSet_nonempty {d : ℕ} (y : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) (r₀ : (Fin d → Bool) → Bool) :
    (agreeSet y seen r₀).Nonempty :=
  ⟨r₀, mem_filter.2 ⟨mem_univ r₀, fun _ _ _ => rfl⟩⟩

private theorem agreeSet_unseen {d : ℕ} (y r₀ : (Fin d → Bool) → Bool) :
    agreeSet y (fun _ => .unseen) r₀ = univ := by
  ext r
  simp only [agreeSet, mem_filter, mem_univ, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
    implies_true, and_self]

/-- Updating `seen` at a coordinate `q` with `y q = false` does not change `agreeSet`. -/
private theorem agreeSet_update_of_y_false {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool} (hyq : y q = false) (st : PairState) :
    agreeSet y (Function.update seen q st) r₀ = agreeSet y seen r₀ := by
  ext r
  simp only [agreeSet, mem_filter, mem_univ, true_and]
  refine forall_congr' fun q' => ?_
  by_cases h : q' = q
  · subst h
    simp only [hyq, Bool.false_eq_true, false_implies]
  · simp only [Function.update_of_ne h]

/-- Updating `seen` from a non-unseen state to another non-unseen state preserves `agreeSet`. -/
private theorem agreeSet_update_of_ne_unseen {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool} (hne : seen q ≠ .unseen)
    {st : PairState} (hst : st ≠ .unseen) :
    agreeSet y (Function.update seen q st) r₀ = agreeSet y seen r₀ := by
  ext r
  simp only [agreeSet, mem_filter, mem_univ, true_and]
  refine forall_congr' fun q' => ?_
  by_cases h : q' = q
  · subst h
    simp only [Function.update_self, hne, hst, ne_eq, not_false_eq_true, forall_const]
  · simp only [Function.update_of_ne h]

/-- Updating a coin vector at an unconstrained coordinate preserves membership in `agreeSet`. -/
private theorem update_mem_agreeSet_of_free {d : ℕ} {y r₀ r : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool}
    (hfree : y q = false ∨ seen q = .unseen) (hr : r ∈ agreeSet y seen r₀) (v : Bool) :
    Function.update r q v ∈ agreeSet y seen r₀ := by
  refine mem_filter.2 ⟨mem_univ _, fun q' hy' hne' => ?_⟩
  by_cases h : q' = q
  · subst h
    rcases hfree with hyf | hun
    · rw [hyf] at hy'
      cases hy'
    · exact absurd hun hne'
  · rw [Function.update_of_ne h]
    exact (mem_filter.1 hr).2 q' hy' hne'

private theorem agreeSet_filter_nonempty_of_free {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool}
    (hfree : y q = false ∨ seen q = .unseen) (v : Bool) :
    ((agreeSet y seen r₀).filter (fun r => r q = v)).Nonempty := by
  obtain ⟨r₁, hr₁⟩ := agreeSet_nonempty y seen r₀
  exact ⟨Function.update r₁ q v,
    mem_filter.2 ⟨update_mem_agreeSet_of_free hfree hr₁ v, Function.update_self ..⟩⟩

/-- Filtering `agreeSet` on an unconstrained coordinate `q` splits it into two equal halves
indexed by `r q = s` and `r q = !s`. -/
private theorem expect_agreeSet_split {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool}
    (hfree : y q = false ∨ seen q = .unseen) (s : Bool)
    (f : ((Fin d → Bool) → Bool) → ℝ) :
    𝔼 r ∈ agreeSet y seen r₀, f r =
      ((𝔼 r ∈ (agreeSet y seen r₀).filter (fun r => r q = s), f r) +
        (𝔼 r ∈ (agreeSet y seen r₀).filter (fun r => r q = !s), f r)) / 2 := by
  set S := agreeSet y seen r₀
  set S₁ := S.filter (fun r => r q = s)
  set S₂ := S.filter (fun r => r q = !s)
  have hinv : ∀ r : (Fin d → Bool) → Bool,
      Function.update (Function.update r q (!r q)) q (!(Function.update r q (!r q) q)) = r := by
    intro r
    funext q'
    by_cases h : q' = q
    · subst h
      simp only [Function.update_self, Bool.not_not]
    · simp only [Function.update_of_ne h]
  have hcard : #S₁ = #S₂ := by
    refine card_nbij' (fun r => Function.update r q (!r q)) (fun r => Function.update r q (!r q))
      (fun r hr => ?_) (fun r hr => ?_) (fun r _ => hinv r) (fun r _ => hinv r)
    · obtain ⟨hrS, hrq⟩ := mem_filter.1 hr
      exact mem_filter.2 ⟨update_mem_agreeSet_of_free hfree hrS (!r q), by
        dsimp only
        rw [Function.update_self, hrq]⟩
    · obtain ⟨hrS, hrq⟩ := mem_filter.1 hr
      exact mem_filter.2 ⟨update_mem_agreeSet_of_free hfree hrS (!r q), by
        dsimp only
        rw [Function.update_self, hrq, Bool.not_not]⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    intro r hr₁ hr₂
    have h1 := (mem_filter.1 hr₁).2
    have h2 := (mem_filter.1 hr₂).2
    rw [h1] at h2
    cases s <;> cases h2
  have hunion : S₁ ∪ S₂ = S := by
    ext r
    simp only [S₁, S₂, mem_union, mem_filter]
    constructor
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    · intro hr
      cases hrq : r q <;> cases s <;> simp only [Bool.not_true, Bool.not_false, hr, true_and,
        or_true, true_or]
  have hSpos : (0 : ℝ) < (#S₁ : ℝ) :=
    Nat.cast_pos.2 (card_pos.2 (agreeSet_filter_nonempty_of_free hfree s))
  have hScard : (#S : ℝ) = 2 * (#S₁ : ℝ) := by
    rw [← hunion, card_union_of_disjoint hdisj, ← hcard]
    push_cast
    ring
  simp only [expect_eq_sum_div_card]
  rw [← hunion, sum_union hdisj, hunion, hScard, ← hcard]
  field_simp

/-- On an unseen `y q = true` coordinate, filtering `agreeSet y seen r₀` by `r q = v` equals
`agreeSet y (Function.update seen q st) (Function.update r₀ q v)` for any `st ≠ .unseen`. -/
private theorem agreeSet_filter_eq_update {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool} (hyq : y q = true)
    (hun : seen q = .unseen) (v : Bool) {st : PairState} (hst : st ≠ .unseen) :
    (agreeSet y seen r₀).filter (fun r => r q = v) =
      agreeSet y (Function.update seen q st) (Function.update r₀ q v) := by
  ext r
  simp only [agreeSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hall, hrq⟩ q' hy' hne'
    by_cases h : q' = q
    · subst h
      rw [Function.update_self]
      exact hrq
    · rw [Function.update_of_ne h] at hne' ⊢
      exact hall q' hy' hne'
  · intro hall
    refine ⟨fun q' hy' hne' => ?_, ?_⟩
    · by_cases h : q' = q
      · subst h
        exact absurd hun hne'
      · have hne'' : Function.update seen q st q' ≠ .unseen := by
          rw [Function.update_of_ne h]
          exact hne'
        have := hall q' hy' hne''
        rwa [Function.update_of_ne h] at this
    · have hst' : Function.update seen q st q ≠ .unseen := by
        rw [Function.update_self]
        exact hst
      have := hall q hyq hst'
      rwa [Function.update_self] at this

/-- Per-pair potential: `b / 2` on a pending `y q = true` pair, and `0` otherwise. -/
private noncomputable def pairPot (b : ℝ) (yVal : Bool) : PairState → ℝ
  | .unseen => 0
  | .seenFirst _ => if yVal then b / 2 else 0
  | .seenBoth _ => 0

private noncomputable def totalPot {d : ℕ} (b : ℝ) (y : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) : ℝ :=
  ∑ q : Fin d → Bool, pairPot b (y q) (seen q)

private theorem totalPot_nonneg {d : ℕ} {b : ℝ} (hb : 0 ≤ b) (y : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) : 0 ≤ totalPot b y seen := by
  refine sum_nonneg fun q _ => ?_
  cases seen q with
  | unseen => exact le_refl 0
  | seenFirst _ =>
    simp only [pairPot]
    split_ifs <;> linarith
  | seenBoth _ => exact le_refl 0

private theorem totalPot_unseen {d : ℕ} (b : ℝ) (y : (Fin d → Bool) → Bool) :
    totalPot b y (fun _ => .unseen) = 0 := by
  simp only [totalPot, pairPot, sum_const_zero]

private theorem totalPot_update {d : ℕ} (b : ℝ) (y : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) (q : Fin d → Bool) (st : PairState) :
    totalPot b y (Function.update seen q st) =
      totalPot b y seen - pairPot b (y q) (seen q) + pairPot b (y q) st := by
  rw [totalPot, totalPot,
    Finset.sum_apply_update_eq_add_sub_of_mem (mem_univ q) (fun q' s => pairPot b (y q') s)]
  ring

/-- On a `y q = false` coordinate, averaging a two-value indicator on `r q = v` over `agreeSet`
gives `(c₁ + c₂) / 2`. -/
private theorem expect_agreeSet_ite_of_y_false {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool} (hyq : y q = false)
    (v : Bool) (c₁ c₂ : ℝ) :
    𝔼 r ∈ agreeSet y seen r₀, (if r q = v then c₁ else c₂) = (c₁ + c₂) / 2 := by
  rw [expect_agreeSet_split (Or.inl hyq) v]
  have h1 : 𝔼 r ∈ (agreeSet y seen r₀).filter (fun r => r q = v),
      (if r q = v then c₁ else c₂) = c₁ := by
    trans (𝔼 _r ∈ (agreeSet y seen r₀).filter (fun r => r q = v), c₁)
    · exact expect_congr rfl fun r hr => by simp only [(mem_filter.1 hr).2, ↓reduceIte]
    · exact expect_const (agreeSet_filter_nonempty_of_free (Or.inl hyq) v) c₁
  have h2 : 𝔼 r ∈ (agreeSet y seen r₀).filter (fun r => r q = !v),
      (if r q = v then c₁ else c₂) = c₂ := by
    have hne_v : ∀ r ∈ (agreeSet y seen r₀).filter (fun r => r q = !v), r q ≠ v := by
      intro r hr hEq
      have hns := (mem_filter.1 hr).2
      rw [hEq] at hns
      revert hns
      cases v <;> decide
    trans (𝔼 _r ∈ (agreeSet y seen r₀).filter (fun r => r q = !v), c₂)
    · exact expect_congr rfl fun r hr => by simp only [hne_v r hr, ↓reduceIte]
    · exact expect_const (agreeSet_filter_nonempty_of_free (Or.inl hyq) (!v)) c₂
  rw [h1, h2]

private theorem weightedCost_node_liftInput_of_y_false {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r : (Fin d → Bool) → Bool}
    (hyq : y (Fin.init p) = false) :
    weightedCost a b (.node p t₀ t₁) (liftInput y r) = b + weightedCost a b t₁ (liftInput y r) := by
  have hbit : liftInput y r p = true := by
    simp only [liftInput, hyq, Bool.false_eq_true, ↓reduceIte]
  simp only [weightedCost_node, hbit, ↓reduceIte]

private theorem simTreeAux_step_of_y_false {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {st : PairState}
    {stepCost : ((Fin d → Bool) → Bool) → ℝ} (hyq : y (Fin.init p) = false)
    (hok' : StateOk y r₀ (Function.update seen (Fin.init p) st))
    (hsim : ∀ r, weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
      stepCost r +
        weightedCost (2 * b) (a + b / 2)
          (simTreeAux r (Function.update seen (Fin.init p) st) t₁) y)
    (havg : 𝔼 r ∈ agreeSet y seen r₀, stepCost r = b)
    (ih₁ : ∀ r₀' seen', StateOk y r₀' seen' →
      𝔼 r ∈ agreeSet y seen' r₀', weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₁) y ≤
        (𝔼 r ∈ agreeSet y seen' r₀', weightedCost a b t₁ (liftInput y r)) + totalPot b y seen') :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  have hset : agreeSet y (Function.update seen (Fin.init p) st) r₀ = agreeSet y seen r₀ :=
    agreeSet_update_of_y_false hyq st
  have hpot : totalPot b y (Function.update seen (Fin.init p) st) = totalPot b y seen := by
    rw [totalPot_update, hyq]
    cases seen (Fin.init p) <;> cases st <;>
      simp only [pairPot, Bool.false_eq_true, ↓reduceIte, sub_zero, add_zero]
  have hih := ih₁ r₀ (Function.update seen (Fin.init p) st) hok'
  rw [hset, hpot] at hih
  calc 𝔼 r ∈ agreeSet y seen r₀,
          weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y
      = (𝔼 r ∈ agreeSet y seen r₀, stepCost r) +
          𝔼 r ∈ agreeSet y seen r₀,
            weightedCost (2 * b) (a + b / 2)
              (simTreeAux r (Function.update seen (Fin.init p) st) t₁) y := by
        rw [expect_congr rfl fun r _ => hsim r, expect_add_distrib]
    _ = b + 𝔼 r ∈ agreeSet y seen r₀,
          weightedCost (2 * b) (a + b / 2)
            (simTreeAux r (Function.update seen (Fin.init p) st) t₁) y := by rw [havg]
    _ ≤ b + ((𝔼 r ∈ agreeSet y seen r₀, weightedCost a b t₁ (liftInput y r)) +
          totalPot b y seen) := by linarith
    _ = (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
          totalPot b y seen := by
        rw [expect_congr rfl fun r _ => weightedCost_node_liftInput_of_y_false hyq,
          expect_add_distrib, expect_const (agreeSet_nonempty y seen r₀)]
        ring

private theorem simTreeAux_step_unseen_false {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen)
    (hsq : seen (Fin.init p) = .unseen) (hyq : y (Fin.init p) = false)
    (ih₁ : ∀ r₀' seen', StateOk y r₀' seen' →
      𝔼 r ∈ agreeSet y seen' r₀', weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₁) y ≤
        (𝔼 r ∈ agreeSet y seen' r₀', weightedCost a b t₁ (liftInput y r)) + totalPot b y seen') :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  let q := Fin.init p
  let s := p (Fin.last d)
  refine simTreeAux_step_of_y_false hyq
    (st := .seenFirst s) (stepCost := fun r => if r q = s then (0 : ℝ) else 2 * b)
    (stateOk_update_seenFirst hok q s fun h => Bool.noConfusion (hyq.symm.trans h))
    (fun r => ?_) ?_ ih₁
  · dsimp only [simTreeAux]
    rw [show seen (Fin.init p) = .unseen from hsq]
    by_cases hrs : r q = s
    · simp only [show r (Fin.init p) = p (Fin.last d) from hrs, ↓reduceIte, zero_add, q, s]
    · simp only [show ¬ r (Fin.init p) = p (Fin.last d) from hrs, ↓reduceIte, weightedCost_node,
        show y (Fin.init p) = false from hyq, Bool.false_eq_true, q, s]
  · rw [expect_agreeSet_ite_of_y_false hyq s 0 (2 * b)]
    ring

private theorem simTreeAux_step_unseen_true_eq {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen)
    (hsq : seen (Fin.init p) = .unseen) (hyq : y (Fin.init p) = true)
    (ih₁ : ∀ r₀' seen', StateOk y r₀' seen' →
      𝔼 r ∈ agreeSet y seen' r₀', weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₁) y ≤
        (𝔼 r ∈ agreeSet y seen' r₀', weightedCost a b t₁ (liftInput y r)) + totalPot b y seen') :
    let q := Fin.init p
    let s := p (Fin.last d)
    let seen₁ := Function.update seen q (.seenFirst s)
    let r₁ := Function.update r₀ q s
    𝔼 r ∈ agreeSet y seen₁ r₁,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen₁ r₁, weightedCost a b (.node p t₀ t₁) (liftInput y r)) -
        b / 2 + totalPot b y seen := by
  intro q s seen₁ r₁
  have hok₁ : StateOk y r₁ seen₁ :=
    stateOk_update_seenFirst (stateOk_update_coin_of_unseen hok hsq s) q s
      fun _ => Function.update_self ..
  have hpot₁ : totalPot b y seen₁ = totalPot b y seen + b / 2 := by
    rw [totalPot_update, hsq, hyq]
    simp only [pairPot, ↓reduceIte, sub_zero]
  have hr_eq : ∀ r ∈ agreeSet y seen₁ r₁, r q = s := fun r hr => by
    have hne1 : seen₁ q ≠ .unseen := by
      dsimp only [seen₁]
      rw [Function.update_self]
      intro h
      cases h
    have h1 := (mem_filter.1 hr).2 q hyq hne1
    dsimp only [r₁] at h1
    rwa [Function.update_self] at h1
  have hsim₁ : ∀ r ∈ agreeSet y seen₁ r₁,
      weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen₁ t₁) y := fun r hr => by
    dsimp only [simTreeAux]
    rw [show seen (Fin.init p) = .unseen from hsq]
    simp only [show r (Fin.init p) = p (Fin.last d) from hr_eq r hr, ↓reduceIte, seen₁, q, s]
  have hA₁ : ∀ r ∈ agreeSet y seen₁ r₁,
      weightedCost a b (.node p t₀ t₁) (liftInput y r) =
        b + weightedCost a b t₁ (liftInput y r) := fun r hr => by
    have hbit : liftInput y r p = true := by
      simp only [liftInput, show y (Fin.init p) = true from hyq,
        show r (Fin.init p) = p (Fin.last d) from hr_eq r hr, beq_self_eq_true, ↓reduceIte]
    simp only [weightedCost_node, hbit, ↓reduceIte]
  rw [expect_congr rfl hsim₁, expect_congr rfl hA₁, expect_add_distrib,
    expect_const (agreeSet_nonempty y seen₁ r₁)]
  have hih₁ := ih₁ r₁ seen₁ hok₁
  rw [hpot₁] at hih₁
  linarith

private theorem simTreeAux_step_unseen_true_ne {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen)
    (hsq : seen (Fin.init p) = .unseen) (hyq : y (Fin.init p) = true)
    (ih₀ : ∀ r₀' seen', StateOk y r₀' seen' →
      𝔼 r ∈ agreeSet y seen' r₀', weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₀) y ≤
        (𝔼 r ∈ agreeSet y seen' r₀', weightedCost a b t₀ (liftInput y r)) + totalPot b y seen') :
    let q := Fin.init p
    let s := p (Fin.last d)
    let seen₂ := Function.update seen q (.seenBoth true)
    let r₂ := Function.update r₀ q (!s)
    𝔼 r ∈ agreeSet y seen₂ r₂,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen₂ r₂, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        b / 2 + totalPot b y seen := by
  intro q s seen₂ r₂
  have hok₂ : StateOk y r₂ seen₂ :=
    stateOk_update_seenBoth (stateOk_update_coin_of_unseen hok hsq (!s)) q true hyq.symm
  have hpot₂ : totalPot b y seen₂ = totalPot b y seen := by
    rw [totalPot_update, hsq, hyq]
    simp only [pairPot, sub_zero, add_zero]
  have hr_ne : ∀ r ∈ agreeSet y seen₂ r₂, r q ≠ s := fun r hr hEq => by
    have hne2 : seen₂ q ≠ .unseen := by
      dsimp only [seen₂]
      rw [Function.update_self]
      intro h
      cases h
    have hns := (mem_filter.1 hr).2 q hyq hne2
    dsimp only [r₂] at hns
    rw [Function.update_self, hEq] at hns
    revert hns
    cases s <;> decide
  have hsim₂ : ∀ r ∈ agreeSet y seen₂ r₂,
      weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
        (a + b / 2) + weightedCost (2 * b) (a + b / 2) (simTreeAux r seen₂ t₀) y := fun r hr => by
    dsimp only [simTreeAux]
    rw [show seen (Fin.init p) = .unseen from hsq]
    simp only [show ¬ r (Fin.init p) = p (Fin.last d) from hr_ne r hr, ↓reduceIte,
      weightedCost_node, show y (Fin.init p) = true from hyq, seen₂, q]
  have hA₂ : ∀ r ∈ agreeSet y seen₂ r₂,
      weightedCost a b (.node p t₀ t₁) (liftInput y r) =
        a + weightedCost a b t₀ (liftInput y r) := fun r hr => by
    have hbit : liftInput y r p = false := by
      simp only [liftInput, show y (Fin.init p) = true from hyq, ↓reduceIte]
      exact beq_eq_false_iff_ne.2 (Ne.symm (hr_ne r hr))
    simp only [weightedCost_node, hbit, Bool.false_eq_true, ↓reduceIte]
  rw [expect_congr rfl hsim₂, expect_add_distrib, expect_const (agreeSet_nonempty y seen₂ r₂),
    expect_congr rfl hA₂, expect_add_distrib, expect_const (agreeSet_nonempty y seen₂ r₂)]
  have hih₂ := ih₀ r₂ seen₂ hok₂
  rw [hpot₂] at hih₂
  linarith

private theorem simTreeAux_step_seenFirst_eq {d : ℕ} {a b : ℝ} (hb : 0 ≤ b) {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen) {s₀ : Bool}
    (hsq : seen (Fin.init p) = .seenFirst s₀) (hss₀ : p (Fin.last d) = s₀)
    (ih₁ : 𝔼 r ∈ agreeSet y seen r₀, weightedCost (2 * b) (a + b / 2) (simTreeAux r seen t₁) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b t₁ (liftInput y r)) + totalPot b y seen) :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  have hsim (r : (Fin d → Bool) → Bool) :
      weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen t₁) y := by
    dsimp only [simTreeAux]
    rw [hsq]
    simp only [hss₀, ↓reduceIte]
  have hA : ∀ r ∈ agreeSet y seen r₀,
      weightedCost a b (.node p t₀ t₁) (liftInput y r) =
        b + weightedCost a b t₁ (liftInput y r) := fun r hr => by
    have hbit : liftInput y r p = true := by
      simp only [liftInput]
      cases hyq : y (Fin.init p) with
      | false => rfl
      | true =>
        have hrq : r (Fin.init p) = r₀ (Fin.init p) :=
          (mem_filter.1 hr).2 (Fin.init p) hyq (fun h => PairState.noConfusion (hsq.symm.trans h))
        have hr0 : r₀ (Fin.init p) = s₀ := hok.1 (Fin.init p) s₀ hsq hyq
        simp only [↓reduceIte, hss₀, hrq.trans hr0, beq_self_eq_true]
    simp only [weightedCost_node, hbit, ↓reduceIte]
  rw [expect_congr rfl fun r _ => hsim r, expect_congr rfl hA, expect_add_distrib,
    expect_const (agreeSet_nonempty y seen r₀)]
  linarith

private theorem simTreeAux_step_seenFirst_ne_false {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen) {s₀ : Bool}
    (hsq : seen (Fin.init p) = .seenFirst s₀) (hss₀ : p (Fin.last d) ≠ s₀)
    (hyq : y (Fin.init p) = false)
    (ih₁ : ∀ r₀' seen', StateOk y r₀' seen' →
      𝔼 r ∈ agreeSet y seen' r₀', weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₁) y ≤
        (𝔼 r ∈ agreeSet y seen' r₀', weightedCost a b t₁ (liftInput y r)) + totalPot b y seen') :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  let q := Fin.init p
  refine simTreeAux_step_of_y_false hyq
    (st := .seenBoth false) (stepCost := fun r => if r q = s₀ then (2 * b : ℝ) else 0)
    (stateOk_update_seenBoth hok q false hyq.symm) (fun r => ?_) ?_ ih₁
  · dsimp only [simTreeAux]
    rw [show seen (Fin.init p) = .seenFirst s₀ from hsq]
    simp only [hss₀, ↓reduceIte]
    by_cases hrs₀ : r q = s₀
    · simp only [show r (Fin.init p) = s₀ from hrs₀, ↓reduceIte, weightedCost_node,
        show y (Fin.init p) = false from hyq, Bool.false_eq_true, q]
    · simp only [show ¬ r (Fin.init p) = s₀ from hrs₀, ↓reduceIte, zero_add, q]
  · rw [expect_agreeSet_ite_of_y_false hyq s₀ (2 * b) 0]
    ring

private theorem simTreeAux_step_seenFirst_ne_true {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen) {s₀ : Bool}
    (hsq : seen (Fin.init p) = .seenFirst s₀) (hss₀ : p (Fin.last d) ≠ s₀)
    (hyq : y (Fin.init p) = true)
    (ih₀ : ∀ r₀' seen', StateOk y r₀' seen' →
      𝔼 r ∈ agreeSet y seen' r₀', weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₀) y ≤
        (𝔼 r ∈ agreeSet y seen' r₀', weightedCost a b t₀ (liftInput y r)) + totalPot b y seen') :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  let q := Fin.init p
  set seen' := Function.update seen q (.seenBoth true)
  have hok' : StateOk y r₀ seen' := stateOk_update_seenBoth hok q true hyq.symm
  have hset : agreeSet y seen' r₀ = agreeSet y seen r₀ :=
    agreeSet_update_of_ne_unseen
      (fun h => PairState.noConfusion (hsq.symm.trans h)) (fun h => by cases h)
  have hpot : totalPot b y seen' = totalPot b y seen - b / 2 := by
    rw [totalPot_update, hsq, hyq]
    simp only [pairPot, ↓reduceIte, add_zero]
  have hr_eq : ∀ r ∈ agreeSet y seen r₀, r q = s₀ := fun r hr => by
    have hrq := (mem_filter.1 hr).2 q hyq (fun h => PairState.noConfusion (hsq.symm.trans h))
    exact hrq.trans (hok.1 q s₀ hsq hyq)
  have hsim : ∀ r ∈ agreeSet y seen r₀,
      weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
        (a + b / 2) + weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₀) y := fun r hr => by
    dsimp only [simTreeAux]
    rw [show seen (Fin.init p) = .seenFirst s₀ from hsq]
    simp only [hss₀, show r (Fin.init p) = s₀ from hr_eq r hr, ↓reduceIte, weightedCost_node,
      show y (Fin.init p) = true from hyq, seen', q]
  have hA : ∀ r ∈ agreeSet y seen r₀,
      weightedCost a b (.node p t₀ t₁) (liftInput y r) =
        a + weightedCost a b t₀ (liftInput y r) := fun r hr => by
    have hbit : liftInput y r p = false := by
      simp only [liftInput, show y (Fin.init p) = true from hyq,
        show r (Fin.init p) = s₀ from hr_eq r hr, ↓reduceIte]
      exact beq_eq_false_iff_ne.2 hss₀
    simp only [weightedCost_node, hbit, Bool.false_eq_true, ↓reduceIte]
  rw [expect_congr rfl hsim, expect_add_distrib, expect_const (agreeSet_nonempty y seen r₀),
    expect_congr rfl hA, expect_add_distrib, expect_const (agreeSet_nonempty y seen r₀)]
  have hih := ih₀ r₀ seen' hok'
  rw [hset, hpot] at hih
  linarith

private theorem simTreeAux_step_seenBoth_false {d : ℕ} {a b : ℝ} (hb : 0 ≤ b)
    {p : Fin (d + 1) → Bool} {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool}
    {y r₀ : (Fin d → Bool) → Bool} {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen)
    {yVal : Bool} (hsq : seen (Fin.init p) = .seenBoth yVal) (hyq : y (Fin.init p) = false)
    (ih₁ : 𝔼 r ∈ agreeSet y seen r₀, weightedCost (2 * b) (a + b / 2) (simTreeAux r seen t₁) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b t₁ (liftInput y r)) + totalPot b y seen) :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  have hyVal : yVal = y (Fin.init p) := hok.2 (Fin.init p) yVal hsq
  have hsim (r : (Fin d → Bool) → Bool) :
      weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen t₁) y := by
    dsimp only [simTreeAux]
    rw [hsq]
    simp only [hyVal, hyq, Bool.false_eq_true, ↓reduceIte]
  rw [expect_congr rfl fun r _ => hsim r,
    expect_congr rfl fun r _ => weightedCost_node_liftInput_of_y_false hyq,
    expect_add_distrib, expect_const (agreeSet_nonempty y seen r₀)]
  linarith

private theorem simTreeAux_step_seenBoth_true {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : Fin (d + 1) → Bool} {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool}
    {y r₀ : (Fin d → Bool) → Bool} {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen)
    {yVal : Bool} (hsq : seen (Fin.init p) = .seenBoth yVal) (hyq : y (Fin.init p) = true)
    (ih₀ : 𝔼 r ∈ agreeSet y seen r₀, weightedCost (2 * b) (a + b / 2) (simTreeAux r seen t₀) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b t₀ (liftInput y r)) + totalPot b y seen)
    (ih₁ : 𝔼 r ∈ agreeSet y seen r₀, weightedCost (2 * b) (a + b / 2) (simTreeAux r seen t₁) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b t₁ (liftInput y r)) + totalPot b y seen) :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  have hyVal : yVal = y (Fin.init p) := hok.2 (Fin.init p) yVal hsq
  have hr_eq : ∀ r ∈ agreeSet y seen r₀, r (Fin.init p) = r₀ (Fin.init p) := fun r hr =>
    (mem_filter.1 hr).2 (Fin.init p) hyq (fun h => PairState.noConfusion (hsq.symm.trans h))
  set bit : Bool := (p (Fin.last d) == r₀ (Fin.init p))
  have hbit : ∀ r ∈ agreeSet y seen r₀, liftInput y r p = bit := fun r hr => by
    simp only [liftInput, hyq, hr_eq r hr, ↓reduceIte, bit]
  have hsim : ∀ r ∈ agreeSet y seen r₀,
      weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
        weightedCost (2 * b) (a + b / 2)
          (simTreeAux r seen (if bit = true then t₁ else t₀)) y := fun r hr => by
    dsimp only [simTreeAux]
    rw [hsq]
    simp only [hyVal, hyq, hr_eq r hr, ↓reduceIte, bit, apply_ite (simTreeAux r seen)]
  have hA : ∀ r ∈ agreeSet y seen r₀,
      weightedCost a b (.node p t₀ t₁) (liftInput y r) =
        (if bit = true then b else a) +
          weightedCost a b (if bit = true then t₁ else t₀) (liftInput y r) := fun r hr => by
    simp only [weightedCost_node, hbit r hr]
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rw [expect_congr rfl hsim, expect_congr rfl hA, expect_add_distrib,
    expect_const (agreeSet_nonempty y seen r₀)]
  cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

private theorem expect_weightedCost_simTreeAux_le {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (A : DecisionTree (Fin (d + 1) → Bool) Bool) (y r₀ : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) (hok : StateOk y r₀ seen) :
    𝔼 r ∈ agreeSet y seen r₀, weightedCost (2 * b) (a + b / 2) (simTreeAux r seen A) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b A (liftInput y r)) + totalPot b y seen := by
  induction A generalizing seen r₀ with
  | leaf c =>
    simp only [simTreeAux, weightedCost_leaf, expect_const_zero, zero_add]
    exact totalPot_nonneg hb y seen
  | node p t₀ t₁ ih₀ ih₁ =>
    cases hsq : seen (Fin.init p) with
    | unseen =>
      cases hyq : y (Fin.init p) with
      | false => exact simTreeAux_step_unseen_false hok hsq hyq ih₁
      | true =>
        have hH₁ := agreeSet_filter_eq_update (r₀ := r₀) hyq hsq (p (Fin.last d))
          (st := .seenFirst (p (Fin.last d))) (fun h => by cases h)
        have hH₂ := agreeSet_filter_eq_update (r₀ := r₀) hyq hsq (!(p (Fin.last d)))
          (st := .seenBoth true) (fun h => by cases h)
        have h1 := simTreeAux_step_unseen_true_eq (t₀ := t₀) hok hsq hyq ih₁
        have h2 := simTreeAux_step_unseen_true_ne (t₁ := t₁) hok hsq hyq ih₀
        rw [expect_agreeSet_split (Or.inr hsq) (p (Fin.last d)),
          expect_agreeSet_split (Or.inr hsq) (p (Fin.last d)), hH₁, hH₂]
        linarith
    | seenFirst s₀ =>
      by_cases hss₀ : p (Fin.last d) = s₀
      · exact simTreeAux_step_seenFirst_eq hb hok hsq hss₀ (ih₁ r₀ seen hok)
      · cases hyq : y (Fin.init p) with
        | false => exact simTreeAux_step_seenFirst_ne_false hok hsq hss₀ hyq ih₁
        | true => exact simTreeAux_step_seenFirst_ne_true hok hsq hss₀ hyq ih₀
    | seenBoth yVal =>
      cases hyq : y (Fin.init p) with
      | false => exact simTreeAux_step_seenBoth_false hb hok hsq hyq (ih₁ r₀ seen hok)
      | true =>
        exact simTreeAux_step_seenBoth_true ha hb hok hsq hyq (ih₀ r₀ seen hok) (ih₁ r₀ seen hok)

/-- **One-step weighted-cost contraction for deterministic trees**: averaging over uniform coins
`r`, the lazy simulation `simTree A r` with weights `(2 * b, a + b / 2)` costs at most `A` on
`liftInput y r` with weights `(a, b)` [SaksWigderson1986]. -/
theorem expect_weightedCost_simTree_le {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (A : DecisionTree (Fin (d + 1) → Bool) Bool) (y : (Fin d → Bool) → Bool) :
    𝔼 r, weightedCost (2 * b) (a + b / 2) (simTree A r) y ≤
      𝔼 r, weightedCost a b A (liftInput y r) := by
  have h := expect_weightedCost_simTreeAux_le ha hb A y (fun _ => false) (fun _ => .unseen)
    (stateOk_unseen y _)
  rw [agreeSet_unseen, totalPot_unseen, add_zero] at h
  exact h

/-! ### Lifting the lazy simulation to randomized decision trees -/

private theorem sum_finset_sum_finsupp {α β : Type*} (S : Finset α)
    (f : α → β →₀ ℝ) (g : β → ℝ) :
    (∑ a ∈ S, f a).sum (fun b w => w * g b) = ∑ a ∈ S, (f a).sum (fun b w => w * g b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty, Finsupp.sum_zero_index]
  | insert a S ha ih =>
    rw [sum_insert ha, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      sum_insert ha, ih]

private theorem finset_sum_finsupp_apply {α β : Type*} (S : Finset α) (f : α → β →₀ ℝ) (b : β) :
    (∑ a ∈ S, f a) b = ∑ a ∈ S, f a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty, FunLike.coe_zero, Pi.zero_apply]
  | insert a S ha ih =>
    rw [sum_insert ha, add_apply, sum_insert ha, ih]

private theorem sum_simRandWeights {d : ℕ}
    (μ : RandomizedDecisionTree (Fin (d + 1) → Bool) Bool)
    (g : DecisionTree (Fin d → Bool) Bool → ℝ) :
    (μ.weights.sum fun t w =>
        ∑ r : (Fin d → Bool) → Bool,
          Finsupp.single (simTree t r) (w * (Fintype.card ((Fin d → Bool) → Bool) : ℝ)⁻¹)).sum
        (fun t' w' => w' * g t') =
      μ.weights.sum fun t w => w * 𝔼 r, g (simTree t r) := by
  rw [Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  rw [sum_finset_sum_finsupp]
  have hsingle (r : (Fin d → Bool) → Bool) :
      (Finsupp.single (simTree t r)
          (μ.weights t * (Fintype.card ((Fin d → Bool) → Bool) : ℝ)⁻¹)).sum
          (fun t' w' => w' * g t') =
        μ.weights t * (Fintype.card ((Fin d → Bool) → Bool) : ℝ)⁻¹ * g (simTree t r) :=
    Finsupp.sum_single_index (zero_mul (g (simTree t r)))
  sum_ring [hsingle, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]

/-- Lazy one-step bottom-up simulation of a randomized decision tree `μ` on `Fin (d + 1) → Bool`:
draw `t ~ μ` and a uniform coin vector `r : (Fin d → Bool) → Bool`, and run `simTree t r`. -/
noncomputable def simRand {d : ℕ}
    (μ : RandomizedDecisionTree (Fin (d + 1) → Bool) Bool) :
    RandomizedDecisionTree (Fin d → Bool) Bool where
  weights := μ.weights.sum fun t w =>
    ∑ r : (Fin d → Bool) → Bool,
      Finsupp.single (simTree t r) (w * (Fintype.card ((Fin d → Bool) → Bool) : ℝ)⁻¹)
  nonneg t' := by
    classical
    rw [Finsupp.sum_apply]
    refine sum_nonneg fun t _ => ?_
    dsimp only
    rw [finset_sum_finsupp_apply]
    refine sum_nonneg fun r _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact mul_nonneg (μ.weights_nonneg t) (inv_nonneg.2 (Nat.cast_nonneg _))
    · exact le_refl 0
  total := by
    have h := sum_simRandWeights μ (fun _ => (1 : ℝ))
    simp only [mul_one, expect_const (univ_nonempty (α := (Fin d → Bool) → Bool)) (1 : ℝ)] at h
    rw [h]
    exact μ.total

/-- The error probability of `simRand μ` on `y` is the average of `μ`'s error probability over
the lifted inputs `liftInput y r`. -/
theorem errorProb_simRand {d : ℕ} (μ : RandomizedDecisionTree (Fin (d + 1) → Bool) Bool)
    (y : (Fin d → Bool) → Bool) :
    (simRand μ).errorProb (nandTree d) y =
      𝔼 r, μ.errorProb (nandTree (d + 1)) (liftInput y r) := by
  rw [errorProb_eq_sum, simRand, sum_simRandWeights]
  have h2 (r : (Fin d → Bool) → Bool) :
      μ.errorProb (nandTree (d + 1)) (liftInput y r) =
        μ.weights.sum fun t w =>
          w * (if t.eval (liftInput y r) = nandTree (d + 1) (liftInput y r) then (0 : ℝ) else 1) :=
    errorProb_eq_sum μ (nandTree (d + 1)) (liftInput y r)
  rw [expect_congr rfl fun r _ => h2 r]
  simp only [Finsupp.sum, expect_sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_expect]
  congr 1
  refine expect_congr rfl fun r _ => ?_
  rw [eval_simTree, nandTree_liftInput]

/-- `simRand` preserves any worst-case error bound `ε` on `nandTree`. -/
theorem computes_simRand {d : ℕ} {ε : ℝ}
    {μ : RandomizedDecisionTree (Fin (d + 1) → Bool) Bool}
    (hμ : μ.Computes ε (nandTree (d + 1))) :
    (simRand μ).Computes ε (nandTree d) := by
  intro y
  rw [errorProb_simRand]
  calc 𝔼 r, μ.errorProb (nandTree (d + 1)) (liftInput y r)
      ≤ 𝔼 _r : (Fin d → Bool) → Bool, ε :=
        expect_le_expect fun r _ => hμ (liftInput y r)
    _ = ε := expect_const univ_nonempty ε

/-- One-step weighted expected-cost contraction for randomized decision trees. -/
theorem weightedExpectedCost_simRand_le {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (μ : RandomizedDecisionTree (Fin (d + 1) → Bool) Bool) (y : (Fin d → Bool) → Bool) :
    weightedExpectedCost (2 * b) (a + b / 2) (simRand μ) y ≤
      𝔼 r, weightedExpectedCost a b μ (liftInput y r) := by
  rw [weightedExpectedCost, simRand, sum_simRandWeights]
  have hstep :
      μ.weights.sum (fun t w => w * 𝔼 r, weightedCost (2 * b) (a + b / 2) (simTree t r) y) ≤
      μ.weights.sum (fun t w => w * 𝔼 r, weightedCost a b t (liftInput y r)) := by
    refine sum_le_sum fun t _ => ?_
    exact mul_le_mul_of_nonneg_left (expect_weightedCost_simTree_le ha hb t y) (μ.weights_nonneg t)
  refine hstep.trans_eq ?_
  simp only [weightedExpectedCost, Finsupp.sum, expect_sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_expect]

/-- Worst-case form of the one-step weighted expected-cost contraction. -/
theorem weightedExpectedCost_simRand_le_of_forall {d : ℕ} {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {μ : RandomizedDecisionTree (Fin (d + 1) → Bool) Bool}
    (hC : ∀ x, weightedExpectedCost a b μ x ≤ C) (y : (Fin d → Bool) → Bool) :
    weightedExpectedCost (2 * b) (a + b / 2) (simRand μ) y ≤ C := by
  calc weightedExpectedCost (2 * b) (a + b / 2) (simRand μ) y
      ≤ 𝔼 r, weightedExpectedCost a b μ (liftInput y r) :=
        weightedExpectedCost_simRand_le ha hb μ y
    _ ≤ 𝔼 _r : (Fin d → Bool) → Bool, C := expect_le_expect fun r _ => hC (liftInput y r)
    _ = C := expect_const univ_nonempty C

/-! ### Single-bit base case (`d = 0`) -/

private def isLeafTree {ι β : Type*} : DecisionTree ι β → Bool
  | .leaf _ => true
  | .node _ _ _ => false

private theorem pNode_mul_le_weightedExpectedCost_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ν : RandomizedDecisionTree (Fin 0 → Bool) Bool) (v : Bool) :
    (ν.weights.sum fun t w => if isLeafTree t then 0 else w) * (if v then b else a) ≤
      weightedExpectedCost a b ν (fun _ => v) := by
  simp only [weightedExpectedCost, Finsupp.sum, sum_mul]
  refine sum_le_sum fun t _ => ?_
  have hw := ν.weights_nonneg t
  cases t with
  | leaf c =>
    simp only [isLeafTree, ↓reduceIte, zero_mul, weightedCost_leaf, mul_zero, le_refl]
  | node i t₀ t₁ =>
    simp only [isLeafTree, Bool.false_eq_true, ↓reduceIte, weightedCost_node]
    cases v with
    | false =>
      have hnonneg := weightedCost_nonneg ha hb t₀ (fun _ => false)
      simp only [Bool.false_eq_true, ↓reduceIte]
      nlinarith
    | true =>
      have hnonneg := weightedCost_nonneg ha hb t₁ (fun _ => true)
      simp only [↓reduceIte]
      nlinarith

/-- **Base case at depth `0`**: any randomized decision tree computing the single-bit function
`nandTree 0` with error at most `ε` makes a query with probability at least `1 - 2 * ε`, hence
incurs weighted expected cost at least `(1 - 2 * ε) * a` on `false` and `(1 - 2 * ε) * b` on
`true`. -/
theorem one_sub_two_mul_le_weightedExpectedCost_zero {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ν : RandomizedDecisionTree (Fin 0 → Bool) Bool} (hν : ν.Computes ε (nandTree 0)) :
    (1 - 2 * ε) * a ≤ weightedExpectedCost a b ν (fun _ => false) ∧
    (1 - 2 * ε) * b ≤ weightedExpectedCost a b ν (fun _ => true) := by
  set pLeaf : ℝ := ν.weights.sum fun t w => if isLeafTree t then w else 0
  set pNode : ℝ := ν.weights.sum fun t w => if isLeafTree t then 0 else w
  have hsum : pLeaf + pNode = 1 := by
    have hadd : pLeaf + pNode = ν.weights.sum fun _ w => w := by
      simp only [pLeaf, pNode, Finsupp.sum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      cases isLeafTree t <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
    rw [hadd, ν.total]
  have hpLeaf_le : pLeaf ≤ 2 * ε := by
    have h0 := hν (fun _ => false)
    have h1 := hν (fun _ => true)
    have hle : pLeaf ≤ ν.errorProb (nandTree 0) (fun _ => false) +
        ν.errorProb (nandTree 0) (fun _ => true) := by
      rw [errorProb_eq_sum, errorProb_eq_sum]
      simp only [pLeaf, Finsupp.sum, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      have hw := ν.weights_nonneg t
      cases t with
      | leaf c =>
        cases c <;> simp only [isLeafTree, eval_leaf, nandTree_zero, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte] <;> linarith
      | node i t₀ t₁ =>
        simp only [isLeafTree, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> linarith
    linarith
  have hpNode_ge : 1 - 2 * ε ≤ pNode := by linarith
  have hfalse := pNode_mul_le_weightedExpectedCost_zero ha hb ν false
  have htrue := pNode_mul_le_weightedExpectedCost_zero ha hb ν true
  simp only [Bool.false_eq_true, ↓reduceIte] at hfalse htrue
  exact ⟨(mul_le_mul_of_nonneg_right hpNode_ge ha).trans hfalse,
    (mul_le_mul_of_nonneg_right hpNode_ge hb).trans htrue⟩

end Cslib.QueryComplexity.NandTree
