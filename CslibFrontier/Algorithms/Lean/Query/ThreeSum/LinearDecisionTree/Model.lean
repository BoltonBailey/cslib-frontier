/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import CslibFrontier.Algorithms.Lean.Query.FreeM.LiftM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Arity-Certified Ternary Linear Sign Query Model

This module defines the `s`-linear ternary sign query model used by deterministic linear decision
trees for 3SUM, Convolution-3SUM, and `k`-SUM over arbitrary ordered abelian groups.

## Main definitions

* `Cslib.Query.ThreeSum.LinearQuery`: an `s`-linear integer query on `n` coordinates with certified
  L1 weight bound `∑ i, (weights i).natAbs ≤ s`.
* `Cslib.Query.ThreeSum.LinearSignQuery`: `FreeM` query signature asking for `compare (q.eval x) 0`.
* `Cslib.Query.ThreeSum.honestLinearOracle`: honest ternary sign oracle for an input vector
  `x : Fin n → G`.
* `Cslib.Query.ThreeSum.weakenLinear`: arity-monotone embedding of `s₁`-linear programs into
  `s₂`-linear programs for `s₁ ≤ s₂`.

## Main results

* `Cslib.Query.ThreeSum.LinearQuery.support_card_le`: every `LinearQuery n s` has support of
  cardinality at most `s`.
* `Cslib.Query.ThreeSum.eval_weakenLinear_oracle`,
  `Cslib.Query.ThreeSum.countQueries_weakenLinear_oracle`,
  `Cslib.Query.ThreeSum.eval_weakenLinear`, `Cslib.Query.ThreeSum.countQueries_weakenLinear`:
  arity weakening preserves both evaluation and query count under arbitrary ternary sign oracles.

## Implementation notes

Certifying the L1 norm `∑ i, (weights i).natAbs ≤ s` rather than only support cardinality prevents
large-coefficient encodings while still implying `support_card_le`. The `eval_*` and
`countQueries_*` equations are registered with `@[simp]` so algebraic expressions in decision-tree
proofs normalize directly to linear combinations of input coordinates `x i`.
-/

public section

namespace Cslib.Query.ThreeSum

/-- An `s`-linear integer query on `n` coordinates: a weight vector `weights : Fin n → ℤ` with
certified L1 norm at most `s`, ensuring both support cardinality at most `s` and that the form
is a signed sum of at most `s` (possibly repeated) coordinates. -/
structure LinearQuery (n s : ℕ) where
  /-- Integer coefficient vector on the `n` input coordinates. -/
  weights : Fin n → ℤ
  /-- L1 norm bound certifying at most `s` signed coordinate occurrences. -/
  l1_norm_le : ∑ i : Fin n, (weights i).natAbs ≤ s

namespace LinearQuery

section Basic

variable {n s s₁ s₂ r : ℕ}

/-- Every `LinearQuery n s` has support of cardinality at most `s`. -/
theorem support_card_le (q : LinearQuery n s) :
    (Finset.univ.filter fun i : Fin n => q.weights i ≠ 0).card ≤ s := by
  rw [Finset.card_filter]
  exact (Finset.sum_le_sum fun i _ => by split_ifs <;> omega).trans q.l1_norm_le

/-- Evaluate a linear query on an input vector `x : Fin n → G`. -/
@[expose] def eval {G : Type*} [AddCommGroup G] (q : LinearQuery n s) (x : Fin n → G) : G :=
  ∑ i : Fin n, q.weights i • x i

/-- The identically zero linear query. -/
@[expose] def zero (n s : ℕ) : LinearQuery n s where
  weights := fun _ => 0
  l1_norm_le := by simp only [Int.natAbs_zero, Finset.sum_const_zero, Nat.zero_le]

/-- Single-coordinate linear query `x i` of arity `1`. -/
@[expose] def coord (i : Fin n) : LinearQuery n 1 where
  weights := fun j => if j = i then 1 else 0
  l1_norm_le := by
    have hsum : (∑ j : Fin n, (if j = i then (1 : ℤ) else 0).natAbs) = 1 := by
      have hterm : ∀ j : Fin n,
          (if j = i then (1 : ℤ) else 0).natAbs = if j = i then 1 else 0 := fun j => by
        split_ifs <;> rfl
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega

/-- Negation of a linear query, preserving arity `s`. -/
@[expose] def neg (q : LinearQuery n s) : LinearQuery n s where
  weights := fun i => -q.weights i
  l1_norm_le := by
    simp only [Int.natAbs_neg]
    exact q.l1_norm_le

/-- Monotonicity of query arity (`s₁ ≤ s₂`). -/
@[expose] def weaken (h : s₁ ≤ s₂) (q : LinearQuery n s₁) : LinearQuery n s₂ where
  weights := q.weights
  l1_norm_le := q.l1_norm_le.trans h

/-- Sum of two linear queries, adding their arity bounds. -/
@[expose] def add (q₁ : LinearQuery n s₁) (q₂ : LinearQuery n s₂) :
    LinearQuery n (s₁ + s₂) where
  weights := fun i => q₁.weights i + q₂.weights i
  l1_norm_le := by
    calc ∑ i : Fin n, (q₁.weights i + q₂.weights i).natAbs
        ≤ ∑ i : Fin n, ((q₁.weights i).natAbs + (q₂.weights i).natAbs) :=
          Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _
      _ = (∑ i : Fin n, (q₁.weights i).natAbs) + (∑ i : Fin n, (q₂.weights i).natAbs) :=
          Finset.sum_add_distrib
      _ ≤ s₁ + s₂ := Nat.add_le_add q₁.l1_norm_le q₂.l1_norm_le

/-- Difference of two linear queries, adding their arity bounds. -/
@[expose] def sub (q₁ : LinearQuery n s₁) (q₂ : LinearQuery n s₂) :
    LinearQuery n (s₁ + s₂) where
  weights := fun i => q₁.weights i - q₂.weights i
  l1_norm_le := by
    calc ∑ i : Fin n, (q₁.weights i - q₂.weights i).natAbs
        ≤ ∑ i : Fin n, ((q₁.weights i).natAbs + (q₂.weights i).natAbs) :=
          Finset.sum_le_sum fun i _ => Int.natAbs_sub_le _ _
      _ = (∑ i : Fin n, (q₁.weights i).natAbs) + (∑ i : Fin n, (q₂.weights i).natAbs) :=
          Finset.sum_add_distrib
      _ ≤ s₁ + s₂ := Nat.add_le_add q₁.l1_norm_le q₂.l1_norm_le

/-- Sum of `r` coordinates `∑ t : Fin r, x (idx t)` as an `r`-linear query. -/
@[expose] def sumCoords (idx : Fin r → Fin n) : LinearQuery n r where
  weights := fun i => ∑ t : Fin r, if i = idx t then (1 : ℤ) else 0
  l1_norm_le := by
    have hnonneg : ∀ i : Fin n,
        (∑ t : Fin r, if i = idx t then (1 : ℤ) else 0).natAbs =
        ∑ t : Fin r, if i = idx t then 1 else 0 := fun i => by
      have hcast : (∑ t : Fin r, if i = idx t then (1 : ℤ) else 0) =
          ((∑ t : Fin r, if i = idx t then (1 : ℕ) else 0 : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> rfl
      rw [hcast, Int.natAbs_natCast]
    simp only [hnonneg]
    rw [Finset.sum_comm]
    have hinner : ∀ t : Fin r, (∑ i : Fin n, if i = idx t then (1 : ℕ) else 0) = 1 := fun t => by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp [hinner]

end Basic

section EvalSimp

variable {n s s₁ s₂ r : ℕ} {G : Type*} [AddCommGroup G]

@[simp] theorem eval_zero (x : Fin n → G) : (zero n s).eval x = 0 := by
  simp only [eval, zero, zero_zsmul, Finset.sum_const_zero]

@[simp] theorem eval_coord (i : Fin n) (x : Fin n → G) : (coord i).eval x = x i := by
  simp [eval, coord, ite_smul]

@[simp] theorem eval_neg (q : LinearQuery n s) (x : Fin n → G) :
    q.neg.eval x = -q.eval x := by
  simp only [eval, neg, neg_zsmul, Finset.sum_neg_distrib]

@[simp] theorem eval_weaken (h : s₁ ≤ s₂) (q : LinearQuery n s₁) (x : Fin n → G) :
    (q.weaken h).eval x = q.eval x := rfl

@[simp] theorem eval_add (q₁ : LinearQuery n s₁) (q₂ : LinearQuery n s₂) (x : Fin n → G) :
    (q₁.add q₂).eval x = q₁.eval x + q₂.eval x := by
  simp only [eval, add, add_zsmul, Finset.sum_add_distrib]

@[simp] theorem eval_sub (q₁ : LinearQuery n s₁) (q₂ : LinearQuery n s₂) (x : Fin n → G) :
    (q₁.sub q₂).eval x = q₁.eval x - q₂.eval x := by
  simp [eval, sub, sub_eq_add_neg, add_zsmul, Finset.sum_add_distrib]

@[simp] theorem eval_sumCoords (idx : Fin r → Fin n) (x : Fin n → G) :
    (sumCoords idx).eval x = ∑ t : Fin r, x (idx t) := by
  simp only [eval, sumCoords, Finset.sum_smul, ite_smul, one_zsmul, zero_zsmul]
  rw [Finset.sum_comm]
  simp

end EvalSimp

end LinearQuery

/-- Ternary sign-query signature for `s`-linear queries on `n` coordinates. -/
inductive LinearSignQuery (n s : ℕ) : Type → Type where
  /-- Ask for `compare (q.eval x) 0` where `q : LinearQuery n s`. -/
  | ask (q : LinearQuery n s) : LinearSignQuery n s Ordering

/-- Lift a single `s`-linear sign query into `FreeM`. -/
@[expose] def LinearSignQuery.askM {n s : ℕ} (q : LinearQuery n s) :
    FreeM (LinearSignQuery n s) Ordering :=
  FreeM.lift (.ask q)

section Oracle

variable {n s s₁ s₂ : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]

/-- Honest ternary sign oracle for an input vector `x : Fin n → G`. -/
@[expose] def honestLinearOracle (x : Fin n → G) : {ι : Type} → LinearSignQuery n s ι → ι
  | _, .ask q => compare (q.eval x) 0

@[simp] theorem eval_askM (x : Fin n → G) (q : LinearQuery n s) :
    (LinearSignQuery.askM q).eval (honestLinearOracle x) = compare (q.eval x) 0 := rfl

@[simp] theorem countQueries_askM (x : Fin n → G) (q : LinearQuery n s) :
    (LinearSignQuery.askM q).countQueries (honestLinearOracle x) = 1 := rfl

/-- Embed a program of arity `s₁` into a program of larger arity `s₂` (`s₁ ≤ s₂`). -/
@[expose] def weakenLinear (h : s₁ ≤ s₂) {α : Type} (p : FreeM (LinearSignQuery n s₁) α) :
    FreeM (LinearSignQuery n s₂) α :=
  p.liftM fun | .ask q => LinearSignQuery.askM (q.weaken h)

/-- Evaluation of `weakenLinear h p` under any general ternary sign oracle `oracle`. -/
theorem eval_weakenLinear_oracle (h : s₁ ≤ s₂) {α : Type}
    (oracle : {ι : Type} → LinearSignQuery n s₂ ι → ι) (p : FreeM (LinearSignQuery n s₁) α) :
    (weakenLinear h p).eval oracle = p.eval fun | .ask q => oracle (.ask (q.weaken h)) := by
  rw [weakenLinear, FreeM.eval_liftM]
  congr 1
  exact funext fun _ => funext fun | .ask _ => rfl

/-- Query count of `weakenLinear h p` under any general ternary sign oracle `oracle`. -/
theorem countQueries_weakenLinear_oracle (h : s₁ ≤ s₂) {α : Type}
    (oracle : {ι : Type} → LinearSignQuery n s₂ ι → ι) (p : FreeM (LinearSignQuery n s₁) α) :
    (weakenLinear h p).countQueries oracle =
      p.countQueries fun | .ask q => oracle (.ask (q.weaken h)) := by
  rw [weakenLinear, FreeM.countQueries, FreeM.cost_liftM]
  congr 1 <;> exact funext fun _ => funext fun | .ask _ => rfl

@[simp] theorem eval_weakenLinear (h : s₁ ≤ s₂) {α : Type} (x : Fin n → G)
    (p : FreeM (LinearSignQuery n s₁) α) :
    (weakenLinear h p).eval (honestLinearOracle x) = p.eval (honestLinearOracle x) :=
  eval_weakenLinear_oracle h (honestLinearOracle x) p

@[simp] theorem countQueries_weakenLinear (h : s₁ ≤ s₂) {α : Type} (x : Fin n → G)
    (p : FreeM (LinearSignQuery n s₁) α) :
    (weakenLinear h p).countQueries (honestLinearOracle x) =
      p.countQueries (honestLinearOracle x) :=
  countQueries_weakenLinear_oracle h (honestLinearOracle x) p

end Oracle

end Cslib.Query.ThreeSum
