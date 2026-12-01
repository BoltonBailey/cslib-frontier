/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Depth-2 Linear Circuits, Combinators, and Disjointness Degree Polynomials

This module defines depth-2 linear circuits over a semiring `R` as finite sums of rank-1
matrices (`Depth2LinearCircuit`), together with their matrix semantics (`evalMatrix`),
wire-weight restrictions (`IsZeroOne`, `IsZeroPMOne`), input/output degrees, total wire count
(`size`), maximum boundary degree (`maxDegree`), and algebraic combinators (`zero`, `add`,
`sumList`, `transpose`, `kronecker`, `reindex`, `restrict`).

It also defines the `2 × 2` disjointness matrix and its Kronecker powers (`disjointnessMatrix`,
`disjointnessPow`), Bernoulli-weighted logarithmic left and right degree polynomials
(`leftDegreePoly`, `rightDegreePoly`), their additivity under Kronecker products
(`leftDegreePoly_tensorDisj`), and the asymptotic size exponent (`sizeExponent`).

## Scope and Provenance

This module provides depth-2 linear circuit and degree-polynomial infrastructure: combinators,
Kronecker powers of the disjointness matrix, the Bernoulli-weighted degree-polynomial tensor
identity, and attainment of the maximum objective on `[0, 1]`. The degree polynomials and the
entropy objective `sizeExponent` follow [Ye2026] (§1.3, Definition 1 and the formula for `σ` in
Theorem 2, pinned to `arXiv:2603.15565v1`). Because `Depth2LinearCircuit R α β` uses the
`Matrix α β R` convention where `α` indexes outputs (rows) and `β` indexes inputs (columns),
Definition 1's input-side polynomial `f` corresponds to Lean's `rightDegreePoly` and its
output-side polynomial `g` corresponds to Lean's `leftDegreePoly`. Theorem 2 in [Ye2026] gives a
size upper bound for a circuit family constructed from a supplied circuit; here the Lean tensor
identity covers positive dimensions and disjointness-computing integer circuits, and the
attainment lemma formalizes the objective and its attainment on `[0, 1]`, leaving the link from
`σ` to the asymptotic size upper bound open.

## Main definitions

- `Cslib.Circuits.Linear.Depth2LinearCircuit`: depth-2 linear circuit over
  a semiring `R` with output (row) layer `α`, input (column) layer `β`, and `mid` middle-layer
  nodes, evaluating to `Matrix α β R`.
- `Cslib.Circuits.Linear.disjointnessPow`: the `n`-th Kronecker power
  `D^{⊗ n}` of the `2 × 2` disjointness matrix `[[1, 1], [1, 0]]`.
- `Cslib.Circuits.Linear.leftDegreePoly`, `rightDegreePoly`,
  `sizeExponent`: Bernoulli-weighted logarithmic degree polynomials and size exponent.
-/

public section

namespace Cslib.Circuits.Linear

open scoped BigOperators Matrix Kronecker

/-- The `2 × 2` disjointness matrix `[[1, 1], [1, 0]]`, indexed by `Bool` with
`false ↦ 0` and `true ↦ 1`. -/
def disjointnessMatrix (R : Type*) [Zero R] [One R] : Matrix Bool Bool R :=
  Matrix.of fun a b ↦ if a && b then 0 else 1

/-- The `n`-th Kronecker power `D^{⊗ n}` of the `2 × 2` disjointness matrix,
indexed by binary vectors `Fin n → Bool`. Entry `(x, y)` is `1` iff `x` and `y` have
disjoint supports (`∀ i, ¬(x i ∧ y i)`), and `0` otherwise. -/
def disjointnessPow (R : Type*) [Zero R] [One R] (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) R :=
  Matrix.of fun x y ↦ if ∀ i, !(x i && y i) then 1 else 0

@[simp]
theorem disjointnessMatrix_apply {R : Type*} [Zero R] [One R] (a b : Bool) :
    disjointnessMatrix R a b = if a && b then 0 else 1 := by
  rfl

@[simp]
theorem disjointnessPow_apply {R : Type*} [Zero R] [One R] {n : ℕ}
    (x y : Fin n → Bool) :
    disjointnessPow R n x y = if ∀ i, !(x i && y i) then 1 else 0 := by
  rfl

theorem disjointnessPow_transpose (R : Type*) [Zero R] [One R] (n : ℕ) :
    (disjointnessPow R n)ᵀ = disjointnessPow R n := by
  ext x y
  simp only [Matrix.transpose_apply, disjointnessPow_apply, Bool.and_comm]

theorem disjointnessPow_zero_right {R : Type*} [Zero R] [One R] {n : ℕ}
    (x : Fin n → Bool) :
    disjointnessPow R n x (fun _ ↦ false) = 1 := by
  simp [disjointnessPow_apply]

theorem disjointnessPow_zero_left {R : Type*} [Zero R] [One R] {n : ℕ}
    (y : Fin n → Bool) :
    disjointnessPow R n (fun _ ↦ false) y = 1 := by
  simp [disjointnessPow_apply]

theorem disjointnessPow_succ_eq_kronecker {R : Type*} [Semiring R] (n : ℕ) :
    disjointnessPow R (n + 1) =
      Matrix.reindex (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool)
        (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool)
        (disjointnessMatrix R ⊗ₖ disjointnessPow R n) := by
  ext x y
  simp only [disjointnessPow_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, disjointnessMatrix_apply, Fin.consEquiv_symm_apply]
  change (if ∀ i : Fin (n + 1), !(x i && y i) then (1 : R) else 0) =
    (if x 0 && y 0 then (0 : R) else 1) *
      (if ∀ i : Fin n, !(x i.succ && y i.succ) then 1 else 0)
  have hiff : (∀ i : Fin (n + 1), (!(x i && y i)) = true) ↔
      (x 0 && y 0) ≠ true ∧ ∀ i : Fin n, (!(x i.succ && y i.succ)) = true := by
    constructor
    · intro h
      refine ⟨fun h0 ↦ ?_, fun i ↦ h i.succ⟩
      have := h 0; rw [h0] at this; cases this
    · rintro ⟨h0, hrest⟩
      refine Fin.cases ?_ hrest
      cases hx : x 0 <;> cases hy : y 0 <;> simp_all
  split_ifs <;> simp_all

/-- Splitting equivalence `(Fin (n₁ + n₂) → Bool) ≃ (Fin n₁ → Bool) × (Fin n₂ → Bool)`. -/
def splitFinBool (n₁ n₂ : ℕ) :
    (Fin (n₁ + n₂) → Bool) ≃ (Fin n₁ → Bool) × (Fin n₂ → Bool) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n₁) (Fin n₂) Bool)

@[simp]
theorem splitFinBool_apply_fst (n₁ n₂ : ℕ) (x : Fin (n₁ + n₂) → Bool) (i : Fin n₁) :
    (splitFinBool n₁ n₂ x).1 i = x (Fin.castAdd n₂ i) := by
  simp [splitFinBool, finSumFinEquiv]

@[simp]
theorem splitFinBool_apply_snd (n₁ n₂ : ℕ) (x : Fin (n₁ + n₂) → Bool) (j : Fin n₂) :
    (splitFinBool n₁ n₂ x).2 j = x (Fin.natAdd n₁ j) := by
  simp [splitFinBool, finSumFinEquiv]

theorem disjointnessPow_add_eq_kronecker {R : Type*} [Semiring R] (n₁ n₂ : ℕ) :
    disjointnessPow R (n₁ + n₂) =
      Matrix.reindex (splitFinBool n₁ n₂).symm (splitFinBool n₁ n₂).symm
        (disjointnessPow R n₁ ⊗ₖ disjointnessPow R n₂) := by
  ext x y
  simp only [disjointnessPow_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Equiv.symm_symm]
  have hiff : (∀ k : Fin (n₁ + n₂), !(x k && y k)) ↔
      (∀ i : Fin n₁, !((splitFinBool n₁ n₂ x).1 i && (splitFinBool n₁ n₂ y).1 i)) ∧
      (∀ j : Fin n₂, !((splitFinBool n₁ n₂ x).2 j && (splitFinBool n₁ n₂ y).2 j)) := by
    constructor
    · intro h
      exact ⟨fun i ↦ by simpa using h (Fin.castAdd n₂ i),
             fun j ↦ by simpa using h (Fin.natAdd n₁ j)⟩
    · rintro ⟨h1, h2⟩ k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simpa using h1 i
      · simpa using h2 j
  have hite : ∀ (p q : Prop) [Decidable p] [Decidable q],
      (if p ∧ q then (1 : R) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
    intro p q _ _
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  rw [if_congr hiff rfl rfl]
  exact hite _ _

/-- Hamming weight of a binary vector `x : Fin n → Bool` via Mathlib's `hammingDist`. -/
private abbrev hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  hammingDist x (fun _ ↦ false)

private theorem hammingWeight_eq_card_filter {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (Finset.univ.filter fun i : Fin n ↦ x i = true).card := by
  simp [hammingWeight, hammingDist]

private theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  simpa [hammingWeight] using hammingDist_le_card_fintype (x := x) (y := fun _ ↦ false)

private theorem hammingWeight_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    hammingWeight (x ∘ π) = hammingWeight x := by
  rw [hammingWeight_eq_card_filter, hammingWeight_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ π.injective h) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro j hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa using hj

private theorem hammingWeight_splitFinBool {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → Bool) :
    hammingWeight x =
      hammingWeight (splitFinBool n₁ n₂ x).1 + hammingWeight (splitFinBool n₁ n₂ x).2 := by
  simp only [hammingWeight_eq_card_filter]
  have h1 : (Finset.univ.filter fun i : Fin (n₁ + n₂) ↦ x i = true).card =
      (Finset.univ.filter fun i : Fin n₁ ⊕ Fin n₂ ↦ x (finSumFinEquiv i) = true).card := by
    refine Finset.card_bij (fun i _ ↦ finSumFinEquiv.symm i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ finSumFinEquiv.symm.injective h) ?_
    · rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by simpa using hi.2⟩
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨finSumFinEquiv j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩,
        finSumFinEquiv.symm_apply_apply j⟩
  rw [h1]
  have hsum : (Finset.univ.filter fun i : Fin n₁ ⊕ Fin n₂ ↦ x (finSumFinEquiv i) = true) =
      (Finset.univ.filter fun i : Fin n₁ ↦ (splitFinBool n₁ n₂ x).1 i = true).map
        ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ.filter fun j : Fin n₂ ↦ (splitFinBool n₁ n₂ x).2 j = true).map
        ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext s
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_map]
    cases s with
    | inl i =>
      simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Sum.inl.injEq,
        reduceCtorEq, and_false, exists_false, or_false, exists_eq_right, Finset.mem_filter,
        splitFinBool_apply_fst]
      rfl
    | inr j =>
      simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Sum.inr.injEq,
        reduceCtorEq, and_false, exists_false, false_or, exists_eq_right, Finset.mem_filter,
        splitFinBool_apply_snd]
      rfl
  rw [hsum, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
    rcases ha with ⟨i, _, rfl⟩
    rcases hb with ⟨j, _, h⟩
    exact Sum.inl_ne_inr h.symm

theorem sum_bernoulli_weight (n : ℕ) (p : ℝ) :
    ∑ x : Fin n → Bool,
      p ^ hammingDist x (fun _ ↦ false) * (1 - p) ^ (n - hammingDist x (fun _ ↦ false)) = 1 := by
  induction n with
  | zero =>
    have : Unique (Fin 0 → Bool) := inferInstance
    simp [hammingDist]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hw : ∀ (b : Bool) (y : Fin n → Bool),
        hammingDist (e (b, y)) (fun _ ↦ false) =
          (if b = true then 1 else 0) + hammingDist y (fun _ ↦ false) := by
      intro b y
      simp only [hammingWeight_eq_card_filter]
      have hcard : (Finset.univ.filter fun i : Fin (n + 1) ↦ e (b, y) i = true).card =
          (Finset.univ.filter fun i : Fin (n + 1) ↦ i = 0 ∧ b = true).card +
          (Finset.univ.filter fun i : Fin (n + 1) ↦ i ≠ 0 ∧ e (b, y) i = true).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext i
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          by_cases hi : i = 0
          · subst hi
            simp [e]
          · simp [hi]
        · rw [Finset.disjoint_left]
          intro a ha hb
          rw [Finset.mem_filter] at ha hb
          exact hb.2.1 ha.2.1
      rw [hcard]
      congr 1
      · by_cases hb : b = true
        · subst hb
          have hset : (Finset.univ.filter fun i : Fin (n + 1) ↦ i = 0 ∧ true = true) = {0} := by
            ext i; rw [Finset.mem_filter, Finset.mem_singleton]; simp
          rw [hset, Finset.card_singleton]; simp
        · have hset : (Finset.univ.filter fun i : Fin (n + 1) ↦ i = 0 ∧ b = true) = ∅ := by
            ext i; rw [Finset.mem_filter]; simp [hb]
          rw [hset, Finset.card_empty]; simp [hb]
      · refine Finset.card_bij (fun i hi ↦ i.pred (Finset.mem_filter.mp hi).2.1)
          (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_)
        · rw [Finset.mem_filter] at hi ⊢
          have hsucc : (i.pred hi.2.1).succ = i := Fin.succ_pred i hi.2.1
          have heval : e (b, y) (i.pred hi.2.1).succ = y (i.pred hi.2.1) := rfl
          rw [hsucc] at heval
          exact ⟨Finset.mem_univ _, heval ▸ hi.2.2⟩
        · have h1 := (Finset.mem_filter.mp hi₁).2.1
          have h2 := (Finset.mem_filter.mp hi₂).2.1
          rw [← Fin.succ_pred i₁ h1, ← Fin.succ_pred i₂ h2, h]
        · rw [Finset.mem_filter] at hj
          refine ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_ne_zero j, hj.2⟩,
            Fin.pred_succ j⟩
    simp only [Fintype.sum_bool, hw, ite_true, Bool.false_eq_true, ite_false, zero_add]
    have htrue : ∑ y : Fin n → Bool,
        p ^ (1 + hammingWeight y) * (1 - p) ^ (n + 1 - (1 + hammingWeight y)) =
        p * ∑ y : Fin n → Bool, p ^ hammingWeight y * (1 - p) ^ (n - hammingWeight y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hsub : n + 1 - (1 + hammingWeight y) = n - hammingWeight y := by omega
      rw [hsub, pow_add, pow_one]
      ring
    have hfalse : ∑ y : Fin n → Bool,
        p ^ hammingWeight y * (1 - p) ^ (n + 1 - hammingWeight y) =
        (1 - p) * ∑ y : Fin n → Bool, p ^ hammingWeight y * (1 - p) ^ (n - hammingWeight y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hle : hammingWeight y ≤ n := hammingWeight_le y
      have hsub : n + 1 - hammingWeight y = (n - hammingWeight y) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [htrue, hfalse, ih]
    ring

/-- A depth-2 linear circuit over a semiring `R` with output (row) layer `α`, input (column) layer
`β`, and `mid` middle-layer nodes, represented by left (output-side) weights `left` and right
(input-side) weights `right` (equivalently a sum of `mid` rank-1 matrices in `Matrix α β R`). -/
@[ext]
public structure Depth2LinearCircuit (R : Type*) (α β : Type*) where
  /-- Number of middle-layer nodes (rank-1 terms). -/
  mid : ℕ
  /-- Left-layer edge weights from middle node `k` to output (row) `i`. -/
  left : Fin mid → α → R
  /-- Right-layer edge weights from input (column) `j` to middle node `k`. -/
  right : Fin mid → β → R

namespace Depth2LinearCircuit

/-- The matrix computed by a depth-2 linear circuit: `∑ k, left k ⊗ right k`. -/
def evalMatrix {R α β : Type*} [Semiring R] (C : Depth2LinearCircuit R α β) :
    Matrix α β R :=
  Matrix.of fun i j ↦ ∑ k : Fin C.mid, C.left k i * C.right k j

@[simp]
theorem evalMatrix_apply {R α β : Type*} [Semiring R] (C : Depth2LinearCircuit R α β)
    (i : α) (j : β) :
    C.evalMatrix i j = ∑ k : Fin C.mid, C.left k i * C.right k j := by
  rfl

/-- `C.Computes A` states that the depth-2 linear circuit `C` computes the matrix `A`. -/
@[expose] def Computes {R α β : Type*} [Semiring R] (C : Depth2LinearCircuit R α β)
    (A : Matrix α β R) : Prop :=
  C.evalMatrix = A

/-- `C.IsZeroOne` holds iff every left and right wire weight lies in `{0, 1}`. -/
@[expose] def IsZeroOne {R α β : Type*} [Zero R] [One R] (C : Depth2LinearCircuit R α β) : Prop :=
  (∀ k i, C.left k i = 0 ∨ C.left k i = 1) ∧ (∀ k j, C.right k j = 0 ∨ C.right k j = 1)

/-- `C.IsZeroPMOne` holds iff every left and right wire weight lies in `{0, 1, -1}`. -/
@[expose] def IsZeroPMOne {R α β : Type*} [Zero R] [One R] [Neg R]
    (C : Depth2LinearCircuit R α β) : Prop :=
  (∀ k i, C.left k i = 0 ∨ C.left k i = 1 ∨ C.left k i = -1) ∧
  (∀ k j, C.right k j = 0 ∨ C.right k j = 1 ∨ C.right k j = -1)

theorem IsZeroOne.isZeroPMOne {R α β : Type*} [Zero R] [One R] [Neg R]
    {C : Depth2LinearCircuit R α β} (h : C.IsZeroOne) : C.IsZeroPMOne :=
  ⟨fun k i ↦ (h.1 k i).imp id Or.inl, fun k j ↦ (h.2 k j).imp id Or.inl⟩

/-- Number of nonzero wires incident to output (row) node `i`. -/
@[expose] def leftDegree {R α β : Type*} [Zero R] [DecidableEq R]
    (C : Depth2LinearCircuit R α β) (i : α) : ℕ :=
  (Finset.univ.filter fun k : Fin C.mid ↦ C.left k i ≠ 0).card

/-- Number of nonzero wires incident to input (column) node `j`. -/
@[expose] def rightDegree {R α β : Type*} [Zero R] [DecidableEq R]
    (C : Depth2LinearCircuit R α β) (j : β) : ℕ :=
  (Finset.univ.filter fun k : Fin C.mid ↦ C.right k j ≠ 0).card

/-- Total wire count of a depth-2 linear circuit. -/
@[expose] def size {R α β : Type*} [Zero R] [DecidableEq R] [Fintype α] [Fintype β]
    (C : Depth2LinearCircuit R α β) : ℕ :=
  (∑ i : α, C.leftDegree i) + (∑ j : β, C.rightDegree j)

/-- Maximum degree over input and output layers. -/
def maxDegree {R α β : Type*} [Zero R] [DecidableEq R] [Fintype α] [Fintype β]
    (C : Depth2LinearCircuit R α β) : ℕ :=
  max (Finset.univ.sup C.leftDegree) (Finset.univ.sup C.rightDegree)

theorem leftDegree_le_maxDegree {R α β : Type*} [Zero R] [DecidableEq R]
    [Fintype α] [Fintype β] (C : Depth2LinearCircuit R α β) (i : α) :
    C.leftDegree i ≤ C.maxDegree :=
  le_trans (Finset.le_sup (f := C.leftDegree) (Finset.mem_univ i)) (le_max_left _ _)

theorem rightDegree_le_maxDegree {R α β : Type*} [Zero R] [DecidableEq R]
    [Fintype α] [Fintype β] (C : Depth2LinearCircuit R α β) (j : β) :
    C.rightDegree j ≤ C.maxDegree :=
  le_trans (Finset.le_sup (f := C.rightDegree) (Finset.mem_univ j)) (le_max_right _ _)

theorem maxDegree_le_iff {R α β : Type*} [Zero R] [DecidableEq R]
    [Fintype α] [Fintype β] {C : Depth2LinearCircuit R α β} {d : ℕ} :
    C.maxDegree ≤ d ↔ (∀ i, C.leftDegree i ≤ d) ∧ (∀ j, C.rightDegree j ≤ d) := by
  simp [maxDegree, Finset.sup_le_iff]

private theorem exists_mid_ne_zero_of_evalMatrix_ne_zero {R α β : Type*} [Semiring R]
    {C : Depth2LinearCircuit R α β} {i : α} {j : β} (h : C.evalMatrix i j ≠ 0) :
    ∃ k : Fin C.mid, C.left k i ≠ 0 ∧ C.right k j ≠ 0 := by
  rw [evalMatrix_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨k, fun h0 ↦ hk (by rw [h0, zero_mul]), fun h0 ↦ hk (by rw [h0, mul_zero])⟩

theorem leftDegree_pos_of_evalMatrix_ne_zero {R α β : Type*} [Semiring R] [DecidableEq R]
    {C : Depth2LinearCircuit R α β} {i : α} {j : β} (h : C.evalMatrix i j ≠ 0) :
    0 < C.leftDegree i := by
  obtain ⟨k, hk, _⟩ := exists_mid_ne_zero_of_evalMatrix_ne_zero h
  exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩

theorem rightDegree_pos_of_evalMatrix_ne_zero {R α β : Type*} [Semiring R] [DecidableEq R]
    {C : Depth2LinearCircuit R α β} {i : α} {j : β} (h : C.evalMatrix i j ≠ 0) :
    0 < C.rightDegree j := by
  obtain ⟨k, _, hk⟩ := exists_mid_ne_zero_of_evalMatrix_ne_zero h
  exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩

theorem leftDegree_pos_of_computes_disjointness {n : ℕ}
    {C : Depth2LinearCircuit ℤ (Fin n → Bool) (Fin n → Bool)}
    (hC : C.Computes (disjointnessPow ℤ n)) (x : Fin n → Bool) :
    0 < C.leftDegree x := by
  apply leftDegree_pos_of_evalMatrix_ne_zero (j := fun _ ↦ false)
  rw [hC, disjointnessPow_zero_right]
  exact one_ne_zero

theorem rightDegree_pos_of_computes_disjointness {n : ℕ}
    {C : Depth2LinearCircuit ℤ (Fin n → Bool) (Fin n → Bool)}
    (hC : C.Computes (disjointnessPow ℤ n)) (y : Fin n → Bool) :
    0 < C.rightDegree y := by
  apply rightDegree_pos_of_evalMatrix_ne_zero (i := fun _ ↦ false)
  rw [hC, disjointnessPow_zero_left]
  exact one_ne_zero

/-- Transpose of a depth-2 linear circuit, swapping left and right layers. -/
def transpose {R α β : Type*} (C : Depth2LinearCircuit R α β) :
    Depth2LinearCircuit R β α where
  mid := C.mid
  left := C.right
  right := C.left

theorem evalMatrix_transpose {R α β : Type*} [CommSemiring R]
    (C : Depth2LinearCircuit R α β) :
    C.transpose.evalMatrix = C.evalMatrixᵀ := by
  ext j i
  simp [transpose, evalMatrix_apply, mul_comm]

theorem Computes.transpose {R α β : Type*} [CommSemiring R]
    {C : Depth2LinearCircuit R α β} {A : Matrix α β R} (hC : C.Computes A) :
    C.transpose.Computes Aᵀ := by
  rw [Computes, evalMatrix_transpose, hC]

theorem IsZeroOne.transpose {R α β : Type*} [Zero R] [One R]
    {C : Depth2LinearCircuit R α β} (h : C.IsZeroOne) : C.transpose.IsZeroOne :=
  ⟨h.2, h.1⟩

theorem IsZeroPMOne.transpose {R α β : Type*} [Zero R] [One R] [Neg R]
    {C : Depth2LinearCircuit R α β} (h : C.IsZeroPMOne) : C.transpose.IsZeroPMOne :=
  ⟨h.2, h.1⟩

@[simp]
theorem leftDegree_transpose {R α β : Type*} [Zero R] [DecidableEq R]
    (C : Depth2LinearCircuit R α β) (j : β) :
    C.transpose.leftDegree j = C.rightDegree j := by
  rfl

@[simp]
theorem rightDegree_transpose {R α β : Type*} [Zero R] [DecidableEq R]
    (C : Depth2LinearCircuit R α β) (i : α) :
    C.transpose.rightDegree i = C.leftDegree i := by
  rfl

/-- Sum of two depth-2 linear circuits (disjoint union of middle layers). -/
def add {R α β : Type*} (C₁ C₂ : Depth2LinearCircuit R α β) :
    Depth2LinearCircuit R α β where
  mid := C₁.mid + C₂.mid
  left k i := Fin.addCases (fun k₁ ↦ C₁.left k₁ i) (fun k₂ ↦ C₂.left k₂ i) k
  right k j := Fin.addCases (fun k₁ ↦ C₁.right k₁ j) (fun k₂ ↦ C₂.right k₂ j) k

theorem evalMatrix_add {R α β : Type*} [Semiring R]
    (C₁ C₂ : Depth2LinearCircuit R α β) :
    (C₁.add C₂).evalMatrix = C₁.evalMatrix + C₂.evalMatrix := by
  ext i j
  simp only [evalMatrix_apply, Matrix.add_apply, add]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp

theorem leftDegree_add {R α β : Type*} [Zero R] [DecidableEq R]
    (C₁ C₂ : Depth2LinearCircuit R α β) (i : α) :
    (C₁.add C₂).leftDegree i = C₁.leftDegree i + C₂.leftDegree i := by
  unfold leftDegree
  simp only [Finset.card_filter]
  change ∑ k : Fin (C₁.mid + C₂.mid),
      (if Fin.addCases (motive := fun _ ↦ R)
        (fun k₁ ↦ C₁.left k₁ i) (fun k₂ ↦ C₂.left k₂ i) k ≠ (0 : R) then 1 else 0) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

theorem rightDegree_add {R α β : Type*} [Zero R] [DecidableEq R]
    (C₁ C₂ : Depth2LinearCircuit R α β) (j : β) :
    (C₁.add C₂).rightDegree j = C₁.rightDegree j + C₂.rightDegree j :=
  leftDegree_add C₁.transpose C₂.transpose j

theorem IsZeroOne.add {R α β : Type*} [Zero R] [One R]
    {C₁ C₂ : Depth2LinearCircuit R α β} (h₁ : C₁.IsZeroOne) (h₂ : C₂.IsZeroOne) :
    (C₁.add C₂).IsZeroOne := by
  refine ⟨fun k i ↦ Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k,
          fun k j ↦ Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k⟩
  · simpa [Depth2LinearCircuit.add] using h₁.1 k₁ i
  · simpa [Depth2LinearCircuit.add] using h₂.1 k₂ i
  · simpa [Depth2LinearCircuit.add] using h₁.2 k₁ j
  · simpa [Depth2LinearCircuit.add] using h₂.2 k₂ j

theorem IsZeroPMOne.add {R α β : Type*} [Zero R] [One R] [Neg R]
    {C₁ C₂ : Depth2LinearCircuit R α β} (h₁ : C₁.IsZeroPMOne) (h₂ : C₂.IsZeroPMOne) :
    (C₁.add C₂).IsZeroPMOne := by
  refine ⟨fun k i ↦ Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k,
          fun k j ↦ Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k⟩
  · simpa [Depth2LinearCircuit.add] using h₁.1 k₁ i
  · simpa [Depth2LinearCircuit.add] using h₂.1 k₂ i
  · simpa [Depth2LinearCircuit.add] using h₁.2 k₁ j
  · simpa [Depth2LinearCircuit.add] using h₂.2 k₂ j

/-- Empty depth-2 linear circuit (0 middle nodes, computes the zero matrix). -/
def zero (R α β : Type*) : Depth2LinearCircuit R α β where
  mid := 0
  left := Fin.elim0
  right := Fin.elim0

@[simp]
theorem evalMatrix_zero {R α β : Type*} [Semiring R] :
    (zero R α β).evalMatrix = 0 := by
  ext i j; simp [zero, evalMatrix_apply]

@[simp]
theorem leftDegree_zero {R α β : Type*} [Zero R] [DecidableEq R] (i : α) :
    (zero R α β).leftDegree i = 0 := by
  unfold leftDegree zero
  exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ↦ k.elim0)

@[simp]
theorem rightDegree_zero {R α β : Type*} [Zero R] [DecidableEq R] (j : β) :
    (zero R α β).rightDegree j = 0 := by
  unfold rightDegree zero
  exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ↦ k.elim0)

theorem isZeroOne_zero {R α β : Type*} [Zero R] [One R] : (zero R α β).IsZeroOne :=
  ⟨fun k ↦ k.elim0, fun k ↦ k.elim0⟩

/-- Finite list sum of depth-2 linear circuits. -/
@[expose] def sumList {R α β : Type*} :
    List (Depth2LinearCircuit R α β) → Depth2LinearCircuit R α β
  | [] => zero R α β
  | C :: Cs => C.add (sumList Cs)

theorem evalMatrix_sumList {R α β : Type*} [Semiring R]
    (Cs : List (Depth2LinearCircuit R α β)) :
    (sumList Cs).evalMatrix = (Cs.map evalMatrix).sum := by
  induction Cs with
  | nil => simp [sumList]
  | cons C Cs ih => simp [sumList, evalMatrix_add, ih]

theorem leftDegree_sumList {R α β : Type*} [Zero R] [DecidableEq R]
    (Cs : List (Depth2LinearCircuit R α β)) (i : α) :
    (sumList Cs).leftDegree i = (Cs.map fun C ↦ C.leftDegree i).sum := by
  induction Cs with
  | nil => simp [sumList]
  | cons C Cs ih => simp [sumList, leftDegree_add, ih]

theorem rightDegree_sumList {R α β : Type*} [Zero R] [DecidableEq R]
    (Cs : List (Depth2LinearCircuit R α β)) (j : β) :
    (sumList Cs).rightDegree j = (Cs.map fun C ↦ C.rightDegree j).sum := by
  induction Cs with
  | nil => simp [sumList]
  | cons C Cs ih => simp [sumList, rightDegree_add, ih]

/-- Kronecker (tensor) product of two depth-2 linear circuits. -/
def kronecker {R α₁ β₁ α₂ β₂ : Type*} [Mul R]
    (C₁ : Depth2LinearCircuit R α₁ β₁) (C₂ : Depth2LinearCircuit R α₂ β₂) :
    Depth2LinearCircuit R (α₁ × α₂) (β₁ × β₂) where
  mid := C₁.mid * C₂.mid
  left k i :=
    let p := finProdFinEquiv.symm k
    C₁.left p.1 i.1 * C₂.left p.2 i.2
  right k j :=
    let p := finProdFinEquiv.symm k
    C₁.right p.1 j.1 * C₂.right p.2 j.2

theorem evalMatrix_kronecker {R α₁ β₁ α₂ β₂ : Type*} [CommSemiring R]
    (C₁ : Depth2LinearCircuit R α₁ β₁) (C₂ : Depth2LinearCircuit R α₂ β₂) :
    (C₁.kronecker C₂).evalMatrix = C₁.evalMatrix ⊗ₖ C₂.evalMatrix := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [evalMatrix_apply, Matrix.kroneckerMap_apply, kronecker]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  ring

theorem leftDegree_kronecker {R α₁ β₁ α₂ β₂ : Type*} [Semiring R] [NoZeroDivisors R]
    [DecidableEq R] (C₁ : Depth2LinearCircuit R α₁ β₁) (C₂ : Depth2LinearCircuit R α₂ β₂)
    (i₁ : α₁) (i₂ : α₂) :
    (C₁.kronecker C₂).leftDegree (i₁, i₂) = C₁.leftDegree i₁ * C₂.leftDegree i₂ := by
  unfold leftDegree
  simp only [Finset.card_filter]
  change ∑ k : Fin (C₁.mid * C₂.mid),
      (if C₁.left (finProdFinEquiv.symm k).1 i₁ * C₂.left (finProdFinEquiv.symm k).2 i₂ ≠ 0
        then 1 else 0) = _
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  by_cases h1 : C₁.left k₁ i₁ = 0 <;> by_cases h2 : C₂.left k₂ i₂ = 0 <;>
    simp [h1, h2, mul_eq_zero]

theorem rightDegree_kronecker {R α₁ β₁ α₂ β₂ : Type*} [Semiring R] [NoZeroDivisors R]
    [DecidableEq R] (C₁ : Depth2LinearCircuit R α₁ β₁) (C₂ : Depth2LinearCircuit R α₂ β₂)
    (j₁ : β₁) (j₂ : β₂) :
    (C₁.kronecker C₂).rightDegree (j₁, j₂) = C₁.rightDegree j₁ * C₂.rightDegree j₂ :=
  leftDegree_kronecker C₁.transpose C₂.transpose j₁ j₂

theorem IsZeroOne.kronecker {R α₁ β₁ α₂ β₂ : Type*} [Semiring R]
    {C₁ : Depth2LinearCircuit R α₁ β₁} {C₂ : Depth2LinearCircuit R α₂ β₂}
    (h₁ : C₁.IsZeroOne) (h₂ : C₂.IsZeroOne) : (C₁.kronecker C₂).IsZeroOne := by
  refine ⟨fun k i ↦ ?_, fun k j ↦ ?_⟩
  · rcases h₁.1 (finProdFinEquiv.symm k).1 i.1 with ha | ha <;>
    rcases h₂.1 (finProdFinEquiv.symm k).2 i.2 with hb | hb <;>
    simp [Depth2LinearCircuit.kronecker, ha, hb]
  · rcases h₁.2 (finProdFinEquiv.symm k).1 j.1 with ha | ha <;>
    rcases h₂.2 (finProdFinEquiv.symm k).2 j.2 with hb | hb <;>
    simp [Depth2LinearCircuit.kronecker, ha, hb]

theorem IsZeroPMOne.kronecker {R α₁ β₁ α₂ β₂ : Type*} [Ring R]
    {C₁ : Depth2LinearCircuit R α₁ β₁} {C₂ : Depth2LinearCircuit R α₂ β₂}
    (h₁ : C₁.IsZeroPMOne) (h₂ : C₂.IsZeroPMOne) : (C₁.kronecker C₂).IsZeroPMOne := by
  refine ⟨fun k i ↦ ?_, fun k j ↦ ?_⟩
  · rcases h₁.1 (finProdFinEquiv.symm k).1 i.1 with ha | ha | ha <;>
    rcases h₂.1 (finProdFinEquiv.symm k).2 i.2 with hb | hb | hb <;>
    simp [Depth2LinearCircuit.kronecker, ha, hb]
  · rcases h₁.2 (finProdFinEquiv.symm k).1 j.1 with ha | ha | ha <;>
    rcases h₂.2 (finProdFinEquiv.symm k).2 j.2 with hb | hb | hb <;>
    simp [Depth2LinearCircuit.kronecker, ha, hb]

/-- Reindex the input and output layers of a depth-2 linear circuit. -/
@[expose] def reindex {R α β α' β' : Type*} (C : Depth2LinearCircuit R α β)
    (eα : α' ≃ α) (eβ : β' ≃ β) : Depth2LinearCircuit R α' β' where
  mid := C.mid
  left k i := C.left k (eα i)
  right k j := C.right k (eβ j)

theorem evalMatrix_reindex {R α β α' β' : Type*} [Semiring R]
    (C : Depth2LinearCircuit R α β) (eα : α' ≃ α) (eβ : β' ≃ β) :
    (C.reindex eα eβ).evalMatrix = Matrix.reindex eα.symm eβ.symm C.evalMatrix := by
  ext i j
  simp [reindex, evalMatrix_apply]

@[simp]
theorem leftDegree_reindex {R α β α' β' : Type*} [Zero R] [DecidableEq R]
    (C : Depth2LinearCircuit R α β) (eα : α' ≃ α) (eβ : β' ≃ β) (i : α') :
    (C.reindex eα eβ).leftDegree i = C.leftDegree (eα i) := by
  rfl

@[simp]
theorem rightDegree_reindex {R α β α' β' : Type*} [Zero R] [DecidableEq R]
    (C : Depth2LinearCircuit R α β) (eα : α' ≃ α) (eβ : β' ≃ β) (j : β') :
    (C.reindex eα eβ).rightDegree j = C.rightDegree (eβ j) := by
  rfl

/-- Kronecker product of two binary-indexed circuits reindexed to `Fin (n₁ + n₂) → Bool`. -/
@[expose] def tensorDisj {R : Type*} [Mul R] {n₁ n₂ : ℕ}
    (C₁ : Depth2LinearCircuit R (Fin n₁ → Bool) (Fin n₁ → Bool))
    (C₂ : Depth2LinearCircuit R (Fin n₂ → Bool) (Fin n₂ → Bool)) :
    Depth2LinearCircuit R (Fin (n₁ + n₂) → Bool) (Fin (n₁ + n₂) → Bool) :=
  (C₁.kronecker C₂).reindex (splitFinBool n₁ n₂) (splitFinBool n₁ n₂)

theorem Computes.tensorDisj {R : Type*} [CommSemiring R] {n₁ n₂ : ℕ}
    {C₁ : Depth2LinearCircuit R (Fin n₁ → Bool) (Fin n₁ → Bool)}
    {C₂ : Depth2LinearCircuit R (Fin n₂ → Bool) (Fin n₂ → Bool)}
    (h₁ : C₁.Computes (disjointnessPow R n₁))
    (h₂ : C₂.Computes (disjointnessPow R n₂)) :
    (C₁.tensorDisj C₂).Computes (disjointnessPow R (n₁ + n₂)) := by
  rw [Computes, Depth2LinearCircuit.tensorDisj, evalMatrix_reindex, evalMatrix_kronecker,
    h₁, h₂, disjointnessPow_add_eq_kronecker]

theorem leftDegree_tensorDisj {R : Type*} [Semiring R] [NoZeroDivisors R] [DecidableEq R]
    {n₁ n₂ : ℕ}
    (C₁ : Depth2LinearCircuit R (Fin n₁ → Bool) (Fin n₁ → Bool))
    (C₂ : Depth2LinearCircuit R (Fin n₂ → Bool) (Fin n₂ → Bool))
    (x : Fin (n₁ + n₂) → Bool) :
    (C₁.tensorDisj C₂).leftDegree x =
      C₁.leftDegree (splitFinBool n₁ n₂ x).1 * C₂.leftDegree (splitFinBool n₁ n₂ x).2 :=
  leftDegree_kronecker C₁ C₂ _ _

theorem rightDegree_tensorDisj {R : Type*} [Semiring R] [NoZeroDivisors R] [DecidableEq R]
    {n₁ n₂ : ℕ}
    (C₁ : Depth2LinearCircuit R (Fin n₁ → Bool) (Fin n₁ → Bool))
    (C₂ : Depth2LinearCircuit R (Fin n₂ → Bool) (Fin n₂ → Bool))
    (y : Fin (n₁ + n₂) → Bool) :
    (C₁.tensorDisj C₂).rightDegree y =
      C₁.rightDegree (splitFinBool n₁ n₂ y).1 * C₂.rightDegree (splitFinBool n₁ n₂ y).2 :=
  rightDegree_kronecker C₁ C₂ _ _

/-- Restrict a depth-2 linear circuit to rows `S_L` and columns `S_R` by zeroing out all
wires outside `S_L` on the left and outside `S_R` on the right. -/
def restrict {R α β : Type*} [Zero R] [DecidableEq α] [DecidableEq β]
    (C : Depth2LinearCircuit R α β) (S_L : Finset α) (S_R : Finset β) :
    Depth2LinearCircuit R α β where
  mid := C.mid
  left k i := if i ∈ S_L then C.left k i else 0
  right k j := if j ∈ S_R then C.right k j else 0

theorem evalMatrix_restrict {R α β : Type*} [Semiring R] [DecidableEq α] [DecidableEq β]
    (C : Depth2LinearCircuit R α β) (S_L : Finset α) (S_R : Finset β) (i : α) (j : β) :
    (C.restrict S_L S_R).evalMatrix i j =
      if i ∈ S_L ∧ j ∈ S_R then C.evalMatrix i j else 0 := by
  by_cases hi : i ∈ S_L <;> by_cases hj : j ∈ S_R <;>
    simp [restrict, evalMatrix_apply, hi, hj]

theorem leftDegree_restrict {R α β : Type*} [Zero R] [DecidableEq R]
    [DecidableEq α] [DecidableEq β]
    (C : Depth2LinearCircuit R α β) (S_L : Finset α) (S_R : Finset β) (i : α) :
    (C.restrict S_L S_R).leftDegree i = if i ∈ S_L then C.leftDegree i else 0 := by
  by_cases hi : i ∈ S_L
  · simp only [hi, ite_true, restrict, leftDegree]
    congr 1
  · simp only [hi, ite_false]
    unfold leftDegree restrict
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by simp [hi])

theorem rightDegree_restrict {R α β : Type*} [Zero R] [DecidableEq R]
    [DecidableEq α] [DecidableEq β]
    (C : Depth2LinearCircuit R α β) (S_L : Finset α) (S_R : Finset β) (j : β) :
    (C.restrict S_L S_R).rightDegree j = if j ∈ S_R then C.rightDegree j else 0 := by
  by_cases hj : j ∈ S_R
  · simp only [hj, ite_true, restrict, rightDegree]
    congr 1
  · simp only [hj, ite_false]
    unfold rightDegree restrict
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by simp [hj])

end Depth2LinearCircuit

/-- Binary entropy in bits: `H₂(p) = -p log₂ p - (1 - p) log₂ (1 - p)` with `H₂(0) = H₂(1) = 0`. -/
noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

@[fun_prop]
theorem continuous_binEntropyBits : Continuous binEntropyBits :=
  Real.binEntropy_continuous.div_const _

/-- Bernoulli-weighted logarithmic left degree polynomial of a depth-2 linear circuit on
`Fin n → Bool`. -/
@[expose] noncomputable def leftDegreePoly {n : ℕ}
    (C : Depth2LinearCircuit ℤ (Fin n → Bool) (Fin n → Bool)) (p : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ x : Fin n → Bool,
    Real.logb 2 (C.leftDegree x : ℝ) *
      p ^ hammingDist x (fun _ ↦ false) * (1 - p) ^ (n - hammingDist x (fun _ ↦ false))

/-- Bernoulli-weighted logarithmic right degree polynomial of a depth-2 linear circuit on
`Fin n → Bool`. -/
@[expose] noncomputable def rightDegreePoly {n : ℕ}
    (C : Depth2LinearCircuit ℤ (Fin n → Bool) (Fin n → Bool)) (q : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ y : Fin n → Bool,
    Real.logb 2 (C.rightDegree y : ℝ) *
      q ^ hammingDist y (fun _ ↦ false) * (1 - q) ^ (n - hammingDist y (fun _ ↦ false))

@[simp]
theorem leftDegreePoly_transpose {n : ℕ}
    (C : Depth2LinearCircuit ℤ (Fin n → Bool) (Fin n → Bool)) (p : ℝ) :
    leftDegreePoly C.transpose p = rightDegreePoly C p := by
  rfl

@[simp]
theorem rightDegreePoly_transpose {n : ℕ}
    (C : Depth2LinearCircuit ℤ (Fin n → Bool) (Fin n → Bool)) (q : ℝ) :
    rightDegreePoly C.transpose q = leftDegreePoly C q := by
  rfl

@[fun_prop]
theorem continuous_leftDegreePoly {n : ℕ}
    (C : Depth2LinearCircuit ℤ (Fin n → Bool) (Fin n → Bool)) :
    Continuous (leftDegreePoly C) := by
  unfold leftDegreePoly
  fun_prop

@[fun_prop]
theorem continuous_rightDegreePoly {n : ℕ}
    (C : Depth2LinearCircuit ℤ (Fin n → Bool) (Fin n → Bool)) :
    Continuous (rightDegreePoly C) :=
  continuous_leftDegreePoly C.transpose

theorem leftDegreePoly_tensorDisj {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {C₁ : Depth2LinearCircuit ℤ (Fin n₁ → Bool) (Fin n₁ → Bool)}
    {C₂ : Depth2LinearCircuit ℤ (Fin n₂ → Bool) (Fin n₂ → Bool)}
    (h₁ : C₁.Computes (disjointnessPow ℤ n₁))
    (h₂ : C₂.Computes (disjointnessPow ℤ n₂)) (p : ℝ) :
    ((n₁ + n₂ : ℕ) : ℝ) * leftDegreePoly (C₁.tensorDisj C₂) p =
      (n₁ : ℝ) * leftDegreePoly C₁ p + (n₂ : ℝ) * leftDegreePoly C₂ p := by
  have hne : ((n₁ + n₂ : ℕ) : ℝ) ≠ 0 := by positivity
  have hne1 : (n₁ : ℝ) ≠ 0 := by positivity
  have hne2 : (n₂ : ℝ) ≠ 0 := by positivity
  simp only [leftDegreePoly]
  rw [← mul_assoc, mul_one_div_cancel hne, one_mul,
      ← mul_assoc, mul_one_div_cancel hne1, one_mul,
      ← mul_assoc, mul_one_div_cancel hne2, one_mul]
  rw [← Equiv.sum_comp (splitFinBool n₁ n₂).symm, Fintype.sum_prod_type]
  have hterm : ∀ (x₁ : Fin n₁ → Bool) (x₂ : Fin n₂ → Bool),
      Real.logb 2 (((C₁.tensorDisj C₂).leftDegree ((splitFinBool n₁ n₂).symm (x₁, x₂))) : ℝ) *
        p ^ hammingWeight ((splitFinBool n₁ n₂).symm (x₁, x₂)) *
        (1 - p) ^ (n₁ + n₂ - hammingWeight ((splitFinBool n₁ n₂).symm (x₁, x₂))) =
      (Real.logb 2 (C₁.leftDegree x₁ : ℝ) * p ^ hammingWeight x₁ *
        (1 - p) ^ (n₁ - hammingWeight x₁)) *
        (p ^ hammingWeight x₂ * (1 - p) ^ (n₂ - hammingWeight x₂)) +
      (p ^ hammingWeight x₁ * (1 - p) ^ (n₁ - hammingWeight x₁)) *
        (Real.logb 2 (C₂.leftDegree x₂ : ℝ) * p ^ hammingWeight x₂ *
          (1 - p) ^ (n₂ - hammingWeight x₂)) := by
    intro x₁ x₂
    rw [Depth2LinearCircuit.leftDegree_tensorDisj, Equiv.apply_symm_apply, Nat.cast_mul]
    have hd1 : (C₁.leftDegree x₁ : ℝ) ≠ 0 := by
      exact_mod_cast (C₁.leftDegree_pos_of_computes_disjointness h₁ x₁).ne'
    have hd2 : (C₂.leftDegree x₂ : ℝ) ≠ 0 := by
      exact_mod_cast (C₂.leftDegree_pos_of_computes_disjointness h₂ x₂).ne'
    rw [Real.logb_mul hd1 hd2]
    have hw : hammingWeight ((splitFinBool n₁ n₂).symm (x₁, x₂)) =
        hammingWeight x₁ + hammingWeight x₂ := by
      simpa using hammingWeight_splitFinBool ((splitFinBool n₁ n₂).symm (x₁, x₂))
    have hle1 : hammingWeight x₁ ≤ n₁ := hammingWeight_le x₁
    have hle2 : hammingWeight x₂ ≤ n₂ := hammingWeight_le x₂
    have hsub : n₁ + n₂ - (hammingWeight x₁ + hammingWeight x₂) =
        (n₁ - hammingWeight x₁) + (n₂ - hammingWeight x₂) := by omega
    rw [hw, hsub, pow_add, pow_add]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [← Finset.mul_sum, sum_bernoulli_weight n₂ p, mul_one]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [← Finset.sum_mul, sum_bernoulli_weight n₁ p, one_mul]

/-- The asymptotic size exponent
`max_{p ∈ [0, 1]} (max {leftDegreePoly C p, rightDegreePoly C p} + binEntropyBits p)`
associated with a finite depth-2 linear circuit `C`. -/
noncomputable def sizeExponent {n : ℕ}
    (C : Depth2LinearCircuit ℤ (Fin n → Bool) (Fin n → Bool)) : ℝ :=
  sSup ((fun p ↦ max (leftDegreePoly C p) (rightDegreePoly C p) + binEntropyBits p) ''
    Set.Icc (0 : ℝ) 1)

theorem sizeExponent_attained {n : ℕ}
    (C : Depth2LinearCircuit ℤ (Fin n → Bool) (Fin n → Bool)) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1,
      max (leftDegreePoly C p) (rightDegreePoly C p) + binEntropyBits p = sizeExponent C := by
  have hcont : ContinuousOn
      (fun p ↦ max (leftDegreePoly C p) (rightDegreePoly C p) + binEntropyBits p)
      (Set.Icc (0 : ℝ) 1) := by
    fun_prop
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨p, hp, le_antisymm ?_ ?_⟩
  · exact le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨p, hp, rfl⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hmax hq

theorem sizeExponent_le {n : ℕ}
    (C : Depth2LinearCircuit ℤ (Fin n → Bool) (Fin n → Bool)) {B : ℝ}
    (hB : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      max (leftDegreePoly C p) (rightDegreePoly C p) + binEntropyBits p ≤ B) :
    sizeExponent C ≤ B := by
  obtain ⟨p, hp, heq⟩ := sizeExponent_attained C
  rw [← heq]
  exact hB p hp

end Cslib.Circuits.Linear

end
