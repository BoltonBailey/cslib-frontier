/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.Computability.Circuit.Decomposable.Peeling
public import CslibFrontier.Computability.Circuit.NNF.ReadOnce
import Mathlib.Tactic.FinCases

/-!
# Checked clients and sharpness witnesses for `Decomposable` and `Decomposable.Peeling`

1. **Sharpness of `+(K - 1)` on a single-leaf d-DNNF** (`singleLeafDAG`): on `Fin 1 → Bool`, every
   `2 × 2` rectangle is impossible, so `S = {fun _ => true}` satisfies `RectangleBias S 2 0`, while
   a single leaf accepts `S` with `unionEdges = products = 0` and `|signedCount S accepted| = 1`,
   attaining `2 * 0 * 1 + (0 + 0 + (2 - 1)) = 1` with equality.
2. **Shared-node deletion (`eraseNode`) on a diamond d-DNNF** (`sharedDAG` on `Fin 8`): a
   deterministic DAG on `Fin 2 → Bool` where two product branches (`5` and `6`) share a common
   union node (`4`) on coordinate `1`. Deleting branch `5` removes `{x | x 0 = false}` while
   keeping `{x | x 0 = true}` intact.
3. **Unsmoothed non-Boolean `DecomposableDAG` and BCMS cover** (`unsmoothedFin3DAG` on `Fin 3 →
   Fin 3`): an unsmoothed DAG (`¬ unsmoothedFin3DAG.IsSmooth`) over the 3-element alphabet `Fin 3`
   with `coverNumber ≤ 3`, plus a 3-valued `ReadOnceProgram` compiled to a smooth deterministic MDD
   via `ReadOnceProgram.toDecomposableDAG`.
-/

public section

open Set Cslib.Circuits Cslib.Circuits.Frontier Cslib.Communication.MultiPartition

namespace CslibFrontierTests.DecomposablePeeling

/-! ### 1. Sharpness of the `+(K - 1)` leaf term -/

/-- Single-leaf d-DNNF on `Fin 1 → Bool` accepting `{fun _ => true}` with zero union edges and
zero product nodes. -/
def singleLeafDAG : DecomposableDAG (Fin 1) Bool Unit where
  scope _ := univ
  root := ()
  gate _ := .leaf
  rank _ := 0
  values _ := {fun _ => true}
  values_subsingleton _ _ := subsingleton_singleton
  scope_union _ _ hg := by cases hg
  rank_union _ _ hg := by cases hg
  values_union _ _ hg := by cases hg
  scope_product _ _ _ hg := by cases hg
  disjoint_product _ _ _ hg := by cases hg
  rank_product _ _ _ hg := by cases hg
  values_product _ _ _ hg := by cases hg

private theorem singleLeafDAG_isSmooth : singleLeafDAG.IsSmooth :=
  ⟨rfl, fun _ _ hg => by cases hg⟩

private theorem singleLeafDAG_isDeterministic : singleLeafDAG.IsDeterministic := by
  intro _ _ hg
  cases hg

/-- On `Fin 1 → Bool`, no cut has both sides of size at least `2`, so *every* set has bias `0` at
threshold `K = 2`. -/
private theorem rectangleBias_two_zero_fin1 (S : Set (Fin 1 → Bool)) :
    RectangleBias S 2 0 := by
  intro X A B hA hB
  by_cases h0 : (0 : Fin 1) ∈ X
  · have hXc : Xᶜ = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      hi (Subsingleton.elim i 0 ▸ h0)
    have hcard : (univ : Set (↥Xᶜ → Bool)).ncard = 1 := by
      rw [Set.ncard_univ, Nat.card_fun, Nat.card_coe_set_eq, hXc, ncard_empty, pow_zero]
    have hle : B.ncard ≤ (univ : Set (↥Xᶜ → Bool)).ncard :=
      ncard_le_ncard (subset_univ B) (toFinite _)
    omega
  · have hX : X = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      h0 (Subsingleton.elim i 0 ▸ hi)
    have hcard : (univ : Set (X → Bool)).ncard = 1 := by
      rw [Set.ncard_univ, Nat.card_fun, Nat.card_coe_set_eq, hX, ncard_empty, pow_zero]
    have hle : A.ncard ≤ (univ : Set (X → Bool)).ncard :=
      ncard_le_ncard (subset_univ A) (toFinite _)
    omega

/-- Peeling applied to `singleLeafDAG` with `K = 2` and `b = 0` yields `|signedCount| ≤ 1`,
exercising the `+(K - 1)` term where `unionEdges = products = 0`. -/
theorem abs_signedCount_singleLeafDAG_le_one :
    |signedCount singleLeafDAG.accepted singleLeafDAG.accepted| ≤ 1 := by
  have h := singleLeafDAG.abs_signedCount_accepted_le singleLeafDAG_isSmooth
    singleLeafDAG_isDeterministic le_rfl (rectangleBias_two_zero_fin1 singleLeafDAG.accepted)
  have hu : singleLeafDAG.unionEdges = 0 := rfl
  have hp : singleLeafDAG.products = 0 := rfl
  rw [hu, hp] at h
  norm_num at h
  exact h

/-! ### 2. Shared-node deterministic DAG (`sharedDAG`) on `Fin 8` -/

-- Nodes `0..3` are literal leaves (`x₀=F, x₀=T, x₁=F, x₁=T`), `4` is the shared union on `{1}`,
-- `5 = product 0 4`, `6 = product 1 4`, and `7 = union {5, 6}` is the root.
private def dScope (v : Fin 8) : Set (Fin 2) :=
  if v.val < 2 then {0} else if v.val < 5 then {1} else univ

private def dGate : Fin 8 → DecomposableDAG.Gate (Fin 8)
  | 0 => .leaf
  | 1 => .leaf
  | 2 => .leaf
  | 3 => .leaf
  | 4 => .union {2, 3}
  | 5 => .product 0 4
  | 6 => .product 1 4
  | 7 => .union {5, 6}

private def dRank (v : Fin 8) : ℕ :=
  if v.val < 4 then 0 else if v.val = 4 then 1 else if v.val < 7 then 2 else 3

private def dValues : (v : Fin 8) → Set (dScope v → Bool)
  | 0 => {fun _ => false}
  | 1 => {fun _ => true}
  | 2 => {fun _ => false}
  | 3 => {fun _ => true}
  | 4 => univ
  | 5 => {a | a ⟨0, mem_univ 0⟩ = false}
  | 6 => {a | a ⟨0, mem_univ 0⟩ = true}
  | 7 => univ

/-- 8-node diamond d-DNNF on `Fin 2 → Bool` where product branches `5` and `6` share union node
`4`. -/
def sharedDAG : DecomposableDAG (Fin 2) Bool (Fin 8) where
  scope := dScope
  root := 7
  gate := dGate
  rank := dRank
  values := dValues
  values_subsingleton v hg := by
    fin_cases v <;> simp only [dGate, reduceCtorEq] at hg
    all_goals exact subsingleton_singleton
  scope_union v c hg u hu := by
    fin_cases v <;> simp only [dGate, reduceCtorEq] at hg
    · injection hg with hc
      subst hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> exact Subset.rfl
    · injection hg with hc
      subst hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> exact Subset.rfl
  rank_union v c hg u hu := by
    fin_cases v <;> simp only [dGate, reduceCtorEq] at hg
    · injection hg with hc
      subst hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> decide
    · injection hg with hc
      subst hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> decide
  values_union v c hg x := by
    fin_cases v <;> simp only [dGate, reduceCtorEq] at hg
    · injection hg with hc
      subst hc
      simp only [dValues, mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
      cases hx1 : x 1
      · refine ⟨2, Or.inl rfl, ?_⟩
        simp only [mem_singleton_iff]
        funext ⟨i, hi⟩
        change x i = false
        rw [mem_singleton_iff.mp hi]
        exact hx1
      · refine ⟨3, Or.inr rfl, ?_⟩
        simp only [mem_singleton_iff]
        funext ⟨i, hi⟩
        change x i = true
        rw [mem_singleton_iff.mp hi]
        exact hx1
    · injection hg with hc
      subst hc
      simp only [dValues, mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
      cases hx0 : x 0
      · exact ⟨5, Or.inl rfl, hx0⟩
      · exact ⟨6, Or.inr rfl, hx0⟩
  scope_product v l r hg := by
    fin_cases v <;> simp only [dGate, reduceCtorEq] at hg
    · injection hg with hl hr
      subst hl hr
      ext i; fin_cases i <;> simp [dScope]
    · injection hg with hl hr
      subst hl hr
      ext i; fin_cases i <;> simp [dScope]
  disjoint_product v l r hg := by
    fin_cases v <;> simp only [dGate, reduceCtorEq] at hg
    · injection hg with hl hr; subst hl hr; simp [dScope]
    · injection hg with hl hr; subst hl hr; simp [dScope]
  rank_product v l r hg := by
    fin_cases v <;> simp only [dGate, reduceCtorEq] at hg
    · injection hg with hl hr; subst hl hr; decide
    · injection hg with hl hr; subst hl hr; decide
  values_product v l r hg x := by
    fin_cases v <;> simp only [dGate, reduceCtorEq] at hg
    · injection hg with hl hr
      subst hl hr
      simp only [dValues, mem_singleton_iff, mem_univ, and_true]
      exact ⟨fun h => funext fun ⟨i, hi⟩ => mem_singleton_iff.mp hi ▸ h,
        fun h => congrFun h ⟨0, mem_singleton 0⟩⟩
    · injection hg with hl hr
      subst hl hr
      simp only [dValues, mem_singleton_iff, mem_univ, and_true]
      exact ⟨fun h => funext fun ⟨i, hi⟩ => mem_singleton_iff.mp hi ▸ h,
        fun h => congrFun h ⟨0, mem_singleton 0⟩⟩

private theorem sharedDAG_isDeterministic : sharedDAG.IsDeterministic := by
  intro v c hg u₁ hu₁ u₂ hu₂ hne
  fin_cases v <;> simp only [sharedDAG, dGate, reduceCtorEq] at hg
  · injection hg with hc
    subst hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
    · exact hne rfl
    · have h1 : x 1 = false := congrFun hx₁ ⟨1, mem_singleton 1⟩
      have h2 : x 1 = true := congrFun hx₂ ⟨1, mem_singleton 1⟩
      rw [h1] at h2; cases h2
    · have h1 : x 1 = true := congrFun hx₁ ⟨1, mem_singleton 1⟩
      have h2 : x 1 = false := congrFun hx₂ ⟨1, mem_singleton 1⟩
      rw [h1] at h2; cases h2
    · exact hne rfl
  · injection hg with hc
    subst hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
    · exact hne rfl
    · change x 0 = false at hx₁
      change x 0 = true at hx₂
      rw [hx₁] at hx₂; cases hx₂
    · change x 0 = true at hx₁
      change x 0 = false at hx₂
      rw [hx₁] at hx₂; cases hx₂
    · exact hne rfl

/-- Deleting branch `5` (`x₀ = false`) removes `{x | x 0 = false}` while preserving
`{x | x 0 = true}`, despite branches `5` and `6` sharing union node `4`. -/
theorem accepted_eraseNode_branch5 :
    (sharedDAG.eraseNode 5).accepted = {x : Fin 2 → Bool | x 0 = true} := by
  rw [sharedDAG.accepted_eraseNode sharedDAG_isDeterministic 5]
  ext x
  simp only [mem_sdiff, mem_ofPred_eq]
  have hroot_acc : x ∈ sharedDAG.accepted := trivial
  constructor
  · rintro ⟨-, hnocc⟩
    cases hx0 : x 0
    · exfalso
      exact hnocc (.union (.root hroot_acc) rfl (by simp) hx0)
    · rfl
  · intro hx0
    refine ⟨hroot_acc, fun hocc => ?_⟩
    have hxF : x ∈ sharedDAG.accepts 5 := hocc.accepts
    change x 0 = false at hxF
    rw [hx0] at hxF
    cases hxF

/-! ### 3. Unsmoothed `DecomposableDAG` and BCMS cover over `Fin 3` -/

private def uScope : Fin 5 → Set (Fin 3)
  | 0 => {0}
  | 1 => {1}
  | 2 => {2}
  | 3 => {1, 2}
  | 4 => univ

private def uGate : Fin 5 → DecomposableDAG.Gate (Fin 5)
  | 0 => .leaf
  | 1 => .leaf
  | 2 => .leaf
  | 3 => .product 1 2
  | 4 => .union {0, 3}

private def uRank : Fin 5 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 2

private def uValues : (v : Fin 5) → Set (uScope v → Fin 3)
  | 0 => {fun _ => 0}
  | 1 => {fun _ => 1}
  | 2 => {fun _ => 2}
  | 3 => {a | a ⟨1, Or.inl rfl⟩ = 1 ∧ a ⟨2, Or.inr rfl⟩ = 2}
  | 4 => {a | a ⟨0, mem_univ 0⟩ = 0 ∨ (a ⟨1, mem_univ 1⟩ = 1 ∧ a ⟨2, mem_univ 2⟩ = 2)}

/-- Unsmoothed 5-node decomposable DAG over the 3-element alphabet `Fin 3` accepting
`x 0 = 0 ∨ (x 1 = 1 ∧ x 2 = 2)`: the root union's children have scopes `{0}` and `{1, 2}`. -/
def unsmoothedFin3DAG : DecomposableDAG (Fin 3) (Fin 3) (Fin 5) where
  scope := uScope
  root := 4
  gate := uGate
  rank := uRank
  values := uValues
  values_subsingleton v hg := by
    fin_cases v <;> simp only [uGate, reduceCtorEq] at hg
    all_goals exact subsingleton_singleton
  scope_union v c hg u hu := by
    fin_cases v <;> simp only [uGate, reduceCtorEq] at hg
    injection hg with hc
    subst hc
    exact subset_univ _
  rank_union v c hg u hu := by
    fin_cases v <;> simp only [uGate, reduceCtorEq] at hg
    injection hg with hc
    subst hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> decide
  values_union v c hg x := by
    fin_cases v <;> simp only [uGate, reduceCtorEq] at hg
    injection hg with hc
    subst hc
    simp only [uValues, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h0 | ⟨h1, h2⟩)
      · refine ⟨0, Or.inl rfl, ?_⟩
        simp only [mem_singleton_iff]
        funext ⟨i, hi⟩
        change x i = 0
        rw [mem_singleton_iff.mp hi]
        exact h0
      · exact ⟨3, Or.inr rfl, h1, h2⟩
    · rintro ⟨u, rfl | rfl, hu⟩
      · left
        exact congrFun hu ⟨0, mem_singleton 0⟩
      · right
        exact hu
  scope_product v l r hg := by
    fin_cases v <;> simp only [uGate, reduceCtorEq] at hg
    injection hg with hl hr
    subst hl hr
    ext i
    simp [uScope, or_comm]
  disjoint_product v l r hg := by
    fin_cases v <;> simp only [uGate, reduceCtorEq] at hg
    injection hg with hl hr
    subst hl hr
    simp [uScope]
  rank_product v l r hg := by
    fin_cases v <;> simp only [uGate, reduceCtorEq] at hg
    injection hg with hl hr
    subst hl hr
    decide
  values_product v l r hg x := by
    fin_cases v <;> simp only [uGate, reduceCtorEq] at hg
    injection hg with hl hr
    subst hl hr
    simp only [uValues, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨funext fun ⟨i, hi⟩ => mem_singleton_iff.mp hi ▸ h1,
        funext fun ⟨i, hi⟩ => mem_singleton_iff.mp hi ▸ h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨congrFun h1 ⟨1, mem_singleton 1⟩, congrFun h2 ⟨2, mem_singleton 2⟩⟩

/-- `unsmoothedFin3DAG` is unsmoothed: child `0` of the root union has scope `{0} ≠ univ`. -/
theorem not_isSmooth_unsmoothedFin3DAG : ¬ unsmoothedFin3DAG.IsSmooth := by
  intro hs
  have h0 : unsmoothedFin3DAG.scope 0 = unsmoothedFin3DAG.scope 4 :=
    hs.scope_union 4 {0, 3} rfl 0 (by simp)
  have h1 : (1 : Fin 3) ∈ unsmoothedFin3DAG.scope 0 := h0 ▸ mem_univ 1
  simp [unsmoothedFin3DAG, uScope] at h1

/-- The BCMS balanced multi-partition cover bound applies to the unsmoothed 3-valued DAG. -/
theorem coverNumber_unsmoothedFin3DAG_le :
    coverNumber unsmoothedFin3DAG.accepted ≤ 3 := by
  have h := unsmoothedFin3DAG.coverNumber_accepted_le_size (by decide)
  have hsize : unsmoothedFin3DAG.size = 3 := rfl
  simpa [hsize] using h

/-- A 3-valued read-once branching program (sum mod 3 of 3 letters in `Fin 3`) compiled directly to
a smooth deterministic `DecomposableDAG` (MDD) with BCMS cover bound. -/
def sumMod3 : Cslib.BranchingPrograms.ReadOnceProgram 3 (Fin 3) (Fin 3) where
  start := 0
  step _ q a := q + a
  accept q := decide (q = 0)

example : (sumMod3.toDecomposableDAG id Function.injective_id).IsDeterministic :=
  sumMod3.isDeterministic_toDecomposableDAG id Function.injective_id

example : (sumMod3.toDecomposableDAG id Function.injective_id).IsSmooth :=
  sumMod3.isSmooth_toDecomposableDAG id Function.injective_id Function.surjective_id

example : (sumMod3.toDecomposableDAG id Function.injective_id).size = 54 := by
  rw [sumMod3.size_toDecomposableDAG id Function.injective_id]
  simp

example : coverNumber {x : Fin 3 → Fin 3 | sumMod3.eval x = true} ≤ 54 := by
  have h := (sumMod3.toDecomposableDAG id Function.injective_id).coverNumber_accepted_le_size
    (by decide)
  rw [sumMod3.accepted_toDecomposableDAG id Function.injective_id,
    sumMod3.size_toDecomposableDAG id Function.injective_id] at h
  simpa using h

end CslibFrontierTests.DecomposablePeeling
