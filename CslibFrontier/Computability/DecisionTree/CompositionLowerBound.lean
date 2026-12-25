/-
Copyright (c) 2026 Nissan Hajaj, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
public import CslibFrontier.Computability.DecisionTree.Cost
public import Mathlib.Data.ENat.Lattice
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Computability.DecisionTree.Restrict
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement
import CslibFrontier.Foundations.Data.Finset.Update

/-!
# Exact Adversary Composition Lower Bounds for Deterministic Decision Trees

This module establishes exact deterministic query-complexity composition theorems for both
Boolean functions and general search relations [Montanaro2014], [Tal2013].

## Main definitions

* `Cslib.DecisionTree.Solves`: a decision tree solves a search relation.
* `Cslib.DecisionTree.relComplexity`: exact deterministic decision-tree complexity of a search
  relation in extended natural numbers (`ℕ∞`).
* `Cslib.DecisionTree.blockComposeRel`: block composition of a search relation with inner Boolean
  functions.
* `Cslib.DecisionTree.searchComposeRel`: sequential composition of two query search relations.

## Main results

1. **Block composition (multiplicative / weighted-depth)**:
   * `Cslib.DecisionTree.exists_solves_weightedDepth_le_of_solves_blockComposeRel`: for any
     search relation `R` and surjective inner Boolean functions `g i`, any decision tree `T`
     solving the block-composed relation simulates an outer decision tree `t` solving `R` with
     weighted depth at most `T.depth`.
   * `Cslib.DecisionTree.exists_solves_blockComposeRel_depth_le`: matching upper bound via
     `DecisionTree.substitute`.
   * `Cslib.DecisionTree.relComplexity_blockComposeRel_eq_mul`: exact multiplicative identity
     for uniform block-composed search relations with surjective inner Boolean function.
   * `Cslib.DecisionTree.complexity_blockCompose_eq_mul` and
     `Cslib.DecisionTree.complexity_booleanBlockCompose_eq_mul`: exact Montanaro–Tal
     multiplicative theorem `D(f ⋄ g) = D(f) · D(g)` for all inner Boolean functions `g`
     [Montanaro2014], [Tal2013].
   * `Cslib.DecisionTree.complexity_iterBlockCompose_eq_pow`: exact iterated power law
     `D(f^{(r)}) = D(f)^r` for repeated block composition.

2. **Sequential search-problem composition (additive)**:
   * `Cslib.DecisionTree.exists_relComplexity_add_le_depth_of_solves_searchComposeRel`: for any
     search relations `R₁` and `R₂`, any decision tree `T` solving their sequential composition
     produces some outer output `i` (`∃ z, (T.eval z).1 = i`) with
     `relComplexity R₁ + relComplexity (R₂ i) ≤ T.depth`.
   * `Cslib.DecisionTree.exists_solves_searchComposeRel_depth_le`: upper bound via
     `DecisionTree.bind`, matching in the uniform case (`R₂` independent of `i`).
   * `Cslib.DecisionTree.relComplexity_searchComposeRel_eq_add`: exact additive composition
     identity for uniform sequential search-problem composition.

## References

* [A. Montanaro, *A Composition Theorem for Decision Tree Complexity*][Montanaro2014]
* [A. Tal, *Properties and Applications of Boolean Function Composition*][Tal2013]
-/

open scoped BigOperators

public section

namespace Cslib.DecisionTree

open Cslib.BitString

section RelationalComplexity

/-- A decision tree `t` solves a search relation `R` if `R x (t.eval x)` holds for every
input `x`. -/
@[expose] def Solves {ι O : Type*} (t : DecisionTree ι O) (R : (ι → Bool) → O → Prop) : Prop :=
  ∀ x : ι → Bool, R x (t.eval x)

/-- Exact deterministic decision-tree complexity of a search relation `R` in `ℕ∞`. -/
@[expose] noncomputable def relComplexity {ι O : Type*} (R : (ι → Bool) → O → Prop) : ℕ∞ :=
  ⨅ (t : DecisionTree ι O) (_ : t.Solves R), (t.depth : ℕ∞)

/-- Any decision tree solving `R` upper-bounds `relComplexity R`. -/
theorem relComplexity_le_of_solves {ι O : Type*} {R : (ι → Bool) → O → Prop}
    {t : DecisionTree ι O} (ht : t.Solves R) :
    relComplexity R ≤ (t.depth : ℕ∞) :=
  iInf₂_le t ht

/-- Lower bound criterion for `relComplexity R`. -/
theorem le_relComplexity {ι O : Type*} {R : (ι → Bool) → O → Prop} {d : ℕ∞}
    (h : ∀ t : DecisionTree ι O, t.Solves R → d ≤ (t.depth : ℕ∞)) :
    d ≤ relComplexity R :=
  le_iInf₂ h

/-- If `relComplexity R ≤ d` for a natural number `d`, there is a solving tree of depth `≤ d`. -/
theorem exists_solves_depth_le_of_relComplexity_le {ι O : Type*}
    {R : (ι → Bool) → O → Prop} {d : ℕ}
    (h : relComplexity R ≤ (d : ℕ∞)) :
    ∃ t : DecisionTree ι O, t.Solves R ∧ t.depth ≤ d := by
  by_contra! hno
  exact not_lt_of_ge ((le_relComplexity fun t ht => Nat.cast_le.2 (hno t ht)).trans h)
    (Nat.cast_lt.2 (Nat.lt_succ_self d))

/-- For a total function `f`, `relComplexity` of its graph equals `DecisionTree.complexity f`. -/
theorem relComplexity_graph_eq_complexity {ι β : Type*} [Finite ι]
    (f : (ι → Bool) → β) :
    relComplexity (fun x y => y = f x) = (complexity f : ℕ∞) := by
  refine le_antisymm ?_ (le_relComplexity fun t ht => Nat.cast_le.2 (complexity_le_depth ht))
  obtain ⟨t, htComp, htDepth⟩ := exists_computes_depth_eq_complexity f
  exact htDepth ▸ relComplexity_le_of_solves htComp

private theorem relComplexity_comp_le {α β O : Type*} (g : β → α) (S : (β → Bool) → O → Prop) :
    relComplexity (fun x o => S (x ∘ g) o) ≤ relComplexity S :=
  le_relComplexity fun t ht =>
    (relComplexity_le_of_solves (t := mapQueries g t) fun x => by
      simpa [eval_mapQueries] using ht (x ∘ g)).trans_eq (by rw [depth_mapQueries])

/-- Reindexing queries by an equivalence preserves `relComplexity`. -/
theorem relComplexity_equiv {ι κ O : Type*} (e : ι ≃ κ)
    (R : (κ → Bool) → O → Prop) :
    relComplexity (fun x : ι → Bool => fun o => R (x ∘ e.symm) o) = relComplexity R := by
  refine le_antisymm (relComplexity_comp_le e.symm R) ?_
  simpa [Function.comp_assoc, Equiv.self_comp_symm] using
    relComplexity_comp_le e (fun x o => R (x ∘ e.symm) o)

/-- Reindexing queries by an equivalence preserves `DecisionTree.complexity`. -/
theorem complexity_equiv {ι κ β : Type*} [Finite ι] [Finite κ] (e : ι ≃ κ)
    (f : (κ → Bool) → β) :
    complexity (fun x : ι → Bool => f (x ∘ e.symm)) = complexity f := by
  simpa [relComplexity_graph_eq_complexity] using relComplexity_equiv e (fun y o => o = f y)

end RelationalComplexity

section PartialAssignmentHelpers

/-- Fix coordinate `j` to `b` in a partial assignment, preserving the `PartialAssignment` type. -/
private abbrev assign {α : Type*} [DecidableEq α] (ρ : PartialAssignment α) (j : α) (b : Bool) :
    PartialAssignment α :=
  Function.update ρ j (some b)

private theorem one_le_complexity_of_surjective {α : Type*} [Finite α]
    {h : (α → Bool) → Bool} (hh : Function.Surjective h) :
    1 ≤ complexity h := by
  by_contra hlt
  obtain ⟨x, hx⟩ := hh false
  obtain ⟨y, hy⟩ := hh true
  exact Bool.false_ne_true (hx ▸ hy ▸ complexity_eq_zero_iff.1 (by omega) x y)

private theorem exists_agrees_eq_of_one_le_complexity_comp_fill {α : Type*} [Finite α]
    {h : (α → Bool) → Bool} {ρ : PartialAssignment α}
    (hpos : 1 ≤ complexity (h ∘ ρ.fill)) (target : Bool) :
    ∃ u : α → Bool, ρ.Agrees u ∧ h u = target := by
  by_contra! hno
  have hconst : Function.IsConst (h ∘ ρ.fill) := fun x y => by
    have hx := hno (ρ.fill x) (PartialAssignment.agrees_fill ρ x)
    have hy := hno (ρ.fill y) (PartialAssignment.agrees_fill ρ y)
    simp only [Function.comp_apply]
    cases hx' : h (ρ.fill x) <;> cases hy' : h (ρ.fill y) <;> cases target <;> simp_all
  exact absurd (complexity_eq_zero_iff.2 hconst) (by omega)

private theorem complexity_comp_fill_le_max_add_one {α : Type*} [Finite α] [DecidableEq α]
    (h : (α → Bool) → Bool) (ρ : PartialAssignment α) (j : α) (hj : ρ j = none) :
    complexity (h ∘ ρ.fill) ≤
      max (complexity (h ∘ (assign ρ j false).fill))
          (complexity (h ∘ (assign ρ j true).fill)) + 1 := by
  obtain ⟨t₀, ht₀, hd₀⟩ := exists_computes_depth_eq_complexity (h ∘ (assign ρ j false).fill)
  obtain ⟨t₁, ht₁, hd₁⟩ := exists_computes_depth_eq_complexity (h ∘ (assign ρ j true).fill)
  refine (complexity_le_depth (t := node j t₀ t₁) fun x => ?_).trans_eq
    (by rw [depth_node, hd₀, hd₁])
  rw [eval_node, Function.comp_apply]
  cases hxj : x j <;> simp only [Bool.cond_false, Bool.cond_true]
  · simpa [assign, ← hxj, ← PartialAssignment.fill_of_eq_none hj x] using ht₀ x
  · simpa [assign, ← hxj, ← PartialAssignment.fill_of_eq_none hj x] using ht₁ x

end PartialAssignmentHelpers

section BlockCompositionLowerBound

/-- Block composition of a search relation `R` with inner Boolean functions `g`. -/
@[expose] def blockComposeRel {ι O : Type*} {κ : ι → Type*}
    (R : (ι → Bool) → O → Prop) (g : (i : ι) → (κ i → Bool) → Bool) :
    ((Σ i, κ i) → Bool) → O → Prop :=
  fun x o => R (fun i => g i (fun j => x ⟨i, j⟩)) o

/-- Query credit accumulated on a still-open block (`0` once the block is constant). -/
private noncomputable def blockCredit {α : Type*} [Finite α]
    (h : (α → Bool) → Bool) (p : PartialAssignment α) : ℕ :=
  if complexity (h ∘ p.fill) = 0 then 0 else complexity h - complexity (h ∘ p.fill)

/-- Outer input `z` agrees with the forced value of every closed (constant) block under `ρ`. -/
private def MatchesClosed {ι : Type*} {κ : ι → Type*} [∀ i, Finite (κ i)]
    (g : (i : ι) → (κ i → Bool) → Bool) (ρ : (i : ι) → PartialAssignment (κ i))
    (z : ι → Bool) : Prop :=
  ∀ i, complexity (g i ∘ (ρ i).fill) = 0 → z i = g i ((ρ i).fill fun _ => false)

private theorem blockComposeRel_eval_branch_of_update
    {ι O : Type*} [DecidableEq ι] {κ : ι → Type*} [∀ i, DecidableEq (κ i)]
    {R : (ι → Bool) → O → Prop} {g : (i : ι) → (κ i → Bool) → Bool}
    {ρ : (i : ι) → PartialAssignment (κ i)} {i : ι} {j : κ i} {b : Bool}
    {l r : DecisionTree (Σ i', κ i') O} (hρij : ρ i j = none)
    (hT : ∀ x : (Σ i', κ i') → Bool,
      (∀ i' : ι, (ρ i').Agrees (fun j' => x ⟨i', j'⟩)) →
      blockComposeRel R g x ((node ⟨i, j⟩ l r).eval x)) :
    ∀ x : (Σ i', κ i') → Bool,
      (∀ i' : ι,
        (Function.update ρ i (assign (ρ i) j b) i').Agrees (fun j' => x ⟨i', j'⟩)) →
      blockComposeRel R g x ((cond b r l).eval x) := by
  intro x hx
  obtain ⟨hOrig, hxb⟩ :=
    (PartialAssignment.agrees_update_iff_of_eq_none hρij b _).1 (by simpa using hx i)
  have hEv := hT x fun i' => by
    rcases eq_or_ne i' i with rfl | hne
    · exact hOrig
    · simpa [hne] using hx i'
  cases b <;> simpa [eval_node, hxb] using hEv

private theorem exists_branch_const_of_both_zero {α : Type*} [Finite α] [DecidableEq α]
    {h : (α → Bool) → Bool} {ρ : PartialAssignment α} {j : α}
    (hpos : 1 ≤ complexity (h ∘ ρ.fill))
    (hd₀ : complexity (h ∘ (assign ρ j false).fill) = 0)
    (hd₁ : complexity (h ∘ (assign ρ j true).fill) = 0) (target : Bool) :
    ∃ b : Bool, h ((assign ρ j b).fill fun _ => false) = target := by
  have hne : h ((assign ρ j false).fill fun _ => false) ≠
      h ((assign ρ j true).fill fun _ => false) := fun heq => by
    have hall (x : α → Bool) : h (ρ.fill x) = h ((assign ρ j false).fill fun _ => false) := by
      have hf := PartialAssignment.agrees_iff_fill_eq.1
        ((PartialAssignment.agrees_fill ρ x).update (i := j) rfl)
      cases hjb : ρ.fill x j <;> rw [← hf, hjb]
      · exact complexity_eq_zero_iff.1 hd₀ _ _
      · exact (complexity_eq_zero_iff.1 hd₁ _ _).trans heq.symm
    have h0 := (complexity_eq_zero_iff (f := h ∘ ρ.fill)).2 fun x y => (hall x).trans (hall y).symm
    omega
  cases hc₀ : h ((assign ρ j false).fill fun _ => false) <;>
    cases hc₁ : h ((assign ρ j true).fill fun _ => false) <;> cases target <;>
    first | exact absurd (hc₀.trans hc₁.symm) hne | exact ⟨false, hc₀⟩ | exact ⟨true, hc₁⟩

private theorem blockCredit_step {α : Type*} [Finite α] [DecidableEq α]
    (h : (α → Bool) → Bool) (ρ : PartialAssignment α) {j : α} (hj : ρ j = none) :
    (∃ b : Bool,
      (complexity (h ∘ (assign ρ j b).fill) = 0 ↔ complexity (h ∘ ρ.fill) = 0) ∧
      (complexity (h ∘ ρ.fill) = 0 →
        h ((assign ρ j b).fill fun _ => false) = h (ρ.fill fun _ => false)) ∧
      blockCredit h (assign ρ j b) ≤ blockCredit h ρ + 1) ∨
    (1 ≤ complexity h ∧ blockCredit h ρ = complexity h - 1 ∧
      ∀ target : Bool, ∃ b : Bool,
        complexity (h ∘ (assign ρ j b).fill) = 0 ∧
        h ((assign ρ j b).fill fun _ => false) = target) := by
  by_cases h0 : complexity (h ∘ ρ.fill) = 0
  · have hEq (x) : h ((assign ρ j false).fill x) = h (ρ.fill fun _ => false) :=
      (congrArg h (PartialAssignment.fill_fill_update hj false x)).symm.trans
        (complexity_eq_zero_iff.1 h0 _ _)
    have h0' := (complexity_eq_zero_iff (f := h ∘ (assign ρ j false).fill)).2 fun x y =>
      (hEq x).trans (hEq y).symm
    exact Or.inl ⟨false, by simp [h0, h0'], fun _ => hEq _, by simp [blockCredit, h0, h0']⟩
  let d (b : Bool) := complexity (h ∘ (assign ρ j b).fill)
  have hBranch : complexity (h ∘ ρ.fill) ≤ max (d false) (d true) + 1 :=
    complexity_comp_fill_le_max_add_one h ρ j hj
  have hle1 := complexity_comp_fill_le ρ h
  have hcr : blockCredit h ρ = complexity h - complexity (h ∘ ρ.fill) := by simp [blockCredit, h0]
  obtain ⟨b, hmax⟩ : ∃ b, d b = max (d false) (d true) :=
    (le_total (d false) (d true)).elim (fun h => ⟨true, (max_eq_right h).symm⟩)
      (fun h => ⟨false, (max_eq_left h).symm⟩)
  have hle2 : d b ≤ complexity h := complexity_comp_fill_le (assign ρ j b) h
  by_cases hb0 : d b = 0
  · have h1 : complexity (h ∘ ρ.fill) = 1 := by omega
    refine Or.inr ⟨by omega, h1 ▸ hcr, fun target => ?_⟩
    obtain ⟨b', hb'⟩ := exists_branch_const_of_both_zero (by omega)
      (by omega : d false = 0) (by omega : d true = 0) target
    exact ⟨b', b'.casesOn (by omega : d false = 0) (by omega : d true = 0), hb'⟩
  · have hcb : blockCredit h (assign ρ j b) = complexity h - d b := by simp [blockCredit, d, hb0]
    exact Or.inl ⟨b, by simp [h0, show complexity (h ∘ (assign ρ j b).fill) ≠ 0 from hb0],
      fun h => absurd h h0, by omega⟩

/-- Inductive core of the exact weighted-depth adversary simulation for `blockComposeRel`. -/
private theorem exists_solves_weightedDepth_le_aux
    {ι O : Type*} {κ : ι → Type*} [∀ i, Finite (κ i)]
    {R : (ι → Bool) → O → Prop} {g : (i : ι) → (κ i → Bool) → Bool}
    (T : DecisionTree (Σ i, κ i) O) :
    ∀ (S : Finset ι) (ρ : (i : ι) → PartialAssignment (κ i)),
      (∀ i ∉ S, blockCredit (g i) (ρ i) = 0) →
      (∀ x : (Σ i, κ i) → Bool,
        (∀ i : ι, (ρ i).Agrees (fun j => x ⟨i, j⟩)) →
        blockComposeRel R g x (T.eval x)) →
      ∃ t : DecisionTree ι O,
        (∀ z : ι → Bool, MatchesClosed g ρ z → R z (t.eval z)) ∧
        t.weightedDepth (fun i => complexity (g i)) ≤
          T.depth + ∑ i ∈ S, blockCredit (g i) (ρ i) := by
  classical
  induction T with
  | leaf o =>
      intro S ρ _ hT
      refine ⟨leaf o, fun z hz => ?_, by simp⟩
      choose u huExt huEq using fun i => (em (complexity (g i ∘ (ρ i).fill) = 0)).elim
        (fun h0 => ⟨(ρ i).fill fun _ => false, PartialAssignment.agrees_fill _ _, (hz i h0).symm⟩)
        (fun h0 => exists_agrees_eq_of_one_le_complexity_comp_fill (by omega) (z i))
      simpa [blockComposeRel, funext huEq] using hT (fun p => u p.1 p.2) huExt
  | node p l r ihl ihr =>
      intro S ρ hZero hT
      rcases p with ⟨i, j⟩
      have hdl : l.depth + 1 ≤ (node ⟨i, j⟩ l r).depth := by simp [depth_node]
      have hdr : r.depth + 1 ≤ (node ⟨i, j⟩ l r).depth := by simp [depth_node]
      cases hρij : ρ i j with
      | some b =>
          cases b
          · exact (ihl S ρ hZero fun x hx => by simpa [eval_node, hx i j _ hρij] using hT x hx).imp
              fun _ ⟨hs, hw⟩ => ⟨hs, by omega⟩
          · exact (ihr S ρ hZero fun x hx => by simpa [eval_node, hx i j _ hρij] using hT x hx).imp
              fun _ ⟨hs, hw⟩ => ⟨hs, by omega⟩
      | none =>
          let ρ' (b : Bool) := Function.update ρ i (assign (ρ i) j b)
          have hStep (b : Bool) : ∃ t : DecisionTree ι O,
              (∀ z, MatchesClosed g (ρ' b) z → R z (t.eval z)) ∧
              t.weightedDepth (fun k => complexity (g k)) + blockCredit (g i) (ρ i) + 1 ≤
                (node ⟨i, j⟩ l r).depth + ∑ k ∈ S, blockCredit (g k) (ρ k) +
                  blockCredit (g i) (assign (ρ i) j b) := by
            have hZ' (k) (hk : k ∉ insert i S) : blockCredit (g k) (ρ' b k) = 0 := by
              simp only [Finset.mem_insert, not_or] at hk
              simpa [ρ', hk.1] using hZero k hk.2
            have hSum : (∑ k ∈ insert i S, blockCredit (g k) (ρ' b k)) + blockCredit (g i) (ρ i) =
                (∑ k ∈ S, blockCredit (g k) (ρ k)) + blockCredit (g i) (assign (ρ i) j b) := by
              rw [Finset.sum_apply_update_add_of_mem (Finset.mem_insert_self i S)
                (fun k p => blockCredit (g k) p)]
              by_cases hi : i ∈ S <;> simp [hi, hZero]
            have hT' := blockComposeRel_eval_branch_of_update (b := b) hρij hT
            cases b
            · exact (ihl _ _ hZ' hT').imp fun _ ⟨hs, hw⟩ => ⟨hs, by omega⟩
            · exact (ihr _ _ hZ' hT').imp fun _ ⟨hs, hw⟩ => ⟨hs, by omega⟩
          rcases blockCredit_step (g i) (ρ i) hρij with ⟨b, hiff, heq, hcred⟩ | ⟨hge1, hci, hClose⟩
          · exact (hStep b).imp fun _ ⟨hs, hw⟩ => ⟨fun z hz => hs z fun k hk => by
              rcases eq_or_ne k i with rfl | hne
              · simp only [ρ', Function.update_self] at hk ⊢
                exact (hz k (hiff.1 hk)).trans (heq (hiff.1 hk)).symm
              · simpa [ρ', hne] using hz k (by simpa [ρ', hne] using hk), by omega⟩
          · have hBuild (target : Bool) : ∃ tSub : DecisionTree ι O,
                (∀ z, MatchesClosed g ρ z → z i = target → R z (tSub.eval z)) ∧
                tSub.weightedDepth (fun k => complexity (g k)) + complexity (g i) ≤
                  (node ⟨i, j⟩ l r).depth + ∑ k ∈ S, blockCredit (g k) (ρ k) := by
              obtain ⟨b, h0', hval⟩ := hClose target
              have hcb : blockCredit (g i) (assign (ρ i) j b) = 0 := by simp [blockCredit, h0']
              exact (hStep b).imp fun _ ⟨hs, hw⟩ => ⟨fun z hz hzi => hs z fun k hk => by
                rcases eq_or_ne k i with rfl | hne
                · simpa [ρ', hzi] using hval.symm
                · simpa [ρ', hne] using hz k (by simpa [ρ', hne] using hk), by omega⟩
            choose tSub htSub hdSub using hBuild
            refine ⟨node i (tSub false) (tSub true), fun z hz => by
              cases hzi : z i <;> simpa [eval_node, hzi] using htSub _ z hz hzi,
              (max_add_add_right ..).symm.trans_le (max_le (hdSub false) (hdSub true))⟩

/-- **Exact Heterogeneous Weighted-Depth Lower Bound for Block-Composed Search Relations**:
for any search relation `R` and surjective inner Boolean functions `g i`, every decision tree `T`
solving `blockComposeRel R g` yields an outer decision tree `t` solving `R` whose weighted depth
under `i ↦ complexity (g i)` is at most `T.depth`. -/
theorem exists_solves_weightedDepth_le_of_solves_blockComposeRel
    {ι O : Type*}
    {κ : ι → Type*} [∀ i, Finite (κ i)]
    {R : (ι → Bool) → O → Prop}
    {g : (i : ι) → (κ i → Bool) → Bool}
    (hg : ∀ i : ι, Function.Surjective (g i))
    {T : DecisionTree (Σ i, κ i) O}
    (hT : T.Solves (blockComposeRel R g)) :
    ∃ t : DecisionTree ι O,
      t.Solves R ∧ t.weightedDepth (fun i => complexity (g i)) ≤ T.depth := by
  obtain ⟨t, htSol, htDepth⟩ :=
    exists_solves_weightedDepth_le_aux (R := R) (g := g) T ∅ (fun _ => PartialAssignment.empty)
      (fun _ _ => by simp [blockCredit, Function.comp_def]) (fun x _ => hT x)
  refine ⟨t, fun z => htSol z fun i h0 => ?_, by simpa using htDepth⟩
  have h1 := one_le_complexity_of_surjective (hg i)
  change complexity (g i) = 0 at h0
  omega

/-- Upper bound for `blockComposeRel`: substituting optimal inner trees into `t` solves
`blockComposeRel R g` with depth at most `t.weightedDepth (fun i => complexity (g i))`. -/
theorem exists_solves_blockComposeRel_depth_le
    {ι O : Type*} {κ : ι → Type*} [∀ i, Finite (κ i)]
    {R : (ι → Bool) → O → Prop}
    {t : DecisionTree ι O} (ht : t.Solves R)
    (g : (i : ι) → (κ i → Bool) → Bool) :
    ∃ T : DecisionTree (Σ i, κ i) O,
      T.Solves (blockComposeRel R g) ∧
      T.depth ≤ t.weightedDepth (fun i => complexity (g i)) := by
  choose s hsComp hsDepth using fun i => exists_computes_depth_eq_complexity (g i)
  refine ⟨t.substitute fun i => mapQueries (Sigma.mk i) (s i), fun x => ?_, ?_⟩
  · have hEq : (fun i => (s i).eval fun j => x ⟨i, j⟩) = fun i => g i fun j => x ⟨i, j⟩ :=
      funext fun i => hsComp i _
    simpa [blockComposeRel, Function.comp_def, hEq] using ht (fun i => g i fun j => x ⟨i, j⟩)
  · exact (depth_substitute_le _ _).trans_eq (by simp only [depth_mapQueries, hsDepth])

/-- **Exact Multiplicative Composition Theorem for Search Relations**:
if `g : (κ → Bool) → Bool` is surjective, then
`relComplexity (blockComposeRel R (fun _ => g)) = relComplexity R * complexity g`. -/
theorem relComplexity_blockComposeRel_eq_mul
    {ι κ O : Type*} [Finite κ]
    (R : (ι → Bool) → O → Prop)
    (g : (κ → Bool) → Bool) (hg : Function.Surjective g) :
    relComplexity (blockComposeRel R (fun _ : ι => g)) =
      relComplexity R * (complexity g : ℕ∞) := by
  refine le_antisymm ?_ (le_relComplexity fun T hT => ?_)
  · by_cases htop : relComplexity R = ⊤
    · rw [htop, ENat.top_mul
        (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (one_le_complexity_of_surjective hg)))]
      exact le_top
    · lift relComplexity R to ℕ using htop with d hd
      obtain ⟨t, htSol, htDepth⟩ := exists_solves_depth_le_of_relComplexity_le hd.symm.le
      obtain ⟨T, hTSol, hTDepth⟩ := exists_solves_blockComposeRel_depth_le htSol (fun _ : ι => g)
      rw [weightedDepth_const] at hTDepth
      exact (relComplexity_le_of_solves hTSol).trans
        (by exact_mod_cast hTDepth.trans (Nat.mul_le_mul_right _ htDepth))
  · obtain ⟨t, htSol, htWeighted⟩ :=
      exists_solves_weightedDepth_le_of_solves_blockComposeRel (fun _ => hg) hT
    rw [weightedDepth_const] at htWeighted
    exact (mul_le_mul_left (relComplexity_le_of_solves htSol) _).trans
      (by exact_mod_cast htWeighted)

/-- **Exact Montanaro–Tal Multiplicative Decision-Tree Composition Theorem**
[Montanaro2014], [Tal2013]: for any outer function `f` and any inner Boolean function `g`,
`complexity (f ⋄ g) = complexity f * complexity g`. -/
theorem complexity_blockCompose_eq_mul
    {ι κ β : Type*} [Finite ι] [Finite κ]
    (f : (ι → Bool) → β) (g : (κ → Bool) → Bool) :
    complexity (fun x : (Σ _ : ι, κ) → Bool => f (fun i => g (fun j => x ⟨i, j⟩))) =
      complexity f * complexity g := by
  by_cases hg : Function.Surjective g
  · have hRel := relComplexity_blockComposeRel_eq_mul (fun z o => o = f z) g hg
    change relComplexity (fun (x : (Σ _ : ι, κ) → Bool) o =>
      o = f (fun i => g (fun j => x ⟨i, j⟩))) = _ at hRel
    rw [relComplexity_graph_eq_complexity, relComplexity_graph_eq_complexity, ← Nat.cast_mul]
      at hRel
    exact Nat.cast_inj.1 hRel
  · rw [Function.Surjective] at hg
    push Not at hg
    obtain ⟨c, hc⟩ := hg
    have hconst : Function.IsConst g := fun x y => by
      cases hgx : g x <;> cases hgy : g y <;> cases c <;> simp_all
    rw [complexity_eq_zero_iff.2 fun x y => congrArg f (funext fun _ => hconst _ _),
      complexity_eq_zero_iff.2 hconst, mul_zero]

/-- Exact multiplicative decision-tree complexity for canonical
`Cslib.BooleanFunction.blockCompose` [Montanaro2014], [Tal2013]. -/
theorem complexity_booleanBlockCompose_eq_mul
    {m k : ℕ} (f : Cslib.BooleanFunction m) (g : Cslib.BooleanFunction k) :
    complexity (f.blockCompose g) = complexity f * complexity g := by
  let e : (Σ _ : Fin m, Fin k) ≃ Fin (m * k) :=
    (Equiv.sigmaEquivProd (Fin m) (Fin k)).trans finProdFinEquiv
  rw [← complexity_equiv e (f.blockCompose g)]
  convert complexity_blockCompose_eq_mul f g using 2
  funext x
  rw [Cslib.BooleanFunction.blockCompose_apply]
  congr 1 with i
  congr 1 with j
  simp [Cslib.BitString.block, e]

/-- Exact power law for deterministic decision-tree complexity of `iterBlockCompose`
[Montanaro2014], [Tal2013]. -/
theorem complexity_iterBlockCompose_eq_pow
    {m : ℕ} (f : Cslib.BooleanFunction m) :
    ∀ r : ℕ, complexity (Cslib.BooleanFunction.iterBlockCompose f r) = (complexity f) ^ r
  | 0 => by
      rw [pow_zero (complexity f)]
      refine le_antisymm ?_ (one_le_complexity_of_surjective fun b => ⟨fun _ => b, rfl⟩)
      refine (complexity_le_depth (t := node ⟨0, Nat.zero_lt_one⟩ (leaf false) (leaf true))
        fun x => ?_).trans_eq rfl
      simp only [eval_node, eval_leaf, Cslib.BooleanFunction.iterBlockCompose_zero]
      cases x ⟨0, Nat.zero_lt_one⟩ <;> rfl
  | r + 1 => by
      rw [Cslib.BooleanFunction.iterBlockCompose_succ f r]
      exact (complexity_booleanBlockCompose_eq_mul
        (Cslib.BooleanFunction.iterBlockCompose f r) f).trans
        (by rw [complexity_iterBlockCompose_eq_pow f r, pow_succ])

end BlockCompositionLowerBound

section SequentialSearchComposition

/-- Sequential composition of query search relations: given `(z₁, z₂)`, find `(i, j)` such that
`R₁ z₁ i` holds and `R₂ i (z₂ i) j` holds. -/
@[expose] def searchComposeRel {ι₁ ι₂ O₁ O₂ : Type*}
    (R₁ : (ι₁ → Bool) → O₁ → Prop) (R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop) :
    (ι₁ ⊕ (O₁ × ι₂) → Bool) → O₁ × O₂ → Prop :=
  fun z ans =>
    R₁ (fun u => z (Sum.inl u)) ans.fst ∧
      R₂ ans.fst (fun v => z (Sum.inr (ans.fst, v))) ans.snd

/-- Decision-tree complexity of a search relation `R` restricted to inputs agreeing with `ρ`. -/
private noncomputable abbrev relRestrComplexity {α O : Type*}
    (R : (α → Bool) → O → Prop) (ρ : PartialAssignment α) : ℕ∞ :=
  relComplexity (fun x o => ρ.Agrees x → R x o)

private theorem exists_update_relRestrComplexity_le_add_one {α O : Type*} [DecidableEq α]
    (R : (α → Bool) → O → Prop) (ρ : PartialAssignment α) (j : α) :
    ∃ b : Bool, relRestrComplexity R ρ ≤ relRestrComplexity R (assign ρ j b) + 1 := by
  by_cases h0 : relRestrComplexity R (assign ρ j false) = ⊤
  · exact ⟨false, by simp [h0]⟩
  by_cases h1 : relRestrComplexity R (assign ρ j true) = ⊤
  · exact ⟨true, by simp [h1]⟩
  lift relRestrComplexity R (assign ρ j false) to ℕ using h0 with d₀ hd₀
  lift relRestrComplexity R (assign ρ j true) to ℕ using h1 with d₁ hd₁
  obtain ⟨t₀, ht₀, htd₀⟩ := exists_solves_depth_le_of_relComplexity_le hd₀.symm.le
  obtain ⟨t₁, ht₁, htd₁⟩ := exists_solves_depth_le_of_relComplexity_le hd₁.symm.le
  have hnode : relRestrComplexity R ρ ≤ ((node j t₀ t₁).depth : ℕ∞) :=
    relComplexity_le_of_solves fun x hx => by
      cases hxj : x j <;> simp only [eval_node, hxj, Bool.cond_false, Bool.cond_true]
      · exact ht₀ x (hx.update hxj)
      · exact ht₁ x (hx.update hxj)
  have hmax : relRestrComplexity R ρ ≤ ((max d₀ d₁ + 1 : ℕ) : ℕ∞) :=
    hnode.trans (Nat.cast_le.2 (Nat.add_le_add_right (max_le_max htd₀ htd₁) 1))
  rcases le_total d₀ d₁ with hle | hge
  · exact ⟨true, hmax.trans (by rw [max_eq_right hle, Nat.cast_add, Nat.cast_one, hd₁])⟩
  · exact ⟨false, hmax.trans (by rw [max_eq_left hge, Nat.cast_add, Nat.cast_one, hd₀])⟩

/-- Inductive core of the additive adversary lower bound for `searchComposeRel`. -/
private theorem exists_relRestrComplexity_add_le_depth_aux
    {ι₁ ι₂ O₁ O₂ : Type*}
    {R₁ : (ι₁ → Bool) → O₁ → Prop} {R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop}
    (T : DecisionTree (ι₁ ⊕ (O₁ × ι₂)) (O₁ × O₂)) :
    ∀ ρ : PartialAssignment (ι₁ ⊕ (O₁ × ι₂)),
      (∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool, ρ.Agrees z → searchComposeRel R₁ R₂ z (T.eval z)) →
      ∃ i : O₁,
        (∃ z, ρ.Agrees z ∧ (T.eval z).1 = i) ∧
        relRestrComplexity R₁ (ρ ∘ Sum.inl) +
          relRestrComplexity (R₂ i) (ρ ∘ fun v => Sum.inr (i, v)) ≤ (T.depth : ℕ∞) := by
  classical
  induction T with
  | leaf ans =>
      intro ρ hT
      refine ⟨ans.1, ⟨ρ.fill fun _ => false, PartialAssignment.agrees_fill ρ _, rfl⟩,
        (add_le_add (b := 0) (d := 0) ?_ ?_).trans_eq (by simp)⟩
      · exact relComplexity_le_of_solves (t := leaf ans.1) fun x₁ hx₁ =>
          PartialAssignment.agrees_iff_fill_eq.1 hx₁ ▸
            (hT (ρ.fill (Sum.elim x₁ fun _ => false)) (PartialAssignment.agrees_fill ρ _)).1
      · exact relComplexity_le_of_solves (t := leaf ans.2) fun x₂ hx₂ =>
          PartialAssignment.agrees_iff_fill_eq.1 hx₂ ▸
            (hT (ρ.fill (Sum.elim (fun _ => false) fun p => x₂ p.2))
              (PartialAssignment.agrees_fill ρ _)).2
  | node q l r ihl ihr =>
      intro ρ hT
      let F ρ' i := relRestrComplexity R₁ (ρ' ∘ Sum.inl) +
        relRestrComplexity (R₂ i) (ρ' ∘ fun v => Sum.inr (i, v))
      have hChild (b : Bool) (ρ' : PartialAssignment _)
          (hLift : ∀ z, ρ'.Agrees z → ρ.Agrees z ∧ z q = b) :
          ∃ i, (∃ z, ρ.Agrees z ∧ ((node q l r).eval z).1 = i) ∧
            F ρ' i + 1 ≤ ((node q l r).depth : ℕ∞) := by
        have hrec : ∃ i, (∃ z, ρ'.Agrees z ∧ ((cond b r l).eval z).1 = i) ∧
            F ρ' i ≤ ((cond b r l).depth : ℕ∞) := by
          cases b
          · exact ihl ρ' fun z hz => by simpa [eval_node, (hLift z hz).2] using hT z (hLift z hz).1
          · exact ihr ρ' fun z hz => by simpa [eval_node, (hLift z hz).2] using hT z (hLift z hz).1
        exact hrec.imp fun _ ⟨⟨z, hz, hze⟩, hi⟩ =>
          ⟨⟨z, (hLift z hz).1, by cases b <;> simpa [eval_node, (hLift z hz).2] using hze⟩,
            (add_le_add hi le_rfl).trans
              (by cases b <;> exact_mod_cast (by simp [depth_node] : _ ≤ (node q l r).depth))⟩
      cases hρq : ρ q with
      | some b => exact (hChild b ρ fun z hz => ⟨hz, hz q _ hρq⟩).imp fun _ ⟨hr, hi⟩ =>
          ⟨hr, le_self_add.trans hi⟩
      | none =>
          have hStep (b : Bool) := hChild b (assign ρ q b) fun z hz =>
            (PartialAssignment.agrees_update_iff_of_eq_none hρq b z).1 hz
          cases q with
          | inl u =>
              obtain ⟨b, hb⟩ := exists_update_relRestrComplexity_le_add_one R₁ (ρ ∘ Sum.inl) u
              obtain ⟨i, hreach, hi⟩ := hStep b
              simp only [F, Function.update_comp_eq_of_injective ρ Sum.inl_injective,
                  Function.update_comp_eq_of_forall_ne ρ _ fun _ => Sum.inr_ne_inl] at hi
              exact ⟨i, hreach, ((add_le_add hb le_rfl).trans_eq (add_right_comm ..)).trans hi⟩
          | inr pair =>
              obtain ⟨b, hb⟩ := exists_update_relRestrComplexity_le_add_one
                (R₂ pair.1) (ρ ∘ fun v => Sum.inr (pair.1, v)) pair.2
              obtain ⟨i, hreach, hi⟩ := hStep b
              simp only [F, Function.update_comp_eq_of_forall_ne ρ _ fun _ => Sum.inl_ne_inr] at hi
              rcases eq_or_ne i pair.1 with rfl | hne
              · rw [Function.update_comp_eq_of_injective ρ
                  (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)] at hi
                exact ⟨pair.1, hreach,
                  ((add_le_add le_rfl hb).trans_eq (add_assoc ..).symm).trans hi⟩
              · rw [Function.update_comp_eq_of_forall_ne ρ _
                  fun _ h => hne (Prod.mk.inj (Sum.inr.inj h)).1] at hi
                exact ⟨i, hreach, le_self_add.trans hi⟩

/-- **Additive Adversary Lower Bound for Sequential Search-Problem Composition**:
every decision tree `T` solving `searchComposeRel R₁ R₂` produces some outer output `i : O₁`
(`∃ z, (T.eval z).1 = i`, hence an `R₁`-valid witness) with
`relComplexity R₁ + relComplexity (R₂ i) ≤ T.depth`. For heterogeneous `R₂`, this yields
`D(R₁) + ⨅ i, D(R₂ i)` over outputs produced by `T` and need not match
`exists_solves_searchComposeRel_depth_le`; exactness holds in the uniform case
(`relComplexity_searchComposeRel_eq_add`). -/
theorem exists_relComplexity_add_le_depth_of_solves_searchComposeRel
    {ι₁ ι₂ O₁ O₂ : Type*}
    {R₁ : (ι₁ → Bool) → O₁ → Prop} {R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop}
    {T : DecisionTree (ι₁ ⊕ (O₁ × ι₂)) (O₁ × O₂)}
    (hT : T.Solves (searchComposeRel R₁ R₂)) :
    ∃ i : O₁, (∃ z, (T.eval z).1 = i) ∧
      relComplexity R₁ + relComplexity (R₂ i) ≤ (T.depth : ℕ∞) := by
  simpa [relRestrComplexity, relComplexity, Solves, PartialAssignment.Agrees] using
    exists_relRestrComplexity_add_le_depth_aux T PartialAssignment.empty fun z _ => hT z

/-- Upper bound for sequential search-problem composition via `DecisionTree.bind`, matching
`exists_relComplexity_add_le_depth_of_solves_searchComposeRel` in the uniform case. -/
theorem exists_solves_searchComposeRel_depth_le
    {ι₁ ι₂ O₁ O₂ : Type*}
    {R₁ : (ι₁ → Bool) → O₁ → Prop} {R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop}
    {t₁ : DecisionTree ι₁ O₁} (ht₁ : t₁.Solves R₁)
    {t₂ : (i : O₁) → DecisionTree ι₂ O₂} (ht₂ : ∀ i : O₁, (t₂ i).Solves (R₂ i))
    {d₂ : ℕ} (hd₂ : ∀ i : O₁, (t₂ i).depth ≤ d₂) :
    ∃ T : DecisionTree (ι₁ ⊕ (O₁ × ι₂)) (O₁ × O₂),
      T.Solves (searchComposeRel R₁ R₂) ∧ T.depth ≤ t₁.depth + d₂ := by
  refine ⟨(mapQueries Sum.inl t₁).bind
    fun i => (mapQueries (fun v => Sum.inr (i, v)) (t₂ i)).map (Prod.mk i), fun z => ?_, ?_⟩
  · simpa [searchComposeRel, Function.comp_def] using
      ⟨ht₁ (fun u => z (Sum.inl u)), ht₂ _ (fun v => z (Sum.inr (_, v)))⟩
  · simpa [depth_mapQueries] using
      depth_bind_le (mapQueries Sum.inl t₁) _ fun i => by
        simpa [depth_map, depth_mapQueries] using hd₂ i

/-- **Exact Additive Composition Identity for Homogeneous Search Relations**:
`relComplexity (searchComposeRel R (fun _ => S)) = relComplexity R + relComplexity S`. -/
theorem relComplexity_searchComposeRel_eq_add
    {ι₁ ι₂ O₁ O₂ : Type*}
    (R : (ι₁ → Bool) → O₁ → Prop) (S : (ι₂ → Bool) → O₂ → Prop) :
    relComplexity (searchComposeRel R (fun _ : O₁ => S)) =
      relComplexity R + relComplexity S := by
  refine le_antisymm ?_ (le_relComplexity fun T hT =>
    (exists_relComplexity_add_le_depth_of_solves_searchComposeRel hT).choose_spec.2)
  by_cases hR : relComplexity R = ⊤
  · simp [hR]
  by_cases hS : relComplexity S = ⊤
  · simp [hS]
  lift relComplexity R to ℕ using hR with d₁ hd₁
  lift relComplexity S to ℕ using hS with d₂ hd₂
  obtain ⟨t₁, ht₁, hd₁'⟩ := exists_solves_depth_le_of_relComplexity_le hd₁.symm.le
  obtain ⟨t₂, ht₂, hd₂'⟩ := exists_solves_depth_le_of_relComplexity_le hd₂.symm.le
  obtain ⟨T, hTSol, hTDepth⟩ :=
    exists_solves_searchComposeRel_depth_le ht₁ (fun _ : O₁ => ht₂) (fun _ => hd₂')
  exact (relComplexity_le_of_solves hTSol).trans
    (by exact_mod_cast hTDepth.trans (Nat.add_le_add_right hd₁' d₂))

end SequentialSearchComposition

end Cslib.DecisionTree
