/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.MonomialSparsity
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# AND-decision trees

An *AND-decision tree* over Boolean variables indexed by `ι` queries arbitrary conjunctions
(monomials) `andOn S x = ∏_{i ∈ S} xᵢ` at each internal node and branches on the Boolean answer
([KnopLovettMcGuireYuan2021a]; [KnopLovettMcGuireYuan2021b]; [McGuire2026], Section 1). Its depth
is the longest root-to-leaf path, and the *AND-decision tree depth* `AndDecisionTree.complexity f`
(`DT_∧(f)`) is the least depth of an AND-decision tree computing `f`.

Every ordinary coordinate decision tree embeds into an AND-decision tree by querying singletons
(`AndDecisionTree.ofDecisionTree`), so `DT_∧(f) ≤ D(f) ≤ |ι|`
(`complexity_le_decisionTree_complexity`, `complexity_le_card`). Conversely, every AND-decision
tree of depth `d` computes a Boolean function whose multilinear representation has at most `3 ^ d`
nonzero monomials and monomial `ℓ₁`-norm at most `3 ^ d` ([KnopLovettMcGuireYuan2021a];
[McGuire2026], Section 1), giving `log₃ spar(f) ≤ DT_∧(f)` and `‖f‖₁ ≤ 3 ^ DT_∧(f)`.

The dimension-free upper bound `DT_∧(f) = O(log⁷ spar(f))` of Sam McGuire [McGuire2026] is proved
in `CslibFrontier.Computability.DecisionTree.AndSparsity`.

## Main definitions

* `Cslib.BitString.andOn`: the conjunction `∏_{i ∈ S} xᵢ` of a subset `S` of coordinates.
* `Cslib.AndDecisionTree`: AND-decision trees over `ι` with outputs in `β`.
* `Cslib.AndDecisionTree.eval`, `Cslib.AndDecisionTree.depth`,
  `Cslib.AndDecisionTree.Computes`, `Cslib.AndDecisionTree.complexity`.
* `Cslib.AndDecisionTree.ofDecisionTree`, `Cslib.AndDecisionTree.map`,
  `Cslib.AndDecisionTree.mapQueries`.

## Main results

* `Cslib.AndDecisionTree.complexity_le_decisionTree_complexity`,
  `Cslib.AndDecisionTree.complexity_le_card`: `DT_∧(f) ≤ D(f) ≤ |ι|`.
* `Cslib.AndDecisionTree.complexity_andOn`,
  `Cslib.AndDecisionTree.complexity_not`,
  `Cslib.AndDecisionTree.complexity_comp_equiv`: basic values and invariance laws.
* `Cslib.AndDecisionTree.card_monomialSupport_le_three_pow_complexity`,
  `Cslib.AndDecisionTree.monomialSparsity_le_three_pow_complexity`,
  `Cslib.AndDecisionTree.logb_three_monomialSparsity_le_complexity`:
  `spar(f) ≤ 3 ^ DT_∧(f)` and `log₃ spar(f) ≤ DT_∧(f)`.
* `Cslib.AndDecisionTree.monomialL1Norm_le_three_pow_complexity`: `‖f‖₁ ≤ 3 ^ DT_∧(f)`.

## References

* [S. McGuire, *Dimension-free log-rank and lifting for AND-functions*][McGuire2026]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Guest column: Models of computation between decision
  trees and communication*][KnopLovettMcGuireYuan2021a]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Log-rank and lifting for
  AND-functions*][KnopLovettMcGuireYuan2021b]
-/

public section

namespace Cslib

namespace BitString

/-- The conjunction `∏_{i ∈ S} xᵢ` of the bits of `x` on the subset `S : Finset ι`. -/
@[expose] def andOn {ι : Type*} (S : Finset ι) (x : ι → Bool) : Bool :=
  decide (∀ i ∈ S, x i = true)

@[simp]
theorem andOn_empty {ι : Type*} (x : ι → Bool) : andOn (∅ : Finset ι) x = true := by
  simp [andOn]

@[simp]
theorem andOn_singleton {ι : Type*} (i : ι) (x : ι → Bool) : andOn ({i} : Finset ι) x = x i := by
  simp [andOn]

theorem andOn_eq_true_iff {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    andOn S x = true ↔ ∀ i ∈ S, x i = true := by
  simp [andOn]

theorem andOn_indicator_iff {ι : Type*} [DecidableEq ι] (S X : Finset ι) :
    andOn S (fun i => decide (i ∈ X)) = true ↔ S ⊆ X := by
  simp [andOn, Finset.subset_iff]

theorem andOn_union {ι : Type*} [DecidableEq ι] (S T : Finset ι) (x : ι → Bool) :
    andOn (S ∪ T) x = (andOn S x && andOn T x) := by
  simp [andOn, or_imp, forall_and]

theorem andOn_and {ι : Type*} (S : Finset ι) (x y : ι → Bool) :
    andOn S (fun i => x i && y i) = (andOn S x && andOn S y) := by
  simp [andOn, forall_and]

theorem bitVal_andOn {ι R : Type*} [CommRing R] (S : Finset ι) (x : ι → Bool) :
    bitVal R (andOn S x) = monomial R S x := by
  simp [andOn, monomial_apply, bitVal]

end BitString

/-- An **AND-decision tree** over Boolean variables indexed by `ι` with outputs in `β`: each
internal node queries the conjunction `BitString.andOn query x = ∏_{i ∈ query} xᵢ` and branches
to `ifFalse` (`0`) or `ifTrue` (`1`) ([KnopLovettMcGuireYuan2021b]; [McGuire2026], Section 1). -/
inductive AndDecisionTree (ι β : Type*) : Type _
  /-- Output `val`. -/
  | leaf (val : β) : AndDecisionTree ι β
  /-- Query `BitString.andOn query x`, continuing with `ifFalse` or `ifTrue`. -/
  | node (query : Finset ι) (ifFalse ifTrue : AndDecisionTree ι β) : AndDecisionTree ι β

namespace AndDecisionTree

open BitString Finset

section Core

variable {ι ι' β γ : Type*}

/-- Evaluate an AND-decision tree on input `x : ι → Bool`. -/
@[expose] def eval : AndDecisionTree ι β → (ι → Bool) → β
  | .leaf b, _ => b
  | .node S t₀ t₁, x => if andOn S x then t₁.eval x else t₀.eval x

/-- The depth (longest root-to-leaf path) of an AND-decision tree. -/
@[expose] def depth : AndDecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- Predicate asserting that `t` computes `f` on every input `x : ι → Bool`. -/
@[expose] def Computes (t : AndDecisionTree ι β) (f : (ι → Bool) → β) : Prop :=
  ∀ x : ι → Bool, t.eval x = f x

@[simp] theorem eval_leaf (b : β) (x : ι → Bool) : (leaf b).eval x = b := rfl

@[simp] theorem eval_node (S : Finset ι) (t₀ t₁ : AndDecisionTree ι β) (x : ι → Bool) :
    (node S t₀ t₁).eval x = if andOn S x then t₁.eval x else t₀.eval x := rfl

@[simp] theorem depth_leaf (b : β) : (leaf b : AndDecisionTree ι β).depth = 0 := rfl

@[simp] theorem depth_node (S : Finset ι) (t₀ t₁ : AndDecisionTree ι β) :
    (node S t₀ t₁).depth = max t₀.depth t₁.depth + 1 := rfl

/-- Embed an ordinary decision tree as an AND-decision tree querying singletons `{i}`. -/
@[expose] def ofDecisionTree : DecisionTree ι β → AndDecisionTree ι β
  | .leaf b => .leaf b
  | .node i t₀ t₁ => .node {i} (ofDecisionTree t₀) (ofDecisionTree t₁)

@[simp]
theorem eval_ofDecisionTree (t : DecisionTree ι β) (x : ι → Bool) :
    (ofDecisionTree t).eval x = t.eval x := by
  induction t <;> simp [ofDecisionTree, DecisionTree.eval, *]

@[simp]
theorem depth_ofDecisionTree (t : DecisionTree ι β) : (ofDecisionTree t).depth = t.depth := by
  induction t <;> simp [ofDecisionTree, DecisionTree.depth, *]

/-- Relabel the leaves of an AND-decision tree. -/
@[expose] def map (g : β → γ) : AndDecisionTree ι β → AndDecisionTree ι γ
  | .leaf b => .leaf (g b)
  | .node S t₀ t₁ => .node S (t₀.map g) (t₁.map g)

@[simp]
theorem eval_map (g : β → γ) (t : AndDecisionTree ι β) (x : ι → Bool) :
    (t.map g).eval x = g (t.eval x) := by
  induction t <;> simp [map, apply_ite g, *]

@[simp]
theorem depth_map (g : β → γ) (t : AndDecisionTree ι β) : (t.map g).depth = t.depth := by
  induction t <;> simp [map, *]

/-- Map every query set `S : Finset ι'` along an embedding `e : ι' ↪ ι`. -/
@[expose] def mapQueries (e : ι' ↪ ι) : AndDecisionTree ι' β → AndDecisionTree ι β
  | .leaf b => .leaf b
  | .node S t₀ t₁ => .node (S.map e) (t₀.mapQueries e) (t₁.mapQueries e)

@[simp]
theorem depth_mapQueries (e : ι' ↪ ι) (t : AndDecisionTree ι' β) :
    (t.mapQueries e).depth = t.depth := by
  induction t <;> simp [mapQueries, *]

@[simp]
theorem eval_mapQueries (e : ι' ↪ ι) (t : AndDecisionTree ι' β) (x : ι → Bool) :
    (t.mapQueries e).eval x = t.eval (x ∘ e) := by
  induction t <;> simp [mapQueries, andOn, *]

/-- Deterministic **AND-decision tree depth** `DT_∧(f)`: the minimum depth of an AND-decision tree
computing `f` ([McGuire2026], Section 1). Finiteness ensures the feasible set is nonempty. -/
-- Finiteness restricts the public domain; `sInf` itself does not require it.
@[expose, nolint unusedArguments]
noncomputable def complexity [Finite ι] (f : (ι → Bool) → β) : ℕ :=
  sInf {d : ℕ | ∃ t : AndDecisionTree ι β, t.Computes f ∧ t.depth ≤ d}

/-- Every function `(ι → Bool) → β` on finitely many variables is computed by an AND-decision tree
of depth at most `|ι|`. -/
theorem exists_computes [Fintype ι] (f : (ι → Bool) → β) :
    ∃ t : AndDecisionTree ι β, t.Computes f ∧ t.depth ≤ Fintype.card ι :=
  let ⟨t, ht, hd⟩ := DecisionTree.exists_computes f
  ⟨ofDecisionTree t, fun x => by simp [ht x], by simpa using hd⟩

/-- Witness extraction: there exists an AND-decision tree computing `f` of depth at most
`complexity f`. -/
theorem exists_computes_complexity [Finite ι] (f : (ι → Bool) → β) :
    ∃ t : AndDecisionTree ι β, t.Computes f ∧ t.depth ≤ complexity f := by
  have := Fintype.ofFinite ι
  obtain ⟨t₀, ht₀, _⟩ := exists_computes f
  exact Nat.sInf_mem (s := {d : ℕ | ∃ t : AndDecisionTree ι β, t.Computes f ∧ t.depth ≤ d})
    ⟨t₀.depth, t₀, ht₀, le_rfl⟩

/-- Upper-bound rule: any AND-decision tree computing `f` bounds `DT_∧(f)` by its depth. -/
theorem complexity_le_of_computes [Finite ι] {f : (ι → Bool) → β} {t : AndDecisionTree ι β}
    (ht : t.Computes f) : complexity f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- `DT_∧(f) ≤ D(f)`: AND-decision trees generalize ordinary coordinate decision trees. -/
theorem complexity_le_decisionTree_complexity [Finite ι] (f : (ι → Bool) → β) :
    complexity f ≤ DecisionTree.complexity f := by
  have := Fintype.ofFinite ι
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  exact (complexity_le_of_computes (t := ofDecisionTree t) fun x => by simp [ht x]).trans
    (by simp [hd])

/-- `DT_∧(f) ≤ |ι|`. -/
theorem complexity_le_card [Fintype ι] (f : (ι → Bool) → β) : complexity f ≤ Fintype.card ι :=
  let ⟨_, ht, hd⟩ := exists_computes f
  (complexity_le_of_computes ht).trans hd

theorem complexity_eq_zero_of_const [Finite ι] {f : (ι → Bool) → β}
    (h : ∃ b, ∀ x, f x = b) : complexity f = 0 :=
  let ⟨b, hb⟩ := h
  Nat.le_zero.mp (complexity_le_of_computes (t := .leaf b) fun x => (hb x).symm)

/-- Any conjunction `andOn S` has AND-decision tree depth `1` if `S` is nonempty and `0` if `S` is
empty (contrasting with ordinary decision tree depth `|S|`). -/
theorem complexity_andOn [Finite ι] (S : Finset ι) :
    complexity (andOn S) = if S.Nonempty then 1 else 0 := by
  split_ifs with hS
  · refine le_antisymm ((complexity_le_of_computes (t := .node S (.leaf false) (.leaf true))
      fun x => by cases h : andOn S x <;> simp [h]).trans (by simp)) ?_
    obtain ⟨t, ht, hd⟩ := exists_computes_complexity (andOn S)
    cases t with
    | leaf b =>
      obtain ⟨i, hi⟩ := hS
      have h : ∀ j, j ∉ S := by
        simpa [andOn] using (ht fun _ => true).symm.trans (ht fun _ => false)
      exact absurd hi (h i)
    | node _ _ _ => exact (Nat.succ_pos _).trans_le hd
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    exact complexity_eq_zero_of_const ⟨true, andOn_empty⟩

/-- Negating the output of a Boolean function preserves `DT_∧(f)`. -/
theorem complexity_not [Finite ι] (f : (ι → Bool) → Bool) :
    complexity (fun x => !f x) = complexity f := by
  have key (g : (ι → Bool) → Bool) : complexity (fun x => !g x) ≤ complexity g := by
    obtain ⟨t, ht, hd⟩ := exists_computes_complexity g
    exact (complexity_le_of_computes (t := t.map (!·)) fun x => by simp [ht x]).trans
      (by simpa using hd)
  exact le_antisymm (key f) (by simpa using key fun x => !f x)

/-- Relabeling variables along an equivalence preserves `DT_∧(f)`. -/
theorem complexity_comp_equiv [Finite ι] [Finite ι'] (e : ι ≃ ι') (f : (ι' → Bool) → β) :
    complexity (fun x => f (x ∘ e.symm)) = complexity f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, ht, hd⟩ := exists_computes_complexity f
    exact (complexity_le_of_computes (t := t.mapQueries e.symm.toEmbedding) fun x => by
      simpa using ht (x ∘ e.symm)).trans (by simpa using hd)
  · obtain ⟨t, ht, hd⟩ := exists_computes_complexity fun x => f (x ∘ e.symm)
    exact (complexity_le_of_computes (t := t.mapQueries e.toEmbedding) fun y => by
      simpa [Function.comp_def] using ht (y ∘ e)).trans (by simpa using hd)

end Core

section SparsityAndL1LowerBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem bitVal_eval_node (S : Finset ι) (t₀ t₁ : AndDecisionTree ι Bool) (x : ι → Bool) :
    bitVal ℝ ((node S t₀ t₁).eval x) =
      bitVal ℝ (t₀.eval x) +
        monomial ℝ S x * (bitVal ℝ (t₁.eval x) - bitVal ℝ (t₀.eval x)) := by
  rw [eval_node, ← bitVal_andOn]
  cases andOn S x <;> simp

omit [Fintype ι] [DecidableEq ι] in
private theorem measure_eval_le_three_pow_depth (μ : ((ι → Bool) → ℝ) → ℝ)
    (hconst : ∀ b : Bool, μ (fun _ => bitVal ℝ b) ≤ 1)
    (hadd : ∀ f g, μ (fun x => f x + g x) ≤ μ f + μ g)
    (hsub : ∀ f g, μ (fun x => f x - g x) ≤ μ f + μ g)
    (hmul : ∀ (S : Finset ι) (g : (ι → Bool) → ℝ),
      μ (fun x => monomial ℝ S x * g x) ≤ μ g)
    (t : AndDecisionTree ι Bool) :
    μ (fun x => bitVal ℝ (t.eval x)) ≤ (3 : ℝ) ^ t.depth := by
  induction t with
  | leaf b => simpa using hconst b
  | node S t₀ t₁ ih₀ ih₁ =>
    rw [funext (bitVal_eval_node S t₀ t₁), depth_node, pow_succ]
    have h1 := hadd (fun x => bitVal ℝ (t₀.eval x))
      (fun x => monomial ℝ S x * (bitVal ℝ (t₁.eval x) - bitVal ℝ (t₀.eval x)))
    have h2 := (hmul S _).trans
      (hsub (fun x => bitVal ℝ (t₁.eval x)) (fun x => bitVal ℝ (t₀.eval x)))
    have hp0 : (3 : ℝ) ^ t₀.depth ≤ (3 : ℝ) ^ max t₀.depth t₁.depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have hp1 : (3 : ℝ) ^ t₁.depth ≤ (3 : ℝ) ^ max t₀.depth t₁.depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    linarith

/-- An AND-decision tree of depth `d` computes a function with at most `3 ^ d` nonzero monomials
([KnopLovettMcGuireYuan2021a]; [McGuire2026], Section 1). -/
theorem card_monomialSupport_eval_le_three_pow_depth (t : AndDecisionTree ι Bool) :
    #(monomialSupport fun x => bitVal ℝ (t.eval x)) ≤ 3 ^ t.depth := by
  exact_mod_cast measure_eval_le_three_pow_depth (ι := ι) (fun g => (#(monomialSupport g) : ℝ))
    (fun b => by exact_mod_cast card_monomialSupport_const_le (ι := ι) (bitVal ℝ b))
    (fun f g => by exact_mod_cast card_monomialSupport_add_le f g)
    (fun f g => by exact_mod_cast card_monomialSupport_sub_le f g)
    (fun S g => by exact_mod_cast card_monomialSupport_mul_monomial_le S g) t

/-- An AND-decision tree of depth `d` computes a function with monomial `ℓ₁`-norm at most `3 ^ d`
([KnopLovettMcGuireYuan2021a]; [McGuire2026], Section 1). -/
theorem monomialL1Norm_eval_le_three_pow_depth (t : AndDecisionTree ι Bool) :
    monomialL1Norm (fun x => bitVal ℝ (t.eval x)) ≤ (3 : ℝ) ^ t.depth :=
  measure_eval_le_three_pow_depth (ι := ι) monomialL1Norm
    (fun b => by cases b <;> simp [monomialL1Norm_const])
    monomialL1Norm_add_le monomialL1Norm_sub_le monomialL1Norm_mul_monomial_le t

/-- Total monomial support size is at most `3 ^ DT_∧(f)`. -/
theorem card_monomialSupport_le_three_pow_complexity (f : (ι → Bool) → Bool) :
    #(monomialSupport fun x => bitVal ℝ (f x)) ≤ 3 ^ complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_complexity f
  rw [show (fun x => bitVal ℝ (f x)) = fun x => bitVal ℝ (t.eval x) from
    funext fun x => congrArg _ (ht x).symm]
  exact (card_monomialSupport_eval_le_three_pow_depth t).trans (Nat.pow_le_pow_right (by decide) hd)

/-- Sparsity lower bound on AND-decision tree depth: `spar(f) ≤ 3 ^ DT_∧(f)`
([KnopLovettMcGuireYuan2021a]; [McGuire2026], Section 1). -/
theorem monomialSparsity_le_three_pow_complexity (f : (ι → Bool) → Bool) :
    monomialSparsity (fun x => bitVal ℝ (f x)) ≤ 3 ^ complexity f :=
  (monomialSparsity_le_card_monomialSupport _).trans
    (card_monomialSupport_le_three_pow_complexity f)

/-- Logarithmic form of the sparsity lower bound: `log₃(spar(f)) ≤ DT_∧(f)`
([KnopLovettMcGuireYuan2021a]; [McGuire2026], Section 1). -/
theorem logb_three_monomialSparsity_le_complexity (f : (ι → Bool) → Bool) :
    Real.logb 3 (monomialSparsity fun x => bitVal ℝ (f x)) ≤ complexity f := by
  rcases Nat.eq_zero_or_pos (monomialSparsity fun x => bitVal ℝ (f x)) with h | h
  · simp [h]
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast monomialSparsity_le_three_pow_complexity f

/-- Monomial `ℓ₁`-norm upper bound in terms of AND-decision tree depth: `‖f‖₁ ≤ 3 ^ DT_∧(f)`
([KnopLovettMcGuireYuan2021a]; [McGuire2026], Section 1). -/
theorem monomialL1Norm_le_three_pow_complexity (f : (ι → Bool) → Bool) :
    monomialL1Norm (fun x => bitVal ℝ (f x)) ≤ (3 : ℝ) ^ complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_complexity f
  rw [show (fun x => bitVal ℝ (f x)) = fun x => bitVal ℝ (t.eval x) from
    funext fun x => congrArg _ (ht x).symm]
  exact (monomialL1Norm_eval_le_three_pow_depth t).trans (pow_le_pow_right₀ (by norm_num) hd)

end SparsityAndL1LowerBounds

end AndDecisionTree

end Cslib
