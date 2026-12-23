/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.DirectSum.Deterministic
public import CslibFrontier.Computability.QueryComplexity.Randomized.Promise.Basic
import CslibFrontier.Computability.DecisionTree.Truncate
import CslibFrontier.Computability.QueryComplexity.Randomized.DistributionalCost

/-!
# Direct Sum Theorems for Deterministic and Randomized Decision Trees

This file proves the bounded-error randomized direct sum theorems for decision tree complexity of
arbitrary (possibly partial) search relations, following Jain, Klauck, and Santha
[JainKlauckSantha2010] (locators follow `arXiv:1004.0105v1`), and re-exports the deterministic
direct sum theorems from `CslibFrontier.Computability.QueryComplexity.DirectSum.Deterministic`.

A relation `R : (ι → Bool) → β → Prop` is evaluated on its domain `{x | ∃ y, R x y}` via its
totalization `Cslib.QueryComplexity.totalizeRel`, which accepts every output outside the domain.
Bounded-error randomized complexity `Cslib.QueryComplexity.relRandComplexity` specializes
`Cslib.RandomizedCost.simplexComplexity` to `Cslib.DecisionTree.randomizedCost` (inheriting Yao's
minimax principle directly).

## Main definitions

* `Cslib.QueryComplexity.relRandComplexity`: bounded-error randomized query complexity `R_ε(R)`.

## Main results

* `Cslib.QueryComplexity.le_relRandComplexity_tensorRel`: randomized direct sum
  `δ² · |J| · R_{ε / (1 - δ) + δ}(R) ≤ R_ε(R^{⊗ J})` for arbitrary relations and `0 < δ < 1`.
* `Cslib.QueryComplexity.le_randomizedComplexity_tensor` and
  `Cslib.QueryComplexity.le_randomizedComplexityOn_tensor`: specializations to total and promise
  functions.

## References

* [R. Jain, H. Klauck, M. Santha, *Optimal Direct Sum Results for Deterministic and Randomized
  Decision Tree Complexity*][JainKlauckSantha2010]
-/

public section

open scoped NNReal

namespace Cslib.QueryComplexity

open Convexity DecisionTree

/-! ## Relational randomized complexity -/

section RandomizedDefinitions

variable {J ι β : Type*}

/-- Bounded-error randomized decision tree complexity `R_ε(R)` of a relation `R`, requiring error
probability at most `ε` on every input in the domain of `R`. Finiteness of `ι` and nonemptiness
of `β` ensure that the underlying `ℕ∞` complexity is finite, so `ENat.toNat` is lossless. -/
-- Finiteness and nonemptiness restrict the public domain; `toNat` itself does not require them.
@[expose, nolint unusedArguments]
noncomputable def relRandComplexity [Finite ι] [Nonempty β] (ε : ℝ≥0)
    (R : (ι → Bool) → β → Prop) : ℕ :=
  ((DecisionTree.randomizedCost ι β).simplexComplexity ε (totalizeRel R)).toNat

/-- For a total function `f`, `relRandComplexity` of its graph agrees with
`randomizedComplexity`. -/
@[simp]
theorem relRandComplexity_graph [Finite ι] [Nonempty β] (ε : ℝ≥0) (f : (ι → Bool) → β) :
    relRandComplexity ε (fun x y => y = f x) = randomizedComplexity ε f := by
  simp only [relRandComplexity, randomizedComplexity, show totalizeRel (fun x y => y = f x) =
    fun x y => y = f x from funext fun x => funext fun y => propext ⟨(· ⟨f x, rfl⟩), fun h _ => h⟩]

private theorem coe_relRandComplexity [Finite ι] [Nonempty β] (ε : ℝ≥0)
    (R : (ι → Bool) → β → Prop) :
    (relRandComplexity ε R : ℕ∞) =
      (DecisionTree.randomizedCost ι β).simplexComplexity ε (totalizeRel R) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes fun x =>
    if h : ∃ y, R x y then h.choose else Classical.arbitrary β
  exact ENat.natCast_toNat <| ne_top_of_le_ne_top (ENat.natCast_ne_top _) <|
    RandomizedCost.simplexComplexity_le_maxCost (C := DecisionTree.randomizedCost ι β)
      (μ := StdSimplex.single t) fun x =>
      (StdSimplex.errorProb_single_of_pos
        (Acc := fun t : DecisionTree ι β => totalizeRel R x (t.eval x))
        fun hx => by simpa only [ht x, hx, ↓reduceDIte] using hx.choose_spec).trans_le ε.coe_nonneg

/-- For a promise function `(P, f)`, `relRandComplexity` of `fun x y => x ∈ P ∧ y = f x` agrees
with `randomizedComplexityOn`. -/
theorem relRandComplexity_promise [Finite ι] [Nonempty β] (ε : ℝ≥0) (P : Set (ι → Bool))
    (f : (ι → Bool) → β) :
    relRandComplexity ε (fun x y => x ∈ P ∧ y = f x) = randomizedComplexityOn ε P f := by
  apply ENat.natCast_inj.mp
  rw [coe_relRandComplexity, coe_randomizedComplexityOn,
    show totalizeRel (fun x y => x ∈ P ∧ y = f x) = fun x y => x ∈ P → y = f x from
      funext fun x => funext fun y => propext
        ⟨fun h hx => (h ⟨f x, hx, rfl⟩).2, fun h ⟨_, hx, _⟩ => ⟨hx, h hx⟩⟩]

end RandomizedDefinitions

/-! ## Bounded-error randomized direct sum theorems -/

section Randomized

variable {J ι β : Type*}

/-- Any input distribution `ν` can be conditioned onto the domain `{x | ∃ y, R x y}` (when
nonempty) without decreasing `simplexDistributionalComplexity` of `totalizeRel R`. -/
private theorem exists_dom_support_distComplexity_ge [Finite ι] [Nonempty β]
    (ε : ℝ≥0) (R : (ι → Bool) → β → Prop) (hdom : ∃ x y, R x y)
    (ν : StdSimplex ℝ (ι → Bool)) :
    ∃ ν' : StdSimplex ℝ (ι → Bool), (∀ x ∈ ν'.weights.support, ∃ y, R x y) ∧
      (DecisionTree.randomizedCost ι β).simplexDistributionalComplexity ε ν (totalizeRel R) ≤
        (DecisionTree.randomizedCost ι β).simplexDistributionalComplexity ε ν' (totalizeRel R) := by
  classical
  have := Fintype.ofFinite ι
  let M : ℝ := ∑ x : ι → Bool, if ∃ y, R x y then ν.weights x else 0
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun x _ => ite_nonneg (ν.nonneg x) le_rfl
  by_cases hM : M = 0
  · obtain ⟨x₀, y₀, hx₀⟩ := hdom
    have herr : ν.errorProb (fun x => totalizeRel R x ((DecisionTree.leaf y₀).eval x)) = 0 :=
      StdSimplex.errorProb_eq_zero_iff.mpr fun x hx hR =>
        (Finsupp.mem_support_iff.mp hx <| by
          simpa [hR] using ((Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
            ite_nonneg (ν.nonneg x) le_rfl).mp hM) x (Finset.mem_univ x)).elim
    exact ⟨StdSimplex.single x₀, fun x hx =>
        (by simpa [StdSimplex.single] using hx : x = x₀) ▸ ⟨y₀, hx₀⟩,
      (RandomizedCost.simplexDistributionalComplexity_le_cost
        (C := DecisionTree.randomizedCost ι β) (m := DecisionTree.leaf y₀)
        (herr.trans_le ε.coe_nonneg)).trans zero_le⟩
  · have hM1 : M ≤ 1 := (Finset.sum_le_sum fun x _ => by
      split_ifs <;> [exact le_rfl; exact ν.nonneg x]).trans_eq (by simp)
    let ν' : StdSimplex ℝ (ι → Bool) := StdSimplex.ofFintype
      (fun x => if ∃ y, R x y then ν.weights x / M else 0)
      (fun x => ite_nonneg (div_nonneg (ν.nonneg x) hM0) le_rfl)
      (by rw [show (∑ x : ι → Bool, if ∃ y, R x y then ν.weights x / M else 0) = M / M by
        simp only [M, Finset.sum_div, apply_ite (· / M), zero_div], div_self hM])
    obtain ⟨t, hterr, htd⟩ := RandomizedCost.exists_simplexDistributionalComplexity_eq
      (C := DecisionTree.randomizedCost ι β) (R := totalizeRel R) (ε := ε) ν'
      (ne_top_of_le_ne_top (coe_relRandComplexity ε R ▸ ENat.natCast_ne_top _)
        (RandomizedCost.simplexDistributionalComplexity_le_simplexComplexity ν'))
    have hscale : ν.errorProb (fun x => totalizeRel R x (t.eval x)) =
        M * ν'.errorProb (fun x => totalizeRel R x (t.eval x)) := by
      rw [StdSimplex.errorProb_eq_sum, StdSimplex.errorProb_eq_sum,
        Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
        Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [ν', StdSimplex.weights_ofFintype]
      by_cases hx : ∃ y, R x y
      · simp [hx, mul_div_cancel₀ _ hM]
      · simp [hx, show totalizeRel R x (t.eval x) from fun h => absurd h hx]
    exact ⟨ν', fun x hx => Classical.byContradiction fun hno =>
        Finsupp.mem_support_iff.mp hx (by simp [ν', hno]),
      (RandomizedCost.simplexDistributionalComplexity_le_cost (C := DecisionTree.randomizedCost ι β)
        (hscale.le.trans ((mul_le_of_le_one_left StdSimplex.errorProb_nonneg hM1).trans
          hterr))).trans htd.le⟩

/-- Restrict a multi-block tree to block `j` by fixing all other blocks to `xrest` and projecting
each leaf to coordinate `j`. -/
private def restrictBlock [DecidableEq J] (j : J) (xrest : {i : J // i ≠ j} → ι → Bool) :
    DecisionTree (J × ι) (J → β) → DecisionTree ι β
  | .leaf b => .leaf (b j)
  | .node (i, p) t₀ t₁ =>
      if h : i = j then .node p (restrictBlock j xrest t₀) (restrictBlock j xrest t₁)
      else cond (xrest ⟨i, h⟩ p) (restrictBlock j xrest t₁) (restrictBlock j xrest t₀)

private def mergeBlock [DecidableEq J] (j : J) (xrest : {i : J // i ≠ j} → ι → Bool)
    (xj : ι → Bool) : J × ι → Bool :=
  fun pt => if h : pt.fst = j then xj pt.snd else xrest ⟨pt.fst, h⟩ pt.snd

private theorem restrictBlock_spec [DecidableEq J] (t : DecisionTree (J × ι) (J → β)) (j : J)
    (xrest : {i : J // i ≠ j} → ι → Bool) (xj : ι → Bool) :
    (restrictBlock j xrest t).cost xj =
        t.weightedCost (fun pt => if pt.fst = j then 1 else 0) (mergeBlock j xrest xj) ∧
      (restrictBlock j xrest t).eval xj = t.eval (mergeBlock j xrest xj) j := by
  induction t with
  | leaf _ => exact ⟨rfl, rfl⟩
  | node ip t₀ t₁ ih₀ ih₁ =>
    rcases ip with ⟨i, p⟩
    by_cases hij : i = j
    · subst hij
      cases hxp : xj p <;> simp [restrictBlock, DecisionTree.cost_node, mergeBlock, hxp, ih₀, ih₁]
    · cases hxr : xrest ⟨i, hij⟩ p <;> simp [restrictBlock, mergeBlock, hij, hxr, ih₀, ih₁]

/-- Truncating `t` at depth `k` with a fallback leaf adds at most `distributionalCost / (k + 1)`
to its distributional error (Markov's inequality on query cost). -/
private theorem errorProb_truncate_le (dflt : β) (t : DecisionTree ι β)
    (ν : StdSimplex ℝ (ι → Bool)) (P : (ι → Bool) → β → Prop) (k : ℕ) :
    ν.errorProb (fun x => P x (((t.truncate k).map (·.getD dflt)).eval x)) ≤
      ν.errorProb (fun x => P x (t.eval x)) + t.distributionalCost ν / ((k : ℝ) + 1) := by
  classical
  have hpath (x : ι → Bool) : (t.path x).length = t.cost x := by
    induction t with
    | leaf _ => rfl
    | node i t₀ t₁ ih₀ ih₁ =>
      cases hx : x i <;> simp [DecisionTree.path, hx, ih₀, ih₁, Nat.add_comm]
  simp only [StdSimplex.errorProb_eq_sum, DecisionTree.distributionalCost_eq_sum, Finsupp.sum,
    Finset.sum_div, ← Finset.sum_add_distrib, mul_div_assoc, ← mul_add]
  gcongr with x _
  by_cases hc : t.cost x ≤ k
  · simp only [DecisionTree.eval_map, DecisionTree.eval_truncate, hpath, hc, ↓reduceIte,
      Option.getD_some]
    exact le_add_of_nonneg_right (by positivity)
  · have h1 : (1 : ℝ) ≤ (t.cost x : ℝ) / ((k : ℝ) + 1) :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hc))
    split_ifs <;> linarith

/-- Product distribution `∏ i : I, ν` as a `StdSimplex`. -/
private noncomputable def piSimplex {I α : Type*} [Fintype I] [DecidableEq I] [Fintype α]
    (ν : StdSimplex ℝ α) : StdSimplex ℝ (I → α) :=
  StdSimplex.ofFintype
    (fun y => ∏ i : I, ν.weights (y i))
    (fun _ => Finset.prod_nonneg fun _ _ => ν.nonneg _)
    (by
      rw [← Fintype.prod_sum fun (_ : I) (a : α) => ν.weights a]
      simp)

/-- Coordinate product distribution `ν^{⊗ J}` on `J × ι → Bool`, factoring at any block `j` into
`piSimplex ν` on `{i : J // i ≠ j}` and `ν` on block `j`. -/
private noncomputable def blockProdSimplex [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    (ν : StdSimplex ℝ (ι → Bool)) : StdSimplex ℝ (J × ι → Bool) :=
  StdSimplex.ofFintype
    (fun x => ∏ j : J, ν.weights fun i => x (j, i))
    (fun _ => Finset.prod_nonneg fun _ _ => ν.nonneg _)
    (by
      have hcv := Fintype.sum_equiv (Equiv.curry J ι Bool)
        (fun x : J × ι → Bool => ∏ j : J, ν.weights fun i => x (j, i))
        (fun y : J → ι → Bool => ∏ j : J, ν.weights (y j)) fun _ => rfl
      rw [hcv, ← Fintype.prod_sum fun (_ : J) (a : ι → Bool) => ν.weights a]
      simp)

private theorem blockProdSimplex_disintegrate [Fintype J] [DecidableEq J] [Fintype ι]
    [DecidableEq ι] (ν : StdSimplex ℝ (ι → Bool)) (j : J) (F : (J × ι → Bool) → ℝ) :
    (piSimplex (I := {i : J // i ≠ j}) ν).weights.sum
        (fun xrest wr => wr * ν.weights.sum fun xj wj => wj * F (mergeBlock j xrest xj)) =
      (blockProdSimplex ν).weights.sum fun x w => w * F x := by
  let e : (({i : J // i ≠ j} → ι → Bool) × (ι → Bool)) ≃ (J × ι → Bool) :=
    { toFun := fun p => mergeBlock j p.1 p.2
      invFun := fun x => (fun i q => x (i.val, q), fun q => x (j, q))
      left_inv := fun ⟨xr, xj⟩ => Prod.ext
        (funext fun i => funext fun q => by simp [mergeBlock, i.prop])
        (funext fun q => by simp [mergeBlock])
      right_inv := fun x => funext fun ⟨i, q⟩ => by by_cases h : i = j <;> simp [mergeBlock, h] }
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  have hinner (xr) :=
    Finsupp.sum_fintype ν.weights (fun xj wj => wj * F (mergeBlock j xr xj)) fun _ => zero_mul _
  simp only [hinner, Finset.mul_sum, piSimplex, blockProdSimplex, StdSimplex.weights_ofFintype]
  rw [← Fintype.sum_prod_type (f := fun p : ({i : J // i ≠ j} → ι → Bool) × (ι → Bool) =>
    (∏ i, ν.weights (p.1 i)) * (ν.weights p.2 * F (mergeBlock j p.1 p.2)))]
  refine Fintype.sum_equiv e _ _ fun ⟨xr, xj⟩ => ?_
  rw [← mul_assoc]
  refine congrArg (· * _) ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, mul_comm]
  exact congrArg₂ (· * ·) (by simp [e, mergeBlock])
    (Finset.prod_congr rfl fun i _ => by simp [e, mergeBlock, i.prop])

private theorem exists_block_expected_cost_le [Fintype J] [DecidableEq J] [Nonempty J]
    (t : DecisionTree (J × ι) (J → β)) (μ : StdSimplex ℝ (J × ι → Bool)) :
    ∃ j : J, (μ.weights.sum fun x w =>
        w * (t.weightedCost (fun pt => if pt.fst = j then 1 else 0) x : ℝ)) ≤
      (t.depth : ℝ) / Fintype.card J := by
  have hpart (x : J × ι → Bool) :
      ∑ j : J, t.weightedCost (fun pt => if pt.fst = j then 1 else 0) x = t.cost x := by
    induction t with
    | leaf _ => simp
    | node ip t₀ t₁ ih₀ ih₁ =>
      cases hx : x ip <;> simp [DecisionTree.cost_node, hx, ← ih₀, ← ih₁, Finset.sum_add_distrib]
  by_contra! h
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne'] at hlt
  refine hlt.not_ge ?_
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  simpa only [← Finset.mul_sum, Finsupp.sum] using
    StdSimplex.sum_mul_le_of_forall_le (μ := μ) fun x _ => by
      exact_mod_cast (hpart x).le.trans (t.cost_le_depth x)

/-- Given a deterministic tree `t₀` of depth at most `c` with `ν^{⊗ J}`-error at most `ε` on
`R^{⊗ J}` (where `ν` is supported on `dom(R)`), extract a single-block tree of depth at most
`⌊c / (δ² |J|)⌋` with `ν`-error at most `ε / (1 - δ) + δ` on `R`. -/
private theorem exists_single_block_tree [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype ι] [DecidableEq ι] [Nonempty β] {R : (ι → Bool) → β → Prop}
    {ν : StdSimplex ℝ (ι → Bool)}
    (hν : ∀ x ∈ ν.weights.support, ∃ y, R x y) (t₀ : DecisionTree (J × ι) (J → β))
    {c : ℕ} (ht₀d : t₀.depth ≤ c) {ε δ : ℝ} (ht₀e : (blockProdSimplex ν).errorProb
      (fun x => totalizeRel (tensorRel R J) x (t₀.eval x)) ≤ ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ s : DecisionTree ι β, s.depth ≤ ⌊(c : ℝ) / (δ ^ 2 * Fintype.card J)⌋₊ ∧
      ν.errorProb (fun xj => totalizeRel R xj (s.eval xj)) ≤ ε / (1 - δ) + δ := by
  classical
  obtain ⟨j, hj⟩ := exists_block_expected_cost_le t₀ (blockProdSimplex ν)
  let P := piSimplex (I := {i : J // i ≠ j}) ν
  have hg : P.weights.sum (fun xr w => w * (restrictBlock j xr t₀).distributionalCost ν) ≤
      (c : ℝ) / Fintype.card J := by
    refine le_trans (le_of_eq ?_) (hj.trans (by gcongr))
    rw [← blockProdSimplex_disintegrate ν j]
    exact Finsupp.sum_congr fun xr _ => by
      simp only [DecisionTree.distributionalCost_eq_sum,
        fun xj => (restrictBlock_spec t₀ j xr xj).left]
  have hh : P.weights.sum (fun xr w => w * ν.errorProb fun xj =>
      totalizeRel (tensorRel R J) (mergeBlock j xr xj) (t₀.eval (mergeBlock j xr xj))) ≤ ε :=
    (show P.weights.sum _ = _ by
      simpa only [P, StdSimplex.errorProb_eq_sum] using
        blockProdSimplex_disintegrate ν j fun x =>
          if totalizeRel (tensorRel R J) x (t₀.eval x) then (0 : ℝ) else 1).le.trans ht₀e
  obtain ⟨xr, hxr, hcost, herr⟩ := P.exists_mem_support_two_bounds
    (fun _ _ => DecisionTree.distributionalCost_nonneg _ _)
    (fun _ _ => StdSimplex.errorProb_nonneg) hg hh hδ0 hδ1
  have hxr_dom (i : {i : J // i ≠ j}) : ∃ y, R (xr i) y :=
    hν (xr i) (Finsupp.mem_support_iff.mpr fun hz => Finsupp.mem_support_iff.mp hxr <|
      (show P.weights xr = ∏ r, ν.weights (xr r) by simp [P, piSimplex]).trans
        (Finset.prod_eq_zero (Finset.mem_univ i) hz))
  let t₁ := restrictBlock j xr t₀
  have ht₁e : ν.errorProb (fun xj => totalizeRel R xj (t₁.eval xj)) ≤ ε / (1 - δ) := by
    refine le_trans ?_ herr
    simp only [StdSimplex.errorProb_eq_sum, Finsupp.sum]
    gcongr with xj hxj
    split_ifs with h1 h2 h2 <;> norm_num
    exact absurd (fun _ => (restrictBlock_spec t₀ j xr xj).2 ▸ by
      simpa [mergeBlock] using h2 ⟨fun r =>
        if hr : r = j then (hν xj hxj).choose else (hxr_dom ⟨r, hr⟩).choose, fun r => by
          rcases eq_or_ne r j with rfl | hr
          · simpa [mergeBlock] using (hν xj hxj).choose_spec
          · simpa [mergeBlock, hr] using (hxr_dom ⟨r, hr⟩).choose_spec⟩ j) h1
  set k : ℕ := ⌊(c : ℝ) / (δ ^ 2 * Fintype.card J)⌋₊
  refine ⟨(t₁.truncate k).map (·.getD (Classical.arbitrary β)),
    by simpa using t₁.depth_truncate_le k,
    (errorProb_truncate_le _ t₁ ν (totalizeRel R) k).trans (add_le_add ht₁e ?_)⟩
  rw [div_le_iff₀ (by positivity)]
  exact hcost.trans <| (le_of_eq (by field_simp)).trans <|
    mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le hδ0.le

/-- **Bounded-error randomized direct sum theorem for relations**
[JainKlauckSantha2010, Section 4, Theorem 2 (p. 5)]: for every (possibly partial) relation
`R : (ι → Bool) → β → Prop`, finite block index type `J`, error parameter `ε : ℝ≥0`, and
`0 < δ < 1`, `δ² · |J| · R_{ε / (1 - δ) + δ}(R) ≤ R_ε(R^{⊗ J})`. -/
theorem le_relRandComplexity_tensorRel [Fintype J] [Finite ι] [Nonempty β]
    (R : (ι → Bool) → β → Prop) (ε : ℝ≥0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ 2 * Fintype.card J *
        (relRandComplexity
          ⟨(ε : ℝ) / (1 - δ) + δ, add_nonneg (div_nonneg ε.coe_nonneg (sub_pos.mpr hδ1).le) hδ0.le⟩
          R : ℝ) ≤
      relRandComplexity ε (tensorRel R J) := by
  classical
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp [Fintype.card_eq_zero]
  have := Fintype.ofFinite ι
  let ε' : ℝ≥0 :=
    ⟨(ε : ℝ) / (1 - δ) + δ, add_nonneg (div_nonneg ε.coe_nonneg (sub_pos.mpr hδ1).le) hδ0.le⟩
  by_cases hdom : ∃ x y, R x y
  · set c : ℕ := relRandComplexity ε (tensorRel R J)
    suffices hk : relRandComplexity ε' R ≤ ⌊(c : ℝ) / (δ ^ 2 * Fintype.card J)⌋₊ from
      (le_div_iff₀' (mul_pos (sq_pos_of_pos hδ0) (Nat.cast_pos.mpr Fintype.card_pos))).mp
        ((Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity)))
    rw [← ENat.natCast_le_natCast, coe_relRandComplexity,
      RandomizedCost.simplexComplexity_le_iff_forall_simplexDistributionalComplexity_le]
    intro ν₀
    obtain ⟨ν, hν, hνle⟩ := exists_dom_support_distComplexity_ge ε' R hdom ν₀
    obtain ⟨μ, hμerr, hμd⟩ := RandomizedCost.exists_simplexComplexity_eq
      (C := DecisionTree.randomizedCost (J × ι) (J → β)) (R := totalizeRel (tensorRel R J))
      (ε := ε) (coe_relRandComplexity ε (tensorRel R J) ▸ ENat.natCast_ne_top _)
    obtain ⟨t₀, ht₀supp, ht₀err⟩ := StdSimplex.exists_errorProb_le
      (fun (t : DecisionTree (J × ι) (J → β)) x => totalizeRel (tensorRel R J) x (t.eval x))
      μ (blockProdSimplex ν) hμerr
    obtain ⟨s, hsd, hse⟩ := exists_single_block_tree hν t₀
      ((StdSimplex.le_maxCost ht₀supp).trans
        (ENat.natCast_inj.mp (hμd.trans (coe_relRandComplexity ε (tensorRel R J)).symm)).le)
      ht₀err hδ0 hδ1
    exact hνle.trans <| (RandomizedCost.simplexDistributionalComplexity_le_cost
      (C := DecisionTree.randomizedCost ι β) hse).trans (ENat.natCast_le_natCast.mpr hsd)
  · have h0 : relRandComplexity ε' R = 0 := Nat.eq_zero_of_le_zero <|
      ENat.natCast_le_natCast.mp <| (coe_relRandComplexity ε' R).trans_le <|
        (RandomizedCost.simplexComplexity_le_maxCost (C := DecisionTree.randomizedCost ι β)
          (μ := StdSimplex.single (.leaf (Classical.arbitrary β))) fun x =>
          (StdSimplex.errorProb_single_of_pos fun ⟨y, hy⟩ => absurd ⟨x, y, hy⟩ hdom).trans_le
            ε'.coe_nonneg).trans (by simp [DecisionTree.randomizedCost])
    change δ ^ 2 * Fintype.card J * (relRandComplexity ε' R : ℝ) ≤ _
    simp [h0]

/-- **Bounded-error randomized direct sum theorem for total functions**
[JainKlauckSantha2010, Section 4, Theorem 2 (p. 5)]: for every `f : (ι → Bool) → β`, finite
index type `J`, `ε : ℝ≥0`, and `0 < δ < 1`,
`δ² · |J| · R_{ε / (1 - δ) + δ}(f) ≤ R_ε(f^{⊗ J})`. -/
theorem le_randomizedComplexity_tensor [Fintype J] [Finite ι]
    (f : (ι → Bool) → β) (ε : ℝ≥0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ 2 * Fintype.card J *
        (randomizedComplexity
          ⟨(ε : ℝ) / (1 - δ) + δ, add_nonneg (div_nonneg ε.coe_nonneg (sub_pos.mpr hδ1).le) hδ0.le⟩
          f : ℝ) ≤
      randomizedComplexity ε (fun (x : J × ι → Bool) (j : J) => f fun i => x (j, i)) := by
  have : Nonempty β := ⟨f fun _ => false⟩
  have h := le_relRandComplexity_tensorRel (J := J) (fun x y => y = f x) ε hδ0 hδ1
  rwa [relRandComplexity_graph
      ⟨(ε : ℝ) / (1 - δ) + δ, add_nonneg (div_nonneg ε.coe_nonneg (sub_pos.mpr hδ1).le) hδ0.le⟩ f,
    show tensorRel (fun x y => y = f x) J =
      fun (x : J × ι → Bool) (ys : J → β) => ys = fun j => f fun i => x (j, i) from
      funext fun _ => funext fun _ => propext funext_iff.symm, relRandComplexity_graph] at h

/-- **Bounded-error randomized direct sum theorem for promise functions**
[JainKlauckSantha2010, Section 4, Theorem 2 (p. 5)]: for every promise domain `P : Set (ι → Bool)`
and target `f : (ι → Bool) → β`,
`δ² · |J| · R_{ε / (1 - δ) + δ}(f|_P) ≤ R_ε(f^{⊗ J}|_{P^J})`. -/
theorem le_randomizedComplexityOn_tensor [Fintype J] [Finite ι]
    (P : Set (ι → Bool)) (f : (ι → Bool) → β) (ε : ℝ≥0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ 2 * Fintype.card J *
        (randomizedComplexityOn
          ⟨(ε : ℝ) / (1 - δ) + δ, add_nonneg (div_nonneg ε.coe_nonneg (sub_pos.mpr hδ1).le) hδ0.le⟩
          P f : ℝ) ≤
      randomizedComplexityOn ε {x : J × ι → Bool | ∀ j, (fun i => x (j, i)) ∈ P}
        (fun x j => f fun i => x (j, i)) := by
  have : Nonempty β := ⟨f fun _ => false⟩
  have h := le_relRandComplexity_tensorRel (J := J) (fun x y => x ∈ P ∧ y = f x) ε hδ0 hδ1
  rwa [relRandComplexity_promise
      ⟨(ε : ℝ) / (1 - δ) + δ, add_nonneg (div_nonneg ε.coe_nonneg (sub_pos.mpr hδ1).le) hδ0.le⟩ P f,
    show tensorRel (fun x y => x ∈ P ∧ y = f x) J =
      fun (x : J × ι → Bool) (ys : J → β) =>
        x ∈ {z : J × ι → Bool | ∀ j, (fun i => z (j, i)) ∈ P} ∧
          ys = fun j => f fun i => x (j, i) by
      ext x ys
      simp only [tensorRel, Set.mem_ofPred_eq, forall_and, funext_iff],
    relRandComplexity_promise] at h

end Randomized

end Cslib.QueryComplexity
