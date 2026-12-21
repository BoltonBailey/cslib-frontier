/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Decomposable
public import CslibFrontier.Computability.Circuit.NNF.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Embedding DNNFs into `DecomposableDAG` and multi-partition covers

Every decomposable NNF (DNNF) `C : NNF ι N` embeds into an unsmoothed `DecomposableDAG ι Bool N`
on the same node type (`NNF.IsDecomposable.toDecomposableDAG`): literals and constants become
leaves, `∧` gates become products, and `∨` gates become binary unions. Acceptance is preserved at
every node (`NNF.IsDecomposable.accepts_toDecomposableDAG`,
`NNF.IsDecomposable.accepted_toDecomposableDAG`), determinism transfers
(`NNF.IsDecomposable.isDeterministic_toDecomposableDAG`), and the DAG's edge-and-product size is
at most `2 * C.size` (`NNF.IsDecomposable.size_toDecomposableDAG_le`).

**Theorem** [BovaCapelliMengelSlivovsky2016]
[ArenasBroadrickLiewVanDenBroeck2026, Theorem 3.1]. Specializing
`DecomposableDAG.exists_isCover_card` along `NNF.IsDecomposable.toDecomposableDAG`, if a DNNF with
`s` nodes computes `f : (ι → Bool) → Bool` and there are at least two variables, then `f⁻¹(1)` is
the union of at most `s` balanced rectangles (`NNF.exists_isCover`), so `Cov^m_1(f) ≤ s`
(`NNF.coverNumberFun_le_size`). Applied to a DNNF for `¬f`, this bounds `Cov^m_0(f)` by the DNNF
size of `¬f` (`NNF.coverNumberFun_false_le_size`).

## Main definitions

* `Cslib.Circuits.NNF.IsDecomposable.toDecomposableDAG`: a DNNF viewed as an unsmoothed
  `DecomposableDAG` on the same node set.

## Main results

* `Cslib.Circuits.NNF.IsDecomposable.accepts_toDecomposableDAG`,
  `Cslib.Circuits.NNF.IsDecomposable.accepted_toDecomposableDAG`: node and root acceptance match
  `NNF.eval` and `NNF.toFun`.
* `Cslib.Circuits.NNF.IsDecomposable.isDeterministic_toDecomposableDAG`: d-DNNFs map to
  deterministic decomposable DAGs.
* `Cslib.Circuits.NNF.IsDecomposable.size_toDecomposableDAG_le`: DAG size bound.
* `Cslib.Circuits.NNF.exists_isCover`: a DNNF with `s` nodes gives a cover of `f⁻¹(1)` by `s`
  balanced rectangles.
* `Cslib.Circuits.NNF.coverNumberFun_le_size`, `Cslib.Circuits.NNF.coverNumberFun_false_le_size`:
  `Cov^m_1(f)` and `Cov^m_0(f)` are at most the size of a DNNF for `f` and for `¬f`.

## References

* [S. Bova, F. Capelli, S. Mengel, F. Slivovsky, *Knowledge compilation meets communication
  complexity*][BovaCapelliMengelSlivovsky2016]
* [M. Arenas, O. Broadrick, V. Liew, G. Van den Broeck, *d-DNNF is not polynomially closed under
  negation*][ArenasBroadrickLiewVanDenBroeck2026]
-/

@[expose] public section

namespace Cslib.Circuits.NNF

open Set Cslib.Communication.MultiPartition

variable {ι N : Type*} [DecidableEq ι] {C : NNF ι N}

private abbrev toDAGGate [DecidableEq N] (C : NNF ι N) (v : N) : DecomposableDAG.Gate N :=
  match C.gate v with
  | .lit _ _ => .leaf
  | .const _ => .leaf
  | .and l r => .product l r
  | .or l r => .union {l, r}

omit [DecidableEq ι] in
private theorem toDAGGate_eq_union [DecidableEq N] {v : N} {c : Finset N}
    (hg : toDAGGate C v = .union c) : ∃ l r, C.gate v = .or l r ∧ c = {l, r} := by
  cases hgv : C.gate v <;>
    simp only [toDAGGate, hgv, reduceCtorEq, DecomposableDAG.Gate.union.injEq] at hg
  exact ⟨_, _, rfl, hg.symm⟩

omit [DecidableEq ι] in
private theorem toDAGGate_eq_product [DecidableEq N] {v l r : N}
    (hg : toDAGGate C v = .product l r) : C.gate v = .and l r := by
  cases hgv : C.gate v <;>
    simp only [toDAGGate, hgv, reduceCtorEq, DecomposableDAG.Gate.product.injEq] at hg
  exact hg.1 ▸ hg.2 ▸ rfl

/-- View a decomposable NNF (DNNF) as an unsmoothed `DecomposableDAG` on the same node type `N`
over `Bool`: literals and constants become leaves, `∧` gates become products, and `∨` gates become
binary unions. -/
def IsDecomposable.toDecomposableDAG [DecidableEq N] (hC : C.IsDecomposable) :
    DecomposableDAG ι Bool N :=
  DecomposableDAG.ofAccepts
    (scope := fun v => (C.vars v : Set ι))
    (root := C.root)
    (gate := fun v => match C.gate v with
      | .lit _ _ => .leaf
      | .const _ => .leaf
      | .and l r => .product l r
      | .or l r => .union {l, r})
    (rank := C.rank)
    (accepts := fun v => {x : ι → Bool | C.eval x v = true})
    (accepts_of_eqOn := by
      intro v x y h hx
      change C.eval y v = true
      rw [← C.eval_congr v h]
      exact hx)
    (leaf_eqOn := by
      intro v hg x hx y hy i hi
      cases hgv : C.gate v with
      | lit j b =>
        simp only [Finset.mem_coe, C.vars_lit hgv, Finset.mem_singleton] at hi
        subst hi
        simp only [mem_ofPred_eq, C.eval_lit hgv, beq_iff_eq] at hx hy
        exact hx.trans hy.symm
      | const _ => simp [C.vars_const hgv] at hi
      | and _ _ | or _ _ => simp [hgv] at hg)
    (scope_union := by
      intro v c hg u hu
      obtain ⟨l, r, hgv, rfl⟩ := toDAGGate_eq_union hg
      rw [C.vars_or hgv]
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.coe_subset.mpr Finset.subset_union_left
      · rw [Finset.mem_singleton.mp hu]
        exact Finset.coe_subset.mpr Finset.subset_union_right)
    (rank_union := by
      intro v c hg u hu
      obtain ⟨l, r, hgv, rfl⟩ := toDAGGate_eq_union hg
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact (C.or_lt v _ _ hgv).1
      · rw [Finset.mem_singleton.mp hu]
        exact (C.or_lt v _ _ hgv).2)
    (accepts_union := by
      intro v c hg x
      obtain ⟨l, r, hgv, rfl⟩ := toDAGGate_eq_union hg
      simp only [mem_ofPred_eq, C.eval_or hgv, Bool.or_eq_true, Finset.mem_insert,
        Finset.mem_singleton, exists_eq_or_imp, exists_eq_left])
    (scope_product := by
      intro v l r hg
      rw [C.vars_and (toDAGGate_eq_product hg), Finset.coe_union])
    (disjoint_product := by
      intro v l r hg
      exact Finset.disjoint_coe.mpr (hC v l r (toDAGGate_eq_product hg)))
    (rank_product := by
      intro v l r hg
      exact C.and_lt v l r (toDAGGate_eq_product hg))
    (accepts_product := by
      intro v l r hg x
      simp only [mem_ofPred_eq, C.eval_and (toDAGGate_eq_product hg), Bool.and_eq_true])

/-- Each node of `hC.toDecomposableDAG` accepts the inputs on which it evaluates to `true`. -/
theorem IsDecomposable.accepts_toDecomposableDAG [DecidableEq N] (hC : C.IsDecomposable) (v : N) :
    hC.toDecomposableDAG.accepts v = {x : ι → Bool | C.eval x v = true} :=
  DecomposableDAG.accepts_ofAccepts v

/-- `hC.toDecomposableDAG` accepts `C.toFun ⁻¹' {true}`. -/
theorem IsDecomposable.accepted_toDecomposableDAG [DecidableEq N] (hC : C.IsDecomposable) :
    hC.toDecomposableDAG.accepted = C.toFun ⁻¹' {true} :=
  hC.accepts_toDecomposableDAG C.root

/-- A deterministic DNNF (d-DNNF) maps to a deterministic `DecomposableDAG`. Note that the converse
fails when an `∨` gate has identical children (`x ∨ x`), since `DecomposableDAG` stores children as
a `Finset` whereas `NNF.IsDeterministic` is positional. -/
theorem IsDecomposable.isDeterministic_toDecomposableDAG [DecidableEq N] (hC : C.IsDecomposable)
    (hdet : C.IsDeterministic) : hC.toDecomposableDAG.IsDeterministic :=
  DecomposableDAG.isDeterministic_ofAccepts_iff.mpr fun v c hg u₁ hu₁ u₂ hu₂ hne => by
    obtain ⟨l, r, hgv, rfl⟩ := toDAGGate_eq_union hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
    · exact hne rfl
    · exact hdet v _ _ hgv x ⟨hx₁, hx₂⟩
    · exact hdet v _ _ hgv x ⟨hx₂, hx₁⟩
    · exact hne rfl

/-- The union-edge and product count of `hC.toDecomposableDAG` is at most twice the node count of
`C`: each `∨` gate contributes at most two union edges and each `∧` gate one product. -/
theorem IsDecomposable.size_toDecomposableDAG_le [DecidableEq N] [Fintype N]
    (hC : C.IsDecomposable) : hC.toDecomposableDAG.size ≤ 2 * C.size := by
  rw [DecomposableDAG.size_eq_sum_weight]
  calc ∑ v : N, (hC.toDecomposableDAG.gate v).weight
      ≤ ∑ _v : N, 2 := Finset.sum_le_sum fun v _ => by
        cases hgv : C.gate v with
        | lit _ _ | const _ | and _ _ => simp [toDecomposableDAG, hgv]
        | or _ _ =>
          simp only [toDecomposableDAG, DecomposableDAG.gate_ofAccepts, hgv,
            DecomposableDAG.Gate.weight_union]
          exact Finset.card_le_two
    _ = 2 * C.size := by simp [size, mul_comm]

/-- Every union gate of `hC.toDecomposableDAG` has at most two children and its scope is the union
of their scopes. -/
theorem IsDecomposable.union_toDecomposableDAG [DecidableEq N] (hC : C.IsDecomposable)
    (v : N) (c : Finset N) (hg : hC.toDecomposableDAG.gate v = .union c) :
    c.card ≤ 2 ∧ hC.toDecomposableDAG.scope v = ⋃ u ∈ c, hC.toDecomposableDAG.scope u := by
  obtain ⟨l, r, hgv, rfl⟩ := toDAGGate_eq_union hg
  refine ⟨Finset.card_le_two, ?_⟩
  ext i
  simp [toDecomposableDAG, C.vars_or hgv]

/-- **DNNF size bounds the cover number**, in the form of an explicit cover: a DNNF with `s`
nodes over at least two variables gives a cover of the inputs it accepts by `s` balanced
rectangles. -/
theorem exists_isCover [Fintype ι] [Fintype N] (hC : C.IsDecomposable)
    (hn : 2 ≤ Fintype.card ι) :
    ∃ R : Fin C.size → Set (ι → Bool), IsCover (C.toFun ⁻¹' {true}) R := by
  classical
  rw [← hC.accepted_toDecomposableDAG]
  exact hC.toDecomposableDAG.exists_isCover_card hn hC.union_toDecomposableDAG

/-- **[BovaCapelliMengelSlivovsky2016], [ArenasBroadrickLiewVanDenBroeck2026, Theorem 3.1].**
Every DNNF computing `f` over at least two variables has at least `Cov^m_1(f)` nodes. -/
theorem coverNumberFun_le_size [Fintype ι] [Fintype N] (hC : C.IsDecomposable)
    (hn : 2 ≤ Fintype.card ι) :
    coverNumberFun true C.toFun ≤ C.size :=
  (exists_isCover hC hn).elim fun _ hR => hR.coverNumber_le

/-- Every DNNF computing `¬f` over at least two variables has at least `Cov^m_0(f)` nodes. -/
theorem coverNumberFun_false_le_size [Fintype ι] [Fintype N] (hC : C.IsDecomposable)
    (hn : 2 ≤ Fintype.card ι) {f : (ι → Bool) → Bool} (hf : ∀ x, C.toFun x = !f x) :
    coverNumberFun false f ≤ C.size := by
  have : f ⁻¹' {false} = C.toFun ⁻¹' {true} := by ext x; simp [hf]
  rw [coverNumberFun, this]
  exact coverNumberFun_le_size hC hn

end Cslib.Circuits.NNF
