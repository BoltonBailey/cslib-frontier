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

private theorem mem_domRestrict_eval_iff (v : N) (x : ι → Bool) :
    (C.vars v : Set ι).domRestrict x ∈
      (C.vars v : Set ι).domRestrict '' {y : ι → Bool | C.eval y v = true} ↔
      C.eval x v = true := by
  refine ⟨fun ⟨y, hy, hxy⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  rwa [C.eval_congr v fun i hi => (congrFun hxy ⟨i, hi⟩).symm]

/-- View a decomposable NNF (DNNF) as an unsmoothed `DecomposableDAG` on the same node type `N`
over `Bool`: literals and constants become leaves, `∧` gates become products, and `∨` gates become
binary unions. -/
def IsDecomposable.toDecomposableDAG [DecidableEq N] (hC : C.IsDecomposable) :
    DecomposableDAG ι Bool N where
  scope v := (C.vars v : Set ι)
  root := C.root
  gate v := match C.gate v with
    | .lit _ _ => .leaf
    | .const _ => .leaf
    | .and l r => .product l r
    | .or l r => .union {l, r}
  rank := C.rank
  values v := (C.vars v : Set ι).domRestrict '' {x : ι → Bool | C.eval x v = true}
  values_subsingleton v hg := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    cases hgv : C.gate v with
    | lit i b =>
      funext ⟨j, hj⟩
      have hji : j = i := by
        simp only [Finset.mem_coe, C.vars_lit hgv, Finset.mem_singleton] at hj
        exact hj
      subst hji
      simp only [mem_ofPred_eq, C.eval_lit hgv, beq_iff_eq] at hx hy
      exact hx.trans hy.symm
    | const b =>
      funext ⟨j, hj⟩
      simp [C.vars_const hgv] at hj
    | and l r => simp [hgv] at hg
    | or l r => simp [hgv] at hg
  scope_union v c hg u hu := by
    cases hgv : C.gate v with
    | lit _ _ | const _ | and _ _ => simp [hgv] at hg
    | or l r =>
      simp only [hgv, DecomposableDAG.Gate.union.injEq] at hg
      subst hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [C.vars_or hgv]
      rcases hu with rfl | rfl
      · exact Finset.coe_subset.mpr Finset.subset_union_left
      · exact Finset.coe_subset.mpr Finset.subset_union_right
  rank_union v c hg u hu := by
    cases hgv : C.gate v with
    | lit _ _ | const _ | and _ _ => simp [hgv] at hg
    | or l r =>
      simp only [hgv, DecomposableDAG.Gate.union.injEq] at hg
      subst hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact (C.or_lt v _ _ hgv).1
      · exact (C.or_lt v _ _ hgv).2
  values_union v c hg x := by
    rw [mem_domRestrict_eval_iff]
    cases hgv : C.gate v with
    | lit _ _ | const _ | and _ _ => simp [hgv] at hg
    | or l r =>
      simp only [hgv, DecomposableDAG.Gate.union.injEq] at hg
      subst hg
      rw [C.eval_or hgv, Bool.or_eq_true]
      constructor
      · rintro (hl | hr)
        · exact ⟨l, Finset.mem_insert_self l {r}, (mem_domRestrict_eval_iff l x).mpr hl⟩
        · exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_singleton_self r),
            (mem_domRestrict_eval_iff r x).mpr hr⟩
      · rintro ⟨u, hu, hxu⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact .inl ((mem_domRestrict_eval_iff u x).mp hxu)
        · exact .inr ((mem_domRestrict_eval_iff u x).mp hxu)
  scope_product v l r hg := by
    cases hgv : C.gate v with
    | lit _ _ | const _ | or _ _ => simp [hgv] at hg
    | and l' r' =>
      simp only [hgv, DecomposableDAG.Gate.product.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rw [C.vars_and hgv, Finset.coe_union]
  disjoint_product v l r hg := by
    cases hgv : C.gate v with
    | lit _ _ | const _ | or _ _ => simp [hgv] at hg
    | and l' r' =>
      simp only [hgv, DecomposableDAG.Gate.product.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      exact Finset.disjoint_coe.mpr (hC v _ _ hgv)
  rank_product v l r hg := by
    cases hgv : C.gate v with
    | lit _ _ | const _ | or _ _ => simp [hgv] at hg
    | and l' r' =>
      simp only [hgv, DecomposableDAG.Gate.product.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      exact C.and_lt v _ _ hgv
  values_product v l r hg x := by
    rw [mem_domRestrict_eval_iff, mem_domRestrict_eval_iff, mem_domRestrict_eval_iff]
    cases hgv : C.gate v with
    | lit _ _ | const _ | or _ _ => simp [hgv] at hg
    | and l' r' =>
      simp only [hgv, DecomposableDAG.Gate.product.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rw [C.eval_and hgv, Bool.and_eq_true]

/-- Each node of `hC.toDecomposableDAG` accepts the inputs on which it evaluates to `true`. -/
theorem IsDecomposable.accepts_toDecomposableDAG [DecidableEq N] (hC : C.IsDecomposable) (v : N) :
    hC.toDecomposableDAG.accepts v = {x : ι → Bool | C.eval x v = true} :=
  Set.ext fun x => mem_domRestrict_eval_iff v x

/-- `hC.toDecomposableDAG` accepts `C.toFun ⁻¹' {true}`. -/
theorem IsDecomposable.accepted_toDecomposableDAG [DecidableEq N] (hC : C.IsDecomposable) :
    hC.toDecomposableDAG.accepted = C.toFun ⁻¹' {true} :=
  hC.accepts_toDecomposableDAG C.root

/-- A deterministic DNNF (d-DNNF) maps to a deterministic `DecomposableDAG`. Note that the converse
fails when an `∨` gate has identical children (`x ∨ x`), since `DecomposableDAG` stores children as
a `Finset` whereas `NNF.IsDeterministic` is positional. -/
theorem IsDecomposable.isDeterministic_toDecomposableDAG [DecidableEq N] (hC : C.IsDecomposable)
    (hdet : C.IsDeterministic) : hC.toDecomposableDAG.IsDeterministic := by
  intro v c hg u₁ hu₁ u₂ hu₂ hne
  cases hgv : C.gate v with
  | lit _ _ | const _ | and _ _ => simp [toDecomposableDAG, hgv] at hg
  | or l r =>
    simp only [toDecomposableDAG, hgv, DecomposableDAG.Gate.union.injEq] at hg
    subst hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [hC.accepts_toDecomposableDAG] at hx₁ hx₂
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
    · exact hne rfl
    · exact hdet v _ _ hgv x ⟨hx₁, hx₂⟩
    · exact hdet v _ _ hgv x ⟨hx₂, hx₁⟩
    · exact hne rfl

/-- The union-edge and product count of `hC.toDecomposableDAG` is at most twice the node count of
`C`: each `∨` gate contributes at most two union edges and each `∧` gate one product. -/
theorem IsDecomposable.size_toDecomposableDAG_le [DecidableEq N] [Fintype N]
    (hC : C.IsDecomposable) : hC.toDecomposableDAG.size ≤ 2 * C.size := by
  rw [DecomposableDAG.size, DecomposableDAG.unionEdges, DecomposableDAG.products,
    ← Finset.sum_add_distrib]
  calc ∑ v : N, ((match hC.toDecomposableDAG.gate v with | .union c => c.card | _ => 0) +
        match hC.toDecomposableDAG.gate v with | .product _ _ => 1 | _ => 0)
      ≤ ∑ _v : N, 2 := Finset.sum_le_sum fun v _ => by
        cases hgv : C.gate v with
        | lit _ _ | const _ => simp [toDecomposableDAG, hgv]
        | and l r => simp [toDecomposableDAG, hgv]
        | or l r =>
          simp only [toDecomposableDAG, hgv, add_zero]
          exact Finset.card_le_two
    _ = 2 * C.size := by simp [size, mul_comm]

/-- **DNNF size bounds the cover number**, in the form of an explicit cover: a DNNF with `s`
nodes over at least two variables gives a cover of the inputs it accepts by `s` balanced
rectangles. -/
theorem exists_isCover [Fintype ι] [Fintype N] (hC : C.IsDecomposable)
    (hn : 2 ≤ Fintype.card ι) :
    ∃ R : Fin C.size → Set (ι → Bool), IsCover (C.toFun ⁻¹' {true}) R := by
  classical
  rw [← hC.accepted_toDecomposableDAG]
  refine hC.toDecomposableDAG.exists_isCover_card hn fun v c hg => ?_
  cases hgv : C.gate v with
  | lit _ _ | const _ | and _ _ => simp [IsDecomposable.toDecomposableDAG, hgv] at hg
  | or l r =>
    simp only [IsDecomposable.toDecomposableDAG, hgv, DecomposableDAG.Gate.union.injEq] at hg
    subst hg
    refine ⟨Finset.card_le_two, ?_⟩
    ext i
    simp [IsDecomposable.toDecomposableDAG, C.vars_or hgv]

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
