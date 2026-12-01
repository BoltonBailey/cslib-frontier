/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.TreeDecomposition.CSP
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Serialized finite-domain CSP model and DP specification over nice tree decompositions

This module defines the pure data structures, post-order serialization, explicit `ℕ`-table DP
(`dpInstTree`), tight active-variable entry bounds (`activeForgetCount`), and step/word envelopes
shared by the Word-RAM nice-tree CSP modules.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.ConstraintTable`: materialized truth table for a
  constraint over `ℕ` variable indices; `ConstraintTable.ofConstraint` deduplicates repeated
  variables in `c.scope` so each table has `q ^ |c.scope.toFinset|` entries (at most `q ^ (k + 1)`
  for a width-`k` decomposition of `F.primalGraph`).
* `Cslib.Algorithms.WordRAM.TreeDecomposition.encodeNiceTree`: post-order 4-word-per-node
  serialization of `NiceTree ℕ`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.dpInstTree`: explicit `ℕ`-table DP over
  `ConstraintTable` lists mirroring `cspCountTree` / `cspDecideTree`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.activeForgetCount`: number of `forget` nodes in a
  `NiceTree ℕ` whose variable belongs to `vars`; bounds counting-mode DP entries by
  `q ^ activeForgetCount vars T` (`= q ^ F.numVars` on valid nice decompositions of `F.primalGraph`,
  independent of redundant tree nodes).
* `Cslib.Algorithms.WordRAM.TreeDecomposition.TreeCSPInstance`: serialized extensional CSP + nice
  tree decomposition instance supporting both decision (`counting = false`) and single-word
  wide-word exact model counting (`counting = true`), with constructors `ofNiceTree`, `ofNice`, and
  the external-preprocessing helper `ofToNiceTreePruned`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.cspNiceStepBound`: explicit FPT step-count polynomial
  for nice-tree DP.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.cspPrunedNiceStepBound`: post-normalization step-count
  bound after computing `R.toNiceTreePruned` externally (does not depend on or charge `n`; #9170).

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.activeForgetCount_eq_card_forgotten`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.TreeCSPInstance.maxEntryBound_ofNice_eq`: exact
  identification of the counting-mode entry bound with `q ^ F.numVars` on valid nice decompositions.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.TreeCSPInstance.result_ofNice_count`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.TreeCSPInstance.result_ofNice_decide`: agreement of
  `TreeCSPInstance.result` with exact model counting and satisfiability on nice decompositions.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.TreeCSPInstance.stepBound_ofNice_le`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.TreeCSPInstance.wordBound_ofNice_le`: explicit
  step-count and word-width upper bounds for `ofNice` (and `ofToNiceTreePruned` post-normalization
  counterparts).
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open SimpleGraph
open Cslib.Logic.PL
open Cslib.Algorithms.Lean.TreeDecomposition

/-! ### Materialized constraint tables -/

/-- Materialized truth table of a single constraint over `ℕ` variable indices and domain `Fin q`.
-/
structure ConstraintTable (q : ℕ) where
  /-- Constrained variable indices in argument order. -/
  scope : List ℕ
  /-- Flattened `{0, 1}` truth table indexed by `toRadix q scope α`. -/
  table : List ℕ
  /-- `table` has length `q ^ scope.length`. -/
  table_len : table.length = q ^ scope.length
  /-- Every entry of `table` is `0` or `1`. -/
  table_bool : ∀ x ∈ table, x ≤ 1

/-- Flat word encoding of a `ConstraintTable`: `[|scope|, |table|] ++ scope ++ table`. -/
@[expose] def ConstraintTable.encode {q : ℕ} (ct : ConstraintTable q) : List ℕ :=
  [ct.scope.length, ct.table.length] ++ ct.scope ++ ct.table

/-- Evaluate a `ConstraintTable` on a natural-valued assignment `α : ℕ → ℕ`. -/
@[expose] def ConstraintTable.eval {q : ℕ} (ct : ConstraintTable q) (α : ℕ → ℕ) : Bool :=
  ct.table.getD (toRadix q ct.scope α) 0 == 1

/-- Compile a `Constraint Rel V` into a materialized `ConstraintTable q` via `e : V ≃ Fin m`,
deduplicating repeated variables in `c.scope` so `table.length = q ^ |c.scope.toFinset|`.
This materialization is performed externally before Word-RAM execution. -/
@[expose] def ConstraintTable.ofConstraint {Rel V : Type*} {q m : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (c : Constraint Rel V) :
    ConstraintTable q :=
  let rawScope := c.scope.map fun v => (e v).val
  let dScope := rawScope.dedup
  { scope := dScope
    table := List.ofFn fun idx : Fin (q ^ dScope.length) =>
      if sem c.rel (rawScope.map (ofRadixFin q hq dScope idx.val)) then 1 else 0
    table_len := by simp
    table_bool := by
      intro x hx
      obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hx
      split_ifs <;> decide }

private theorem toRadix_map {U W : Type*} (q : ℕ) (f : U → W) (xs : List U) (α : W → ℕ) :
    toRadix q (xs.map f) α = toRadix q xs (fun u => α (f u)) := by
  induction xs with
  | nil => rfl
  | cons u rest ih => simp [toRadix_cons, ih]

theorem ConstraintTable.eval_ofConstraint {Rel V : Type*} {q m : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (c : Constraint Rel V)
    (σ : V → Fin q) (α : ℕ → ℕ) (hα : ∀ v ∈ c.scope, α (e v).val = (σ v).val) :
    (ConstraintTable.ofConstraint hq e sem c).eval α = c.eval sem σ := by
  unfold ConstraintTable.eval ConstraintTable.ofConstraint Constraint.eval
  dsimp only
  set rawScope := c.scope.map fun v => (e v).val
  set dScope := rawScope.dedup
  have hlt : toRadix q dScope α < q ^ dScope.length := toRadix_lt hq dScope α
  have hα_lt : ∀ u ∈ dScope, α u < q := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hu)
    rw [hα v hv]
    exact (σ v).isLt
  have hmap : rawScope.map (ofRadixFin q hq dScope (toRadix q dScope α)) = c.scope.map σ := by
    rw [show rawScope = c.scope.map fun v => (e v).val from rfl, List.map_map]
    refine List.map_congr_left fun v hv => Fin.ext ?_
    have hu : (e v).val ∈ dScope := List.mem_dedup.2 (List.mem_map.2 ⟨v, hv, rfl⟩)
    exact (ofRadix_toRadix hq hα_lt hu).trans (hα v hv)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt),
    Option.getD_some, List.getElem_ofFn, hmap]
  cases sem c.rel (c.scope.map σ) <;> rfl

/-! ### Post-order serialization of `NiceTree ℕ` and pure `ℕ`-table DP -/

/-- Post-order 4-word-per-node serialization of `S` starting at node index `offset`:
* `leaf` → `[0, 0, 0, 0]`
* `introduce v child` → `encode child ++ [1, v, root(child), 0]`
* `forget v child` → `encode child ++ [2, v, root(child), 0]`
* `join left right` → `encode left ++ encode right ++ [3, 0, root(left), root(right)]`. -/
@[expose] def encodeNiceTreeAux : ℕ → NiceTree ℕ → List ℕ
  | _, .leaf => [0, 0, 0, 0]
  | offset, .introduce v child =>
    encodeNiceTreeAux offset child ++ [1, v, offset + child.size - 1, 0]
  | offset, .forget v child =>
    encodeNiceTreeAux offset child ++ [2, v, offset + child.size - 1, 0]
  | offset, .join left right =>
    encodeNiceTreeAux offset left ++
      encodeNiceTreeAux (offset + left.size) right ++
      [3, 0, offset + left.size - 1, offset + left.size + right.size - 1]

/-- Post-order 4-word-per-node serialization of `T : NiceTree ℕ` rooted at `T.size - 1`. -/
@[expose] def encodeNiceTree (T : NiceTree ℕ) : List ℕ :=
  encodeNiceTreeAux 0 T

@[simp] theorem length_encodeNiceTreeAux (offset : ℕ) (T : NiceTree ℕ) :
    (encodeNiceTreeAux offset T).length = 4 * T.size := by
  induction T generalizing offset with
  | leaf => rfl
  | introduce v child ih | forget v child ih =>
    simp only [encodeNiceTreeAux, List.length_append, ih, List.length_cons, List.length_nil,
      NiceTree.size_introduce, NiceTree.size_forget]
    omega
  | join left right ihl ihr =>
    simp only [encodeNiceTreeAux, List.length_append, ihl, ihr, List.length_cons, List.length_nil,
      NiceTree.size_join]
    omega

@[simp] theorem length_encodeNiceTree (T : NiceTree ℕ) :
    (encodeNiceTree T).length = 4 * T.size :=
  length_encodeNiceTreeAux 0 T

private theorem width_child_le_introduce (v : ℕ) (c : NiceTree ℕ) :
    c.width ≤ (NiceTree.introduce v c).width :=
  Nat.sub_le_sub_right (le_max_right _ _) 1

private theorem width_child_le_forget (v : ℕ) (c : NiceTree ℕ) :
    c.width ≤ (NiceTree.forget v c).width :=
  Nat.sub_le_sub_right (le_max_right _ _) 1

private theorem width_left_le_join (l r : NiceTree ℕ) :
    l.width ≤ (NiceTree.join l r).width :=
  Nat.sub_le_sub_right ((le_max_left _ _).trans (le_max_right _ _)) 1

private theorem width_right_le_join (l r : NiceTree ℕ) :
    r.width ≤ (NiceTree.join l r).width :=
  Nat.sub_le_sub_right ((le_max_right _ _).trans (le_max_right _ _)) 1

/-- Largest vertex label occurring anywhere in `T`. -/
@[expose] def maxTreeVert : NiceTree ℕ → ℕ
  | .leaf => 0
  | .introduce v child => max v (maxTreeVert child)
  | .forget v child => max v (maxTreeVert child)
  | .join left right => max (maxTreeVert left) (maxTreeVert right)

/-- Every vertex in `bagList T` is bounded by `maxTreeVert T`. -/
theorem mem_bagList_le_maxTreeVert :
    ∀ (T : NiceTree ℕ) {u : ℕ}, u ∈ bagList T → u ≤ maxTreeVert T
  | .leaf, _, h => absurd h List.not_mem_nil
  | .introduce v child, u, h => by
    simp only [bagList, List.mem_cons] at h
    rcases h with rfl | hc
    exacts [le_max_left _ _, (mem_bagList_le_maxTreeVert child hc).trans (le_max_right _ _)]
  | .forget v child, u, h =>
    (mem_bagList_le_maxTreeVert child (List.mem_of_mem_erase h)).trans (le_max_right _ _)
  | .join left _, u, h =>
    (mem_bagList_le_maxTreeVert left h).trans (le_max_left _ _)

/-- Every word emitted by `encodeNiceTreeAux offset T` is bounded by
`max 3 (max (maxTreeVert T) (offset + T.size))`. -/
theorem encodeNiceTreeAux_max_le (offset : ℕ) (T : NiceTree ℕ) :
    ∀ x ∈ encodeNiceTreeAux offset T, x ≤ max 3 (max (maxTreeVert T) (offset + T.size)) := by
  induction T generalizing offset with
  | leaf =>
    simp only [encodeNiceTreeAux, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl) <;> omega
  | introduce v child ih | forget v child ih =>
    simp only [encodeNiceTreeAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      maxTreeVert, NiceTree.size_introduce, NiceTree.size_forget]
    rintro x (hsub | rfl | rfl | rfl | rfl)
    · exact (ih offset x hsub).trans (by omega)
    all_goals omega
  | join left right ihl ihr =>
    simp only [encodeNiceTreeAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      maxTreeVert, NiceTree.size_join]
    rintro x ((hL | hR) | rfl | rfl | rfl | rfl)
    · exact (ihl offset x hL).trans (by omega)
    · exact (ihr (offset + left.size) x hR).trans (by omega)
    all_goals omega

/-- Unified natural-valued DP table over `ConstraintTable q` matching both `cspDecideTree`
(`counting = false`, `{0, 1}` entries) and `cspCountTree` (`counting = true`, `ℕ` entries). -/
@[expose] def dpInstTree (counting : Bool) (q : ℕ) (cs : List (ConstraintTable q))
    (vars : List ℕ) : NiceTree ℕ → List ℕ
  | .leaf =>
    let ok := cs.all fun ct => !decide (ct.scope = []) || ct.eval (fun _ => 0)
    [if ok then 1 else 0]
  | .introduce v child =>
    let childTbl := dpInstTree counting q cs vars child
    let LB := v :: bagList child
    List.ofFn fun m : Fin (q ^ LB.length) =>
      let ok := cs.all fun ct =>
        !(decide (ct.scope.toFinset ⊆ LB.toFinset) && decide (v ∈ ct.scope)) ||
          ct.eval (ofRadix q LB m.val)
      if ok then childTbl.getD (m.val / q) 0 else 0
  | .forget v child =>
    let childTbl := dpInstTree counting q cs vars child
    let LB := (bagList child).erase v
    let addFn : ℕ → ℕ → ℕ :=
      if counting then (· + ·) else fun acc val => if val = 0 then acc else 1
    List.ofFn fun m : Fin (q ^ LB.length) =>
      if v ∈ vars then
        dpAlgFold 0 addFn q fun d =>
          let idx := toRadix q (bagList child) (Function.update (ofRadix q LB m.val) v d)
          childTbl.getD idx 0
      else
        let idx := toRadix q (bagList child) (Function.update (ofRadix q LB m.val) v 0)
        childTbl.getD idx 0
  | .join left right =>
    let leftTbl := dpInstTree counting q cs vars left
    let rightTbl := dpInstTree counting q cs vars right
    let LL := bagList left
    let LR := bagList right
    List.ofFn fun m : Fin (q ^ LL.length) =>
      let mr := toRadix q LR (ofRadix q LL m.val)
      leftTbl.getD m.val 0 * rightTbl.getD mr 0

/-- `dpInstTree` emits `q ^ (bagList T).length` entries. -/
@[simp] theorem length_dpInstTree (counting : Bool) (q : ℕ)
    (cs : List (ConstraintTable q)) (vars : List ℕ) (T : NiceTree ℕ) :
    (dpInstTree counting q cs vars T).length = q ^ (bagList T).length := by
  cases T <;> simp [dpInstTree, bagList]

/-- Number of `forget` nodes in `T` whose forgotten variable belongs to `vars`.
Bounds the exponent of `q` in counting-mode DP entries (`mem_dpInstTree_le`), and equals
`((T.subtreeVerts \ T.bag) ∩ vars.toFinset).card` whenever `T.LocalValid` holds. -/
@[expose] def activeForgetCount (vars : List ℕ) : NiceTree ℕ → ℕ
  | .leaf => 0
  | .introduce _ child => activeForgetCount vars child
  | .forget v child => activeForgetCount vars child + if v ∈ vars then 1 else 0
  | .join left right => activeForgetCount vars left + activeForgetCount vars right

/-- On any locally valid nice tree `T`, `activeForgetCount vars T` equals the number of distinct
active variables already forgotten below the root bag of `T`. -/
theorem activeForgetCount_eq_card_forgotten (vars : List ℕ) :
    ∀ {T : NiceTree ℕ}, T.LocalValid →
      activeForgetCount vars T = ((T.subtreeVerts \ T.bag) ∩ vars.toFinset).card
  | .leaf, _ => by simp [activeForgetCount, NiceTree.subtreeVerts, NiceTree.bag]
  | .introduce v child, hval => by
    have hsdiff :
        (NiceTree.introduce v child).subtreeVerts \ (NiceTree.introduce v child).bag =
          child.subtreeVerts \ child.bag := by
      ext x
      simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_insert, not_or]
      exact ⟨fun ⟨hx, hne, hnb⟩ => ⟨hx.resolve_left hne, hnb⟩,
        fun ⟨hx, hnb⟩ => ⟨Or.inr hx, fun h => hval.1 (h ▸ hx), hnb⟩⟩
    rw [activeForgetCount, hsdiff, activeForgetCount_eq_card_forgotten vars hval.2]
  | .forget v child, hval => by
    have hsdiff :
        (NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag =
          insert v (child.subtreeVerts \ child.bag) := by
      ext x
      simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_insert, not_and]
      constructor
      · rintro ⟨hx, hnb⟩
        by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨hx, hnb hxv⟩
      · rintro (rfl | ⟨hx, hnb⟩)
        · exact ⟨child.bag_subset_subtreeVerts hval.1, fun h => absurd rfl h⟩
        · exact ⟨hx, fun _ => hnb⟩
    have hv_not : v ∉ child.subtreeVerts \ child.bag := by
      simp [hval.1]
    rw [activeForgetCount, hsdiff, activeForgetCount_eq_card_forgotten vars hval.2]
    by_cases hv : v ∈ vars
    · have hinter :
          insert v (child.subtreeVerts \ child.bag) ∩ vars.toFinset =
            insert v ((child.subtreeVerts \ child.bag) ∩ vars.toFinset) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun ⟨hx, hxv⟩ => hx.imp id (fun h => ⟨h, hxv⟩),
          fun hx => hx.elim (fun h => ⟨Or.inl h, h ▸ hv⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
      have hv_not' : v ∉ (child.subtreeVerts \ child.bag) ∩ vars.toFinset :=
        fun h => hv_not (Finset.mem_inter.1 h).1
      rw [ite_eq_left hv, hinter, Finset.card_insert_of_notMem hv_not']
    · have hinter :
          insert v (child.subtreeVerts \ child.bag) ∩ vars.toFinset =
            (child.subtreeVerts \ child.bag) ∩ vars.toFinset := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun ⟨hx, hxv⟩ => ⟨hx.resolve_left (fun h => hv (h ▸ hxv)), hxv⟩,
          fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
      rw [ite_eq_right hv, hinter, Nat.add_zero]
  | .join left right, hval => by
    obtain ⟨hbag, hdisj, hL, hR⟩ := hval
    have hsdiff :
        (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag =
          (left.subtreeVerts \ left.bag) ∪ (right.subtreeVerts \ right.bag) := by
      ext x
      simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_union, ← hbag]
      tauto
    have hdisj' : Disjoint ((left.subtreeVerts \ left.bag) ∩ vars.toFinset)
        ((right.subtreeVerts \ right.bag) ∩ vars.toFinset) := by
      refine Finset.disjoint_left.2 fun x hxL hxR => ?_
      exact Finset.disjoint_left.1 hdisj (Finset.mem_inter.1 hxL).1
        (Finset.mem_sdiff.1 (Finset.mem_inter.1 hxR).1).1
    rw [activeForgetCount, hsdiff, Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint hdisj',
      activeForgetCount_eq_card_forgotten vars hL,
      activeForgetCount_eq_card_forgotten vars hR]

/-- On any locally valid nice tree `T`, `activeForgetCount vars T ≤ vars.toFinset.card`. -/
theorem activeForgetCount_le_card_vars (vars : List ℕ) {T : NiceTree ℕ} (hval : T.LocalValid) :
    activeForgetCount vars T ≤ vars.toFinset.card :=
  (activeForgetCount_eq_card_forgotten vars hval).trans_le
    (Finset.card_le_card Finset.inter_subset_right)

/-- Entry magnitude bound for `dpInstTree`: `≤ 1` in decision mode and
`≤ q ^ activeForgetCount vars T` in counting mode. -/
theorem mem_dpInstTree_le (counting : Bool) {q : ℕ}
    (cs : List (ConstraintTable q)) (vars : List ℕ) (T : NiceTree ℕ) :
    ∀ x ∈ dpInstTree counting q cs vars T,
      x ≤ if counting then q ^ activeForgetCount vars T else 1 := by
  cases counting
  · simp only [Bool.false_eq_true, ↓reduceIte]
    induction T with
    | leaf =>
      simp only [dpInstTree, List.mem_singleton, forall_eq]
      split_ifs <;> omega
    | introduce v child ih =>
      simp only [dpInstTree, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
      intro m
      split_ifs
      exacts [List.getD_le_of_forall_le ih _, Nat.zero_le _]
    | forget v child ih =>
      intro x hx
      simp only [dpInstTree, Bool.false_eq_true, ↓reduceIte] at hx
      obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hx
      split_ifs with hmem
      · suffices ∀ k,
            (dpAlgFold 0 (fun acc val => if val = 0 then acc else 1) k fun d =>
              (dpInstTree false q cs vars child).getD
                (toRadix q (bagList child) (Function.update (ofRadix q _ m.val) v d)) 0) ≤ 1 from
          this q
        intro k
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ihk =>
          dsimp only [dpAlgFold]
          split_ifs <;> omega
      · exact List.getD_le_of_forall_le ih _
    | join left right ihl ihr =>
      simp only [dpInstTree, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
      exact fun _ => (Nat.mul_le_mul (List.getD_le_of_forall_le ihl _)
        (List.getD_le_of_forall_le ihr _)).trans (by decide)
  · simp only [↓reduceIte]
    induction T with
    | leaf =>
      simp only [dpInstTree, activeForgetCount, Nat.pow_zero, List.mem_singleton, forall_eq]
      split_ifs <;> omega
    | introduce v child ih =>
      simp only [dpInstTree, activeForgetCount, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff]
      intro m
      split_ifs
      exacts [List.getD_le_of_forall_le ih _, Nat.zero_le _]
    | forget v child ih =>
      intro x hx
      simp only [dpInstTree, ↓reduceIte] at hx
      obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hx
      split_ifs with hmem
      · rw [dpAlgFold_nat, activeForgetCount, ite_eq_left hmem, Nat.pow_succ, Nat.mul_comm]
        simpa only [Finset.card_range, smul_eq_mul] using
          Finset.sum_le_card_nsmul (Finset.range q) _ (q ^ activeForgetCount vars child)
            fun d _ => List.getD_le_of_forall_le ih _
      · rw [activeForgetCount, ite_eq_right hmem, Nat.add_zero]
        exact List.getD_le_of_forall_le ih _
    | join left right ihl ihr =>
      intro x hx
      simp only [dpInstTree] at hx
      obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hx
      rw [activeForgetCount, Nat.pow_add]
      exact Nat.mul_le_mul (List.getD_le_of_forall_le ihl _) (List.getD_le_of_forall_le ihr _)

/-! ### Agreement of `dpInstTree` with `cspCountTree` and `cspDecideTree` -/

private theorem bagList_map {U W : Type*} [DecidableEq U] [DecidableEq W]
    {f : U → W} (hf : Function.Injective f) (T : NiceTree U) :
    bagList (T.map f) = (bagList T).map f := by
  induction T with
  | leaf => rfl
  | introduce v child ih => simp [NiceTree.map, bagList, ih]
  | forget v child ih =>
    simp only [NiceTree.map, bagList, ih]
    clear ih
    induction bagList child with
    | nil => rfl
    | cons u rest ihr =>
      simp only [List.map_cons, List.erase_cons]
      obtain rfl | huv := eq_or_ne u v
      · simp
      · simp [beq_eq_false_iff_ne.2 huv, beq_eq_false_iff_ne.2 (hf.ne huv), ihr]
  | join left _ ihl _ => simp [NiceTree.map, bagList, ihl]

private theorem ofRadix_map_inj {U W : Type*} [DecidableEq U] [DecidableEq W]
    {f : U → W} (hf : Function.Injective f) (q : ℕ) (L : List U) (m : ℕ) (u : U) :
    ofRadix q (L.map f) m (f u) = ofRadix q L m u := by
  induction L generalizing m with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons, ofRadix]
    obtain rfl | huv := eq_or_ne u v
    · simp
    · simp [huv, hf.ne huv, ih]

private theorem dpAlgFold_bool_toNat (k : ℕ) (g : ℕ → Bool) :
    (if dpAlgFold false (· || ·) k g then 1 else 0) =
      dpAlgFold 0 (fun acc val => if val = 0 then acc else 1) k
        (fun d => if g d then 1 else 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dpAlgFold, dpAlgFold, ← ih]
    cases dpAlgFold false (· || ·) k g <;> cases g k <;> rfl

private theorem getD_map_boolToNat (xs : List Bool) (k : ℕ) :
    (xs.map fun b => if b then 1 else 0).getD k 0 = if xs.getD k false then 1 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases xs[k]? with _ | (_ | _) <;> rfl

private theorem all_ofConstraint_leaf {Rel V : Type*} {q m : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) :
    ((F.map (ConstraintTable.ofConstraint hq e sem)).all fun ct =>
      !decide (ct.scope = []) || ct.eval (fun _ => 0)) =
    (F.all fun c => !decide (c.scope = []) || c.eval sem (fun _ => ⟨0, hq⟩)) := by
  rw [List.all_map]
  refine congrArg F.all (funext fun c => ?_)
  dsimp only [Function.comp_def]
  rw [ConstraintTable.eval_ofConstraint hq e sem c (fun _ => ⟨0, hq⟩) (fun _ => 0)
    (fun _ _ => rfl)]
  have hnil : (ConstraintTable.ofConstraint hq e sem c).scope = [] ↔ c.scope = [] := by
    simp only [ConstraintTable.ofConstraint, List.eq_nil_iff_forall_not_mem, List.mem_dedup,
      List.mem_map, not_exists, not_and]
    exact ⟨fun h v hv => h (e v).val v hv rfl, fun h _ v hv _ => h v hv⟩
  rw [decide_eq_decide.2 hnil]

private theorem mem_map_val_iff {V : Type*} {m : ℕ} (e : V ≃ Fin m) (v : V) (vars : List V) :
    ((e v).val ∈ vars.map fun u => (e u).val) ↔ v ∈ vars :=
  List.mem_map_of_injective (Fin.val_injective.comp e.injective)

private theorem all_ofConstraint_introduce {Rel V : Type*} [DecidableEq V] {q m : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (v : V) (child : NiceTree V) (idx : ℕ) :
    ((F.map (ConstraintTable.ofConstraint hq e sem)).all fun ct =>
      !(decide (ct.scope.toFinset ⊆
          ((e v).val :: bagList (child.map fun u => (e u).val)).toFinset) &&
        decide ((e v).val ∈ ct.scope)) ||
        ct.eval (ofRadix q ((e v).val :: bagList (child.map fun u => (e u).val)) idx)) =
    (F.all fun c =>
      !(decide (c.scope.toFinset ⊆ (v :: bagList child).toFinset) && decide (v ∈ c.scope)) ||
        c.eval sem (ofRadixFin q hq (v :: bagList child) idx)) := by
  have hinj : Function.Injective (fun u : V => (e u).val) := Fin.val_injective.comp e.injective
  have hcons_map : (e v).val :: bagList (child.map fun u => (e u).val) =
      (v :: bagList child).map fun u => (e u).val := by
    simp [bagList_map hinj child]
  rw [List.all_map]
  refine congrArg F.all (funext fun c => ?_)
  dsimp only [Function.comp_def]
  have hsub :
      decide ((ConstraintTable.ofConstraint hq e sem c).scope.toFinset ⊆
        ((e v).val :: bagList (child.map fun u => (e u).val)).toFinset) =
      decide (c.scope.toFinset ⊆ (v :: bagList child).toFinset) := by
    rw [hcons_map]
    exact decide_eq_decide.2 (by
      simp [ConstraintTable.ofConstraint, Finset.subset_iff, hinj.eq_iff])
  have hmem :
      decide ((e v).val ∈ (ConstraintTable.ofConstraint hq e sem c).scope) =
      decide (v ∈ c.scope) :=
    decide_eq_decide.2 (by
      simpa only [ConstraintTable.ofConstraint, List.mem_dedup] using mem_map_val_iff e v c.scope)
  have hev := ConstraintTable.eval_ofConstraint hq e sem c
    (ofRadixFin q hq (v :: bagList child) idx)
    (ofRadix q ((e v).val :: bagList (child.map fun u => (e u).val)) idx)
    (fun u _ => hcons_map ▸ ofRadix_map_inj hinj q (v :: bagList child) idx u)
  rw [hsub, hmem, hev]

private theorem toRadix_forget_map {V : Type*} [DecidableEq V] {q m : ℕ} (e : V ≃ Fin m)
    (v : V) (child : NiceTree V) (idx d : ℕ) :
    toRadix q (bagList (child.map fun u => (e u).val))
      (Function.update
        (ofRadix q ((bagList (child.map fun u => (e u).val)).erase (e v).val) idx)
        (e v).val d) =
    toRadix q (bagList child)
      (Function.update (ofRadix q ((bagList child).erase v) idx) v d) := by
  have hinj : Function.Injective (fun u : V => (e u).val) := Fin.val_injective.comp e.injective
  have hbl := bagList_map hinj child
  have herase := bagList_map hinj (.forget v child)
  simp only [NiceTree.map, bagList] at herase
  rw [herase, hbl, toRadix_map]
  refine toRadix_congr fun u _ => ?_
  obtain rfl | huv := eq_or_ne u v
  · simp
  · simp [huv, hinj.ne huv, ofRadix_map_inj hinj]

private theorem toRadix_join_map {V : Type*} [DecidableEq V] {q m : ℕ} (e : V ≃ Fin m)
    (left right : NiceTree V) (idx : ℕ) :
    toRadix q (bagList (right.map fun u => (e u).val))
      (ofRadix q (bagList (left.map fun u => (e u).val)) idx) =
    toRadix q (bagList right) (ofRadix q (bagList left) idx) := by
  have hinj : Function.Injective (fun u : V => (e u).val) := Fin.val_injective.comp e.injective
  rw [bagList_map hinj left, bagList_map hinj right, toRadix_map]
  exact toRadix_congr fun u _ => ofRadix_map_inj hinj q (bagList left) idx u

private theorem getD_toList {α : Type*} (a : Array α) (i : ℕ) (d : α) :
    a.toList.getD i d = a.getD i d := by
  rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, Array.getElem?_toList]

private theorem dpInstTree_ofConstraint_count {Rel V : Type*} [DecidableEq V] {q m : ℕ}
    (hq : 0 < q) (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (vars : List V) (T : NiceTree V) :
    dpInstTree true q (F.map (ConstraintTable.ofConstraint hq e sem))
      (vars.map fun v => (e v).val) (T.map fun v => (e v).val) =
      (cspCountTree q hq sem F vars T).toList := by
  have hinj : Function.Injective (fun v : V => (e v).val) := Fin.val_injective.comp e.injective
  induction T with
  | leaf =>
    simp only [NiceTree.map, dpInstTree, cspCountTree, dpTree, dpCountAlg, List.toList_toArray]
    rw [all_ofConstraint_leaf]
  | introduce v child ih =>
    have hbl := bagList_map hinj child
    simp only [NiceTree.map, dpInstTree, cspCountTree, dpTree, dpCountAlg]
    rw [Array.toList_ofFn]
    refine List.ext_getElem (by simp [hbl]) fun idx h1 h2 => ?_
    simp only [List.getElem_ofFn, all_ofConstraint_introduce, ih, getD_toList, cspCountTree,
      dpCountAlg]
  | forget v child ih =>
    have herase := bagList_map hinj (.forget v child)
    simp only [NiceTree.map, bagList] at herase
    simp only [NiceTree.map, dpInstTree, cspCountTree, dpTree, dpCountAlg, ↓reduceIte]
    rw [Array.toList_ofFn]
    refine List.ext_getElem (by simp [herase]) fun idx h1 h2 => ?_
    simp only [List.getElem_ofFn]
    have hmem := mem_map_val_iff e v vars
    rw [ih]
    by_cases hv : v ∈ vars
    · simp only [hmem.2 hv, hv, ↓reduceIte]
      refine dpAlgFold_congr fun d _ => ?_
      simp only [toRadix_forget_map, getD_toList, cspCountTree, dpCountAlg]
    · simp only [mt hmem.1 hv, hv, ↓reduceIte, toRadix_forget_map, getD_toList, cspCountTree,
        dpCountAlg]
  | join left right ihl ihr =>
    have hblL := bagList_map hinj left
    simp only [NiceTree.map, dpInstTree, cspCountTree, dpTree, dpCountAlg]
    rw [Array.toList_ofFn, ihl, ihr]
    refine List.ext_getElem (by simp [hblL]) fun idx h1 h2 => ?_
    simp only [List.getElem_ofFn, toRadix_join_map, getD_toList, cspCountTree, dpCountAlg]

private theorem dpInstTree_ofConstraint_decide {Rel V : Type*} [DecidableEq V] {q m : ℕ}
    (hq : 0 < q) (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (vars : List V) (T : NiceTree V) :
    dpInstTree false q (F.map (ConstraintTable.ofConstraint hq e sem))
      (vars.map fun v => (e v).val) (T.map fun v => (e v).val) =
      (cspDecideTree q hq sem F vars T).toList.map (fun b => if b then 1 else 0) := by
  have hinj : Function.Injective (fun v : V => (e v).val) := Fin.val_injective.comp e.injective
  have hget_arr (C : NiceTree V) (k : ℕ) :
      ((cspDecideTree q hq sem F vars C).toList.map (fun b => if b then 1 else 0)).getD k 0 =
        if (cspDecideTree q hq sem F vars C).getD k false then 1 else 0 := by
    rw [getD_map_boolToNat, getD_toList]
  induction T with
  | leaf =>
    simp only [NiceTree.map, dpInstTree, cspDecideTree, dpTree, dpDecideAlg,
      List.toList_toArray, List.map_cons, List.map_nil]
    rw [all_ofConstraint_leaf]
    cases F.all fun c => !decide (c.scope = []) || c.eval sem (fun _ => ⟨0, hq⟩) <;> rfl
  | introduce v child ih =>
    have hbl := bagList_map hinj child
    simp only [NiceTree.map, dpInstTree, cspDecideTree, dpTree, dpDecideAlg]
    rw [Array.toList_ofFn]
    refine List.ext_getElem (by simp [hbl]) fun idx h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_map]
    rw [all_ofConstraint_introduce, ih, hget_arr child (idx / q)]
    cases F.all fun c =>
      !(decide (c.scope.toFinset ⊆ (v :: bagList child).toFinset) && decide (v ∈ c.scope)) ||
        c.eval sem (ofRadixFin q hq (v :: bagList child) idx) <;> rfl
  | forget v child ih =>
    have herase := bagList_map hinj (.forget v child)
    simp only [NiceTree.map, bagList] at herase
    simp only [NiceTree.map, dpInstTree, cspDecideTree, dpTree, dpDecideAlg,
      Bool.false_eq_true, ↓reduceIte]
    rw [Array.toList_ofFn]
    refine List.ext_getElem (by simp [herase]) fun idx h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_map]
    have hmem := mem_map_val_iff e v vars
    rw [ih]
    by_cases hv : v ∈ vars
    · simp only [hmem.2 hv, hv, ↓reduceIte]
      rw [dpAlgFold_bool_toNat]
      refine dpAlgFold_congr fun d _ => ?_
      rw [toRadix_forget_map, hget_arr child]; rfl
    · simp only [mt hmem.1 hv, hv, ↓reduceIte, toRadix_forget_map]
      exact hget_arr child _
  | join left right ihl ihr =>
    have hblL := bagList_map hinj left
    simp only [NiceTree.map, dpInstTree, cspDecideTree, dpTree, dpDecideAlg]
    rw [Array.toList_ofFn, ihl, ihr]
    refine List.ext_getElem (by simp [hblL]) fun idx h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_map]
    rw [toRadix_join_map, hget_arr left, hget_arr right]
    change _ = if ((cspDecideTree q hq sem F vars left).getD idx false &&
        (cspDecideTree q hq sem F vars right).getD _ false) = true then 1 else 0
    cases (cspDecideTree q hq sem F vars left).getD idx false <;>
      cases (cspDecideTree q hq sem F vars right).getD
        (toRadix q (bagList right) (ofRadix q (bagList left) idx)) false <;> rfl

/-! ### `TreeCSPInstance` and FPT step bounds -/

/-- Worst-case table exponent across `T`: bounds `(bagList S).length` at all nodes and
`((bagList child).erase v).length + 1` at `forget` nodes, while staying `≤ T.width + 1` whenever
`T.LocalValid` holds. -/
@[expose] def maxTableExp : NiceTree ℕ → ℕ
  | .leaf => 0
  | .introduce v child => max (v :: bagList child).length (maxTableExp child)
  | .forget v child => max (((bagList child).erase v).length + 1) (maxTableExp child)
  | .join left right => max (bagList left).length (max (maxTableExp left) (maxTableExp right))

/-- The bag length at `T` is bounded by `maxTableExp T`. -/
theorem bagList_length_le_maxTableExp (T : NiceTree ℕ) :
    (bagList T).length ≤ maxTableExp T := by
  cases T <;> simp [bagList, maxTableExp]

private theorem maxTableExp_le_width_succ {T : NiceTree ℕ} (hval : T.LocalValid) :
    maxTableExp T ≤ T.width + 1 := by
  induction T with
  | leaf => simp [maxTableExp]
  | introduce v child ih =>
    exact max_le (length_bagList_le hval)
      ((ih hval.2).trans (Nat.add_le_add_right (width_child_le_introduce v child) 1))
  | forget v child ih =>
    have hv_mem : v ∈ bagList child :=
      List.mem_toFinset.1 ((toFinset_bagList hval.2).symm ▸ hval.1)
    have hlen_er := List.length_erase_add_one hv_mem
    exact max_le (hlen_er.trans_le ((length_bagList_le hval.2).trans
        (Nat.add_le_add_right (width_child_le_forget v child) 1)))
      ((ih hval.2).trans (Nat.add_le_add_right (width_child_le_forget v child) 1))
  | join left right ihl ihr =>
    exact max_le (length_bagList_le hval)
      (max_le ((ihl hval.2.2.1).trans (Nat.add_le_add_right (width_left_le_join left right) 1))
        ((ihr hval.2.2.2).trans (Nat.add_le_add_right (width_right_le_join left right) 1)))

/-- FPT `memoryCost` bound for extensional CSP decision or single-word wide-word model counting on a
pre-serialized nice tree decomposition of size `numNodes` and width `≤ k`, domain size `q`,
`numCons = |F|`, and `varsLen = |F.vars|` (total arity across all constraints):
`O(numNodes · q ^ (k + 1) · ((k + 1) ^ 2 + |F| + |F.vars| · (k + 1)) + numNodes · |F.vars|)`. -/
@[expose] def cspNiceStepBound (q numNodes k varsLen numCons : ℕ) : ℕ :=
  let W1 := k + 1
  12 + numNodes *
    (16 + 4 * W1 + varsLen +
      q ^ W1 * (W1 ^ 2 + W1 + 4 + 3 * numCons + varsLen * (2 * W1 + 3)))

/-- Post-normalization FPT `memoryCost` bound for the nice-tree DP phase on a nice tree of size
`≤ (3 * k + 5) * (cardV + 1)` produced externally by `R.toNiceTreePruned`.
This bound covers only the nice-tree DP pass after external conversion and has no dependence on the
input rooted decomposition's node count `n`; Word-RAM rooted-to-nice normalization remains open
(#9170). -/
@[expose] def cspPrunedNiceStepBound (q cardV k varsLen numCons : ℕ) : ℕ :=
  cspNiceStepBound q ((3 * k + 5) * (cardV + 1)) k varsLen numCons

theorem cspNiceStepBound_mono {q n₁ n₂ k₁ k₂ v₁ v₂ c₁ c₂ : ℕ} (hq : 0 < q)
    (hn : n₁ ≤ n₂) (hk : k₁ ≤ k₂) (hv : v₁ ≤ v₂) (hc : c₁ ≤ c₂) :
    cspNiceStepBound q n₁ k₁ v₁ c₁ ≤ cspNiceStepBound q n₂ k₂ v₂ c₂ := by
  unfold cspNiceStepBound
  dsimp only
  gcongr
  omega

/-- Serialized finite-domain extensional CSP instance with a pre-serialized nice tree decomposition
for Word-RAM execution. -/
structure TreeCSPInstance where
  /-- `false` for satisfiability (`{0, 1}` output), `true` for single-word exact model counting. -/
  counting : Bool
  /-- Domain size `q > 0`. -/
  domainSize : ℕ
  /-- Positivity of `domainSize`. -/
  domainSize_pos : 0 < domainSize
  /-- Active variable indices (`F.vars`). -/
  vars : List ℕ
  /-- Materialized constraint truth tables. -/
  constraints : List (ConstraintTable domainSize)
  /-- Nice tree decomposition over `ℕ` vertex indices. -/
  tree : NiceTree ℕ

namespace TreeCSPInstance

/-- Flat word encoding loaded into `State.init`:
`[mode, q, |vars|, |constraints|, tree.size] ++ vars ++ encodeNiceTree tree ++ constraints`. -/
@[expose] def encode (inst : TreeCSPInstance) : List ℕ :=
  [if inst.counting then 1 else 0,
   inst.domainSize,
   inst.vars.length,
   inst.constraints.length,
   inst.tree.size] ++
  inst.vars ++
  encodeNiceTree inst.tree ++
  inst.constraints.flatMap ConstraintTable.encode

/-- Root DP answer (`1`/`0` for satisfiability when `counting = false`, exact model count when
`counting = true`). -/
@[expose] def result (inst : TreeCSPInstance) : ℕ :=
  (dpInstTree inst.counting inst.domainSize inst.constraints inst.vars inst.tree).getD 0 0

/-- Total arity across all materialized constraints. -/
@[expose] def totalArity (inst : TreeCSPInstance) : ℕ :=
  (inst.constraints.map fun ct => ct.scope.length).sum

/-- Maximum variable index occurring in `vars`, `tree`, or any constraint scope. -/
@[expose] def maxVarLabel (inst : TreeCSPInstance) : ℕ :=
  max (inst.vars.foldl max 0)
    (max (maxTreeVert inst.tree)
      ((inst.constraints.flatMap fun ct => ct.scope).foldl max 0))

/-- Maximum DP entry value: `1` in decision mode, `q ^ activeForgetCount vars tree` in counting
mode (which equals `q ^ F.numVars` on valid nice tree decompositions of `F.primalGraph`,
independent of redundant tree nodes). -/
@[expose] def maxEntryBound (inst : TreeCSPInstance) : ℕ :=
  if inst.counting then inst.domainSize ^ activeForgetCount inst.vars inst.tree else 1

/-- Sufficient word bound covering all memory frontiers, node/bag/table indices, variable names,
and DP entry values. -/
@[expose] def wordBound (inst : TreeCSPInstance) : ℕ :=
  let E := maxTableExp inst.tree
  inst.encode.length + 8 +
    4 * inst.tree.size +
    inst.tree.size * (E + 2 + inst.domainSize ^ E) +
    inst.domainSize * inst.domainSize ^ E +
    inst.maxVarLabel +
    inst.maxEntryBound

/-- Step-count bound (`memoryCost`) for `inst`. -/
@[expose] def stepBound (inst : TreeCSPInstance) : ℕ :=
  let E := maxTableExp inst.tree
  12 + inst.tree.size *
    (16 + 4 * E + inst.vars.length +
      inst.domainSize ^ E *
        (E ^ 2 + E + 4 + 3 * inst.constraints.length + inst.totalArity * (2 * E + 3)))

/-- Compile a `CSP Rel V` and `NiceTree V` into a `TreeCSPInstance` via `e : V ≃ Fin m`,
materializing deduplicated constraint truth tables externally. -/
@[expose] def ofNiceTree {Rel V : Type*} {m : ℕ} (counting : Bool) (q : ℕ) (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) (T : NiceTree V) :
    TreeCSPInstance where
  counting := counting
  domainSize := q
  domainSize_pos := hq
  vars := F.vars.map fun v => (e v).val
  constraints := F.map (ConstraintTable.ofConstraint hq e sem)
  tree := T.map fun v => (e v).val

/-- Compile a `CSP Rel V` and `NiceTreeDecomposition` of `F.primalGraph`. -/
@[expose] def ofNice {Rel V : Type*} [DecidableEq V] {m : ℕ} (counting : Bool) (q : ℕ) (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (N : F.primalGraph.NiceTreeDecomposition) : TreeCSPInstance :=
  ofNiceTree counting q hq e sem F N.tree

/-- External-preprocessing convenience wrapper compiling a `CSP Rel V` and
`RootedTreeDecomposition` of `F.primalGraph` by running `R.toNiceTreePruned` and
`ConstraintTable.ofConstraint` outside the Word-RAM before serialization.
This is not a Word-RAM encoding of `R` (the machine never sees `R` or its node count `n`; #9170).
-/
@[expose] def ofToNiceTreePruned {Rel V : Type*} [LinearOrder V] {m n : ℕ}
    (counting : Bool) (q : ℕ) (hq : 0 < q) (e : V ≃ Fin m)
    (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (R : F.primalGraph.RootedTreeDecomposition n) : TreeCSPInstance :=
  ofNice counting q hq e sem F R.toNiceTreePruned

theorem result_ofNiceTree_count {Rel V : Type*} [DecidableEq V] {q m : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) (T : NiceTree V) :
    (ofNiceTree true q hq e sem F T).result = cspCountNiceTree q hq sem F T := by
  unfold result ofNiceTree cspCountNiceTree
  dsimp only
  rw [dpInstTree_ofConstraint_count hq e sem F F.vars T, getD_toList]

theorem result_ofNiceTree_decide {Rel V : Type*} [DecidableEq V] {q m : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) (T : NiceTree V) :
    (ofNiceTree false q hq e sem F T).result =
      if cspDecideNiceTree q hq sem F T then 1 else 0 := by
  unfold result ofNiceTree cspDecideNiceTree
  dsimp only
  rw [dpInstTree_ofConstraint_decide hq e sem F F.vars T, getD_map_boolToNat, getD_toList]

theorem result_ofNice_count {Rel V : Type*} [DecidableEq V] {q m : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (N : F.primalGraph.NiceTreeDecomposition) :
    (ofNice true q hq e sem F N).result =
      @CSP.modelCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩ sem F := by
  rw [ofNice, result_ofNiceTree_count, ← cspCountNice_eq_modelCount hq sem N]
  rfl

theorem result_ofNice_decide {Rel V : Type*} [DecidableEq V] {q m : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (N : F.primalGraph.NiceTreeDecomposition) :
    (ofNice false q hq e sem F N).result = 1 ↔ CSP.Satisfiable sem F := by
  rw [ofNice, result_ofNiceTree_decide, ← cspDecideNice_eq_true_iff hq sem N]
  unfold cspDecideNice
  cases cspDecideNiceTree q hq sem F N.tree <;> simp

theorem result_ofToNiceTreePruned_count {Rel V : Type*} [LinearOrder V] {q m n : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (R : F.primalGraph.RootedTreeDecomposition n) :
    (ofToNiceTreePruned true q hq e sem F R).result =
      @CSP.modelCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩ sem F :=
  result_ofNice_count hq e sem F R.toNiceTreePruned

theorem result_ofToNiceTreePruned_decide {Rel V : Type*} [LinearOrder V] {q m n : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (R : F.primalGraph.RootedTreeDecomposition n) :
    (ofToNiceTreePruned false q hq e sem F R).result = 1 ↔ CSP.Satisfiable sem F :=
  result_ofNice_decide hq e sem F R.toNiceTreePruned

private theorem card_le_maxBagCard_of_coversFinset {V : Type*} [DecidableEq V] {K : Finset V} :
    ∀ {T : NiceTree V}, T.CoversFinset K → K.card ≤ T.maxBagCard
  | .leaf, h => Finset.card_le_card h
  | .introduce _ _, h =>
    h.elim (fun hb => (Finset.card_le_card hb).trans (le_max_left _ _))
      (fun hc => (card_le_maxBagCard_of_coversFinset hc).trans (le_max_right _ _))
  | .forget _ _, h =>
    h.elim (fun hb => (Finset.card_le_card hb).trans (le_max_left _ _))
      (fun hc => (card_le_maxBagCard_of_coversFinset hc).trans (le_max_right _ _))
  | .join _ _, h =>
    h.elim (fun hb => (Finset.card_le_card hb).trans (le_max_left _ _))
      (fun hc => hc.elim
        (fun hl => (card_le_maxBagCard_of_coversFinset hl).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
        (fun hr => (card_le_maxBagCard_of_coversFinset hr).trans
          ((le_max_right _ _).trans (le_max_right _ _))))

private theorem maxTreeVert_map_le {V : Type*} (f : V → ℕ) (m : ℕ) (hf : ∀ v, f v ≤ m) :
    ∀ T : NiceTree V, maxTreeVert (T.map f) ≤ m
  | .leaf => Nat.zero_le m
  | .introduce v child => max_le (hf v) (maxTreeVert_map_le f m hf child)
  | .forget v child => max_le (hf v) (maxTreeVert_map_le f m hf child)
  | .join left right =>
    max_le (maxTreeVert_map_le f m hf left) (maxTreeVert_map_le f m hf right)

private theorem sum_map_le_of_forall_le {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hrest := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

/-- On any valid nice tree decomposition of `F.primalGraph`, the counting-mode entry bound
`maxEntryBound` equals `q ^ F.numVars` (independent of redundant tree nodes). -/
theorem maxEntryBound_ofNice_eq {Rel V : Type*} [DecidableEq V] {q m : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (N : F.primalGraph.NiceTreeDecomposition) :
    (ofNice true q hq e sem F N).maxEntryBound = q ^ F.numVars := by
  have hinj : Function.Injective (fun v : V => (e v).val) := Fin.val_injective.comp e.injective
  have hvars_fin : (F.vars.map fun v => (e v).val).toFinset =
      F.vars.toFinset.image (fun v => (e v).val) := by
    ext x; simp
  have hsub : F.vars.toFinset.image (fun v => (e v).val) ⊆
      N.tree.subtreeVerts.image (fun v => (e v).val) :=
    Finset.image_subset_image fun v _ => N.exists_mem_bag v
  unfold maxEntryBound ofNice ofNiceTree
  dsimp only
  rw [activeForgetCount_eq_card_forgotten _ (NiceTree.localValid_map hinj N.localValid),
    NiceTree.bag_map hinj N.tree, N.bag_root, Finset.image_empty, Finset.sdiff_empty,
    NiceTree.subtreeVerts_map, hvars_fin, Finset.inter_eq_right.2 hsub,
    Finset.card_image_of_injective _ hinj]
  rfl

/-- Closed-form upper bound on `(ofNice counting q hq e sem F N).wordBound`.
In decision mode (`counting = false`), the entry term is `1`, so logarithmic word width
`w = O(log(m + N.size + |F.vars| + |F| + q ^ (k + 1)))` suffices even with repeated variables in
constraint scopes. In counting mode (`counting = true`), the entry term is `q ^ F.numVars`
(independent of redundant tree nodes), requiring single-word width `w > F.numVars · log₂ q`. -/
theorem wordBound_ofNice_le {Rel V : Type*} [DecidableEq V] {q m k : ℕ} (hq : 0 < q)
    (counting : Bool) (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (N : F.primalGraph.NiceTreeDecomposition) (hk : N.width ≤ k) :
    (ofNice counting q hq e sem F N).wordBound ≤
      (5 + F.vars.length + 4 * N.size + F.length * (2 + (k + 1) + q ^ (k + 1))) + 8 +
        4 * N.size + N.size * (k + 3 + q ^ (k + 1)) + q * q ^ (k + 1) + m +
        (if counting then q ^ F.numVars else 1) := by
  have hinj : Function.Injective (fun v : V => (e v).val) := Fin.val_injective.comp e.injective
  have hexp : maxTableExp (N.tree.map fun v => (e v).val) ≤ k + 1 :=
    (maxTableExp_le_width_succ (NiceTree.localValid_map hinj N.localValid)).trans
      (NiceTree.width_map hinj N.tree ▸ Nat.add_le_add_right hk 1)
  have hsize : (N.tree.map fun v => (e v).val).size = N.size := NiceTree.size_map _ N.tree
  have hcons_le :
      ((F.map (ConstraintTable.ofConstraint hq e sem)).flatMap ConstraintTable.encode).length ≤
        F.length * (2 + (k + 1) + q ^ (k + 1)) := by
    rw [List.length_flatMap, List.map_map]
    refine sum_map_le_of_forall_le F _ _ fun c hc => ?_
    dsimp only [Function.comp_def, ConstraintTable.encode, ConstraintTable.ofConstraint]
    have hsc_fin : ((c.scope.map fun v => (e v).val).dedup).toFinset =
        c.scope.toFinset.image (fun v => (e v).val) := by
      ext x; simp
    have hsc_len : ((c.scope.map fun v => (e v).val).dedup).length ≤ k + 1 := by
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), hsc_fin,
        Finset.card_image_of_injective _ hinj]
      exact (card_le_maxBagCard_of_coversFinset (F.exists_coversFinset_scope_of_mem N hc)).trans
        (NiceTree.width_le_iff.1 hk)
    have hpow_sc : q ^ ((c.scope.map fun v => (e v).val).dedup).length ≤ q ^ (k + 1) :=
      Nat.pow_le_pow_right hq hsc_len
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
    omega
  have hmv_le : (ofNice counting q hq e sem F N).maxVarLabel ≤ m := by
    unfold maxVarLabel ofNice ofNiceTree
    dsimp only
    refine max_le (List.foldl_max_le (Nat.zero_le m) fun x hx => ?_)
      (max_le (maxTreeVert_map_le _ m (fun v => le_of_lt (e v).isLt) N.tree)
        (List.foldl_max_le (Nat.zero_le m) fun x hx => ?_))
    · obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx
      exact le_of_lt (e v).isLt
    · obtain ⟨ct, hct, hxs⟩ := List.mem_flatMap.1 hx
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hct
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hxs)
      exact le_of_lt (e v).isLt
  have hentry_eq :
      (ofNice counting q hq e sem F N).maxEntryBound = if counting then q ^ F.numVars else 1 := by
    cases counting
    · rfl
    · exact maxEntryBound_ofNice_eq hq e sem F N
  have henc_le :
      (ofNice counting q hq e sem F N).encode.length ≤
        5 + F.vars.length + 4 * N.size + F.length * (2 + (k + 1) + q ^ (k + 1)) := by
    unfold encode ofNice ofNiceTree
    dsimp only
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      length_encodeNiceTree, hsize]
    omega
  have hpow_exp : q ^ maxTableExp (N.tree.map fun v => (e v).val) ≤ q ^ (k + 1) :=
    Nat.pow_le_pow_right hq hexp
  have hmul1 : N.size * (maxTableExp (N.tree.map fun v => (e v).val) + 2 +
        q ^ maxTableExp (N.tree.map fun v => (e v).val)) ≤
      N.size * (k + 3 + q ^ (k + 1)) :=
    Nat.mul_le_mul_left N.size (by omega)
  have hmul2 : q * q ^ maxTableExp (N.tree.map fun v => (e v).val) ≤ q * q ^ (k + 1) :=
    Nat.mul_le_mul_left q hpow_exp
  unfold wordBound
  rw [hentry_eq]
  change (ofNice counting q hq e sem F N).encode.length + 8 +
      4 * (N.tree.map fun v => (e v).val).size +
      (N.tree.map fun v => (e v).val).size *
        (maxTableExp (N.tree.map fun v => (e v).val) + 2 +
          q ^ maxTableExp (N.tree.map fun v => (e v).val)) +
      q * q ^ maxTableExp (N.tree.map fun v => (e v).val) +
      (ofNice counting q hq e sem F N).maxVarLabel +
      (if counting then q ^ F.numVars else 1) ≤ _
  rw [hsize]
  omega

/-- Closed-form upper bound on `(ofToNiceTreePruned counting q hq e sem F R).wordBound` via
`R.toNiceTreePruned_size_le` and `R.toNiceTreePruned_width_le`. -/
theorem wordBound_ofToNiceTreePruned_le {Rel V : Type*} [LinearOrder V] {q m n k : ℕ}
    (hq : 0 < q) (counting : Bool) (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool)
    (F : CSP Rel V) (R : F.primalGraph.RootedTreeDecomposition n) (hk : R.width ≤ k) :
    let N_ub := (3 * k + 5) * (m + 1)
    (ofToNiceTreePruned counting q hq e sem F R).wordBound ≤
      (5 + F.vars.length + 4 * N_ub + F.length * (2 + (k + 1) + q ^ (k + 1))) + 8 +
        4 * N_ub + N_ub * (k + 3 + q ^ (k + 1)) + q * q ^ (k + 1) + m +
        (if counting then q ^ F.numVars else 1) := by
  let _ : Fintype V := Fintype.ofEquiv (Fin m) e.symm
  have hs : R.toNiceTreePruned.size ≤ (3 * k + 5) * (m + 1) := by
    have h1 := R.toNiceTreePruned_size_le
    rw [Fintype.card_congr e, Fintype.card_fin] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  have hw := wordBound_ofNice_le hq counting e sem F R.toNiceTreePruned
    (R.toNiceTreePruned_width_le.trans hk)
  have hmul : R.toNiceTreePruned.size * (k + 3 + q ^ (k + 1)) ≤
      (3 * k + 5) * (m + 1) * (k + 3 + q ^ (k + 1)) :=
    Nat.mul_le_mul_right _ hs
  dsimp only [ofToNiceTreePruned] at hw ⊢
  omega

theorem stepBound_ofNice_le {Rel V : Type*} [DecidableEq V] {q m k : ℕ} (hq : 0 < q)
    (counting : Bool) (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (N : F.primalGraph.NiceTreeDecomposition) (hk : N.width ≤ k) :
    (ofNice counting q hq e sem F N).stepBound ≤
      cspNiceStepBound q N.size k F.vars.length F.length := by
  have hinj : Function.Injective (fun v : V => (e v).val) := Fin.val_injective.comp e.injective
  have hexp : maxTableExp (N.tree.map fun v => (e v).val) ≤ k + 1 :=
    (maxTableExp_le_width_succ (NiceTree.localValid_map hinj N.localValid)).trans
      (NiceTree.width_map hinj N.tree ▸ Nat.add_le_add_right hk 1)
  have harity : (ofNice counting q hq e sem F N).totalArity ≤ F.vars.length := by
    unfold ofNice ofNiceTree totalArity CSP.vars
    dsimp only
    rw [List.length_flatMap, List.map_map]
    have hle : ∀ cs : List (Constraint Rel V),
        (cs.map ((fun ct => ct.scope.length) ∘ ConstraintTable.ofConstraint hq e sem)).sum ≤
          (cs.map (fun c => c.scope.length)).sum := by
      intro cs
      induction cs with
      | nil => exact le_rfl
      | cons c rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hded : ((ConstraintTable.ofConstraint hq e sem c).scope).length ≤ c.scope.length := by
          dsimp only [ConstraintTable.ofConstraint]
          exact (List.Sublist.length_le (List.dedup_sublist _)).trans_eq (List.length_map ..)
        exact Nat.add_le_add hded ih
    exact hle F
  have hsize : (N.tree.map fun v => (e v).val).size = N.size := NiceTree.size_map _ N.tree
  unfold stepBound cspNiceStepBound
  unfold ofNice ofNiceTree at harity ⊢
  dsimp only at harity ⊢
  simp only [hsize, List.length_map]
  gcongr
  omega

/-- Post-normalization step bound for `ofToNiceTreePruned` (`≤ cspPrunedNiceStepBound`,
independent of the rooted decomposition's node count `n`; #9170). -/
theorem stepBound_ofToNiceTreePruned_le {Rel V : Type*} [LinearOrder V] {q m n k : ℕ} (hq : 0 < q)
    (counting : Bool) (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (R : F.primalGraph.RootedTreeDecomposition n) (hk : R.width ≤ k) :
    (ofToNiceTreePruned counting q hq e sem F R).stepBound ≤
      cspPrunedNiceStepBound q m k F.vars.length F.length := by
  let _ : Fintype V := Fintype.ofEquiv (Fin m) e.symm
  have hs : R.toNiceTreePruned.size ≤ (3 * k + 5) * (m + 1) := by
    have h1 := R.toNiceTreePruned_size_le
    rw [Fintype.card_congr e, Fintype.card_fin] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  exact (stepBound_ofNice_le hq counting e sem F R.toNiceTreePruned
      (R.toNiceTreePruned_width_le.trans hk)).trans
    (cspNiceStepBound_mono hq hs le_rfl le_rfl le_rfl)

end TreeCSPInstance

/-- Monotonicity of `maxTreeVert` across `introduce`. -/
theorem maxTreeVert_le_introduce (v : ℕ) (child : NiceTree ℕ) :
    maxTreeVert child ≤ maxTreeVert (.introduce v child) := le_max_right _ _

/-- Monotonicity of `maxTreeVert` across `forget`. -/
theorem maxTreeVert_le_forget (v : ℕ) (child : NiceTree ℕ) :
    maxTreeVert child ≤ maxTreeVert (.forget v child) := le_max_right _ _

/-- Monotonicity of `maxTreeVert` into the left child of `join`. -/
theorem maxTreeVert_le_join_left (left right : NiceTree ℕ) :
    maxTreeVert left ≤ maxTreeVert (.join left right) := le_max_left _ _

/-- Monotonicity of `maxTreeVert` into the right child of `join`. -/
theorem maxTreeVert_le_join_right (left right : NiceTree ℕ) :
    maxTreeVert right ≤ maxTreeVert (.join left right) := le_max_right _ _

/-- Monotonicity of `maxTableExp` across `introduce`. -/
theorem maxTableExp_le_introduce (v : ℕ) (child : NiceTree ℕ) :
    maxTableExp child ≤ maxTableExp (.introduce v child) := le_max_right _ _

/-- Monotonicity of `maxTableExp` across `forget`. -/
theorem maxTableExp_le_forget (v : ℕ) (child : NiceTree ℕ) :
    maxTableExp child ≤ maxTableExp (.forget v child) := le_max_right _ _

/-- Monotonicity of `maxTableExp` into the left child of `join`. -/
theorem maxTableExp_le_join_left (left right : NiceTree ℕ) :
    maxTableExp left ≤ maxTableExp (.join left right) :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- Monotonicity of `maxTableExp` into the right child of `join`. -/
theorem maxTableExp_le_join_right (left right : NiceTree ℕ) :
    maxTableExp right ≤ maxTableExp (.join left right) :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Monotonicity of `activeForgetCount` across `introduce`. -/
theorem activeForgetCount_le_introduce (vars : List ℕ) (v : ℕ) (child : NiceTree ℕ) :
    activeForgetCount vars child ≤ activeForgetCount vars (.introduce v child) := le_rfl

/-- Monotonicity of `activeForgetCount` across `forget`. -/
theorem activeForgetCount_le_forget (vars : List ℕ) (v : ℕ) (child : NiceTree ℕ) :
    activeForgetCount vars child ≤ activeForgetCount vars (.forget v child) := Nat.le_add_right _ _

/-- Monotonicity of `activeForgetCount` into the left child of `join`. -/
theorem activeForgetCount_le_join_left (vars : List ℕ) (left right : NiceTree ℕ) :
    activeForgetCount vars left ≤ activeForgetCount vars (.join left right) := Nat.le_add_right _ _

/-- Monotonicity of `activeForgetCount` into the right child of `join`. -/
theorem activeForgetCount_le_join_right (vars : List ℕ) (left right : NiceTree ℕ) :
    activeForgetCount vars right ≤ activeForgetCount vars (.join left right) := Nat.le_add_left _ _

end Cslib.Algorithms.WordRAM.TreeDecomposition
