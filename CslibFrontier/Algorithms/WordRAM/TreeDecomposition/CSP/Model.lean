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
import Mathlib.Data.List.GetD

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

/-- Length of a serialized `ConstraintTable`: `2 + |scope| + |table|`. -/
@[simp]
theorem ConstraintTable.length_encode {q : ℕ} (ct : ConstraintTable q) :
    ct.encode.length = 2 + ct.scope.length + ct.table.length := by
  simp only [ConstraintTable.encode, List.length_append, List.length_cons, List.length_nil]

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
  have hα_lt : ∀ u ∈ (c.scope.map fun v => (e v).val).dedup, α u < q := fun u hu =>
    let ⟨v, hv, heq⟩ := List.mem_map.1 (List.mem_dedup.1 hu)
    heq ▸ hα v hv ▸ (σ v).isLt
  have hmap : (c.scope.map fun v => (e v).val).map
      (ofRadixFin q hq (c.scope.map fun v => (e v).val).dedup
        (toRadix q (c.scope.map fun v => (e v).val).dedup α)) = c.scope.map σ := by
    rw [List.map_map]
    exact List.map_congr_left fun v hv => Fin.ext <|
      (ofRadix_toRadix hq hα_lt (List.mem_dedup.2 (List.mem_map.2 ⟨v, hv, rfl⟩))).trans (hα v hv)
  simp only [eval, ofConstraint, Constraint.eval, List.getD_ofFn_of_lt _ (toRadix_lt hq _ α), hmap]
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
  induction T generalizing offset <;>
    simp only [encodeNiceTreeAux, List.length_append, List.length_cons, List.length_nil,
      NiceTree.size_leaf, NiceTree.size_introduce, NiceTree.size_forget, NiceTree.size_join] <;>
    grind

@[simp] theorem length_encodeNiceTree (T : NiceTree ℕ) :
    (encodeNiceTree T).length = 4 * T.size :=
  length_encodeNiceTreeAux 0 T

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
  | .introduce _ c, _, h =>
    (List.mem_cons.1 h).elim (· ▸ le_max_left _ _) fun hc =>
      (mem_bagList_le_maxTreeVert c hc).trans (le_max_right _ _)
  | .forget _ c, _, h =>
    (mem_bagList_le_maxTreeVert c (List.mem_of_mem_erase h)).trans (le_max_right _ _)
  | .join l _, _, h => (mem_bagList_le_maxTreeVert l h).trans (le_max_left _ _)

/-- Every word emitted by `encodeNiceTreeAux offset T` is bounded by
`max 3 (max (maxTreeVert T) (offset + T.size))`. -/
theorem encodeNiceTreeAux_max_le (offset : ℕ) (T : NiceTree ℕ) :
    ∀ x ∈ encodeNiceTreeAux offset T, x ≤ max 3 (max (maxTreeVert T) (offset + T.size)) := by
  induction T generalizing offset <;>
    simp only [encodeNiceTreeAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      maxTreeVert, NiceTree.size_leaf, NiceTree.size_introduce, NiceTree.size_forget,
      NiceTree.size_join] <;>
    grind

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
    rw [activeForgetCount, activeForgetCount_eq_card_forgotten vars hval.2]
    congr 2
    ext x
    simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_insert]
    grind [hval.1]
  | .forget v child, hval => by
    have hv_sub := child.bag_subset_subtreeVerts hval.1
    rw [activeForgetCount, activeForgetCount_eq_card_forgotten vars hval.2,
      show (NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag =
          insert v (child.subtreeVerts \ child.bag) from Finset.ext fun x => by
        simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_erase,
          Finset.mem_insert]
        grind]
    by_cases hv : v ∈ vars <;>
      simp [hv, Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem,
        Finset.card_insert_of_notMem, hval.1]
  | .join left right, ⟨hbag, hdisj, hL, hR⟩ => by
    rw [activeForgetCount,
      show (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag =
          (left.subtreeVerts \ left.bag) ∪ (right.subtreeVerts \ right.bag) from
        Finset.ext fun x => by
          simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_union,
            ← hbag]
          tauto,
      Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint
        (hdisj.mono Finset.inter_subset_left (Finset.inter_subset_left.trans Finset.sdiff_subset)),
      activeForgetCount_eq_card_forgotten vars hL, activeForgetCount_eq_card_forgotten vars hR]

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
  induction T with
  | leaf =>
    simp only [dpInstTree, activeForgetCount, Nat.pow_zero, List.mem_singleton, forall_eq]
    cases counting <;> split_ifs <;> omega
  | introduce v child ih =>
    simp only [dpInstTree, activeForgetCount, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro m
    split
    exacts [List.getD_le_of_forall_le ih _, Nat.zero_le _]
  | forget v child ih =>
    simp only [dpInstTree, activeForgetCount, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro m
    cases counting <;> simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;> split_ifs
    · refine (Nat.rec (motive := fun k =>
          dpAlgFold 0 (fun acc val => if val = 0 then acc else 1) k _ ≤ 1)
        (Nat.zero_le _) fun _ ihk => by dsimp only [dpAlgFold]; split_ifs <;> omega) q
    · exact List.getD_le_of_forall_le ih _
    · rw [dpAlgFold_nat, Nat.pow_succ, Nat.mul_comm]
      simpa only [Finset.card_range, smul_eq_mul] using
        Finset.sum_le_card_nsmul (Finset.range q) _ _ fun _ _ => List.getD_le_of_forall_le ih _
    · simpa only [Nat.add_zero] using List.getD_le_of_forall_le ih _
  | join left right ihl ihr =>
    simp only [dpInstTree, activeForgetCount, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro _
    cases counting <;> simp only [Bool.false_eq_true, ↓reduceIte] at ihl ihr ⊢ <;>
      simpa only [Nat.one_mul, Nat.pow_add] using
        Nat.mul_le_mul (List.getD_le_of_forall_le ihl _) (List.getD_le_of_forall_le ihr _)

/-! ### Agreement of `dpInstTree` with `cspCountTree` and `cspDecideTree` -/

private theorem bagList_map {U W : Type*} [DecidableEq U] [DecidableEq W]
    {f : U → W} (hf : Function.Injective f) (T : NiceTree U) :
    bagList (T.map f) = (bagList T).map f := by
  induction T with
  | leaf => rfl
  | introduce _ _ ih | join _ _ ih _ => simp [NiceTree.map, bagList, ih]
  | forget v child ih =>
    simp only [NiceTree.map, bagList, ih]
    induction bagList child with
    | nil => rfl
    | cons u _ ihr =>
      simp only [List.map_cons, List.erase_cons]
      obtain rfl | huv := eq_or_ne u v <;> simp [*, hf.ne]

private theorem ofRadix_map_inj {U W : Type*} [DecidableEq U] [DecidableEq W]
    {f : U → W} (hf : Function.Injective f) (q : ℕ) (L : List U) (m : ℕ) (u : U) :
    ofRadix q (L.map f) m (f u) = ofRadix q L m u := by
  induction L generalizing m with
  | nil => rfl
  | cons v _ ih =>
    simp only [List.map_cons, ofRadix, hf.eq_iff]
    split_ifs <;> simp [ih]

private theorem dpAlgFold_hom {β : Type} {A : DPAlg β} (counting : Bool) (toNat : β → ℕ)
    (hzero : toNat A.zero = 0)
    (hadd : ∀ a b, toNat (A.add a b) =
      if counting then toNat a + toNat b else if toNat b = 0 then toNat a else 1)
    (k : ℕ) (g : ℕ → β) :
    toNat (dpAlgFold A.zero A.add k g) =
      dpAlgFold 0 (if counting then (· + ·) else fun acc val => if val = 0 then acc else 1) k
        (fun d => toNat (g d)) := by
  induction k with
  | zero => exact hzero
  | succ k ih =>
    rw [dpAlgFold, dpAlgFold, hadd, ih]
    cases counting <;> rfl

private theorem getD_toList {α : Type*} (a : Array α) (i : ℕ) (d : α) :
    a.toList.getD i d = a.getD i d := by
  rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, Array.getElem?_toList]

private theorem dpInstTree_ofConstraint_hom {Rel V : Type*} {β : Type} [DecidableEq V] {q m : ℕ}
    (hq : 0 < q) (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (vars : List V) (counting : Bool) (A : DPAlg β) (toNat : β → ℕ)
    (hzero : toNat A.zero = 0) (hone : toNat A.one = 1)
    (hadd : ∀ a b, toNat (A.add a b) =
      if counting then toNat a + toNat b else if toNat b = 0 then toNat a else 1)
    (hmul : ∀ a b, toNat (A.mul a b) = toNat a * toNat b)
    (T : NiceTree V) :
    dpInstTree counting q (F.map (ConstraintTable.ofConstraint hq e sem))
      (vars.map fun v => (e v).val) (T.map fun v => (e v).val) =
      (dpTree A q hq sem F vars T).toList.map toNat := by
  have hinj : Function.Injective (fun v : V => (e v).val) := Fin.val_injective.comp e.injective
  have hget (C : NiceTree V) (k : ℕ) :
      ((dpTree A q hq sem F vars C).toList.map toNat).getD k 0 =
        toNat ((dpTree A q hq sem F vars C).getD k A.zero) := by
    rw [← hzero, List.getD_map, getD_toList]
  induction T with
  | leaf =>
    simp only [NiceTree.map, dpInstTree, dpTree, List.toList_toArray, List.map_cons, List.map_nil,
      List.all_map, Function.comp_def, apply_ite toNat]
    refine congrArg (fun x => [x]) (if_congr (iff_of_eq (congrArg (· = true)
      (congrArg F.all (funext fun c => ?_)))) hone.symm hzero.symm)
    rw [ConstraintTable.eval_ofConstraint hq e sem c (fun _ => ⟨0, hq⟩) (fun _ => 0) fun _ _ => rfl]
    simp [ConstraintTable.ofConstraint]
  | introduce v child ih =>
    have hcons : (e v).val :: bagList (child.map fun u => (e u).val) =
        (v :: bagList child).map fun u => (e u).val := by simp [bagList_map hinj]
    simp only [NiceTree.map, dpInstTree, dpTree, Array.toList_ofFn]
    refine List.ext_getElem (by simp [bagList_map hinj]) fun idx _ _ => ?_
    simp only [List.getElem_ofFn, List.getElem_map, List.all_map, Function.comp_def, ih, hget,
      apply_ite toNat]
    refine if_congr (iff_of_eq (congrArg (· = true)
      (congrArg F.all (funext fun c => ?_)))) rfl hzero.symm
    rw [ConstraintTable.eval_ofConstraint hq e sem c (ofRadixFin q hq (v :: bagList child) idx) _
      (fun u _ => hcons ▸ ofRadix_map_inj hinj q _ idx u), hcons]
    simp [ConstraintTable.ofConstraint, Finset.subset_iff, hinj.eq_iff]
  | forget v child ih =>
    have herase := bagList_map hinj (.forget v child)
    simp only [NiceTree.map, bagList] at herase
    have hupd (idx d : ℕ) : (fun u => Function.update
        (ofRadix q (((bagList child).erase v).map fun w => (e w).val) idx) (e v).val d (e u).val) =
        Function.update (ofRadix q ((bagList child).erase v) idx) v d := funext fun u => by
      obtain rfl | huv := eq_or_ne u v <;> simp [*, hinj.ne, ofRadix_map_inj hinj]
    simp only [NiceTree.map, dpInstTree, dpTree, Array.toList_ofFn]
    refine List.ext_getElem (by simp [herase]) fun idx _ _ => ?_
    simp only [List.getElem_ofFn, List.getElem_map, ih, List.mem_map_of_injective hinj, hget,
      herase]
    simp only [bagList_map hinj child, toRadix_map, hupd]
    by_cases hv : v ∈ vars <;> simp [hv, dpAlgFold_hom counting toNat hzero hadd]
  | join left right ihl ihr =>
    simp only [NiceTree.map, dpInstTree, dpTree, Array.toList_ofFn, ihl, ihr]
    refine List.ext_getElem (by simp [bagList_map hinj]) fun idx _ _ => ?_
    simp only [List.getElem_ofFn, List.getElem_map, hget, hmul,
      bagList_map hinj left, bagList_map hinj right, toRadix_map]
    exact congrArg (fun k => _ * toNat ((dpTree A q hq sem F vars right).getD k A.zero))
      (toRadix_congr fun u _ => ofRadix_map_inj hinj q _ idx u)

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
  | introduce _ _ ih =>
    grind [ih hval.2, length_bagList_le hval, maxTableExp, bagList, NiceTree.width,
      NiceTree.maxBagCard]
  | forget _ _ ih =>
    grind [ih hval.2, length_bagList_le hval.2,
      List.length_erase_add_one (List.mem_toFinset.1 ((toFinset_bagList hval.2).symm ▸ hval.1)),
      maxTableExp, NiceTree.width, NiceTree.maxBagCard]
  | join _ _ ihl ihr =>
    grind [ihl hval.2.2.1, ihr hval.2.2.2, length_bagList_le hval,
      maxTableExp, bagList, NiceTree.width, NiceTree.maxBagCard]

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
  dsimp only [cspNiceStepBound]
  gcongr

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

/-- Length of `inst.encode` in words. -/
@[simp]
theorem length_encode (inst : TreeCSPInstance) :
    inst.encode.length =
      5 + inst.vars.length + 4 * inst.tree.size +
        (inst.constraints.flatMap ConstraintTable.encode).length := by
  simp only [encode, List.length_append, List.length_cons, List.length_nil, length_encodeNiceTree]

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

/-- `maxTreeVert inst.tree` is bounded by `inst.maxVarLabel`. -/
theorem maxTreeVert_le_maxVarLabel (inst : TreeCSPInstance) :
    maxTreeVert inst.tree ≤ inst.maxVarLabel :=
  (le_max_left _ _).trans (le_max_right _ _)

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
  simp only [result, ofNiceTree, cspCountNiceTree, cspCountTree,
    dpInstTree_ofConstraint_hom hq e sem F F.vars true dpCountAlg id rfl rfl (fun _ _ => rfl)
      (fun _ _ => rfl) T, List.map_id, getD_toList]

theorem result_ofNiceTree_decide {Rel V : Type*} [DecidableEq V] {q m : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) (T : NiceTree V) :
    (ofNiceTree false q hq e sem F T).result =
      if cspDecideNiceTree q hq sem F T then 1 else 0 := by
  have hhom := dpInstTree_ofConstraint_hom hq e sem F F.vars false dpDecideAlg
    (fun b => if b then 1 else 0) rfl rfl (fun a b => by cases a <;> cases b <;> rfl)
    (fun a b => by cases a <;> cases b <;> rfl) T
  rw [result, ofNiceTree, cspDecideNiceTree, cspDecideTree, hhom, ← getD_toList]
  exact List.getD_map _ false _

theorem result_ofNice_count {Rel V : Type*} [DecidableEq V] {q m : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (N : F.primalGraph.NiceTreeDecomposition) :
    (ofNice true q hq e sem F N).result =
      @CSP.modelCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩ sem F :=
  (result_ofNiceTree_count hq e sem F N.tree).trans (cspCountNice_eq_modelCount hq sem N)

theorem result_ofNice_decide {Rel V : Type*} [DecidableEq V] {q m : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (N : F.primalGraph.NiceTreeDecomposition) :
    (ofNice false q hq e sem F N).result = 1 ↔ CSP.Satisfiable sem F := by
  rw [ofNice, result_ofNiceTree_decide, ← cspDecideNice_eq_true_iff hq sem N, cspDecideNice]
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

private theorem card_le_maxBagCard_of_coversFinset {V : Type*} [DecidableEq V] {K : Finset V}
    {T : NiceTree V} (h : T.CoversFinset K) : K.card ≤ T.maxBagCard := by
  induction T with
  | leaf => exact Finset.card_le_card h
  | introduce _ _ ih | forget _ _ ih =>
    rcases h with hb | hc
    exacts [(Finset.card_le_card hb).trans (le_max_left _ _), (ih hc).trans (le_max_right _ _)]
  | join _ _ ihl ihr =>
    rcases h with hb | hl | hr
    exacts [(Finset.card_le_card hb).trans (le_max_left _ _),
      (ihl hl).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (ihr hr).trans ((le_max_right _ _).trans (le_max_right _ _))]

private theorem maxTreeVert_map_le {V : Type*} (f : V → ℕ) (m : ℕ) (hf : ∀ v, f v ≤ m) :
    ∀ T : NiceTree V, maxTreeVert (T.map f) ≤ m
  | .leaf => Nat.zero_le m
  | .introduce v child | .forget v child => max_le (hf v) (maxTreeVert_map_le f m hf child)
  | .join left right =>
    max_le (maxTreeVert_map_le f m hf left) (maxTreeVert_map_le f m hf right)

private theorem toNiceTreePruned_size_le_of_equiv {Rel V : Type*} [LinearOrder V] {m n k : ℕ}
    (e : V ≃ Fin m) {F : CSP Rel V} (R : F.primalGraph.RootedTreeDecomposition n)
    (hk : R.width ≤ k) :
    R.toNiceTreePruned.size ≤ (3 * k + 5) * (m + 1) := by
  let _ : Fintype V := Fintype.ofEquiv (Fin m) e.symm
  have h1 := R.toNiceTreePruned_size_le
  rw [Fintype.card_congr e, Fintype.card_fin] at h1
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

private theorem maxTableExp_map_le_of_width_le {V : Type*} [DecidableEq V] {m k : ℕ}
    (e : V ≃ Fin m) {T : NiceTree V} (hval : T.LocalValid) (hk : T.width ≤ k) :
    maxTableExp (T.map fun v => (e v).val) ≤ k + 1 :=
  have hinj := Fin.val_injective.comp e.injective
  (maxTableExp_le_width_succ (NiceTree.localValid_map hinj hval)).trans
    (NiceTree.width_map hinj T ▸ Nat.add_le_add_right hk 1)

/-- On any valid nice tree decomposition of `F.primalGraph`, the counting-mode entry bound
`maxEntryBound` equals `q ^ F.numVars` (independent of redundant tree nodes). -/
theorem maxEntryBound_ofNice_eq {Rel V : Type*} [DecidableEq V] {q m : ℕ} (hq : 0 < q)
    (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (N : F.primalGraph.NiceTreeDecomposition) :
    (ofNice true q hq e sem F N).maxEntryBound = q ^ F.numVars := by
  have hinj : Function.Injective (fun v : V => (e v).val) := Fin.val_injective.comp e.injective
  have hsub : F.vars.toFinset.image (fun v => (e v).val) ⊆
      N.tree.subtreeVerts.image (fun v => (e v).val) :=
    Finset.image_subset_image fun v _ => N.exists_mem_bag v
  simp only [maxEntryBound, ofNice, ofNiceTree, ↓reduceIte,
    activeForgetCount_eq_card_forgotten _ (NiceTree.localValid_map hinj N.localValid),
    NiceTree.bag_map hinj N.tree, N.bag_root, Finset.image_empty, Finset.sdiff_empty,
    NiceTree.subtreeVerts_map, List.toFinset_map, Finset.inter_eq_right.2 hsub,
    Finset.card_image_of_injective _ hinj, CSP.numVars]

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
  have hexp := maxTableExp_map_le_of_width_le e N.localValid hk
  have hcons_le :
      ((F.map (ConstraintTable.ofConstraint hq e sem)).flatMap ConstraintTable.encode).length ≤
        F.length * (2 + (k + 1) + q ^ (k + 1)) := by
    rw [List.length_flatMap, List.map_map]
    refine (List.sum_le_sum (g := fun _ => 2 + (k + 1) + q ^ (k + 1)) fun c hc => ?_).trans
      (by simp)
    have hsc : ((c.scope.map fun v => (e v).val).dedup).length ≤ k + 1 := by
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup,
        List.toFinset_map, Finset.card_image_of_injective _ hinj]
      exact (card_le_maxBagCard_of_coversFinset (F.exists_coversFinset_scope_of_mem N hc)).trans
        (NiceTree.width_le_iff.1 hk)
    simpa only [Function.comp_def, ConstraintTable.length_encode, ConstraintTable.ofConstraint,
      List.length_ofFn] using
        Nat.add_le_add (Nat.add_le_add_left hsc 2) (Nat.pow_le_pow_right hq hsc)
  have hmv_le : (ofNice counting q hq e sem F N).maxVarLabel ≤ m :=
    max_le (List.foldl_max_le (Nat.zero_le m) fun _ hx =>
      let ⟨v, _, h⟩ := List.mem_map.1 hx
      h ▸ (e v).isLt.le)
      (max_le (maxTreeVert_map_le _ m (fun v => (e v).isLt.le) N.tree)
        (List.foldl_max_le (Nat.zero_le m) fun _ hx =>
          let ⟨_, hct, hx⟩ := List.mem_flatMap.1 hx
          let ⟨_, _, hct⟩ := List.mem_map.1 hct
          let ⟨v, _, hv⟩ := List.mem_map.1 (List.mem_dedup.1 (hct ▸ hx))
          hv ▸ (e v).isLt.le))
  have hentry_eq :
      (ofNice counting q hq e sem F N).maxEntryBound = if counting then q ^ F.numVars else 1 := by
    cases counting
    exacts [rfl, maxEntryBound_ofNice_eq hq e sem F N]
  rw [wordBound, hentry_eq, length_encode, show k + 3 = (k + 1) + 2 by omega]
  simp only [ofNice, ofNiceTree, List.length_map, NiceTree.size_map,
    SimpleGraph.NiceTreeDecomposition.size] at hmv_le ⊢
  gcongr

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
  have hs := toNiceTreePruned_size_le_of_equiv e R hk
  refine (wordBound_ofNice_le hq counting e sem F R.toNiceTreePruned
    (R.toNiceTreePruned_width_le.trans hk)).trans ?_
  gcongr

theorem stepBound_ofNice_le {Rel V : Type*} [DecidableEq V] {q m k : ℕ} (hq : 0 < q)
    (counting : Bool) (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (N : F.primalGraph.NiceTreeDecomposition) (hk : N.width ≤ k) :
    (ofNice counting q hq e sem F N).stepBound ≤
      cspNiceStepBound q N.size k F.vars.length F.length := by
  have hexp := maxTableExp_map_le_of_width_le e N.localValid hk
  have harity : (ofNice counting q hq e sem F N).totalArity ≤ F.vars.length := by
    simp only [ofNice, ofNiceTree, totalArity, CSP.vars, List.length_flatMap, List.map_map]
    exact List.sum_le_sum fun _ _ =>
      (List.Sublist.length_le (List.dedup_sublist _)).trans_eq (List.length_map ..)
  simp only [stepBound, cspNiceStepBound, ofNice, ofNiceTree, NiceTree.size_map,
    SimpleGraph.NiceTreeDecomposition.size, List.length_map] at harity ⊢
  gcongr

/-- Post-normalization step bound for `ofToNiceTreePruned` (`≤ cspPrunedNiceStepBound`,
independent of the rooted decomposition's node count `n`; #9170). -/
theorem stepBound_ofToNiceTreePruned_le {Rel V : Type*} [LinearOrder V] {q m n k : ℕ} (hq : 0 < q)
    (counting : Bool) (e : V ≃ Fin m) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
    (R : F.primalGraph.RootedTreeDecomposition n) (hk : R.width ≤ k) :
    (ofToNiceTreePruned counting q hq e sem F R).stepBound ≤
      cspPrunedNiceStepBound q m k F.vars.length F.length :=
  (stepBound_ofNice_le hq counting e sem F R.toNiceTreePruned
      (R.toNiceTreePruned_width_le.trans hk)).trans
    (cspNiceStepBound_mono hq (toNiceTreePruned_size_le_of_equiv e R hk) le_rfl le_rfl le_rfl)

end TreeCSPInstance

attribute [scoped grind =] TreeCSPInstance.length_encode TreeCSPInstance.wordBound
scoped grind_pattern TreeCSPInstance.maxTreeVert_le_maxVarLabel => inst.maxVarLabel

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
