/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Arborescence.ChuLiuEdmonds
import CslibFrontier.Foundations.Data.List.ArgMin
import CslibFrontier.Foundations.Data.List.Finset

/-!
# Materialized-table Chu–Liu/Edmonds

Whereas `Cslib.Algorithms.Lean.Arborescence.edmonds` passes contracted adjacency predicates and cost
functions across recursive calls as unmemoised closures, this module materializes per-level `n × n`
`Vector` tables (`AdjTable`, `CostTable`) indexed through `FinEnum.equiv` and runs the contraction
algorithm over flat `Fin n`-indexed `Vector` arrays (`edmondsTable`, `edmondsOutTable`).

Each contraction level stores its contracted graph, costs, cycle membership mask, other-cycle-cost
sum, and best-entry / best-exit tables in flat `Fin n`-indexed `Vector` arrays before recursing, so
no level re-evaluates earlier levels. Transfer lemmas identify the returned parent map with
`ChuLiuEdmonds.edmonds` (`edmondsTable_eq_edmonds`, `edmondsOutTable_eq_edmondsOut`), transferring
all correctness and optimality theorems (`edmondsTable_spec`, `edmondsTable_optimal`,
`edmondsOutTable_spec`).

Machine-checked running-time bounds live in sibling modules:
`CslibFrontier.Algorithms.WordRAM.Arborescence` proves `O(n³)` Word-RAM running time on
materialized matrices, and `CslibFrontier.Algorithms.Lean.Arborescence.PolyTime` proves multi-tape
Turing-machine polynomial time (`P`) on binary integer weights.

## Main definitions

* `Cslib.Algorithms.Lean.Arborescence.AdjTable`, `CostTable`, `ParentTable`: materialized `Vector`
  tables on `Fin n`.
* `Cslib.Algorithms.Lean.Arborescence.SelectParentsResult`, `selectParents`, `findCycleTable`,
  `cycleMask`, `otherCycleCost`, `bestEntryTable`, `bestExitTable`, `contractAdjTable`,
  `contractCostTable`, `expandParentTable`: per-level `Vector`-table operations on `Fin n`.
* `Cslib.Algorithms.Lean.Arborescence.edmondsTableAux`: fuel-indexed contraction solver on `Fin n`.
* `Cslib.Algorithms.Lean.Arborescence.edmondsTable`,
  `Cslib.Algorithms.Lean.Arborescence.edmondsOutTable`: entry points for arbitrary `[FinEnum V]`,
  transported via `FinEnum.equiv`.

## Main results

* `Cslib.Algorithms.Lean.Arborescence.edmondsTableAux_eq_edmondsAux`,
  `Cslib.Algorithms.Lean.Arborescence.edmondsTable_eq_edmonds`,
  `Cslib.Algorithms.Lean.Arborescence.edmondsOutTable_eq_edmondsOut`: the materialized table
  algorithm returns the exact same parent map as `edmondsAux`, `edmonds`, and `edmondsOut`.
* `Cslib.Algorithms.Lean.Arborescence.edmondsTable_spec`,
  `Cslib.Algorithms.Lean.Arborescence.edmondsTable_optimal`,
  `Cslib.Algorithms.Lean.Arborescence.edmondsOutTable_spec`: transferred correctness and
  optimality.

## References

* [J. Edmonds, *Optimum Branchings*][Edmonds1967Branchings], Section 4
-/

public section

namespace Cslib.Algorithms.Lean.Arborescence

/-! ### Materialized tables and helpers -/

/-- An `n × n` materialized adjacency matrix over `Fin n`. -/
abbrev AdjTable (n : ℕ) : Type := Vector (Vector Bool n) n

/-- An `n × n` materialized arc-cost table over `Fin n`. -/
abbrev CostTable (β : Type*) (n : ℕ) : Type _ := Vector (Vector β n) n

/-- A materialized parent vector over `Fin n`. -/
abbrev ParentTable (n : ℕ) : Type := Vector (Fin n) n

/-- Materialize the `n × n` Boolean adjacency matrix of a relation on `Fin n`. -/
@[expose] def initAdjTable (n : ℕ) (adj : Fin n → Fin n → Bool) : AdjTable n :=
  Vector.ofFn fun u : Fin n => Vector.ofFn fun w : Fin n => adj u w

/-- Materialize the `n × n` cost matrix on `Fin n`. -/
@[expose] def initCostTable {β : Type*} (n : ℕ) (cost : Fin n → Fin n → β) : CostTable β n :=
  Vector.ofFn fun u : Fin n => Vector.ofFn fun w : Fin n => cost u w

@[simp]
theorem getElem_initAdjTable (n : ℕ) (adj : Fin n → Fin n → Bool) (u w : Fin n) :
    (initAdjTable n adj)[u.val][w.val] = adj u w := by
  simp [initAdjTable]

@[simp]
theorem getElem_initCostTable {β : Type*} (n : ℕ) (cost : Fin n → Fin n → β) (u w : Fin n) :
    (initCostTable n cost)[u.val][w.val] = cost u w := by
  simp [initCostTable]

/-- Scan `List.finRange n` for the first minimizer of `val` satisfying `pred`. -/
@[expose] def argMinFin {β : Type*} [LinearOrder β] (n : ℕ) (pred : Fin n → Bool)
    (val : Fin n → β) : Option (Fin n) :=
  (List.finRange n).foldl
    (fun acc i => if pred i then List.argAux (fun x y => val x < val y) acc i else acc)
    none

private theorem foldl_argAux_skip {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (pred : α → Bool) (l : List α) (acc : Option α) :
    l.foldl (fun a i => if pred i then List.argAux r a i else a) acc =
      (l.filter pred).foldl (List.argAux r) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons i l ih => cases h : pred i <;> simp [h, ih]

private theorem argMinFin_eq_argmin {β : Type*} [LinearOrder β] (n : ℕ) (pred : Fin n → Bool)
    (val : Fin n → β) :
    argMinFin n pred val = ((List.finRange n).filter pred).argmin val :=
  foldl_argAux_skip (fun x y => val x < val y) pred (List.finRange n) none

private theorem argMinFin_map_equiv {β : Type*} [LinearOrder β] {V : Type*} [FinEnum V]
    {p : Fin (FinEnum.card V) → Bool} {q : V → Bool}
    {f : Fin (FinEnum.card V) → β} {g : V → β}
    (hp : ∀ i, p i = q ((@FinEnum.equiv V _).symm i))
    (hf : ∀ i, p i = true → f i = g ((@FinEnum.equiv V _).symm i)) :
    (argMinFin (FinEnum.card V) p f).map (@FinEnum.equiv V _).symm =
      ((FinEnum.toList V).filter q).argmin g := by
  rw [argMinFin_eq_argmin,
    List.argmin_congr_mem (g := g ∘ (@FinEnum.equiv V _).symm) _ _ (fun _ h => h)
      fun i hi => hf i (List.mem_filter.mp hi).2,
    List.argmin_map_equiv (@FinEnum.equiv V _).symm, FinEnum.toList, List.filter_map]
  exact congrArg (List.argmin g ∘ List.map _) (List.filter_congr fun i _ => hp i)

/-! ### Per-level subroutines -/

section Level

variable {β : Type*} [LinearOrder β] {n : ℕ}

/-- Result of selecting optimal parents. -/
structure SelectParentsResult (n : ℕ) where
  /-- True if every non-root node has at least one incoming edge, so a valid parent was found. -/
  feasible : Bool
  /-- The selected parents. -/
  parents : ParentTable n

/-- Select the cheapest outgoing candidate parent for every non-root vertex (`r` maps to `some r`),
check feasibility, and materialize the parent vector `f`. -/
@[expose] def selectParents (a : AdjTable n) (c : CostTable β n) (r : Fin n) :
    SelectParentsResult n :=
  let opts := Vector.ofFn fun v : Fin n =>
    if v = r then some r
    else argMinFin n (fun w => a[v.val][w.val] && w != v) (fun w => c[v.val][w.val])
  let feas := (List.finRange n).foldl (fun acc v => acc && opts[v.val].isSome) true
  let tbl := Vector.ofFn fun v : Fin n => opts[v.val].getD v
  { feasible := feas, parents := tbl }

/-- Fold state for cycle search. -/
private structure CycleSearchState (n : ℕ) where
  /-- Current node in the traversal. -/
  current : Fin n
  /-- True if the traversal has hit the starting node again. -/
  hit : Bool

/-- Test whether iterating `f` starting from `x` returns to `x` within `n` steps. -/
def hasCycleFrom (x : Fin n) (f : ParentTable n) : Bool :=
  let st := (List.range n).foldl
    (fun (st : CycleSearchState n) _ =>
      let nxt := f[st.current.val]
      { current := nxt, hit := st.hit || (nxt == x) : CycleSearchState n })
    ({ current := x, hit := false } : CycleSearchState n)
  st.hit

theorem hasCycleFrom_eq (x : Fin n) (f : ParentTable n) :
    hasCycleFrom x f =
      (List.range n).any fun k => (fun i : Fin n => f[i.val])^[k + 1] x == x := by
  have h : ∀ m, (List.range m).foldl
      (fun (st : CycleSearchState n) _ =>
        ⟨f[st.current.val], st.hit || (f[st.current.val] == x)⟩) ⟨x, false⟩ =
      ⟨(fun i : Fin n => f[i.val])^[m] x,
        (List.range m).any fun k => (fun i : Fin n => f[i.val])^[k + 1] x == x⟩ := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.range_succ, ih, Function.iterate_succ_apply']
  exact congrArg CycleSearchState.hit (h n)

/-- Find the first vertex `x ≠ r` lying on a cycle of `f`, if any. -/
@[expose] def findCycleTable (r : Fin n) (f : ParentTable n) : Option (Fin n) :=
  (List.finRange n).foldl
    (fun acc x =>
      match acc with
      | some x0 => some x0
      | none =>
        if x == r then none
        else if hasCycleFrom x f then some x else none)
    none

/-- Fold state for cycle masking. -/
private structure CycleMaskState (n : ℕ) where
  /-- Current node in the traversal. -/
  current : Fin n
  /-- Accumulator for the cycle mask. -/
  mask : Vector Bool n

/-- Materialize the cycle indicator vector `inCycle` of the orbit `cycleOf f x0`. -/
def cycleMask (f : ParentTable n) (x0 : Fin n) : Vector Bool n :=
  let init := Vector.ofFn fun _ : Fin n => false
  let st := (List.range n).foldl
    (fun (st : CycleMaskState n) _ =>
      let cur := st.current
      { current := f[cur.val], mask := st.mask.set cur.val true cur.isLt : CycleMaskState n })
    ({ current := x0, mask := init } : CycleMaskState n)
  st.mask

theorem getElem_cycleMask (f : ParentTable n) (x0 y : Fin n) :
    (cycleMask f x0)[y.val] = true ↔ ∃ k < n, (fun i : Fin n => f[i.val])^[k] x0 = y := by
  suffices ∀ m, let st := ((List.range m).foldl
      (fun (st : CycleMaskState n) _ =>
        ⟨f[st.current.val], st.mask.set st.current.val true st.current.isLt⟩)
      ⟨x0, Vector.ofFn fun _ => false⟩)
      st.current = (fun i : Fin n => f[i.val])^[m] x0 ∧
        ∀ j : Fin n, st.mask[j.val] = true ↔ ∃ k < m, (fun i : Fin n => f[i.val])^[k] x0 = j from
    (this n).2 y
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih.1,
      Function.iterate_succ_apply', Vector.getElem_set, Nat.lt_succ_iff_lt_or_eq]
    exact ⟨trivial, fun j => by
      split_ifs with hj <;> simp [ih.2 j, or_and_right, exists_or, Fin.ext_iff, hj]⟩

/-- Materialize `bestEntry` for every vertex `u : Fin n`. -/
@[expose] def bestEntryTable (a : AdjTable n) (c : CostTable β n) (inCycle : Vector Bool n) :
    Vector (Option (Fin n)) n :=
  Vector.ofFn fun u : Fin n =>
    argMinFin n (fun y => inCycle[y.val] && a[u.val][y.val]) (fun y => c[u.val][y.val])

section AddMonoidLevel

variable [AddCommMonoid β]

/-- Tabulate for every `x : Fin n` the sum `∑ y ∈ C.erase x, c y (f y)` when `x ∈ C`, without
using subtraction. -/
@[expose] def otherCycleCost (c : CostTable β n) (f : ParentTable n)
    (inCycle : Vector Bool n) : Vector β n :=
  Vector.ofFn fun x : Fin n =>
    if inCycle[x.val] then
      (List.finRange n).foldl
        (fun acc y => if inCycle[y.val] && y != x then acc + c[y.val][f[y.val].val] else acc)
        0
    else 0

omit [LinearOrder β] in
private theorem foldl_add_filter {α : Type*} (pred : α → Bool) (val : α → β) :
    ∀ (l : List α) (acc : β),
      l.foldl (fun a y => if pred y then a + val y else a) acc =
        acc + ((l.filter pred).map val).sum
  | [], acc => by simp
  | y :: l, acc => by
    cases h : pred y <;> simp [h, foldl_add_filter pred val l, add_assoc]

/-- Materialize `bestExit` for every vertex `w : Fin n`. -/
@[expose] def bestExitTable (a : AdjTable n) (c : CostTable β n)
    (inCycle : Vector Bool n) (other : Vector β n) : Vector (Option (Fin n)) n :=
  Vector.ofFn fun w : Fin n =>
    argMinFin n (fun x => inCycle[x.val] && a[x.val][w.val])
      (fun x => c[x.val][w.val] + other[x.val])

end AddMonoidLevel

/-- Materialize the contracted `n × n` adjacency table using `O(1)` table lookups per cell. -/
@[expose] def contractAdjTable (a : AdjTable n) (inCycle : Vector Bool n)
    (bestEntry bestExit : Vector (Option (Fin n)) n) (x0 r : Fin n) : AdjTable n :=
  Vector.ofFn fun u : Fin n => Vector.ofFn fun w : Fin n =>
    if inCycle[u.val] then
      if u == x0 then !(inCycle[w.val]) && (bestExit[w.val]).isSome
      else w == r
    else
      if inCycle[w.val] then (w == x0) && (bestEntry[u.val]).isSome
      else a[u.val][w.val]

@[simp]
theorem getElem_contractAdjTable (a : AdjTable n) (inCycle : Vector Bool n)
    (bestEntry bestExit : Vector (Option (Fin n)) n) (x0 r u w : Fin n) :
    (contractAdjTable a inCycle bestEntry bestExit x0 r)[u.val][w.val] =
      if inCycle[u.val] then
        if u == x0 then !(inCycle[w.val]) && (bestExit[w.val]).isSome
        else w == r
      else
        if inCycle[w.val] then (w == x0) && (bestEntry[u.val]).isSome
        else a[u.val][w.val] := by
  simp [contractAdjTable]

omit [LinearOrder β] in
/-- Materialize the contracted `n × n` cost table using `O(1)` table lookups per cell. -/
@[expose] def contractCostTable [AddCommMonoid β] (c : CostTable β n) (inCycle : Vector Bool n)
    (other : Vector β n) (bestEntry bestExit : Vector (Option (Fin n)) n) (x0 : Fin n) :
    CostTable β n :=
  Vector.ofFn fun u : Fin n => Vector.ofFn fun w : Fin n =>
    if inCycle[u.val] then
      if u == x0 then
        match bestExit[w.val] with
        | some x => c[x.val][w.val] + other[x.val]
        | none => c[u.val][w.val]
      else 0
    else
      if w == x0 then
        match bestEntry[u.val] with
        | some y => c[u.val][y.val]
        | none => c[u.val][w.val]
      else c[u.val][w.val]

omit [LinearOrder β] in
@[simp]
theorem getElem_contractCostTable [AddCommMonoid β] (c : CostTable β n)
    (inCycle : Vector Bool n) (other : Vector β n)
    (bestEntry bestExit : Vector (Option (Fin n)) n) (x0 u w : Fin n) :
    (contractCostTable c inCycle other bestEntry bestExit x0)[u.val][w.val] =
      if inCycle[u.val] then
        if u == x0 then
          match bestExit[w.val] with
          | some x => c[x.val][w.val] + other[x.val]
          | none => c[u.val][w.val]
        else 0
      else
        if w == x0 then
          match bestEntry[u.val] with
          | some y => c[u.val][y.val]
          | none => c[u.val][w.val]
        else c[u.val][w.val] := by
  simp [contractCostTable]

/-- Expand a contracted parent vector `q` using the precomputed level tables. -/
@[expose] def expandParentTable (f : ParentTable n) (inCycle : Vector Bool n)
    (bestEntry bestExit : Vector (Option (Fin n)) n) (x0 : Fin n) (q : ParentTable n) :
    ParentTable n :=
  Vector.ofFn fun v : Fin n =>
    if inCycle[v.val] then
      match bestExit[(q[x0.val]).val] with
      | some x => if v == x then q[x0.val] else f[v.val]
      | none => f[v.val]
    else if q[v.val] == x0 then (bestEntry[v.val]).getD v
    else q[v.val]

@[simp]
theorem getElem_expandParentTable (f : ParentTable n) (inCycle : Vector Bool n)
    (bestEntry bestExit : Vector (Option (Fin n)) n) (x0 : Fin n) (q : ParentTable n)
    (v : Fin n) :
    (expandParentTable f inCycle bestEntry bestExit x0 q)[v.val] =
      if inCycle[v.val] then
        match bestExit[(q[x0.val]).val] with
        | some x => if v == x then q[x0.val] else f[v.val]
        | none => f[v.val]
      else if q[v.val] == x0 then (bestEntry[v.val]).getD v
      else q[v.val] := by
  simp [expandParentTable]

end Level

/-! ### Full contraction solver -/

section Main

variable {β : Type*} [LinearOrder β] [AddCommMonoid β]

/-- Materialized-table Chu–Liu/Edmonds recursion with fuel `fuel` on `Fin n`. -/
@[expose] def edmondsTableAux {n : ℕ} (r : Fin n) :
    ℕ → AdjTable n → CostTable β n → Option (ParentTable n)
  | 0, _, _ => none
  | fuel + 1, a, c =>
    let sel := selectParents a c r
    if sel.feasible then
      match findCycleTable r sel.parents with
      | none => some sel.parents
      | some x0 =>
        let inCycle := cycleMask sel.parents x0
        let other := otherCycleCost c sel.parents inCycle
        let bEntry := bestEntryTable a c inCycle
        let bExit := bestExitTable a c inCycle other
        let a' := contractAdjTable a inCycle bEntry bExit x0 r
        let c' := contractCostTable c inCycle other bEntry bExit x0
        (edmondsTableAux r fuel a' c').map
          (expandParentTable sel.parents inCycle bEntry bExit x0)
    else none

/-! ### Equivalence with `edmondsAux` -/

section Transfer

omit [AddCommMonoid β] in
private theorem selectParents_spec {V : Type*} [FinEnum V]
    (a : AdjTable (FinEnum.card V)) (c : CostTable β (FinEnum.card V))
    (aV : V → V → Bool) (cV : V → V → β) (rV : V)
    (ha : ∀ u w, a[u.val][w.val] =
      aV ((@FinEnum.equiv V _).symm u) ((@FinEnum.equiv V _).symm w))
    (hc : ∀ u w, c[u.val][w.val] =
      cV ((@FinEnum.equiv V _).symm u) ((@FinEnum.equiv V _).symm w)) :
    let sel := selectParents a c (@FinEnum.equiv V _ rV)
    (sel.feasible = true ↔ ∀ v : V, v ≠ rV → candidates aV v ≠ []) ∧
      ∀ i : Fin (FinEnum.card V),
        (@FinEnum.equiv V _).symm (sel.parents[i.val]) =
          cheapestParent aV cV rV ((@FinEnum.equiv V _).symm i) := by
  let e : V ≃ Fin (FinEnum.card V) := @FinEnum.equiv V _
  let optFn (v : Fin (FinEnum.card V)) :=
    if v = e rV then some (e rV)
    else argMinFin _ (fun w => a[v.val][w.val] && w != v) (fun w => c[v.val][w.val])
  have hopt (v : Fin (FinEnum.card V)) : (optFn v).map e.symm =
      if e.symm v = rV then some rV else (candidates aV (e.symm v)).argmin (cV (e.symm v)) := by
    by_cases hv : v = e rV
    · simp [optFn, hv, e]
    · simp only [optFn, hv, ↓reduceIte, show e.symm v ≠ rV from mt e.symm_apply_eq.mp hv]
      exact argMinFin_map_equiv
        (fun w => Bool.eq_iff_iff.mpr (by simp [e, ha, e.symm.injective.eq_iff]))
        (fun w _ => hc v w)
  have hfold (p : Fin (FinEnum.card V) → Bool) (l : List _) (b : Bool) :
      l.foldl (fun acc v => acc && p v) b = (b && l.all p) := by
    induction l generalizing b <;> simp [*, Bool.and_assoc]
  have hsome (v : Fin (FinEnum.card V)) :
      (optFn v).isSome = true ↔ e.symm v = rV ∨ candidates aV (e.symm v) ≠ [] := by
    rw [← Option.isSome_map (f := e.symm), hopt v]
    split_ifs with hvr <;> simp [hvr, Option.isSome_iff_ne_none, List.argmin_eq_none]
  refine ⟨?_, fun i => ?_⟩
  · simp only [selectParents, Vector.getElem_ofFn, hfold, Bool.true_and, List.all_eq_true]
    exact ⟨fun h v hv => by simpa [e, hv] using (hsome (e v)).mp (h (e v) (List.mem_finRange _)),
      fun h v _ => (hsome v).mpr ((em _).imp_right (h _))⟩
  · simp only [selectParents, Vector.getElem_ofFn, cheapestParent]
    rw [show e.symm ((optFn i).getD i) = ((optFn i).map e.symm).getD (e.symm i) by
      cases optFn i <;> rfl, hopt i]
    by_cases hir : e.symm i = rV <;> simp [e, hir]

private theorem findCycleTable_spec {V : Type*} [FinEnum V] (f : ParentTable (FinEnum.card V))
    (fV : V → V)
    (hf : ∀ i : Fin (FinEnum.card V),
      (@FinEnum.equiv V _).symm f[i.val] = fV ((@FinEnum.equiv V _).symm i))
    (rV : V) :
    (findCycleTable (@FinEnum.equiv V _ rV) f).map (@FinEnum.equiv V _).symm =
      findCycle rV fV := by
  let e : V ≃ Fin (FinEnum.card V) := @FinEnum.equiv V _
  have hfold (p : Fin (FinEnum.card V) → Bool) (l : List _) (acc : Option (Fin (FinEnum.card V))) :
      l.foldl (fun a x => a.or (if p x then some x else none)) acc = acc.or (l.find? p) := by
    induction l generalizing acc with
    | nil => cases acc <;> rfl
    | cons x _ ih => cases acc <;> cases h : p x <;> simp [h, ih]
  rw [show findCycleTable (e rV) f =
      (List.finRange _).find? fun x => x != e rV && hasCycleFrom x f from
    (congrArg (fun g => (List.finRange _).foldl g none)
      (funext fun a => funext fun x => by cases a <;> by_cases h : x = e rV <;> simp [h])).trans
      (hfold _ _ none),
    findCycle, FinEnum.toList, List.find?_map]
  refine congrArg (Option.map e.symm) (congrArg (List.find? · _) (funext fun x =>
    Bool.eq_iff_iff.mpr ?_))
  simp only [hasCycleFrom_eq, Function.comp_apply, Bool.and_eq_true, bne_iff_ne,
    List.any_eq_true, beq_iff_eq]
  exact and_congr (by simp [e, e.symm_apply_eq]) <| exists_congr fun k =>
    and_congr_right fun _ => by
      rw [← Function.Semiconj.iterate_right hf (k + 1) x, e.symm.injective.eq_iff]

private theorem cycleMask_spec {V : Type*} [FinEnum V] (f : ParentTable (FinEnum.card V))
    (fV : V → V)
    (hf : ∀ i, (@FinEnum.equiv V _).symm f[i.val] = fV ((@FinEnum.equiv V _).symm i))
    (x0 y : Fin (FinEnum.card V)) :
    (cycleMask f x0)[y.val] = true ↔
      (@FinEnum.equiv V _).symm y ∈ cycleOf fV ((@FinEnum.equiv V _).symm x0) := by
  rw [getElem_cycleMask, mem_cycleOf]
  exact exists_congr fun k => and_congr_right fun _ => by
    rw [← Function.Semiconj.iterate_right hf k x0, (@FinEnum.equiv V _).symm.injective.eq_iff]

omit [LinearOrder β] in
private theorem otherCycleCost_spec {V : Type*} [FinEnum V]
    (c : CostTable β (FinEnum.card V)) (f : ParentTable (FinEnum.card V))
    (inCycle : Vector Bool (FinEnum.card V))
    (cV : V → V → β) (fV : V → V) (C : Finset V)
    (hc : ∀ u w, c[u.val][w.val] =
      cV ((@FinEnum.equiv V _).symm u) ((@FinEnum.equiv V _).symm w))
    (hf : ∀ i, (@FinEnum.equiv V _).symm f[i.val] = fV ((@FinEnum.equiv V _).symm i))
    (hmask : ∀ y, inCycle[y.val] = true ↔ (@FinEnum.equiv V _).symm y ∈ C)
    {x : Fin (FinEnum.card V)} (hx : inCycle[x.val] = true) :
    (otherCycleCost c f inCycle)[x.val] =
      ∑ y ∈ C.erase ((@FinEnum.equiv V _).symm x), cV y (fV y) := by
  let e : V ≃ Fin (FinEnum.card V) := @FinEnum.equiv V _
  rw [show (otherCycleCost c f inCycle)[x.val] =
      ((((List.finRange _).filter fun y => inCycle[y.val] && y != x).map e.symm).map
        fun y => cV y (fV y)).sum by
    simp only [otherCycleCost, Vector.getElem_ofFn, hx, ↓reduceIte, foldl_add_filter, zero_add,
      List.map_map, Function.comp_def]
    exact congrArg List.sum (List.map_congr_left fun y _ => by rw [hc, hf])]
  exact (((List.nodup_finRange _).filter _).map e.symm.injective).sum_map_eq_sum_of_mem_iff
    fun y => by simp [e, hmask, Finset.mem_erase, e.symm_apply_eq, e.eq_symm_apply, and_comm]

omit [AddCommMonoid β] in
private theorem bestEntryTable_spec {V : Type*} [FinEnum V]
    (a : AdjTable (FinEnum.card V)) (c : CostTable β (FinEnum.card V))
    (inCycle : Vector Bool (FinEnum.card V))
    (aV : V → V → Bool) (cV : V → V → β) (C : Finset V)
    (ha : ∀ u w, a[u.val][w.val] =
      aV ((@FinEnum.equiv V _).symm u) ((@FinEnum.equiv V _).symm w))
    (hc : ∀ u w, c[u.val][w.val] =
      cV ((@FinEnum.equiv V _).symm u) ((@FinEnum.equiv V _).symm w))
    (hmask : ∀ y, inCycle[y.val] = true ↔ (@FinEnum.equiv V _).symm y ∈ C)
    (u : Fin (FinEnum.card V)) :
    (bestEntryTable a c inCycle)[u.val].map (@FinEnum.equiv V _).symm =
      bestEntry aV cV C ((@FinEnum.equiv V _).symm u) := by
  rw [bestEntryTable, Vector.getElem_ofFn, bestEntry]
  exact argMinFin_map_equiv (fun y => Bool.eq_iff_iff.mpr (by simp [hmask, ha])) (fun y _ => hc u y)

private theorem bestExitTable_spec {V : Type*} [FinEnum V]
    (a : AdjTable (FinEnum.card V)) (c : CostTable β (FinEnum.card V))
    (inCycle : Vector Bool (FinEnum.card V)) (other : Vector β (FinEnum.card V))
    (aV : V → V → Bool) (cV : V → V → β) (fV : V → V) (C : Finset V)
    (ha : ∀ u w, a[u.val][w.val] =
      aV ((@FinEnum.equiv V _).symm u) ((@FinEnum.equiv V _).symm w))
    (hc : ∀ u w, c[u.val][w.val] =
      cV ((@FinEnum.equiv V _).symm u) ((@FinEnum.equiv V _).symm w))
    (hmask : ∀ y, inCycle[y.val] = true ↔ (@FinEnum.equiv V _).symm y ∈ C)
    (hother : ∀ {x}, inCycle[x.val] = true →
      other[x.val] = ∑ y ∈ C.erase ((@FinEnum.equiv V _).symm x), cV y (fV y))
    (w : Fin (FinEnum.card V)) :
    (bestExitTable a c inCycle other)[w.val].map (@FinEnum.equiv V _).symm =
      bestExit aV cV fV C ((@FinEnum.equiv V _).symm w) := by
  rw [bestExitTable, Vector.getElem_ofFn, bestExit]
  exact argMinFin_map_equiv (fun x => Bool.eq_iff_iff.mpr (by simp [hmask, ha]))
    fun x hx => by rw [hc x w, hother (Bool.and_eq_true _ _ |>.mp hx).1]; rfl

private theorem contractAdjTable_spec {V : Type*} [FinEnum V]
    (a : AdjTable (FinEnum.card V)) (inCycle : Vector Bool (FinEnum.card V))
    (bEntry bExit : Vector (Option (Fin (FinEnum.card V))) (FinEnum.card V))
    (x0 : Fin (FinEnum.card V)) (aV : V → V → Bool) (cV : V → V → β) (fV : V → V)
    (C : Finset V) (rV : V)
    (ha : ∀ u w, a[u.val][w.val] =
      aV ((@FinEnum.equiv V _).symm u) ((@FinEnum.equiv V _).symm w))
    (hmask : ∀ y, inCycle[y.val] = true ↔ (@FinEnum.equiv V _).symm y ∈ C)
    (hbEntry : ∀ u, bEntry[u.val].map (@FinEnum.equiv V _).symm =
      bestEntry aV cV C ((@FinEnum.equiv V _).symm u))
    (hbExit : ∀ w, bExit[w.val].map (@FinEnum.equiv V _).symm =
      bestExit aV cV fV C ((@FinEnum.equiv V _).symm w))
    (u w : Fin (FinEnum.card V)) :
    (contractAdjTable a inCycle bEntry bExit x0 (@FinEnum.equiv V _ rV))[u.val][w.val] =
      contractAdj aV C ((@FinEnum.equiv V _).symm x0) rV
        ((@FinEnum.equiv V _).symm u) ((@FinEnum.equiv V _).symm w) := by
  let e := @FinEnum.equiv V _
  rw [getElem_contractAdjTable, contractAdj]
  refine Bool.eq_iff_iff.mpr ?_
  by_cases hu : inCycle[u.val] = true
  · simp only [hu, (hmask u).mp hu, ↓reduceIte]
    by_cases hux : u = x0
    · rw [← Option.isSome_map (f := e.symm), hbExit w, bestExit, List.isSome_argmin_filter]
      simp [hux, ← hmask]
    · simp [e, hux, e.symm.injective.eq_iff, e.symm_apply_eq]
  · simp only [hu, (hmask u).not.mp hu, Bool.false_eq_true, ↓reduceIte]
    by_cases hw : inCycle[w.val] = true
    · rw [← Option.isSome_map (f := e.symm), hbEntry u, bestEntry, List.isSome_argmin_filter]
      simp [e, hw, ← hmask, e.symm.injective.eq_iff]
    · simp [hw, ← hmask, ha]

private theorem contractCostTable_spec {V : Type*} [FinEnum V]
    (c : CostTable β (FinEnum.card V)) (inCycle : Vector Bool (FinEnum.card V))
    (other : Vector β (FinEnum.card V))
    (bEntry bExit : Vector (Option (Fin (FinEnum.card V))) (FinEnum.card V))
    (x0 : Fin (FinEnum.card V))
    (aV : V → V → Bool) (cV : V → V → β) (fV : V → V) (C : Finset V)
    (hc : ∀ u w, c[u.val][w.val] =
      cV ((@FinEnum.equiv V _).symm u) ((@FinEnum.equiv V _).symm w))
    (hmask : ∀ y, inCycle[y.val] = true ↔ (@FinEnum.equiv V _).symm y ∈ C)
    (hother : ∀ {x}, inCycle[x.val] = true →
      other[x.val] = ∑ y ∈ C.erase ((@FinEnum.equiv V _).symm x), cV y (fV y))
    (hbEntry : ∀ u : Fin (FinEnum.card V), bEntry[u.val].map (@FinEnum.equiv V _).symm =
      bestEntry aV cV C ((@FinEnum.equiv V _).symm u))
    (hbExit : ∀ w : Fin (FinEnum.card V), bExit[w.val].map (@FinEnum.equiv V _).symm =
      bestExit aV cV fV C ((@FinEnum.equiv V _).symm w))
    (u w : Fin (FinEnum.card V)) :
    (contractCostTable c inCycle other bEntry bExit x0)[u.val][w.val] =
      contractCost aV cV fV C ((@FinEnum.equiv V _).symm x0)
        ((@FinEnum.equiv V _).symm u) ((@FinEnum.equiv V _).symm w) := by
  rw [getElem_contractCostTable, contractCost]
  by_cases hu : inCycle[u.val] = true
  · by_cases hux : u = x0
    · subst hux
      rw [← hbExit w]
      cases hbx : bExit[w.val] with
      | none => simp [hu, ← hmask, hc]
      | some xs =>
        have hmem := List.argmin_mem (by simpa [hbx, bestExit] using (hbExit w).symm)
        simp [hu, ← hmask, hc, exitCost, hother <| (hmask xs).mpr
          (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hmem).2).1)]
    · simp [hu, hux, ← hmask, (@FinEnum.equiv V _).symm.injective.eq_iff]
  · by_cases hwx : w = x0
    · subst hwx
      rw [← hbEntry u]
      cases bEntry[u.val] <;> simp [hu, ← hmask, hc]
    · simp [hu, hwx, ← hmask, (@FinEnum.equiv V _).symm.injective.eq_iff, hc]

private theorem expandParentTable_spec {V : Type*} [FinEnum V]
    (f : ParentTable (FinEnum.card V)) (inCycle : Vector Bool (FinEnum.card V))
    (bEntry bExit : Vector (Option (Fin (FinEnum.card V))) (FinEnum.card V))
    (x0 : Fin (FinEnum.card V)) (q : ParentTable (FinEnum.card V))
    (aV : V → V → Bool) (cV : V → V → β) (fV : V → V) (C : Finset V) (qV : V → V)
    (hf : ∀ i, (@FinEnum.equiv V _).symm f[i.val] = fV ((@FinEnum.equiv V _).symm i))
    (hq : ∀ i, (@FinEnum.equiv V _).symm q[i.val] = qV ((@FinEnum.equiv V _).symm i))
    (hmask : ∀ y, inCycle[y.val] = true ↔ (@FinEnum.equiv V _).symm y ∈ C)
    (hbEntry : ∀ u : Fin (FinEnum.card V), bEntry[u.val].map (@FinEnum.equiv V _).symm =
      bestEntry aV cV C ((@FinEnum.equiv V _).symm u))
    (hbExit : ∀ w : Fin (FinEnum.card V), bExit[w.val].map (@FinEnum.equiv V _).symm =
      bestExit aV cV fV C ((@FinEnum.equiv V _).symm w))
    (v : V) :
    (@FinEnum.equiv V _).symm
        ((expandParentTable f inCycle bEntry bExit x0 q)[(@FinEnum.equiv V _ v).val]) =
      expandParent aV cV fV C ((@FinEnum.equiv V _).symm x0) qV v := by
  obtain ⟨v, rfl⟩ := (@FinEnum.equiv V _).symm.surjective v
  simp only [Equiv.apply_symm_apply]
  rw [getElem_expandParentTable, expandParent]
  by_cases hvC : inCycle[v.val] = true
  · simp only [hvC, (hmask v).mp hvC, ↓reduceIte]
    rw [← hq x0, ← hbExit q[x0.val]]
    cases bExit[q[x0.val].val] with
    | none => exact hf v
    | some xs => by_cases hvxs : v = xs <;>
        simp [hvxs, (@FinEnum.equiv V _).symm.injective.eq_iff, hq x0, hf v]
  · by_cases hqeq : q[v.val] = x0
    · rw [← hbEntry v]
      cases bEntry[v.val] <;> simp [hvC, ← hmask, hqeq, ← hq v]
    · simp [hvC, ← hmask, hqeq, ← hq v, (@FinEnum.equiv V _).symm.injective.eq_iff]

/-- **Exact equivalence with `ChuLiuEdmonds.edmondsAux`**: at every recursion depth `fuel`, the
materialized table solver `edmondsTableAux` computes the exact same parent map (up to
`FinEnum.equiv`) as `ChuLiuEdmonds.edmondsAux`. -/
theorem edmondsTableAux_eq_edmondsAux {V : Type*} [FinEnum V] :
    ∀ (fuel : ℕ) (a : AdjTable (FinEnum.card V)) (c : CostTable β (FinEnum.card V))
      (aV : V → V → Bool) (cV : V → V → β) (rV : V),
      (∀ u w, a[u.val][w.val] =
        aV ((@FinEnum.equiv V _).symm u) ((@FinEnum.equiv V _).symm w)) →
      (∀ u w, c[u.val][w.val] =
        cV ((@FinEnum.equiv V _).symm u) ((@FinEnum.equiv V _).symm w)) →
      (edmondsTableAux (@FinEnum.equiv V _ rV) fuel a c).map
        (fun p v => (@FinEnum.equiv V _).symm p[((@FinEnum.equiv V _) v).val]) =
        edmondsAux rV fuel aV cV
  | 0, _, _, _, _, _, _, _ => rfl
  | fuel + 1, a, c, aV, cV, rV, ha, hc => by
    obtain ⟨hfeas, hf⟩ := selectParents_spec a c aV cV rV ha hc
    set sel := selectParents a c (@FinEnum.equiv V _ rV) with hsel
    set fV := cheapestParent aV cV rV
    dsimp only [edmondsTableAux]
    rw [edmondsAux]
    by_cases hcond : sel.feasible = true
    swap
    · simp [← hsel, hcond, mt hfeas.mpr hcond]
    simp only [← hsel, hcond, ↓reduceIte]
    rw [ite_eq_left_iff.mpr fun h => absurd (hfeas.mp hcond) h,
      ← findCycleTable_spec sel.parents fV hf rV]
    cases findCycleTable (@FinEnum.equiv V _ rV) sel.parents with
    | none => exact congrArg some (funext fun v => by simpa using hf (@FinEnum.equiv V _ v))
    | some x0 =>
      simp only [Option.map_some]
      have hmask := cycleMask_spec sel.parents fV hf x0
      have hother {x : Fin (FinEnum.card V)} (hx : (cycleMask sel.parents x0)[x.val] = true) :=
        otherCycleCost_spec c sel.parents _ cV fV _ hc hf hmask hx
      have hbEntry := bestEntryTable_spec a c _ aV cV _ ha hc hmask
      have hbExit := bestExitTable_spec a c _ _ aV cV fV _ ha hc hmask hother
      rw [← edmondsTableAux_eq_edmondsAux fuel _ _ _ _ rV
        (contractAdjTable_spec a _ _ _ x0 aV cV fV _ rV ha hmask hbEntry hbExit)
        (contractCostTable_spec c _ _ _ _ x0 aV cV fV _ hc hmask hother hbEntry hbExit),
        Option.map_map, Option.map_map]
      exact congrArg (Option.map · _) (funext fun q => funext fun v =>
        expandParentTable_spec sel.parents _ _ _ x0 q aV cV fV _ _ hf
          (fun _ => by simp) hmask hbEntry hbExit v)

end Transfer

/-! ### Top-level materialized solvers for `[FinEnum V]` -/

/-- Materialized-table Chu–Liu/Edmonds algorithm for spanning in-arborescences rooted at `r`,
transporting `G` and `c` onto flat `Fin (FinEnum.card V)` tables via `FinEnum.equiv`. -/
@[expose] def edmondsTable {V : Type*} [FinEnum V] (G : Digraph V) [DecidableRel G.Adj]
    (c : V → V → β) (r : V) : Option (V → V) :=
  let e : V ≃ Fin (FinEnum.card V) := @FinEnum.equiv V _
  let a := initAdjTable (FinEnum.card V) fun u w => decide (G.Adj (e.symm u) (e.symm w))
  let ct := initCostTable (FinEnum.card V) fun u w => c (e.symm u) (e.symm w)
  (edmondsTableAux (e r) (FinEnum.card V) a ct).map fun p v => e.symm p[(e v).val]

/-- **Equivalence with `ChuLiuEdmonds.edmonds`:** `edmondsTable` returns the exact same parent
map as `edmonds`. -/
theorem edmondsTable_eq_edmonds {V : Type*} [FinEnum V] (G : Digraph V) [DecidableRel G.Adj]
    (c : V → V → β) (r : V) : edmondsTable G c r = edmonds G c r :=
  edmondsTableAux_eq_edmondsAux (FinEnum.card V) _ _
    (fun u w => decide (G.Adj u w)) c r
    (fun u w => getElem_initAdjTable _ _ u w) (fun u w => getElem_initCostTable _ _ u w)

/-- Materialized-table correctness for spanning in-arborescences, transferred from
`edmonds_spec`. -/
theorem edmondsTable_spec [IsOrderedAddMonoid β] {V : Type*} [FinEnum V]
    {G : Digraph V} [DecidableRel G.Adj] {c : V → V → β} {r : V} :
    (∀ p, edmondsTable G c r = some p →
      IsInArborescenceParent G.Adj r p ∧
        ∀ t, IsInArborescenceParent G.Adj r t → parentCost c r p ≤ parentCost c r t) ∧
    (edmondsTable G c r = none → ∀ t, ¬ IsInArborescenceParent G.Adj r t) :=
  edmondsTable_eq_edmonds G c r ▸ edmonds_spec

/-- Materialized-table optimality over `Digraph.IsInArborescence`, transferred from
`edmonds_optimal`. -/
theorem edmondsTable_optimal [IsOrderedAddMonoid β] {V : Type*} [FinEnum V]
    {G : Digraph V} [DecidableRel G.Adj] {c : V → V → β} {r : V}
    {p : V → V} (hp : edmondsTable G c r = some p) :
    (Digraph.parentDigraph r p).IsInArborescence r ∧ Digraph.parentDigraph r p ≤ G ∧
      ∀ (T : Digraph V) [DecidableRel T.Adj], T.IsInArborescence r → T ≤ G →
        arcCost (Digraph.parentDigraph r p) c ≤ arcCost T c :=
  edmonds_optimal (edmondsTable_eq_edmonds G c r ▸ hp)

/-- Materialized-table Chu–Liu/Edmonds algorithm for out-arborescences (arcs directed away from
`r`). -/
@[expose] def edmondsOutTable {V : Type*} [FinEnum V] (G : Digraph V) [DecidableRel G.Adj]
    (c : V → V → β) (r : V) : Option (V → V) :=
  let e : V ≃ Fin (FinEnum.card V) := @FinEnum.equiv V _
  let a := initAdjTable (FinEnum.card V) fun u w => decide (G.Adj (e.symm w) (e.symm u))
  let ct := initCostTable (FinEnum.card V) fun u w => c (e.symm w) (e.symm u)
  (edmondsTableAux (e r) (FinEnum.card V) a ct).map fun p v => e.symm p[(e v).val]

/-- `edmondsOutTable` computes the exact same parent map as `edmondsOut`. -/
theorem edmondsOutTable_eq_edmondsOut {V : Type*} [FinEnum V] (G : Digraph V)
    [DecidableRel G.Adj] (c : V → V → β) (r : V) :
    edmondsOutTable G c r = edmondsOut G c r :=
  edmondsTableAux_eq_edmondsAux (FinEnum.card V) _ _
    (fun u w => decide (G.Adj w u)) (fun u w => c w u) r
    (fun u w => getElem_initAdjTable _ _ u w) (fun u w => getElem_initCostTable _ _ u w)

/-- Materialized-table correctness for out-arborescences, transferred from `edmondsOut_spec`. -/
theorem edmondsOutTable_spec [IsOrderedAddMonoid β] {V : Type*} [FinEnum V]
    {G : Digraph V} [DecidableRel G.Adj] {c : V → V → β} {r : V} :
    (∀ p, edmondsOutTable G c r = some p →
      IsInArborescenceParent (fun u w => G.Adj w u) r p ∧
        ∀ t, IsInArborescenceParent (fun u w => G.Adj w u) r t →
          parentCost (fun u w => c w u) r p ≤ parentCost (fun u w => c w u) r t) ∧
    (edmondsOutTable G c r = none →
      ∀ t, ¬ IsInArborescenceParent (fun u w => G.Adj w u) r t) :=
  edmondsOutTable_eq_edmondsOut G c r ▸ edmondsOut_spec

end Main

end Cslib.Algorithms.Lean.Arborescence
