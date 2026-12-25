/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevConsumer
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPureBuilder
import CslibFrontier.Computability.Circuit.Boolean.CompareSwapCode
import CslibFrontier.Computability.Circuit.Encoding.EntryLookup

/-!
# Leaves of a traced sorter in a circuit DAG

`DagState.buildSortTraceAux` appends a traced bitonic sorter of depth `d` on `2 ^ d` records of `r`
wires to a circuit DAG. A sorter of depth one is a comparator on its two records. From depth two on,
each sort root is a chain over the paired sort roots of depth `d - 1`, so following the earlier
parts of three compositions down to a parallel node (`Dag.sortTraceChildren`) splits it into its two
half-sorters, and the comparators at the `2 ^ (d - 1)` leaves of this tree sit side by side in the
flattened code.

`Dag.countSortLeaves` descends this tree to count the leaves that start before a cut, where
subtrees are measured in gates or in argument slots. This file shows that at both sort roots of
depth `d ≥ 1` each count is monotone, grows by at most one per position, is positive at every
positive cut and reaches `2 ^ (d - 1)` at the whole root. Every input wire below `2 ^ d * r` that a
gate or an argument slot reads lies in the two records of the leaf that the count names, and every
wire of those two records is read by an argument slot of that leaf.

## Main definitions

* `Dag.compChild?`, `Dag.parallelChildren?`, `Dag.sortTraceChildren`: the child of a composition,
  the two children of a parallel node, and the two half-sorters of a sort root.
* `Dag.countSortLeaves`, `Dag.findLeafForGate`, `Dag.findLeafForArg`: the number of leaves that
  start before a cut, measured in gates or in argument slots.
* `Dag.LeafCountSpec`, `Dag.SortLeafSpec`: the properties of the leaf counts at a sort root.

## Main results

* `Dag.buildSortTraceAux_sortTraceChildren`: the sort roots of depth `d + 2` have the sort roots of
  depth `d + 1` as their half-sorters.
* `Dag.buildSortTraceAux_sortLeafSpec`: both sort roots of depth `d ≥ 1`, built from two
  comparator nodes that are marked in `Dag.allGates`, read some wire and read every input wire
  below `r + r`, satisfy `Dag.SortLeafSpec` and are marked in `Dag.allGates`.
* `Dag.buildSortTrace_sortLeafSpec`: the root of `DagState.buildSortTrace` of depth `d ≥ 1`
  satisfies `Dag.SortLeafSpec`.
* `Dag.SortLeafSpec.of_isPrefix`: appending nodes to a `Dag` whose children precede their parents
  keeps `Dag.SortLeafSpec`.
* `Dag.compChild?_of_isPrefix`: appending nodes keeps the child of a composition.
-/

public section

namespace Cslib.Circuits.Boolean.Dag

open Circuit WireExpr
open BitonicSort (arity arity_eq_two_pow mergeTraceSize sortTraceSize)
open scoped DagState

/-! ### The half-sorters of a sort root -/

section Children

variable {W S F : Type*}

/-- The child `pick (d, c)` of a composition `comp n d c`, or `none` at any other node. -/
@[expose] def compChild? (D : Dag W S F) (pick : ℕ × ℕ → ℕ) (i : ℕ) : Option ℕ :=
  match D.nodes[i]? with
  | some (.comp _ d c) => some (pick (d, c))
  | _ => none

/-- Both parts of a parallel node, or `none` at any other node. -/
@[expose] def parallelChildren? (D : Dag W S F) (i : ℕ) : Option (ℕ × ℕ) :=
  match D.nodes[i]? with
  | some (.parallel _ _ l r) => some (l, r)
  | _ => none

/-- The two half-sorters of a sort root: the parts of the parallel node reached by following the
earlier parts of three compositions. -/
@[expose] def sortTraceChildren (D : Dag W S F) (node : ℕ) : Option (ℕ × ℕ) := do
  let inner ← compChild? D Prod.snd node
  let hs ← compChild? D Prod.snd inner
  let par ← compChild? D Prod.snd hs
  parallelChildren? D par

/-- The two half-sorters of a sort root are the parts of a parallel node reached by following the
earlier parts of three compositions. -/
theorem sortTraceChildren_path {D : Dag W S F} {node l r : ℕ}
    (h : sortTraceChildren D node = some (l, r)) :
    ∃ i j k, compChild? D Prod.snd node = some i ∧ compChild? D Prod.snd i = some j ∧
      compChild? D Prod.snd j = some k ∧ ∃ n m, D.nodes[k]? = some (.parallel n m l r) := by
  obtain ⟨i, hi, hj⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨k, hk, hpar⟩ := Option.bind_eq_some_iff.mp hk
  refine ⟨i, j, k, hi, hj, hk, ?_⟩
  unfold parallelChildren? at hpar
  grind only

/-- The number of leaves of depth `d` under `node` that start before `cut`, in the tree given by
`children`, where each subtree is measured by `weight`. A leaf starts before `cut` when `cut` is
positive, and from depth two on the count descends into the subtree that contains `cut`.

The recurrence is total, but its value is a leaf count only on a full tree: every node it visits at
depth two or more has two children, every subtree has positive weight, and the weight of a node
leaves room for both children. Otherwise it can credit missing leaves: at depth three, a root with
two childless children of weight one gets count `2` at cut `2`. `Dag.buildSortTraceAux_sortLeafSpec`
proves the count laws at the sort roots of `DagState.buildSortTraceAux`. -/
@[expose] def countSortLeaves (children : ℕ → Option (ℕ × ℕ)) (weight : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, _, cut => if cut = 0 then 0 else 1
  | d + 2, node, cut =>
    match children node with
    | none => 0
    | some (l, r) =>
      if cut ≤ weight l then countSortLeaves children weight (d + 1) l cut
      else if cut ≤ weight l + weight r then
        2 ^ d + countSortLeaves children weight (d + 1) r (cut - weight l)
      else 2 ^ (d + 1)

/-- The number of leaves of the sorter of depth `d` at `node` that start before gate `cut`, in the
sense of `Dag.countSortLeaves`: a leaf count only on a full sorter tree. -/
abbrev findLeafForGate (D : Dag W S F) (K : DagCache) (d node cut : ℕ) : ℕ :=
  countSortLeaves (sortTraceChildren D) K.size d node cut

/-- The number of leaves of the sorter of depth `d` at `node` that start before argument slot
`cut`, in the sense of `Dag.countSortLeaves`: a leaf count only on a full sorter tree. -/
abbrev findLeafForArg (D : Dag W S F) (K : DagCache) (d node cut : ℕ) : ℕ :=
  countSortLeaves (sortTraceChildren D) K.arity d node cut

/-- A leaf count `count` of depth `d` over a node of weight `width`: the weight is positive, every
positive cut has a leaf, the whole node holds the `2 ^ (d - 1)` leaves, and the count is monotone
and grows by at most the growth of the cut. -/
structure LeafCountSpec (d width : ℕ) (count : ℕ → ℕ) : Prop where
  /-- The node has positive weight. -/
  weight_pos : 1 ≤ width
  /-- Some leaf starts before every positive cut. -/
  pos : ∀ j, 1 ≤ j → 1 ≤ count j
  /-- The whole node holds all `2 ^ (d - 1)` leaves. -/
  full : count width = 2 ^ (d - 1)
  /-- The count is monotone and grows by at most the growth of the cut. -/
  lip : ∀ a b, a ≤ b → count b - count a ≤ b - a ∧ count a ≤ count b

variable [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]

/-- The leaves of a sort root `node` of depth `d` on records of `r` wires, measured by the cache
`K`. Leaf `q` reads the records `2 * q` and `2 * q + 1`, that is, the input wires in
`[2 * q * r, (2 * q + 2) * r)`. -/
structure SortLeafSpec (D : Dag W S F) (K : DagCache) (r d node : ℕ) : Prop where
  /-- The gate count is a leaf count. -/
  gates : LeafCountSpec d (K.size node) (findLeafForGate D K d node)
  /-- The argument count is a leaf count. -/
  args : LeafCountSpec d (K.arity node) (findLeafForArg D K d node)
  /-- Every input wire that gate `g` reads lies in the records of the leaf of `g`. -/
  gate_wires : ∀ g op args, (D.code node).1[g]? = some (op, args) →
    ∀ u ∈ args, u < 2 ^ d * r →
      let q := findLeafForGate D K d node (g + 1) - 1
      q < 2 ^ (d - 1) ∧ 2 * q * r ≤ u ∧ u < (2 * q + 2) * r
  /-- Every input wire that argument slot `k` reads lies in the records of the leaf of `k`. -/
  arg_wires : ∀ k u, (argWires (D.code node))[k]? = some u → u < 2 ^ d * r →
    let q := findLeafForArg D K d node (k + 1) - 1
    q < 2 ^ (d - 1) ∧ 2 * q * r ≤ u ∧ u < (2 * q + 2) * r
  /-- Every wire of the records of leaf `q` is read by an argument slot of leaf `q`. -/
  leaf_hit : ∀ q < 2 ^ (d - 1), ∀ u, 2 * q * r ≤ u → u < (2 * q + 2) * r →
    ∃ k < K.arity node, (argWires (D.code node))[k]? = some u ∧
      findLeafForArg D K d node (k + 1) = q + 1

end Children

/-! ### Leaf counts -/

private theorem countSortLeaves_zero (children : ℕ → Option (ℕ × ℕ)) (w : ℕ → ℕ) :
    ∀ d node, countSortLeaves children w d node 0 = 0
  | 0, _ | 1, _ => rfl
  | d + 2, node => by
    unfold countSortLeaves
    cases children node with
    | none => rfl
    | some p =>
      simpa only [Nat.zero_le, ↓reduceIte] using countSortLeaves_zero children w (d + 1) p.1

/-- A leaf count of depth `d` is at most `2 ^ (d - 1)` at every cut. -/
theorem countSortLeaves_le (children : ℕ → Option (ℕ × ℕ)) (weight : ℕ → ℕ) :
    ∀ d node cut, countSortLeaves children weight d node cut ≤ 2 ^ (d - 1)
  | 0, _, _ => Nat.zero_le _
  | 1, _, _ => by unfold countSortLeaves; split_ifs <;> simp
  | d + 2, node, cut => by
    have hl := countSortLeaves_le children weight (d + 1)
    have hpow : 2 ^ (d + 2 - 1) = 2 ^ d + 2 ^ d := by
      rw [show d + 2 - 1 = d + 1 by omega, pow_succ, mul_two]
    rw [hpow]
    unfold countSortLeaves
    rcases children node with _ | ⟨l, r⟩
    · exact Nat.zero_le _
    have := hl l cut
    have := hl r (cut - weight l)
    simp only [Nat.add_sub_cancel] at *
    split_ifs <;> omega

private theorem LeafCountSpec.one {children : ℕ → Option (ℕ × ℕ)} {w : ℕ → ℕ} {node : ℕ}
    (h : 1 ≤ w node) : LeafCountSpec 1 (w node) (countSortLeaves children w 1 node) :=
  ⟨h, fun _ _ => by unfold countSortLeaves; split_ifs <;> omega,
    by unfold countSortLeaves; split_ifs <;> omega,
    fun _ _ _ => by unfold countSortLeaves; split_ifs <;> omega⟩

-- A cut splits into its parts in the two subtrees. Cuts past both subtrees add no leaves.
private theorem LeafCountSpec.step {children : ℕ → Option (ℕ × ℕ)} {w : ℕ → ℕ} {d node l r : ℕ}
    (hl : LeafCountSpec (d + 1) (w l) (countSortLeaves children w (d + 1) l))
    (hr : LeafCountSpec (d + 1) (w r) (countSortLeaves children w (d + 1) r))
    (hpar : children node = some (l, r)) (hs : w l + w r ≤ w node) :
    LeafCountSpec (d + 2) (w node) (countSortLeaves children w (d + 2) node) := by
  let count := countSortLeaves children w (d + 1)
  have hsplit (j : ℕ) : countSortLeaves children w (d + 2) node j =
      count l (min j (w l)) + count r (min (j - w l) (w r)) := by
    rw [countSortLeaves, hpar]
    dsimp only [count]
    split_ifs with h₁ h₂
    · simp only [min_eq_left h₁, Nat.sub_eq_zero_of_le h₁, Nat.zero_min, countSortLeaves_zero,
        Nat.add_zero]
    · rw [min_eq_right (by omega : w l ≤ j), min_eq_left (by omega : j - w l ≤ w r), hl.full]
      rfl
    · rw [min_eq_right (by omega : w l ≤ j), min_eq_right (by omega : w r ≤ j - w l),
        hl.full, hr.full, pow_succ, mul_two]
      rfl
  refine ⟨by have := hl.weight_pos; omega, fun j hj => ?_, ?_, fun a b hab => ?_⟩
  · rw [hsplit]
    exact (hl.pos _ (by have := hl.weight_pos; omega)).trans (Nat.le_add_right ..)
  · rw [hsplit, min_eq_right (by omega : w l ≤ w node),
      min_eq_right (by omega : w r ≤ w node - w l)]
    simp [count, hl.full, hr.full, pow_succ, mul_two]
  · rw [hsplit, hsplit]
    have h₁ := hl.lip (min a (w l)) (min b (w l)) (by omega)
    have h₂ := hr.lip (min (a - w l) (w r)) (min (b - w l) (w r)) (by omega)
    dsimp only [count]
    omega

-- A position in the left subtree has its leaf there.
private theorem countSortLeaves_left {children : ℕ → Option (ℕ × ℕ)} {weight : ℕ → ℕ}
    {d node l rt i : ℕ} (hpar : children node = some (l, rt)) (hi : i < weight l) :
    countSortLeaves children weight (d + 2) node (i + 1) =
      countSortLeaves children weight (d + 1) l (i + 1) := by
  rw [countSortLeaves, hpar]
  simp only [show i + 1 ≤ weight l by omega, ↓reduceIte]

-- A position in the right subtree has its leaf there, after the `2 ^ d` leaves of the left one.
private theorem countSortLeaves_right {children : ℕ → Option (ℕ × ℕ)} {weight : ℕ → ℕ}
    {d node l rt i : ℕ} (hpar : children node = some (l, rt)) (hlo : weight l ≤ i)
    (hi : i < weight l + weight rt) :
    countSortLeaves children weight (d + 2) node (i + 1) =
      2 ^ d + countSortLeaves children weight (d + 1) rt (i - weight l + 1) := by
  rw [countSortLeaves, hpar]
  simp only [show ¬ i + 1 ≤ weight l by omega, show i + 1 ≤ weight l + weight rt by omega,
    ↓reduceIte, show i + 1 - weight l = i - weight l + 1 by omega]

-- Position `i` of the left subtree reads the wire `v` of the left half: its leaf at the root is its
-- leaf in the left subtree.
private theorem covers_left {children : ℕ → Option (ℕ × ℕ)} {weight : ℕ → ℕ}
    {r d node l rt i u v : ℕ} (hpar : children node = some (l, rt)) (hi : i < weight l)
    (he : shiftCodeWire (2 ^ (d + 1) * r) (2 ^ (d + 1) * r) v = u)
    (child : v < 2 ^ (d + 1) * r →
      let q := countSortLeaves children weight (d + 1) l (i + 1) - 1
      q < 2 ^ d ∧ 2 * q * r ≤ v ∧ v < (2 * q + 2) * r)
    (hu : u < 2 ^ (d + 2) * r) :
    let q := countSortLeaves children weight (d + 2) node (i + 1) - 1
    q < 2 ^ (d + 1) ∧ 2 * q * r ≤ u ∧ u < (2 * q + 2) * r := by
  have hN : 2 ^ (d + 2) * r = 2 ^ (d + 1) * r + 2 ^ (d + 1) * r := by rw [pow_succ]; ring
  obtain ⟨hv, rfl⟩ : u < 2 ^ (d + 1) * r ∧ v = u := by
    rcases shiftCodeWire_eq_iff.mp he with h | h <;> omega
  have h := child hv
  rw [countSortLeaves_left hpar hi]
  exact ⟨by rw [pow_succ]; omega, h.2⟩

-- Position `i` past the left subtree of weight `weight l` reads the wire `v` of the right half: its
-- leaf at the root is `2 ^ d` past its leaf in the right subtree.
private theorem covers_right {children : ℕ → Option (ℕ × ℕ)} {weight : ℕ → ℕ}
    {r d node l rt i u v len : ℕ} (hpar : children node = some (l, rt))
    (spec : LeafCountSpec (d + 1) (weight rt) (countSortLeaves children weight (d + 1) rt))
    (hlo : weight l ≤ i) (hi : i < weight l + weight rt)
    (he : (shiftCodeWire (2 ^ (d + 2) * r) len ∘ shiftCodeWire 0 (2 ^ (d + 1) * r)) v = u)
    (child : v < 2 ^ (d + 1) * r →
      let q := countSortLeaves children weight (d + 1) rt (i - weight l + 1) - 1
      q < 2 ^ d ∧ 2 * q * r ≤ v ∧ v < (2 * q + 2) * r)
    (hu : u < 2 ^ (d + 2) * r) :
    let q := countSortLeaves children weight (d + 2) node (i + 1) - 1
    q < 2 ^ (d + 1) ∧ 2 * q * r ≤ u ∧ u < (2 * q + 2) * r := by
  have hN : 2 ^ (d + 2) * r = 2 ^ (d + 1) * r + 2 ^ (d + 1) * r := by rw [pow_succ]; ring
  rw [Function.comp_apply, hN] at he
  have hv : v < 2 ^ (d + 1) * r ∧ u = 2 ^ (d + 1) * r + v := by
    rcases shiftCodeWire_parallelRight_eq_iff.mp he with h | h <;> omega
  have h := child hv.1
  have hpos := spec.pos (i - weight l + 1) (by omega)
  rw [countSortLeaves_right hpar hlo hi, Nat.add_sub_assoc hpos, hv.2]
  generalize countSortLeaves children weight (d + 1) rt (i - weight l + 1) - 1 = q at h ⊢
  have hlo' : 2 * (2 ^ d + q) * r = 2 ^ (d + 1) * r + 2 * q * r := by ring
  have hhi' : (2 * (2 ^ d + q) + 2) * r = 2 ^ (d + 1) * r + (2 * q + 2) * r := by ring
  exact ⟨by rw [pow_succ]; omega, by rw [hlo']; omega, by rw [hhi']; omega⟩

/-! ### The sorter of depth one -/

section DepthOne

variable {S F : Type*} [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilyGates F]
  {D : Dag WireExpr S F}

-- A comparator layer of one pair has the gates of its comparator, and is marked in `Dag.allGates`
-- when the comparator is.
private theorem buildLayer_one_code (hD : D.ChildrenEarlier) {r cmp l : ℕ}
    {st s : DagState WireExpr S F} (h : st.buildLayer r 1 cmp = (s, l)) (hIn : s.InDag D)
    (hAGc : D.allGates.getD cmp false = true) :
    (D.code l).1 = (D.code cmp).1 ∧ D.allGates.getD l false = true := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  dsimp only [DagState.buildLayer] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  refine ⟨?_, allGates_comp_right hD h5x (allGates_comp_left hD h3x
    (allGates_replicate hD h2x hAGc))⟩
  have hgat : D.code (st.push (.wire ((1 + 1) * r) (1 * (r + r))
      (DagSort.gatherExpr 1 r))).2 = ([], List.range (r + r)) := by
    rw [hD.code_eq h1x]
    simp only [DagNode.eval, Nat.one_mul]
    congr 1
    conv_rhs => rw [← List.map_id (List.range (r + r))]
    exact List.map_congr_left fun j hj => by
      simp [WireExpr.wire_eq_eval, DagSort.eval_gatherExpr_one (List.mem_range.mp hj)]
  have replicateId (n m : ℕ) : Circuit.replicateWire n m 1 0 = _root_.id :=
    funext fun u => by
      simp only [Circuit.replicateWire, id_eq]
      split <;> omega
  rw [code_comp_wire_fst hD h5x h4x, hD.code_eq h3x, DagNode.eval, hgat, Boolean.compCode,
    Circuit.compCode, List.nil_append, hD.code_eq h2x]
  simp [DagNode.eval, Circuit.replicateCode, List.range_one, replicateId,
    show (1 + 1) * r = r + r by omega, compCodeWire_range_self]

-- The merge chain of depth one over paired merges `hm` without gates has the gates of its layer
-- `l`, and is marked in `Dag.allGates` when `l` is.
private theorem buildChain_merge_one_code (hD : D.ChildrenEarlier) {r l hm m : ℕ}
    {st s : DagState WireExpr S F}
    (h : st.buildChain ((1 + 1) * r) 1 (0 + 0) (1 + 1) (1 + 1) r l hm = (s, m))
    (hIn : s.InDag D) (hhm : (D.code hm).1 = []) (hAGl : D.allGates.getD l false = true) :
    (D.code m).1 = (D.code l).1 ∧ D.allGates.getD m false = true := by
  obtain ⟨_, par, _, _, h1x, h2x, h3x, h4x, h5x⟩ := DagState.buildChain_nodes h hIn
  refine ⟨?_, allGates_comp_right hD h5x (allGates_comp_right hD h3x hAGl)⟩
  have hparNil : (D.code par).1 = [] := by
    rw [hD.code_eq h2x, DagNode.eval, hD.code_eq h1x]
    simp [DagNode.eval, parallelCode, Circuit.appendCode, Circuit.compCode, hhm]
  rw [code_comp_wire_fst hD h5x h4x, hD.code_eq h3x, DagNode.eval, Boolean.compCode,
    Circuit.compCode, hparNil, List.map_nil, List.append_nil]

-- The sort chain of depth one over the paired identity wirings `hs` has the gates of its merge
-- root `m`, and is marked in `Dag.allGates` when `m` is.
private theorem buildChain_sort_one_code (hD : D.ChildrenEarlier) {r hs m x : ℕ}
    {st s : DagState WireExpr S F}
    (h : st.buildChain ((1 + 1) * r) (0 + 0) 1 (1 + 1) (1 + 1) r hs m = (s, x))
    (hIn : s.InDag D) (hhs : D.code hs = ([], List.range (2 * r)))
    (hAGm : D.allGates.getD m false = true) :
    (D.code x).1 = (D.code m).1 ∧ D.allGates.getD x false = true := by
  obtain ⟨_, _, _, _, h1x, h2x, h3x, h4x, h5x⟩ := DagState.buildChain_nodes h hIn
  have hAGidn : D.allGates.getD _ false = true := (hD.allGates_eq h1x).trans (by rfl)
  refine ⟨?_, allGates_comp_right hD h5x (allGates_comp_left hD h3x
    (allGates_parallel hD h2x hAGidn hAGm))⟩
  rw [code_comp_wire_fst hD h5x h4x, hD.code_eq h3x, DagNode.eval, hhs, Boolean.compCode,
    Circuit.compCode, List.nil_append, hD.code_eq h2x, DagNode.eval, hD.code_eq h1x]
  simp [DagNode.eval, parallelCode, Circuit.appendCode, Circuit.compCode,
    compCodeWire_range_self, shiftCodeWire_zero, two_mul]

-- One direction of the sorter of depth one has the gates of its comparator, and is marked in
-- `Dag.allGates` when the comparator is.
private theorem sortRoot_one_code (hD : D.ChildrenEarlier) {r cmp id0 : ℕ}
    (hAGc : D.allGates.getD cmp false = true) (hid0x : D.nodes[id0]? = some (.wire r r idE))
    {sa sb sc sd se sf sg sh si sj : DagState WireExpr S F} {l hm m hs x : ℕ}
    (hL : sa.buildLayer r 1 cmp = (sb, l)) (hLIn : sb.InDag D)
    (hH : sc.buildHalves 0 0 1 r id0 id0 = (sd, hm)) (hHIn : sd.InDag D)
    (hM : se.buildChain ((1 + 1) * r) 1 (0 + 0) (1 + 1) (1 + 1) r l hm = (sf, m))
    (hMIn : sf.InDag D) (hHs : sg.buildHalves 0 0 1 r id0 id0 = (sh, hs)) (hHsIn : sh.InDag D)
    (hS : si.buildChain ((1 + 1) * r) (0 + 0) 1 (1 + 1) (1 + 1) r hs m = (sj, x))
    (hSIn : sj.InDag D) :
    (D.code x).1 = (D.code cmp).1 ∧ D.allGates.getD x false = true := by
  obtain ⟨hl, hAGl⟩ := buildLayer_one_code hD hL hLIn hAGc
  obtain ⟨hm', hAGm⟩ := buildChain_merge_one_code hD hM hMIn
    (by rw [buildHalves_id_code hD hid0x hH hHIn]) hAGl
  obtain ⟨hx, hAGx⟩ := buildChain_sort_one_code hD hS hSIn (buildHalves_id_code hD hid0x hHs hHsIn)
    hAGm
  exact ⟨hx.trans (hm'.trans hl), hAGx⟩

omit [DagCodeFamilyGates F] in
-- A node with the gates of a code that reads some wire and every input wire below `r + r` has
-- the leaves of depth one.
private theorem sortLeafSpec_one {K : DagCache} (hK : K.Valid D) {r node cmp : ℕ}
    (hcode : (D.code node).1 = (D.code cmp).1) (hne : argWires (D.code cmp) ≠ [])
    (hread : ∀ u < r + r, u ∈ argWires (D.code cmp)) : SortLeafSpec D K r 1 node := by
  have hargs : argWires (D.code node) = argWires (D.code cmp) := by simp only [argWires, hcode]
  have hmem : ∀ u < r + r, u ∈ argWires (D.code node) := fun u hu => hargs ▸ hread u hu
  have hApos : 1 ≤ K.arity node := by
    rw [hK.arity_eq node, hargs]
    exact List.length_pos_of_ne_nil hne
  have hSpos : 1 ≤ K.size node := by
    rw [(hK node).1]
    exact List.length_pos_of_ne_nil fun h => hne (by simp [argWires, ← hcode, h])
  refine ⟨.one hSpos, .one hApos,
    fun _ _ _ _ _ _ _ => by unfold findLeafForGate countSortLeaves; simp; omega,
    fun _ _ _ _ => by unfold findLeafForArg countSortLeaves; simp; omega,
    fun q hq u _ hu2 => ?_⟩
  obtain rfl : q = 0 := by simp at hq; omega
  obtain ⟨idx, hidxLt, hidxEq⟩ := List.mem_iff_getElem.1 (hmem u (by omega))
  refine ⟨idx, by rw [hK.arity_eq node]; exact hidxLt,
    by rw [List.getElem?_eq_getElem hidxLt, hidxEq], ?_⟩
  unfold findLeafForArg countSortLeaves
  simp

end DepthOne

/-! ### Sort roots from depth two on -/

section Step

variable {S F : Type*} {D : Dag WireExpr S F}

/-- The nodes of the chain `sX` of a sort of depth `d + 2` over the paired sort roots `sT` and `sF`
of depth `d + 1`. -/
private def SortChainNodes (D : Dag WireExpr S F) (r d sT sF sX : ℕ) : Prop :=
  let n := arity (d + 1)
  let a := sortTraceSize (d + 1)
  let b := mergeTraceSize (d + 2)
  ∃ (hs mX w1 inner par idn w2 parH : ℕ),
    D.nodes[sX]? = some (.comp ((n + n) * r) w1 inner) ∧
    D.nodes[w1]? = some (.wire ((a + a) * 2 + (b * 2 + (n + n) * r))
      (((a + a) + b) * 2 + (n + n) * r) idE) ∧
    D.nodes[inner]? = some (.comp ((n + n) * r) par hs) ∧
    D.nodes[par]? = some (.parallel ((a + a) * 2) ((n + n) * r) idn mX) ∧
    D.nodes[idn]? = some (.wire ((a + a) * 2) ((a + a) * 2) idE) ∧
    D.nodes[hs]? = some (.comp ((n + n) * r) w2 parH) ∧
    D.nodes[w2]? = some (.wire (a * 2 + n * r + (a * 2 + n * r)) ((a + a) * 2 + (n + n) * r)
      (DagSort.collectExpr a a n r)) ∧
    D.nodes[parH]? = some (.parallel (n * r) (n * r) sT sF)

private theorem SortChainNodes.children {r d sT sF sX : ℕ}
    (nodes : SortChainNodes D r d sT sF sX) : sortTraceChildren D sX = some (sT, sF) := by
  obtain ⟨_, _, _, _, _, _, _, _, hxSX, -, hxIn, -, -, hxHs, -, hxParH⟩ := nodes
  simp [sortTraceChildren, compChild?, parallelChildren?, hxSX, hxIn, hxHs, hxParH]

-- Both sort chains of depth `d + 2` sit over the paired sort roots of depth `d + 1`.
private theorem buildSortTraceAux_chains {r cmpT cmpF d : ℕ} {st next : DagState WireExpr S F}
    {mergeT mergeF sortT sortF : ℕ}
    (h : DagState.buildSortTraceAux r cmpT cmpF (d + 2) st = (next, mergeT, mergeF, sortT, sortF))
    (hIn : next.InDag D) {prev : DagState WireExpr S F} {mergeT₀ mergeF₀ sortT₀ sortF₀ : ℕ}
    (hprev : DagState.buildSortTraceAux r cmpT cmpF (d + 1) st =
      (prev, mergeT₀, mergeF₀, sortT₀, sortF₀)) :
    prev.InDag D ∧ SortChainNodes D r d sortT₀ sortF₀ sortT ∧
      SortChainNodes D r d sortT₀ sortF₀ sortF := by
  have hIn' : (DagState.buildSortTraceAux r cmpT cmpF (d + 2) st).1.InDag D := by
    rw [h]
    exact hIn
  refine DagState.buildSortTraceAux_succ_cases hIn' ?_
  intro n mt sts s0 mT mF sT sF hPrev hIn0 s1 lT hL1 hIn1 s2 lF hL2 hIn2
    s3 hmT hH1 hIn3 s4 hmF hH2 hIn4 s5 mT' hC1 hIn5 s6 mF' hC2 hIn6
    s7 hs hHs hIn7 s8 sT' hS1 hIn8 s9 sF' hS2 hIn9 hres
  have hroots := h.symm.trans hres
  simp only [Prod.mk.injEq] at hroots
  obtain ⟨-, -, -, rfl, rfl⟩ := hroots
  rw [hprev] at hPrev
  simp only [Prod.mk.injEq] at hPrev
  obtain ⟨rfl, -, -, rfl, rfl⟩ := hPrev
  obtain ⟨_, _, hxParH, hxW2, hxHs⟩ := DagState.buildHalves_nodes hHs hIn7
  have mkStep : ∀ (sx sy : DagState WireExpr S F) (mX sX : ℕ),
      sx.buildChain ((n + n) * r) (sts + sts) (mergeTraceSize (d + 2))
        (n + n) (n + n) r hs mX = (sy, sX) → sy.InDag D →
      SortChainNodes D r d sortT₀ sortF₀ sX := by
    intro sx sy mX sX hch hInY
    obtain ⟨_, _, _, _, hxIdn, hxPar, hxIn, hxW1, hxSX⟩ := DagState.buildChain_nodes hch hInY
    exact ⟨_, _, _, _, _, _, _, _, hxSX, hxW1, hxIn, hxPar, hxIdn, hxHs, hxW2, hxParH⟩
  exact ⟨hIn0, mkStep _ s8 mT' _ hS1 hIn8, mkStep s8 s9 mF' _ hS2 hIn9⟩

/-- **Half-sorters of the sort roots.** If `DagState.buildSortTraceAux` of depth `d + 2` returns
the state `next` and the sort roots `sortT` and `sortF`, `next` sits in `D`, and the sorter of
depth `d + 1` returns the state `prev` and the sort roots `sortT₀` and `sortF₀`, then `prev` sits
in `D` and both `sortT` and `sortF` have `sortT₀` and `sortF₀` as their half-sorters. -/
theorem buildSortTraceAux_sortTraceChildren {r cmpT cmpF d : ℕ}
    {st next : DagState WireExpr S F} {mergeT mergeF sortT sortF : ℕ}
    (h : DagState.buildSortTraceAux r cmpT cmpF (d + 2) st = (next, mergeT, mergeF, sortT, sortF))
    (hIn : next.InDag D) {prev : DagState WireExpr S F} {mergeT₀ mergeF₀ sortT₀ sortF₀ : ℕ}
    (hprev : DagState.buildSortTraceAux r cmpT cmpF (d + 1) st =
      (prev, mergeT₀, mergeF₀, sortT₀, sortF₀)) :
    prev.InDag D ∧ sortTraceChildren D sortT = some (sortT₀, sortF₀) ∧
      sortTraceChildren D sortF = some (sortT₀, sortF₀) := by
  obtain ⟨hPrev, hT, hF⟩ := buildSortTraceAux_chains h hIn hprev
  exact ⟨hPrev, hT.children, hF.children⟩

variable [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilyGates F]

-- The gates of a sort chain of depth `d + 2`: those of the left half-sorter on the first half of
-- the input wires, those of the right half-sorter on the second half, then gates that read no
-- input wire. The argument wires follow the same order.
private theorem SortChainNodes.code_eq (hD : D.ChildrenEarlier) (hA : D.GateOutputArities)
    {r d sT sF sX : ℕ} (nodes : SortChainNodes D r d sT sF sX)
    (hGL : D.allGates.getD sT false = true) (hGR : D.allGates.getD sF false = true) :
    ∃ tail : List (Op × List ℕ), (D.code sX).1 =
      (D.code sT).1.map (dagRelabel (shiftCodeWire (2 ^ (d + 1) * r) (2 ^ (d + 1) * r))) ++
        (D.code sF).1.map (dagRelabel (shiftCodeWire (2 ^ (d + 2) * r) (D.code sT).1.length ∘
          shiftCodeWire 0 (2 ^ (d + 1) * r))) ++ tail ∧
      argWires (D.code sX) =
        (argWires (D.code sT)).map (shiftCodeWire (2 ^ (d + 1) * r) (2 ^ (d + 1) * r)) ++
          (argWires (D.code sF)).map (shiftCodeWire (2 ^ (d + 2) * r) (D.code sT).1.length ∘
            shiftCodeWire 0 (2 ^ (d + 1) * r)) ++ argWires (tail, []) ∧
      ∀ u ∈ argWires (tail, []), 2 ^ (d + 2) * r ≤ u := by
  obtain ⟨hs, mX, w1, inner, par, idn, w2, parH, hxSX, hxW1, hxIn, -, -, hxHs, hxW2,
    hxParH⟩ := nodes
  have hAGhs := allGates_comp_right hD hxHs (allGates_parallel hD hxParH hGL hGR)
  have hN : (arity (d + 1) + arity (d + 1)) * r = 2 ^ (d + 2) * r := by
    rw [arity_eq_two_pow, pow_succ 2 (d + 1)]; ring
  have hin : D.inputs hs = 2 ^ (d + 2) * r := by
    rw [D.inputs_of_getElem? hxHs, DagNode.inputs, hN]
  have hgates : (D.code sX).1 =
      (D.code sT).1.map (dagRelabel (shiftCodeWire (2 ^ (d + 1) * r) (2 ^ (d + 1) * r))) ++
        (D.code sF).1.map (dagRelabel (shiftCodeWire (2 ^ (d + 2) * r) (D.code sT).1.length ∘
          shiftCodeWire 0 (2 ^ (d + 1) * r))) ++
        (D.code par).1.map (dagRelabel (Circuit.compCodeWire (2 ^ (d + 2) * r) (D.code hs))) := by
    rw [code_comp_wire_fst hD hxSX hxW1, hD.code_eq hxIn, DagNode.eval, Boolean.compCode,
      Circuit.compCode, code_comp_wire_fst hD hxHs hxW2, hD.code_eq hxParH, DagNode.eval,
      parallelCode_eq_shift, hN]
    simp only [Circuit.appendCode, Circuit.shiftCode, List.length_map, List.map_map,
      Function.comp_def, arity_eq_two_pow]
    rw [show 2 ^ (d + 1) * r + 2 ^ (d + 1) * r = 2 ^ (d + 2) * r by rw [pow_succ 2 (d + 1)]; ring]
    rfl
  refine ⟨_, hgates, ?_, fun u hu => ?_⟩
  · rw [show argWires (D.code sX) = argWires ((D.code sX).1, []) from rfl, hgates,
      argWires_append_fst, argWires_append_fst, argWires_map_dagRelabel, argWires_map_dagRelabel]
    rfl
  · rw [argWires_map_dagRelabel] at hu
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hu
    exact hin ▸ le_compCodeWire_of_allGates hD hA hAGhs v

omit [DagSubstMap S] in
-- A sort chain over marked half-sorters is marked in `Dag.allGates`.
private theorem SortChainNodes.allGates (hD : D.ChildrenEarlier) {r d sT sF sX : ℕ}
    (nodes : SortChainNodes D r d sT sF sX) (hGL : D.allGates.getD sT false = true)
    (hGR : D.allGates.getD sF false = true) : D.allGates.getD sX false = true := by
  obtain ⟨_, _, _, _, _, _, _, _, hxSX, -, hxIn, -, -, hxHs, -, hxParH⟩ := nodes
  exact allGates_comp_right hD hxSX (allGates_comp_right hD hxIn
    (allGates_comp_right hD hxHs (allGates_parallel hD hxParH hGL hGR)))

-- Every input wire that a gate or an argument slot of a sort chain of depth `d + 2` reads lies in
-- the records of its leaf.
private theorem SortChainNodes.wires (hD : D.ChildrenEarlier) (hA : D.GateOutputArities)
    {K : DagCache} (hK : K.Valid D) {r d sT sF sX : ℕ} (nodes : SortChainNodes D r d sT sF sX)
    (hL : SortLeafSpec D K r (d + 1) sT) (hR : SortLeafSpec D K r (d + 1) sF)
    (hGL : D.allGates.getD sT false = true) (hGR : D.allGates.getD sF false = true) :
    (∀ g op args, (D.code sX).1[g]? = some (op, args) → ∀ u ∈ args, u < 2 ^ (d + 2) * r →
      let q := findLeafForGate D K (d + 2) sX (g + 1) - 1
      q < 2 ^ (d + 1) ∧ 2 * q * r ≤ u ∧ u < (2 * q + 2) * r) ∧
    ∀ k u, (argWires (D.code sX))[k]? = some u → u < 2 ^ (d + 2) * r →
      let q := findLeafForArg D K (d + 2) sX (k + 1) - 1
      q < 2 ^ (d + 1) ∧ 2 * q * r ≤ u ∧ u < (2 * q + 2) * r := by
  have hpar := nodes.children
  obtain ⟨tail, hgates, hargs, htail⟩ := nodes.code_eq hD hA hGL hGR
  have hST := (hK sT).1
  have hAT := hK.arity_eq sT
  refine ⟨fun g op args hg u hu huLt => ?_, fun k u hk huLt => ?_⟩
  · have hSF := (hK sF).1
    have unpack {f : ℕ → ℕ} {l : List (Op × List ℕ)} {j : ℕ}
        (h : (l.map (dagRelabel f))[j]? = some (op, args)) :
        ∃ op₀ args₀, l[j]? = some (op₀, args₀) ∧ ∃ v ∈ args₀, f v = u := by
      rw [List.getElem?_map] at h
      obtain ⟨⟨op₀, args₀⟩, hx, he⟩ := Option.map_eq_some_iff.mp h
      simp only [dagRelabel, Prod.map_apply, Prod.mk.injEq] at he
      obtain ⟨v, hv, heq⟩ := List.mem_map.mp (he.2 ▸ hu)
      exact ⟨op₀, args₀, hx, v, hv, heq⟩
    rw [hgates, List.getElem?_append, List.length_append, List.length_map, List.length_map] at hg
    split at hg
    · rw [List.getElem?_append, List.length_map] at hg
      split at hg <;> obtain ⟨op₀, args₀, hx, v, hv, heq⟩ := unpack hg
      · exact covers_left hpar (by omega) heq (hL.gate_wires g op₀ args₀ hx v hv) huLt
      · refine covers_right hpar hR.gates (by omega) (by omega) heq ?_ huLt
        rw [hST]
        exact hR.gate_wires _ op₀ args₀ hx v hv
    · exact absurd huLt (htail u (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? hg, hu⟩)).not_gt
  · have hAF := hK.arity_eq sF
    rw [hargs, List.getElem?_append, List.length_append, List.length_map, List.length_map] at hk
    split at hk
    · rw [List.getElem?_append, List.length_map] at hk
      split at hk <;>
        (rw [List.getElem?_map] at hk; obtain ⟨v, hx, he⟩ := Option.map_eq_some_iff.mp hk)
      · exact covers_left hpar (by omega) he (hL.arg_wires k v hx) huLt
      · refine covers_right hpar hR.args (by omega) (by omega) he ?_ huLt
        rw [hAT]
        exact hR.arg_wires _ v hx
    · exact absurd huLt (htail u (List.mem_of_getElem? hk)).not_gt

omit [DagCodeFamilyGates F] in
-- Every wire of the records of a leaf of a sort chain of depth `d + 2` is read by an argument slot
-- of that leaf: the leaves of the left half-sorter come first, then those of the right one.
private theorem leaf_hit_step {K : DagCache} (hK : K.Valid D) {r d sT sF sX : ℕ}
    {tail : List (Op × List ℕ)} (hpar : sortTraceChildren D sX = some (sT, sF))
    (hargs : argWires (D.code sX) =
      (argWires (D.code sT)).map (shiftCodeWire (2 ^ (d + 1) * r) (2 ^ (d + 1) * r)) ++
        (argWires (D.code sF)).map (shiftCodeWire (2 ^ (d + 2) * r) (D.code sT).1.length ∘
          shiftCodeWire 0 (2 ^ (d + 1) * r)) ++ argWires (tail, []))
    (harity : K.arity sT + K.arity sF ≤ K.arity sX)
    (hL : SortLeafSpec D K r (d + 1) sT) (hR : SortLeafSpec D K r (d + 1) sF)
    {q : ℕ} (hq : q < 2 ^ (d + 1)) {u : ℕ} (hu1 : 2 * q * r ≤ u) (hu2 : u < (2 * q + 2) * r) :
    ∃ k < K.arity sX, (argWires (D.code sX))[k]? = some u ∧
      findLeafForArg D K (d + 2) sX (k + 1) = q + 1 := by
  have hN : 2 ^ (d + 2) * r = 2 ^ (d + 1) * r + 2 ^ (d + 1) * r := by rw [pow_succ]; ring
  have hlenL : ((argWires (D.code sT)).map
      (shiftCodeWire (2 ^ (d + 1) * r) (2 ^ (d + 1) * r))).length = K.arity sT := by
    rw [List.length_map, hK.arity_eq sT]
  have inHalf {j v : ℕ} (hj : j < 2 ^ d) (hv : v < (2 * j + 2) * r) : v < 2 ^ (d + 1) * r := by
    rw [pow_succ]; exact hv.trans_le (Nat.mul_le_mul_right r (by omega))
  by_cases hqL : q < 2 ^ d
  · obtain ⟨k, hkLt, hkEq, hkLeaf⟩ := hL.leaf_hit q (by simpa using hqL) u hu1 hu2
    refine ⟨k, by omega, ?_, (countSortLeaves_left hpar hkLt).trans hkLeaf⟩
    rw [hargs, List.getElem?_append_left (by rw [List.length_append, hlenL]; omega),
      List.getElem?_append_left (by omega), List.getElem?_map, hkEq]
    simp [shiftCodeWire, inHalf hqL hu2]
  obtain ⟨q', hq'Lt, rfl⟩ : ∃ q', q' < 2 ^ d ∧ q = 2 ^ d + q' :=
    ⟨q - 2 ^ d, by rw [pow_succ] at hq; omega, by omega⟩
  have hoff : 2 * (2 ^ d + q') * r = 2 ^ (d + 1) * r + 2 * q' * r := by ring
  have hoffEnd : (2 * (2 ^ d + q') + 2) * r = 2 ^ (d + 1) * r + (2 * q' + 2) * r := by ring
  obtain ⟨k', hk'Lt, hk'Eq, hk'Leaf⟩ :=
    hR.leaf_hit q' (by simpa using hq'Lt) (u - 2 ^ (d + 1) * r) (by omega) (by omega)
  have hu' := inHalf (v := u - 2 ^ (d + 1) * r) hq'Lt (by omega)
  have hlenR : ((argWires (D.code sF)).map (shiftCodeWire (2 ^ (d + 2) * r) (D.code sT).1.length ∘
      shiftCodeWire 0 (2 ^ (d + 1) * r))).length = K.arity sF := by
    rw [List.length_map, hK.arity_eq sF]
  refine ⟨K.arity sT + k', by omega, ?_, ?_⟩
  · rw [hargs, List.getElem?_append_left (by rw [List.length_append, hlenL, hlenR]; omega),
      List.getElem?_append_right (by omega), List.getElem?_map, hlenL, Nat.add_sub_cancel_left,
      hk'Eq]
    simp [shiftCodeWire, Nat.sub_add_cancel (show 2 ^ (d + 1) * r ≤ u by omega),
      show u < 2 ^ (d + 2) * r by omega]
  · rw [findLeafForArg, countSortLeaves_right hpar (by omega) (by omega), Nat.add_sub_cancel_left]
    exact congrArg (2 ^ d + ·) hk'Leaf

-- A sort chain of depth `d + 2` over half-sorters with the leaves of depth `d + 1` has the leaves
-- of depth `d + 2`.
private theorem SortChainNodes.sortLeafSpec (hD : D.ChildrenEarlier) (hA : D.GateOutputArities)
    {K : DagCache} (hK : K.Valid D) {r d sT sF sX : ℕ} (nodes : SortChainNodes D r d sT sF sX)
    (hL : SortLeafSpec D K r (d + 1) sT) (hR : SortLeafSpec D K r (d + 1) sF)
    (hGL : D.allGates.getD sT false = true) (hGR : D.allGates.getD sF false = true) :
    SortLeafSpec D K r (d + 2) sX := by
  have hpar := nodes.children
  obtain ⟨tail, hgates, hargs, -⟩ := nodes.code_eq hD hA hGL hGR
  have hsize : K.size sT + K.size sF ≤ K.size sX := by
    rw [(hK sX).1, hgates, (hK sT).1, (hK sF).1]
    simp only [List.length_append, List.length_map]
    omega
  have harity : K.arity sT + K.arity sF ≤ K.arity sX := by
    rw [hK.arity_eq sX, hargs, hK.arity_eq sT, hK.arity_eq sF]
    simp only [List.length_append, List.length_map]
    omega
  obtain ⟨hgw, haw⟩ := nodes.wires hD hA hK hL hR hGL hGR
  exact ⟨hL.gates.step hR.gates hpar hsize, hL.args.step hR.args hpar harity, hgw, haw,
    fun q hq u hu1 hu2 => leaf_hit_step hK hpar hargs harity hL hR (by simpa using hq) hu1 hu2⟩

end Step

/-! ### Appending nodes -/

section Prefix

variable {W S F : Type*} {D₀ D : Dag W S F}

-- Appending nodes does not change the child of a composition at an existing node.
private theorem compChild?_eq_of_isPrefix (h : D₀.nodes <+: D.nodes) {i : ℕ}
    (hi : i < D₀.nodes.length) (pick : ℕ × ℕ → ℕ) : compChild? D pick i = compChild? D₀ pick i := by
  rw [compChild?, compChild?, List.prefix_iff_getElem?.1 h i hi, List.getElem?_eq_getElem hi]

/-- Appending nodes keeps the child of a composition. -/
theorem compChild?_of_isPrefix (h : D₀.nodes <+: D.nodes) {pick : ℕ × ℕ → ℕ} {i j : ℕ}
    (hj : compChild? D₀ pick i = some j) : compChild? D pick i = some j := by
  have hi : i < D₀.nodes.length := by
    by_contra hge
    simp [compChild?, List.getElem?_eq_none (not_lt.1 hge)] at hj
  rwa [compChild?_eq_of_isPrefix h hi]

/-- In a `Dag` whose children precede their parents, the earlier part of a composition comes
before the composition. -/
theorem compChild?_snd_lt (hD : D₀.ChildrenEarlier) {i j : ℕ}
    (hj : compChild? D₀ Prod.snd i = some j) : j < i := by
  unfold compChild? at hj
  split at hj
  · next hx =>
    obtain rfl := Option.some.inj hj
    exact hD.lt hx (by simp [DagNode.children])
  · cases hj

-- In a `Dag` whose children precede their parents, the half-sorters of a node are earlier.
private theorem sortTraceChildren_lt (hD : D₀.ChildrenEarlier) {i l r : ℕ}
    (h : sortTraceChildren D₀ i = some (l, r)) : l < i ∧ r < i := by
  obtain ⟨a, b, c, ha, hb, hc, _, _, hx⟩ := sortTraceChildren_path h
  have := compChild?_snd_lt hD ha
  have := compChild?_snd_lt hD hb
  have := compChild?_snd_lt hD hc
  have := hD.lt hx (j := l) (by simp [DagNode.children])
  have := hD.lt hx (j := r) (by simp [DagNode.children])
  omega

-- Appending nodes does not change the half-sorters of an existing node.
private theorem sortTraceChildren_eq_of_isPrefix (hD₀ : D₀.ChildrenEarlier)
    (h : D₀.nodes <+: D.nodes) {i : ℕ} (hi : i < D₀.nodes.length) :
    sortTraceChildren D i = sortTraceChildren D₀ i := by
  have hc (j : ℕ) (hj : j < D₀.nodes.length) := compChild?_eq_of_isPrefix h hj Prod.snd
  simp only [sortTraceChildren, hc i hi]
  refine Option.bind_congr fun a ha => ?_
  have ha' := (compChild?_snd_lt hD₀ ha).trans hi
  rw [hc a ha']
  refine Option.bind_congr fun b hb => ?_
  have hb' := (compChild?_snd_lt hD₀ hb).trans ha'
  rw [hc b hb']
  refine Option.bind_congr fun c hc' => ?_
  have hlt := (compChild?_snd_lt hD₀ hc').trans hb'
  rw [parallelChildren?, parallelChildren?, List.prefix_iff_getElem?.1 h c hlt,
    List.getElem?_eq_getElem hlt]

-- The leaf count at a node depends only on the children and weights of the nodes below it.
private theorem countSortLeaves_congr {c₁ c₂ : ℕ → Option (ℕ × ℕ)} {w₁ w₂ : ℕ → ℕ} {N : ℕ}
    (hc : ∀ i < N, c₁ i = c₂ i) (hw : ∀ i < N, w₁ i = w₂ i)
    (hlt : ∀ i l r, c₂ i = some (l, r) → l < i ∧ r < i) :
    ∀ d node, node < N → countSortLeaves c₁ w₁ d node = countSortLeaves c₂ w₂ d node
  | 0, _, _ | 1, _, _ => rfl
  | d + 2, node, hn => by
    funext cut
    rw [countSortLeaves, countSortLeaves, hc node hn]
    cases hch : c₂ node with
    | none => rfl
    | some p =>
      obtain ⟨l, r⟩ := p
      obtain ⟨hl, hr⟩ := hlt node l r hch
      dsimp only
      rw [hw l (hl.trans hn), hw r (hr.trans hn),
        countSortLeaves_congr hc hw hlt (d + 1) l (hl.trans hn),
        countSortLeaves_congr hc hw hlt (d + 1) r (hr.trans hn)]

variable [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]

/-- **Appending nodes.** Let `D₀` have its children before their parents, and let its nodes be a
prefix of those of `D`. If a node satisfies `Dag.SortLeafSpec` in `D₀` with a valid cache `K₀`,
it satisfies it in `D` with any valid cache `K`. -/
theorem SortLeafSpec.of_isPrefix (hD₀ : D₀.ChildrenEarlier) (h : D₀.nodes <+: D.nodes)
    {K₀ K : DagCache} (hK₀ : K₀.Valid D₀) (hK : K.Valid D) {r d node : ℕ}
    (hS : SortLeafSpec D₀ K₀ r d node) : SortLeafSpec D K r d node := by
  have hnode : node < D₀.nodes.length := by
    by_contra hge
    have := hS.gates.weight_pos
    rw [(hK₀ node).1, code_of_getElem?_eq_none _ (List.getElem?_eq_none (not_lt.1 hge))] at this
    simp at this
  have hcode := code_eq_of_isPrefix h hnode
  have hch (i : ℕ) (hi : i < D₀.nodes.length) := sortTraceChildren_eq_of_isPrefix hD₀ h hi
  have hlt (i l r : ℕ) := sortTraceChildren_lt hD₀ (i := i) (l := l) (r := r)
  have hG : findLeafForGate D K d node = findLeafForGate D₀ K₀ d node :=
    countSortLeaves_congr hch (fun i hi => by
      rw [(hK i).1, (hK₀ i).1, code_eq_of_isPrefix h hi]) hlt d node hnode
  have hA : findLeafForArg D K d node = findLeafForArg D₀ K₀ d node :=
    countSortLeaves_congr hch (fun i hi => by
      rw [(hK i).2.2, (hK₀ i).2.2, code_eq_of_isPrefix h hi]) hlt d node hnode
  have hsize : K.size node = K₀.size node := by rw [(hK node).1, (hK₀ node).1, hcode]
  have harity : K.arity node = K₀.arity node := by rw [(hK node).2.2, (hK₀ node).2.2, hcode]
  obtain ⟨hg, ha, hgw, haw, hhit⟩ := hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [hsize, hG]
  · rwa [harity, hA]
  · rwa [hcode, hG]
  · rwa [hcode, hA]
  · rwa [harity, hcode, hA]

end Prefix

/-! ### The leaves of a traced sorter -/

variable {S F : Type*} [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilyGates F]
  {D : Dag WireExpr S F}

/-- **Leaves of a traced sorter.** Let `D` have its children before their parents and satisfy
`Dag.GateOutputArities`, and let `K` be a valid cache for it. Let the comparator nodes `cmpT` and
`cmpF` be marked in `Dag.allGates`, read some wire and read every input wire below `r + r`. If
`DagState.buildSortTraceAux` of depth `d ≥ 1` returns the state `next` and the sort roots `sortT`
and `sortF`, and `next` sits in `D`, then both sort roots satisfy `Dag.SortLeafSpec` at depth `d`
on records of `r` wires and are marked in `Dag.allGates`. -/
theorem buildSortTraceAux_sortLeafSpec (hD : D.ChildrenEarlier) (hA : D.GateOutputArities)
    {K : DagCache} (hK : K.Valid D) {r cmpT cmpF : ℕ}
    (hAGcT : D.allGates.getD cmpT false = true) (hAGcF : D.allGates.getD cmpF false = true)
    (hneT : argWires (D.code cmpT) ≠ []) (hneF : argWires (D.code cmpF) ≠ [])
    (hreadT : ∀ u < r + r, u ∈ argWires (D.code cmpT))
    (hreadF : ∀ u < r + r, u ∈ argWires (D.code cmpF)) {d : ℕ} (hd : 1 ≤ d)
    {st next : DagState WireExpr S F} {mergeT mergeF sortT sortF : ℕ}
    (h : DagState.buildSortTraceAux r cmpT cmpF d st = (next, mergeT, mergeF, sortT, sortF))
    (hIn : next.InDag D) :
    (SortLeafSpec D K r d sortT ∧ D.allGates.getD sortT false = true) ∧
      (SortLeafSpec D K r d sortF ∧ D.allGates.getD sortF false = true) := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  clear hd
  induction d generalizing next mergeT mergeF sortT sortF with
  | zero =>
    have hone := DagState.buildSortTraceAux_one_cases h hIn (P := fun cmp x =>
        D.allGates.getD cmp false = true → argWires (D.code cmp) ≠ [] →
          (∀ u < r + r, u ∈ argWires (D.code cmp)) →
          SortLeafSpec D K r (0 + 1) x ∧ D.allGates.getD x false = true)
      fun hid0x hL hLIn hH hHIn hM hMIn hHs hHsIn hS hSIn hAGc hne hread =>
        have hx := sortRoot_one_code hD hAGc hid0x hL hLIn hH hHIn hM hMIn hHs hHsIn hS hSIn
        ⟨sortLeafSpec_one hK hx.1 hne hread, hx.2⟩
    exact ⟨hone.1 hAGcT hneT hreadT, hone.2 hAGcF hneF hreadF⟩
  | succ d ih =>
    rcases hprev : DagState.buildSortTraceAux r cmpT cmpF (d + 1) st with
      ⟨prev, mergeT₀, mergeF₀, sortT₀, sortF₀⟩
    obtain ⟨hInPrev, hT, hF⟩ := buildSortTraceAux_chains h hIn hprev
    obtain ⟨⟨hL, hGL⟩, hR, hGR⟩ := ih hInPrev hprev
    exact ⟨⟨hT.sortLeafSpec hD hA hK hL hR hGL hGR, hT.allGates hD hGL hGR⟩,
      hF.sortLeafSpec hD hA hK hL hR hGL hGR, hF.allGates hD hGL hGR⟩

/-- **Leaves of a traced sorter.** Let `D` have its children before their parents and satisfy
`Dag.GateOutputArities`, let `K` be a valid cache for it, and let `1 ≤ d`. If the state after
`DagState.buildSortTrace` of depth `d` on records of `r` wires sits in `D`, then its root satisfies
`Dag.SortLeafSpec` at depth `d` on records of `r` wires. -/
theorem buildSortTrace_sortLeafSpec (hD : D.ChildrenEarlier) (hA : D.GateOutputArities)
    {K : DagCache} (hK : K.Valid D) {k r d : ℕ} {key : Fin k → Fin r} (hd : 1 ≤ d)
    {st : DagState WireExpr S F} (hIn : (st.buildSortTrace key d).1.InDag D) :
    SortLeafSpec D K r d (st.buildSortTrace key d).2 := by
  dsimp only [DagState.buildSortTrace] at hIn ⊢
  have hIn2 : (st.push _ |>.1.push _).1.InDag D :=
    ((PureBuilder.buildSortTraceAux r _ _ d).extends _).inDag hIn
  peel_pushes hIn2 => [hcmpT, hcmpF]
  have hcT := hD.code_eq hcmpT
  have hcF := hD.code_eq hcmpF
  exact (buildSortTraceAux_sortLeafSpec hD hA hK
    (allGates_leaf hD hcmpT (bitonicSortTraceCircuit.le_of_mem_comparator_code_snd key true))
    (allGates_leaf hD hcmpF (bitonicSortTraceCircuit.le_of_mem_comparator_code_snd key false))
    (hcT ▸ bitonicSortTraceCircuit.argWires_pair_code_ne_nil _ true)
    (hcF ▸ bitonicSortTraceCircuit.argWires_pair_code_ne_nil _ false)
    (fun _ hu => hcT ▸ bitonicSortTraceCircuit.mem_argWires_pair_code _ true hu)
    (fun _ hu => hcF ▸ bitonicSortTraceCircuit.mem_argWires_pair_code _ false hu)
    hd rfl hIn).1.1

end Cslib.Circuits.Boolean.Dag
