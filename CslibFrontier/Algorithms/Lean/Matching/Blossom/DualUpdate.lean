/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.Blossom.Basic

/-!
# Integer-Scaled Primal-Dual Updates on Partitioned Laminar Blossoms

This module defines labeled top-level blossom partitions (`BlossomLabel`, `LabeledBlossom`,
`DualState`) and Edmonds' integer-scaled primal-dual update step (`DualState.update`), proving
exact formulas for the change in effective vertex potentials (`effPot_update`) and edge duals
(`edgeDual_update_same_blossom`, `edgeDual_update_diff_blossom`), feasibility preservation
(`isFeasible_update`), mod-2 slack integrality (`even_slack_of_same_effPot_parity`), parity
preservation (`effPot_parity_update`), dual invariance under zero-weight blossom shells and
permutations (`OddSetDual.edgeDual_eq_of_filter_pos_perm`), and the dual magnitude bound
(`effPot_le_two_mul_bound`).

This is the second part of Milestone 2 (`#20970`) toward Edmonds' polynomial-time weighted
blossom algorithm ([Edmonds1965]; [KorteVygen2018], Chapter 11) and polynomial-time Christofides
`3/2`-approximation for metric TSP.

## Model

A `DualState n` holds vertex potentials `vertexPot : Fin n → ℤ` and a list `topLevel` of labeled
top-level blossoms (`outer`, `inner`, `free`) whose vertex sets partition `Fin n`
(`DualState.IsPartition`). Its extracted odd-cut dual `toOddSetDual` collects all nested odd sets
from every top-level blossom.

A dual step `st.update Δ` modifies only top-level duals:
- outer singleton `leaf v`: `vertexPot v ↦ vertexPot v + Δ`;
- inner singleton `leaf v`: `vertexPot v ↦ vertexPot v - Δ`;
- outer non-trivial `node w h t`: `w ↦ w + Δ` (internal vertex potentials and nested blossoms
  untouched);
- inner non-trivial `node w h t`: `w ↦ w - Δ` (requiring `Δ ≤ w`);
- free blossoms: untouched.

Consequently, every vertex in an outer top-level blossom gains `+Δ` in `effPot`, every vertex in
an inner top-level blossom loses `-Δ`, every free vertex is unchanged, every edge inside any
top-level blossom is unchanged, and every cross-blossom edge changes by
`(l₁.sign + l₂.sign) * Δ`.

## Main definitions

* `Cslib.Algorithms.Lean.Matching.BlossomLabel`, `Cslib.Algorithms.Lean.Matching.LabeledBlossom`,
  `Cslib.Algorithms.Lean.Matching.DualState`: labeled top-level blossom partition and dual state.
* `Cslib.Algorithms.Lean.Matching.BlossomLabel.sign`: `+1` (outer), `-1` (inner), `0` (free).
* `Cslib.Algorithms.Lean.Matching.DualState.IsPartition`: structural validity and vertex partition.
* `Cslib.Algorithms.Lean.Matching.DualState.toOddSetDual`: extracted `OddSetDual n`.
* `Cslib.Algorithms.Lean.Matching.DualState.update`: one integer primal-dual update step.

## Main results

* `DualState.isPartition_update`, `DualState.isPartition_of_update`: dual updates preserve and
  reflect `IsPartition`.
* `DualState.effPot_update`: exact change of `effPot` by `label.sign * Δ`.
* `DualState.edgeDual_eq_effPot_add_of_diff_blossom`: across distinct top-level blossoms,
  `edgeDual (u, v) = effPot u + effPot v`.
* `DualState.edgeDual_update_same_blossom`: edges inside a top-level blossom are dual-invariant.
* `DualState.edgeDual_update_diff_blossom`: cross-blossom edges change by `(l₁.sign + l₂.sign) * Δ`.
* `DualState.isFeasible_update`: feasibility preservation under valid step size `Δ`.
* `OddSetDual.even_slack_of_same_effPot_parity`, `DualState.effPot_parity_update`,
  `effPot_parity_inside_blossom`: exact integrality of the outer–outer half-slack step under
  `2 * δ` scaling and uniform effective-potential parity within tight blossoms.
* `OddSetDual.effPot_eq_of_filter_pos_perm`, `OddSetDual.edgeDual_eq_of_filter_pos_perm`,
  `OddSetDual.isFeasible_iff_of_filter_pos_perm`: dual invariance under zero-weight shells and
  permutations of odd sets.
* `DualState.effPot_le_two_mul_bound`: upper bound `effPot v ≤ 2 * W` when two distinct top-level
  blossoms hold nonnegative-potential roots.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Algorithms.Lean.Matching

variable {n : ℕ}

/-! ### Top-level labeled blossoms and dual state -/

/-- Alternating-forest label of a top-level blossom: `outer` (even distance from an unmatched
root), `inner` (odd distance), or `free` (unreached). -/
inductive BlossomLabel where
  | outer
  | inner
  | free
  deriving DecidableEq

/-- Dual-update sign of a blossom label: `+1` for `outer`, `-1` for `inner`, `0` for `free`. -/
@[expose] def BlossomLabel.sign : BlossomLabel → ℤ
  | .outer => 1
  | .inner => -1
  | .free => 0

/-- A top-level blossom paired with its alternating-forest label. -/
@[ext]
structure LabeledBlossom (n : ℕ) where
  /-- The top-level blossom tree. -/
  blossom : Blossom n
  /-- Its alternating-forest label. -/
  label : BlossomLabel

/-- Primal-dual state on `Fin n`: integer vertex potentials and a list of labeled top-level
blossoms. -/
@[ext]
structure DualState (n : ℕ) where
  /-- Integer vertex potentials. -/
  vertexPot : Fin n → ℤ
  /-- Labeled top-level blossoms. -/
  topLevel : List (LabeledBlossom n)

namespace Blossom

/-- Update only the outermost shell weight of a non-trivial blossom by `+Δ` (`outer`) or `-Δ`
(`inner`); leaves and `free` blossoms are unchanged. -/
@[expose] def updateTopWeight (lbl : BlossomLabel) (Δ : ℕ) : Blossom n → Blossom n
  | .leaf v => .leaf v
  | .node w head tail =>
      match lbl with
      | .outer => .node (w + Δ) head tail
      | .inner => .node (w - Δ) head tail
      | .free => .node w head tail

theorem verts_updateTopWeight (lbl : BlossomLabel) (Δ : ℕ) (b : Blossom n) :
    (b.updateTopWeight lbl Δ).verts = b.verts := by
  cases b with
  | leaf v => rfl
  | node w head tail =>
    cases lbl <;> simp only [updateTopWeight, verts_node]

theorem base_updateTopWeight (lbl : BlossomLabel) (Δ : ℕ) (b : Blossom n) :
    (b.updateTopWeight lbl Δ).base = b.base := by
  cases b with
  | leaf v => rfl
  | node w head tail =>
    cases lbl <;> simp only [updateTopWeight, base_node]

theorem internalMatching_updateTopWeight (lbl : BlossomLabel) (Δ : ℕ) (b : Blossom n) :
    (b.updateTopWeight lbl Δ).internalMatching = b.internalMatching := by
  cases b with
  | leaf v => rfl
  | node w head tail =>
    cases lbl <;> simp only [updateTopWeight, internalMatching_node]

theorem allEdges_updateTopWeight (lbl : BlossomLabel) (Δ : ℕ) (b : Blossom n) :
    (b.updateTopWeight lbl Δ).allEdges = b.allEdges := by
  cases b with
  | leaf v => rfl
  | node w head tail =>
    cases lbl <;> simp only [updateTopWeight, allEdges_node]

theorem structValid_updateTopWeight_iff (lbl : BlossomLabel) (Δ : ℕ) {b : Blossom n} :
    (b.updateTopWeight lbl Δ).StructValid ↔ b.StructValid := by
  cases b with
  | leaf v => rfl
  | node w head tail =>
    cases lbl <;> simp only [updateTopWeight, structValid_node_iff]

end Blossom

namespace DualState

/-- `st` is a valid top-level blossom partition of `Fin n`: every top-level blossom is
structurally valid, their vertex sets are pairwise disjoint, and they cover all of `Fin n`. -/
@[expose] def IsPartition (st : DualState n) : Prop :=
  (∀ lb ∈ st.topLevel, lb.blossom.StructValid) ∧
  st.topLevel.Pairwise (fun a b => Disjoint a.blossom.verts b.blossom.verts) ∧
  ∀ v : Fin n, ∃ lb ∈ st.topLevel, v ∈ lb.blossom.verts

/-- Extract the `OddSetDual n` carried by a valid top-level blossom partition. -/
@[expose] def toOddSetDual (st : DualState n) (hp : st.IsPartition) : OddSetDual n where
  vertexPot := st.vertexPot
  oddSets := st.topLevel.attach.flatMap fun ⟨lb, hlb⟩ => lb.blossom.toOddSets (hp.1 lb hlb)

/-- Whether a step size `Δ` does not make any inner non-trivial blossom weight negative. -/
@[expose] def ValidInnerStep (st : DualState n) (Δ : ℕ) : Prop :=
  ∀ lb ∈ st.topLevel, lb.label = .inner →
    match lb.blossom with
    | .leaf _ => True
    | .node w _ _ => Δ ≤ w

/-- Find the top-level blossom containing `v`, if any. -/
@[expose] def findTop (st : DualState n) (v : Fin n) : Option (LabeledBlossom n) :=
  st.topLevel.find? fun lb => decide (v ∈ lb.blossom.verts)

/-- Apply one integer primal-dual update step of size `Δ` to `st`. -/
@[expose] def update (st : DualState n) (Δ : ℕ) : DualState n where
  vertexPot := fun v =>
    match st.findTop v with
    | some ⟨.leaf _, .outer⟩ => st.vertexPot v + (Δ : ℤ)
    | some ⟨.leaf _, .inner⟩ => st.vertexPot v - (Δ : ℤ)
    | _ => st.vertexPot v
  topLevel := st.topLevel.map fun lb => ⟨lb.blossom.updateTopWeight lb.label Δ, lb.label⟩

/-! ### Partition and uniqueness helpers -/

/-- Two top-level positions in a partition that share a vertex must be the same index. -/
theorem IsPartition.unique_idx {st : DualState n} (hp : st.IsPartition)
    {i j : ℕ} (hi : i < st.topLevel.length) (hj : j < st.topLevel.length)
    {v : Fin n} (hv₁ : v ∈ st.topLevel[i].blossom.verts)
    (hv₂ : v ∈ st.topLevel[j].blossom.verts) : i = j := by
  by_contra hij
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact Finset.disjoint_left.mp
      (List.pairwise_iff_getElem.mp hp.2.1 i j hi hj hlt) hv₁ hv₂
  · exact Finset.disjoint_left.mp
      (List.pairwise_iff_getElem.mp hp.2.1 j i hj hi hgt) hv₂ hv₁

theorem IsPartition.unique_of_mem {st : DualState n} (hp : st.IsPartition)
    {lb₁ lb₂ : LabeledBlossom n} (h₁ : lb₁ ∈ st.topLevel) (h₂ : lb₂ ∈ st.topLevel)
    {v : Fin n} (hv₁ : v ∈ lb₁.blossom.verts) (hv₂ : v ∈ lb₂.blossom.verts) :
    lb₁ = lb₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
  cases hp.unique_idx hi hj hv₁ hv₂
  rfl

theorem findTop_eq_some_of_mem {st : DualState n} (hp : st.IsPartition)
    {lb : LabeledBlossom n} (hlb : lb ∈ st.topLevel) {v : Fin n} (hv : v ∈ lb.blossom.verts) :
    st.findTop v = some lb := by
  unfold findTop
  cases h : st.topLevel.find? (fun x => decide (v ∈ x.blossom.verts)) with
  | none =>
    exact absurd (decide_eq_true hv) (by simpa using List.find?_eq_none.mp h lb hlb)
  | some lb' =>
    have hmem' := List.mem_of_find?_eq_some h
    have hv' : v ∈ lb'.blossom.verts :=
      of_decide_eq_true (List.find?_some
        (p := fun x : LabeledBlossom n => decide (v ∈ x.blossom.verts)) h)
    exact congrArg some (hp.unique_of_mem hmem' hlb hv' hv)

theorem isPartition_update {st : DualState n} (hp : st.IsPartition) (Δ : ℕ) :
    (st.update Δ).IsPartition := by
  refine ⟨?_, ?_, ?_⟩
  · intro lb' hlb'
    obtain ⟨lb, hlb, rfl⟩ := List.mem_map.mp hlb'
    exact (Blossom.structValid_updateTopWeight_iff lb.label Δ).mpr (hp.1 lb hlb)
  · simp only [update, List.pairwise_map]
    refine hp.2.1.imp fun {a b} hd => ?_
    simpa only [Blossom.verts_updateTopWeight] using hd
  · intro v
    obtain ⟨lb, hlb, hv⟩ := hp.2.2 v
    refine ⟨⟨lb.blossom.updateTopWeight lb.label Δ, lb.label⟩, List.mem_map_of_mem hlb, ?_⟩
    simpa only [Blossom.verts_updateTopWeight] using hv

theorem isPartition_of_update {st : DualState n} {Δ : ℕ} (hp : (st.update Δ).IsPartition) :
    st.IsPartition := by
  refine ⟨?_, ?_, ?_⟩
  · intro lb hlb
    exact (Blossom.structValid_updateTopWeight_iff lb.label Δ).mp
      (hp.1 _ (List.mem_map_of_mem hlb))
  · have hpw := hp.2.1
    simp only [update, List.pairwise_map] at hpw
    exact hpw.imp fun {a b} hd => by simpa only [Blossom.verts_updateTopWeight] using hd
  · intro v
    obtain ⟨lb', hlb', hv⟩ := hp.2.2 v
    obtain ⟨lb, hlb, rfl⟩ := List.mem_map.mp hlb'
    exact ⟨lb, hlb, by simpa only [Blossom.verts_updateTopWeight] using hv⟩

/-! ### Effective potential and edge dual update laws -/

private theorem sum_filter_oddSets_single (b : Blossom n) (hb : b.StructValid)
    (P : Finset (Fin n) → Bool) :
    (((b.toOddSets hb).filter fun B => P B.verts).map fun B => (B.weight : ℤ)).sum =
      ((b.oddSetEntries.filter fun p => P p.1).map fun p => (p.2 : ℤ)).sum := by
  have hmap : ∀ (l : List (Finset (Fin n) × ℕ)) (h : ∀ p ∈ l, Odd p.1.card),
      (((l.attach.map fun ⟨p, hp⟩ => (⟨p.1, p.2, h p hp⟩ : OddSet n)).filter
          fun B => P B.verts).map fun B => (B.weight : ℤ)).sum =
        ((l.filter fun p => P p.1).map fun p => (p.2 : ℤ)).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro h
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
        List.filter_cons]
      have htail : (List.map (fun x : {x // x ∈ l} =>
          OddSet.mk x.val.1 x.val.2 (h x.val (List.mem_cons_of_mem _ x.property))) l.attach) =
          l.attach.map fun ⟨q, hq⟩ => ⟨q.1, q.2, h q (List.mem_cons_of_mem _ hq)⟩ := rfl
      rw [htail]
      cases P p.1 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
  exact hmap b.oddSetEntries (Blossom.odd_card_of_mem_oddSetEntries hb)

private theorem sum_filter_flatMap_oddSets (st : DualState n) (hp : st.IsPartition)
    (P : Finset (Fin n) → Bool) :
    (((st.toOddSetDual hp).oddSets.filter fun B => P B.verts).map fun B => (B.weight : ℤ)).sum =
      (st.topLevel.map fun lb =>
        ((lb.blossom.oddSetEntries.filter fun p => P p.1).map fun p => (p.2 : ℤ)).sum).sum := by
  change (((st.topLevel.attach.flatMap fun ⟨lb, hlb⟩ => lb.blossom.toOddSets (hp.1 lb hlb)).filter
      fun B => P B.verts).map fun B => (B.weight : ℤ)).sum = _
  have haux : ∀ (l : List (LabeledBlossom n)) (h : ∀ lb ∈ l, lb.blossom.StructValid),
      (((l.attach.flatMap fun ⟨lb, hlb⟩ => lb.blossom.toOddSets (h lb hlb)).filter
          fun B => P B.verts).map fun B => (B.weight : ℤ)).sum =
        (l.map fun lb =>
          ((lb.blossom.oddSetEntries.filter fun p => P p.1).map fun p => (p.2 : ℤ)).sum).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons lb l ih =>
      intro h
      simp only [List.attach_cons, List.flatMap_cons, List.filter_append, List.map_append,
        List.sum_append, List.map_cons, List.sum_cons]
      rw [sum_filter_oddSets_single lb.blossom (h lb List.mem_cons_self) P]
      have htail : (List.map (fun x : {x // x ∈ l} =>
          (⟨x.val, List.mem_cons_of_mem lb x.property⟩ : {x // x ∈ lb :: l})) l.attach).flatMap
            (fun x => x.val.blossom.toOddSets (h x.val x.property)) =
          l.attach.flatMap
            fun ⟨x, hx⟩ => x.blossom.toOddSets (h x (List.mem_cons_of_mem _ hx)) := by
        rw [List.flatMap_map]
      rw [htail, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  exact haux st.topLevel hp.1

private theorem effPot_eq_topLevel_contrib (st : DualState n) (hp : st.IsPartition)
    {lb : LabeledBlossom n} (hlb : lb ∈ st.topLevel) {v : Fin n} (hv : v ∈ lb.blossom.verts) :
    (st.toOddSetDual hp).effPot v =
      st.vertexPot v +
        ((lb.blossom.oddSetEntries.filter fun p => decide (v ∈ p.1)).map
          fun p => (p.2 : ℤ)).sum := by
  rw [OddSetDual.effPot]
  have hsum := sum_filter_flatMap_oddSets st hp (fun s => decide (v ∈ s))
  change st.vertexPot v +
    (((st.toOddSetDual hp).oddSets.filter fun B => decide (v ∈ B.verts)).map
      fun B => (B.weight : ℤ)).sum = _
  rw [hsum]
  congr 1
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hlb
  have hp_pw := hp.2.1
  rw [hsplit, List.pairwise_append] at hp_pw
  have hzero : ∀ l : List (LabeledBlossom n), (∀ x ∈ l, v ∉ x.blossom.verts) →
      (l.map fun x =>
        ((x.blossom.oddSetEntries.filter fun p => decide (v ∈ p.1)).map
          fun p => (p.2 : ℤ)).sum).sum = 0 := fun l hl =>
    List.sum_eq_zero fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hnil : (x.blossom.oddSetEntries.filter fun p => decide (v ∈ p.1)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp_m hvp =>
          hl x hx (Blossom.subset_verts_of_mem_oddSetEntries hp_m (of_decide_eq_true hvp))
      simp [hnil]
  rw [hsplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    hzero l₁ (fun x hx hxv =>
      Finset.disjoint_left.mp (hp_pw.2.2 x hx lb List.mem_cons_self) hxv hv),
    hzero l₂ (fun x hx hxv =>
      Finset.disjoint_left.mp ((List.pairwise_cons.mp hp_pw.2.1).1 x hx) hv hxv)]
  omega

/-- **Effective potential update law**: `st.update Δ` shifts `effPot v` by `lb.label.sign * Δ`
for every vertex `v` in top-level blossom `lb`. -/
theorem effPot_update {st : DualState n} (hp : st.IsPartition) {Δ : ℕ}
    (hvalid : st.ValidInnerStep Δ) {lb : LabeledBlossom n} (hlb : lb ∈ st.topLevel)
    {v : Fin n} (hv : v ∈ lb.blossom.verts) :
    ((st.update Δ).toOddSetDual (isPartition_update hp Δ)).effPot v =
      (st.toOddSetDual hp).effPot v + lb.label.sign * (Δ : ℤ) := by
  have hp' := isPartition_update hp Δ
  let lb' : LabeledBlossom n := ⟨lb.blossom.updateTopWeight lb.label Δ, lb.label⟩
  have hv' : v ∈ lb'.blossom.verts := by simpa only [lb', Blossom.verts_updateTopWeight] using hv
  rw [effPot_eq_topLevel_contrib (st.update Δ) hp' (List.mem_map_of_mem hlb) hv',
    effPot_eq_topLevel_contrib st hp hlb hv]
  have hfind : st.findTop v = some lb := findTop_eq_some_of_mem hp hlb hv
  rcases lb with ⟨b, lbl⟩
  simp only [update, hfind]
  cases b with
  | leaf u =>
    cases lbl <;>
      simp only [Blossom.updateTopWeight, Blossom.oddSetEntries_leaf, List.filter_nil,
        List.map_nil, List.sum_nil, add_zero, BlossomLabel.sign, one_mul, neg_mul, zero_mul]
    omega
  | node w head tail =>
    have hv_node : v ∈ (Blossom.node w head tail).verts := hv
    simp only [Blossom.verts_node, List.map_cons] at hv_node
    cases lbl with
    | outer =>
      simp only [Blossom.updateTopWeight, Blossom.oddSetEntries_node, Blossom.verts_node,
        List.map_cons, List.filter_cons, hv_node, decide_true, ↓reduceIte, BlossomLabel.sign,
        one_mul, List.sum_cons, Nat.cast_add]
      omega
    | inner =>
      have hle : Δ ≤ w := hvalid ⟨Blossom.node w head tail, .inner⟩ hlb rfl
      simp only [Blossom.updateTopWeight, Blossom.oddSetEntries_node, Blossom.verts_node,
        List.map_cons, List.filter_cons, hv_node, decide_true, ↓reduceIte, BlossomLabel.sign,
        neg_mul, one_mul, List.sum_cons, Nat.cast_sub hle]
      omega
    | free =>
      simp only [Blossom.updateTopWeight, BlossomLabel.sign, zero_mul, add_zero]

/-- **Cross-blossom edge dual**: for vertices `u, v` in distinct top-level blossoms, no odd set in
`st` contains both `u` and `v`, so `edgeDual (u, v) = effPot u + effPot v`. -/
theorem edgeDual_eq_effPot_add_of_diff_blossom {st : DualState n} (hp : st.IsPartition)
    {lb₁ lb₂ : LabeledBlossom n} (h₁ : lb₁ ∈ st.topLevel) (h₂ : lb₂ ∈ st.topLevel)
    (hne : lb₁ ≠ lb₂) {u v : Fin n} (hu : u ∈ lb₁.blossom.verts) (hv : v ∈ lb₂.blossom.verts) :
    (st.toOddSetDual hp).edgeDual (u, v) =
      (st.toOddSetDual hp).effPot u + (st.toOddSetDual hp).effPot v := by
  rw [OddSetDual.edgeDual_eq_effPot_add_sub]
  have hnil : ((st.toOddSetDual hp).oddSets.filter fun B =>
      decide (s(u, v) ∈ B.verts.sym2)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro B hB
    simp only [toOddSetDual, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hB
    obtain ⟨lb, hlb, hBlb⟩ := hB
    intro hboth
    obtain ⟨huB, hvB⟩ := Finset.mk_mem_sym2_iff.mp (of_decide_eq_true hboth)
    have hsub := Blossom.subset_verts_of_mem_toOddSets (hp.1 lb hlb) hBlb
    have heq1 := hp.unique_of_mem h₁ hlb hu (hsub huB)
    have heq2 := hp.unique_of_mem h₂ hlb hv (hsub hvB)
    exact hne (heq1.trans heq2.symm)
  rw [hnil]
  simp

/-- **Cross-blossom edge dual update**: for vertices `u, v` in distinct top-level blossoms,
`edgeDual (u, v)` changes by `(lb₁.label.sign + lb₂.label.sign) * Δ`. -/
theorem edgeDual_update_diff_blossom {st : DualState n} (hp : st.IsPartition) {Δ : ℕ}
    (hvalid : st.ValidInnerStep Δ) {lb₁ lb₂ : LabeledBlossom n} (h₁ : lb₁ ∈ st.topLevel)
    (h₂ : lb₂ ∈ st.topLevel) (hne : lb₁ ≠ lb₂) {u v : Fin n}
    (hu : u ∈ lb₁.blossom.verts) (hv : v ∈ lb₂.blossom.verts) :
    ((st.update Δ).toOddSetDual (isPartition_update hp Δ)).edgeDual (u, v) =
      (st.toOddSetDual hp).edgeDual (u, v) + (lb₁.label.sign + lb₂.label.sign) * (Δ : ℤ) := by
  have hp' := isPartition_update hp Δ
  let lb₁' : LabeledBlossom n := ⟨lb₁.blossom.updateTopWeight lb₁.label Δ, lb₁.label⟩
  let lb₂' : LabeledBlossom n := ⟨lb₂.blossom.updateTopWeight lb₂.label Δ, lb₂.label⟩
  have h₁' : lb₁' ∈ (st.update Δ).topLevel := List.mem_map_of_mem h₁
  have h₂' : lb₂' ∈ (st.update Δ).topLevel := List.mem_map_of_mem h₂
  have hu' : u ∈ lb₁'.blossom.verts := by simpa only [lb₁', Blossom.verts_updateTopWeight] using hu
  have hv' : v ∈ lb₂'.blossom.verts := by simpa only [lb₂', Blossom.verts_updateTopWeight] using hv
  have hne' : lb₁' ≠ lb₂' := by
    intro heq
    have huv : u ∈ lb₂.blossom.verts := by
      have : u ∈ lb₂'.blossom.verts := heq ▸ hu'
      simpa only [lb₂', Blossom.verts_updateTopWeight] using this
    exact hne (hp.unique_of_mem h₁ h₂ hu huv)
  rw [edgeDual_eq_effPot_add_of_diff_blossom hp' h₁' h₂' hne' hu' hv',
    edgeDual_eq_effPot_add_of_diff_blossom hp h₁ h₂ hne hu hv,
    effPot_update hp hvalid h₁ hu, effPot_update hp hvalid h₂ hv, add_mul]
  omega

/-- **Intra-blossom edge dual invariance**: for any two distinct vertices `u, v` inside the same
top-level blossom `lb`, `edgeDual (u, v)` is completely unchanged by `st.update Δ`. -/
theorem edgeDual_update_same_blossom {st : DualState n} (hp : st.IsPartition) (Δ : ℕ)
    {lb : LabeledBlossom n} (hlb : lb ∈ st.topLevel) {u v : Fin n}
    (hu : u ∈ lb.blossom.verts) (hv : v ∈ lb.blossom.verts) (huv : u ≠ v) :
    ((st.update Δ).toOddSetDual (isPartition_update hp Δ)).edgeDual (u, v) =
      (st.toOddSetDual hp).edgeDual (u, v) := by
  have hp' := isPartition_update hp Δ
  have hnot_leaf : ∀ x, lb.blossom ≠ .leaf x := by
    intro x hx
    rw [hx, Blossom.verts_leaf] at hu hv
    exact huv ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)
  have hpot_eq : ∀ z, z ∈ lb.blossom.verts → (st.update Δ).vertexPot z = st.vertexPot z := by
    intro z hz
    simp only [update, findTop_eq_some_of_mem hp hlb hz]
    rcases lb with ⟨b, lbl⟩
    cases b with
    | leaf x => exact absurd rfl (hnot_leaf x)
    | node _ _ _ => rfl
  rw [OddSetDual.edgeDual, OddSetDual.edgeDual]
  change (st.update Δ).vertexPot u + (st.update Δ).vertexPot v +
      ((((st.update Δ).toOddSetDual hp').oddSets.filter
        fun B => SimpleGraph.crossesCut B.verts s(u, v)).map fun B => (B.weight : ℤ)).sum =
    st.vertexPot u + st.vertexPot v +
      (((st.toOddSetDual hp).oddSets.filter
        fun B => SimpleGraph.crossesCut B.verts s(u, v)).map fun B => (B.weight : ℤ)).sum
  rw [hpot_eq u hu, hpot_eq v hv,
    sum_filter_flatMap_oddSets (st.update Δ) hp' (fun s => SimpleGraph.crossesCut s s(u, v)),
    sum_filter_flatMap_oddSets st hp (fun s => SimpleGraph.crossesCut s s(u, v))]
  congr 1
  simp only [update, List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  by_cases hxlb : x = lb
  · subst hxlb
    rcases x with ⟨b, lbl⟩
    cases b with
    | leaf z => exact absurd rfl (hnot_leaf z)
    | node w head tail =>
      have hnc : SimpleGraph.crossesCut (Blossom.node w head tail).verts s(u, v) = false := by
        simp [SimpleGraph.crossesCut, hu, hv]
      rw [Blossom.verts_node] at hnc
      cases lbl <;>
        simp only [Blossom.updateTopWeight, Blossom.oddSetEntries_node, List.filter_cons,
          Blossom.verts_node, hnc, Bool.false_eq_true, ↓reduceIte]
  · have hnu : u ∉ x.blossom.verts := fun hux => hxlb (hp.unique_of_mem hx hlb hux hu)
    have hnv : v ∉ x.blossom.verts := fun hvx => hxlb (hp.unique_of_mem hx hlb hvx hv)
    have hnil : ∀ b : Blossom n, u ∉ b.verts → v ∉ b.verts →
        (b.oddSetEntries.filter fun p => SimpleGraph.crossesCut p.1 s(u, v)) = [] := by
      intro b hbu hbv
      rw [List.filter_eq_nil_iff]
      intro p hp_mem hc
      simp only [SimpleGraph.crossesCut, Sym2.lift_mk, bne_iff_ne, ne_eq, decide_eq_decide] at hc
      by_cases h1 : u ∈ p.1
      · exact hbu (Blossom.subset_verts_of_mem_oddSetEntries hp_mem h1)
      · have h2 : v ∈ p.1 := by
          by_contra h2
          exact hc (iff_of_false h1 h2)
        exact hbv (Blossom.subset_verts_of_mem_oddSetEntries hp_mem h2)
    rw [hnil _ (by simpa only [Blossom.verts_updateTopWeight] using hnu)
        (by simpa only [Blossom.verts_updateTopWeight] using hnv),
      hnil _ hnu hnv]

/-! ### Feasibility, parity, and dual magnitude bounds -/

/-- **Feasibility preservation**: if `Δ` respects inner blossom weights, outer–free slacks, and
outer–outer half-slacks, then `st.update Δ` preserves dual feasibility. -/
theorem isFeasible_update {st : DualState n} (hp : st.IsPartition) {c : Fin n → Fin n → ℤ}
    (hfeas : (st.toOddSetDual hp).IsFeasible c) {Δ : ℕ} (hvalid : st.ValidInnerStep Δ)
    (hOF : ∀ lb₁ ∈ st.topLevel, lb₁.label = .outer → ∀ lb₂ ∈ st.topLevel, lb₂.label = .free →
      ∀ u ∈ lb₁.blossom.verts, ∀ v ∈ lb₂.blossom.verts,
        (Δ : ℤ) ≤ c u v - (st.toOddSetDual hp).edgeDual (u, v))
    (hFO : ∀ lb₁ ∈ st.topLevel, lb₁.label = .free → ∀ lb₂ ∈ st.topLevel, lb₂.label = .outer →
      ∀ u ∈ lb₁.blossom.verts, ∀ v ∈ lb₂.blossom.verts,
        (Δ : ℤ) ≤ c u v - (st.toOddSetDual hp).edgeDual (u, v))
    (hOO : ∀ lb₁ ∈ st.topLevel, lb₁.label = .outer → ∀ lb₂ ∈ st.topLevel, lb₂.label = .outer →
      lb₁ ≠ lb₂ → ∀ u ∈ lb₁.blossom.verts, ∀ v ∈ lb₂.blossom.verts,
        2 * (Δ : ℤ) ≤ c u v - (st.toOddSetDual hp).edgeDual (u, v)) :
    ((st.update Δ).toOddSetDual (isPartition_update hp Δ)).IsFeasible c := by
  intro u v huv
  obtain ⟨lb₁, h₁, hu⟩ := hp.2.2 u
  obtain ⟨lb₂, h₂, hv⟩ := hp.2.2 v
  by_cases heq : lb₁ = lb₂
  · subst heq
    rw [edgeDual_update_same_blossom hp Δ h₁ hu hv huv]
    exact hfeas u v huv
  · rw [edgeDual_update_diff_blossom hp hvalid h₁ h₂ heq hu hv]
    have hf := hfeas u v huv
    cases hl1 : lb₁.label <;> cases hl2 : lb₂.label <;>
      simp only [BlossomLabel.sign]
    · have := hOO lb₁ h₁ hl1 lb₂ h₂ hl2 heq u hu v hv; omega
    · omega
    · have := hOF lb₁ h₁ hl1 lb₂ h₂ hl2 u hu v hv; omega
    · omega
    · omega
    · omega
    · have := hFO lb₁ h₁ hl1 lb₂ h₂ hl2 u hu v hv; omega
    · omega
    · omega

/-- **Parity preservation under dual update**: if all `outer` and `inner` vertices share a common
parity `p` of `effPot`, then after `st.update Δ` they still share a common parity of `effPot`. -/
theorem effPot_parity_update {st : DualState n} (hp : st.IsPartition) {Δ : ℕ}
    (hvalid : st.ValidInnerStep Δ) {p : Prop}
    (hpar : ∀ lb ∈ st.topLevel, lb.label ≠ .free →
      ∀ v ∈ lb.blossom.verts, Even ((st.toOddSetDual hp).effPot v) ↔ p) :
    ∀ lb' ∈ (st.update Δ).topLevel, lb'.label ≠ .free →
      ∀ v ∈ lb'.blossom.verts,
        Even (((st.update Δ).toOddSetDual (isPartition_update hp Δ)).effPot v) ↔
          (p ↔ Even (Δ : ℤ)) := by
  intro lb' hlb' hnf v hv'
  obtain ⟨lb, hlb, rfl⟩ := List.mem_map.mp hlb'
  have hv : v ∈ lb.blossom.verts := by simpa only [Blossom.verts_updateTopWeight] using hv'
  rw [effPot_update hp hvalid hlb hv]
  have hvp := hpar lb hlb hnf v hv
  cases hl : lb.label with
  | free => exact absurd hl hnf
  | outer =>
    simp only [BlossomLabel.sign, one_mul]
    rw [Int.even_add, hvp]
  | inner =>
    simp only [BlossomLabel.sign, neg_mul, one_mul]
    have hsub : (st.toOddSetDual hp).effPot v + -(Δ : ℤ) =
        (st.toOddSetDual hp).effPot v - (Δ : ℤ) := by omega
    rw [hsub, Int.even_sub, hvp]

/-- **Dual magnitude upper bound**: if `st` is feasible for `2 * δ` with `δ ≤ W` and two distinct
top-level blossoms contain vertices `r₁, r₂` with nonnegative `effPot`, then `effPot v ≤ 2 * W`
for every vertex `v : Fin n`. -/
theorem effPot_le_two_mul_bound {st : DualState n} (hp : st.IsPartition)
    {δ : Fin n → Fin n → ℕ} {W : ℕ} (hW : ∀ u v, δ u v ≤ W)
    (hfeas : (st.toOddSetDual hp).IsFeasible fun u v => 2 * (δ u v : ℤ))
    {lb₁ lb₂ : LabeledBlossom n} (h₁ : lb₁ ∈ st.topLevel) (h₂ : lb₂ ∈ st.topLevel)
    (hne : lb₁ ≠ lb₂) {r₁ r₂ : Fin n} (hr₁ : r₁ ∈ lb₁.blossom.verts) (hr₂ : r₂ ∈ lb₂.blossom.verts)
    (hpos₁ : 0 ≤ (st.toOddSetDual hp).effPot r₁) (hpos₂ : 0 ≤ (st.toOddSetDual hp).effPot r₂)
    (v : Fin n) :
    (st.toOddSetDual hp).effPot v ≤ 2 * (W : ℤ) := by
  obtain ⟨lb, hlb, hv⟩ := hp.2.2 v
  by_cases hlb1 : lb = lb₁
  · subst hlb1
    have hne_vr : v ≠ r₂ := fun h => hne (hp.unique_of_mem hlb h₂ hv (h ▸ hr₂))
    have hf : (st.toOddSetDual hp).edgeDual (v, r₂) ≤ 2 * (δ v r₂ : ℤ) := hfeas v r₂ hne_vr
    rw [edgeDual_eq_effPot_add_of_diff_blossom hp hlb h₂ hne hv hr₂] at hf
    have hle : (δ v r₂ : ℤ) ≤ (W : ℤ) := Nat.cast_le.mpr (hW v r₂)
    omega
  · have hne_vr : v ≠ r₁ := fun h => hlb1 (hp.unique_of_mem hlb h₁ hv (h ▸ hr₁))
    have hf : (st.toOddSetDual hp).edgeDual (v, r₁) ≤ 2 * (δ v r₁ : ℤ) := hfeas v r₁ hne_vr
    rw [edgeDual_eq_effPot_add_of_diff_blossom hp hlb h₁ hlb1 hv hr₁] at hf
    have hle : (δ v r₁ : ℤ) ≤ (W : ℤ) := Nat.cast_le.mpr (hW v r₁)
    omega

end DualState

/-! ### Invariance under zero-weight odd sets and permutations -/

namespace OddSetDual

/-- **Mod-2 slack integrality**: under `2 * δ` scaled costs, if `effPot u` and `effPot v` have
the same parity, then the slack `2 * δ u v - edgeDual (u, v)` is even, so `slack / 2` is exact. -/
theorem even_slack_of_same_effPot_parity {d : OddSetDual n} (δ : Fin n → Fin n → ℕ)
    {u v : Fin n} (hpar : Even (d.effPot u) ↔ Even (d.effPot v)) :
    Even (2 * (δ u v : ℤ) - d.edgeDual (u, v)) := by
  have hev : Even (d.edgeDual (u, v)) := (d.even_edgeDual_iff_effPot_parity u v).mpr hpar
  obtain ⟨k, hk⟩ := hev
  exact ⟨(δ u v : ℤ) - k, by omega⟩

private theorem sum_filter_weight_eq_sum_filter_pos (Bs : List (OddSet n))
    (p : OddSet n → Bool) :
    ((Bs.filter p).map fun B => (B.weight : ℤ)).sum =
      (((Bs.filter fun B => decide (0 < B.weight)).filter p).map fun B => (B.weight : ℤ)).sum := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.filter_cons]
    by_cases hw : 0 < B.weight
    · simp only [decide_eq_true hw, ↓reduceIte, List.filter_cons]
      cases hp : p B <;> simp [ih]
    · have h0 : B.weight = 0 := Nat.eq_zero_of_not_pos hw
      simp only [decide_eq_false hw, Bool.false_eq_true, ↓reduceIte]
      cases hp : p B <;> simp [h0, ih]

/-- Two `OddSetDual`s with the same vertex potentials and permuted positive-weight odd sets
(e.g. after contracting or expanding a zero-weight blossom shell or rerooting a blossom) assign
identical effective potentials to every vertex. -/
theorem effPot_eq_of_filter_pos_perm {d₁ d₂ : OddSetDual n}
    (hv : d₁.vertexPot = d₂.vertexPot)
    (hperm : (d₁.oddSets.filter fun B => decide (0 < B.weight)).Perm
      (d₂.oddSets.filter fun B => decide (0 < B.weight))) (v : Fin n) :
    d₁.effPot v = d₂.effPot v := by
  simp only [effPot, hv]
  rw [sum_filter_weight_eq_sum_filter_pos d₁.oddSets,
    sum_filter_weight_eq_sum_filter_pos d₂.oddSets,
    ((hperm.filter _).map fun B => (B.weight : ℤ)).sum_eq]

/-- Two `OddSetDual`s with the same vertex potentials and permuted positive-weight odd sets assign
identical `edgeDual` values to every edge. -/
theorem edgeDual_eq_of_filter_pos_perm {d₁ d₂ : OddSetDual n}
    (hv : d₁.vertexPot = d₂.vertexPot)
    (hperm : (d₁.oddSets.filter fun B => decide (0 < B.weight)).Perm
      (d₂.oddSets.filter fun B => decide (0 < B.weight))) (e : Fin n × Fin n) :
    d₁.edgeDual e = d₂.edgeDual e := by
  simp only [edgeDual, hv]
  rw [sum_filter_weight_eq_sum_filter_pos d₁.oddSets,
    sum_filter_weight_eq_sum_filter_pos d₂.oddSets,
    ((hperm.filter _).map fun B => (B.weight : ℤ)).sum_eq]

/-- Dual feasibility is preserved whenever vertex potentials are unchanged and positive-weight odd
sets are permuted (in particular under zero-weight contraction, expansion, and rerooting). -/
theorem isFeasible_iff_of_filter_pos_perm {d₁ d₂ : OddSetDual n}
    (hv : d₁.vertexPot = d₂.vertexPot)
    (hperm : (d₁.oddSets.filter fun B => decide (0 < B.weight)).Perm
      (d₂.oddSets.filter fun B => decide (0 < B.weight))) (c : Fin n → Fin n → ℤ) :
    d₁.IsFeasible c ↔ d₂.IsFeasible c := by
  simp only [IsFeasible, edgeDual_eq_of_filter_pos_perm hv hperm]

end OddSetDual

/-- Within any structurally valid blossom whose cycle edges all have even `edgeDual`, all vertices
have the same parity of `effPot`. -/
theorem effPot_parity_inside_blossom {d : OddSetDual n} :
    ∀ {b : Blossom n}, b.StructValid →
      (∀ e ∈ b.allEdges, Even (d.edgeDual e)) →
      ∀ u ∈ b.verts, ∀ v ∈ b.verts, Even (d.effPot u) ↔ Even (d.effPot v)
  | .leaf x, _, _, u, hu, v, hv => by
    rw [Blossom.verts_leaf, Finset.mem_singleton] at hu hv
    subst hu
    subst hv
    rfl
  | .node w head tail, hb, heven, u, hu, v, hv => by
    obtain ⟨_, hsub, _, halign, _⟩ := (Blossom.structValid_node_iff w head tail).mp hb
    set ring := head :: tail
    have hslot_par : ∀ s ∈ ring, ∀ x ∈ s.sub.verts, ∀ y ∈ s.sub.verts,
        Even (d.effPot x) ↔ Even (d.effPot y) := fun s hs => by
      have hsz := Blossom.sizeOf_sub_lt_node_of_mem w head tail hs
      exact effPot_parity_inside_blossom (hsub s hs) (fun e he =>
        heven e (by
          rw [Blossom.allEdges_node, List.mem_append]
          exact Or.inl (List.mem_flatMap.mpr ⟨s, hs, he⟩)))
    have hstep : ∀ (k : ℕ) (hk : k + 1 < ring.length),
        Even (d.effPot ring[k].sub.base) ↔ Even (d.effPot ring[k + 1].sub.base) := by
      intro k hk
      have hk0 : k < ring.length := by omega
      have ha := halign k hk0
      have hmod : (k + 1) % ring.length = k + 1 := Nat.mod_eq_of_lt hk
      simp only [hmod] at ha
      have he_mem : ring[k].edge.toPair ∈ (Blossom.node w head tail).allEdges := by
        rw [Blossom.allEdges_node, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨ring[k], List.getElem_mem hk0, rfl⟩)
      have hpar_e := (d.even_edgeDual_iff_effPot_parity _ _).mp (heven _ he_mem)
      have hp1 := hslot_par ring[k] (List.getElem_mem hk0) _ (Blossom.base_mem_verts _) _ ha.1
      have hp2 := hslot_par ring[k + 1] (List.getElem_mem hk) _ ha.2 _ (Blossom.base_mem_verts _)
      exact hp1.trans (hpar_e.trans hp2)
    have hto0 : ∀ (k : ℕ) (hk : k < ring.length),
        Even (d.effPot ring[k].sub.base) ↔ Even (d.effPot ring[0].sub.base) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; exact (hstep k hk).symm.trans (ih (by omega))
    obtain ⟨su, hsu, hus⟩ := Blossom.mem_verts_node_iff.mp hu
    obtain ⟨sv, hsv, hvs⟩ := Blossom.mem_verts_node_iff.mp hv
    obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hsu
    obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hsv
    exact (hslot_par _ (List.getElem_mem hiu) _ hus _ (Blossom.base_mem_verts _)).trans
      ((hto0 iu hiu).trans ((hto0 iv hiv).symm.trans
        (hslot_par _ (List.getElem_mem hiv) _ (Blossom.base_mem_verts _) _ hvs)))
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

/-! ### Non-vacuity witness -/

/-- Witness on `Fin 4`: an `outer` triangle blossom `{0, 1, 2}` (weight `1`) and a `free` leaf `3`
updated by `Δ = 1`. Vertex potentials stay unchanged inside the blossom, while `effPot` rises by
`+1` on `{0, 1, 2}`, stays fixed on `3`, internal edge duals stay unchanged, and cross edges rise by
`+1`. -/
private example :
    let tri : Blossom 4 :=
      Blossom.node 1 ⟨Blossom.leaf 0, ⟨0, 1⟩⟩ [⟨Blossom.leaf 1, ⟨1, 2⟩⟩, ⟨Blossom.leaf 2, ⟨2, 0⟩⟩]
    let st : DualState 4 := ⟨fun _ => 2, [⟨tri, .outer⟩, ⟨Blossom.leaf 3, .free⟩]⟩
    ∃ hp : st.IsPartition,
      let hp' := DualState.isPartition_update hp 1
      ((st.update 1).toOddSetDual hp').effPot 0 = (st.toOddSetDual hp).effPot 0 + 1 ∧
      ((st.update 1).toOddSetDual hp').effPot 3 = (st.toOddSetDual hp).effPot 3 ∧
      ((st.update 1).toOddSetDual hp').edgeDual (0, 1) = (st.toOddSetDual hp).edgeDual (0, 1) ∧
      ((st.update 1).toOddSetDual hp').edgeDual (0, 3) =
        (st.toOddSetDual hp).edgeDual (0, 3) + 1 := by
  intro tri st
  have htv : tri.verts = {0, 1, 2} := by
    simp only [tri, Blossom.verts_node, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, Blossom.verts_leaf, Finset.union_empty]
    decide
  have htri : tri.StructValid := by
    rw [Blossom.structValid_node_iff]
    refine ⟨by decide, ?_, ?_, ?_,
      ⟨by simp [Blossom.base_leaf], by simp [Blossom.base_leaf], trivial⟩⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> exact Blossom.structValid_leaf _
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, false_implies, implies_true, and_true, forall_eq_or_imp, forall_eq,
        Blossom.verts_leaf]
      decide
    · intro k hk
      match k, hk with
      | 0, _ | 1, _ | 2, _ => simp [Blossom.verts_leaf]
  have hp : st.IsPartition := by
    refine ⟨?_, ?_, ?_⟩
    · intro lb hlb
      simp only [st, List.mem_cons, List.not_mem_nil, or_false] at hlb
      rcases hlb with rfl | rfl
      · exact htri
      · exact Blossom.structValid_leaf 3
    · simp only [st, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, false_implies, implies_true, and_true, forall_eq, htv,
        Blossom.verts_leaf]
      decide
    · intro v
      match v with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        exact ⟨⟨tri, .outer⟩, by simp [st], by rw [htv]; simp⟩
      | ⟨3, _⟩ => exact ⟨⟨Blossom.leaf 3, .free⟩, by simp [st], by simp [Blossom.verts_leaf]⟩
  have hvalid : st.ValidInnerStep 1 := by
    intro lb hlb hinner
    simp only [st, List.mem_cons, List.not_mem_nil, or_false] at hlb
    rcases hlb with rfl | rfl <;> cases hinner
  have h0 : (0 : Fin 4) ∈ tri.verts := by rw [htv]; decide
  have h1 : (1 : Fin 4) ∈ tri.verts := by rw [htv]; decide
  have h3 : (3 : Fin 4) ∈ (Blossom.leaf (3 : Fin 4)).verts := by simp [Blossom.verts_leaf]
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · have h := DualState.effPot_update hp hvalid (lb := ⟨tri, .outer⟩) (by simp [st]) h0
    simpa [BlossomLabel.sign] using h
  · have h := DualState.effPot_update hp hvalid (lb := ⟨Blossom.leaf 3, .free⟩) (by simp [st]) h3
    simpa [BlossomLabel.sign] using h
  · exact DualState.edgeDual_update_same_blossom hp 1 (lb := ⟨tri, .outer⟩) (by simp [st])
      h0 h1 (by decide)
  · have hne : (⟨tri, .outer⟩ : LabeledBlossom 4) ≠ ⟨Blossom.leaf 3, .free⟩ := by simp
    have h := DualState.edgeDual_update_diff_blossom hp hvalid (lb₁ := ⟨tri, .outer⟩)
      (lb₂ := ⟨Blossom.leaf 3, .free⟩) (by simp [st]) (by simp [st]) hne h0 h3
    simpa [BlossomLabel.sign] using h

end Cslib.Algorithms.Lean.Matching
