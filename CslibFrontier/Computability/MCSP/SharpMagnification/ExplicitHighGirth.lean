/-
Copyright (c) 2026 Dan Borkhus, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification.HighGirthDetector
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic Polynomial-Time Greedy High-Girth Graphs (Chandran / CLY22)

This module turns the existential greedy high-girth graph construction of `HighGirthDetector.lean`
(`exists_highGirth_simpleGraph`) into a deterministic, executable, polynomial-time computable
edge-list generator `greedyHighGirthEdges (m d g E : ℕ) : List (ℕ × ℕ)`:

1. At each of `E` steps, `greedyHighGirthStep` picks the least vertex `u < m` of degree `< 2 * d`,
   computes its closed ball of radius `g - 2` by `g - 2` breadth-first expansion steps
   (`edgeListBall`), and picks the least vertex `v < m` of degree `< 2 * d` outside that ball,
   appending `(u, v)`.
2. Whenever `3 ≤ g`, `(2 * d + 1) ^ (g - 2) ≤ m / 2`, and `E ≤ d * m / 2`, `greedyHighGirthEdges`
   outputs exactly `E` distinct non-loop edges in `Fin m` forming a simple graph
   `graphOfEdgeList m (greedyHighGirthEdges m d g E)` with `E` edges, maximum degree `≤ 2 * d`,
   and girth at least `g` (`greedyHighGirthEdges_spec`).
3. `computableInPolyTime_greedyHighGirthEdges` certifies that `greedyHighGirthEdges` is
   `ComputableInPolyTime` on unary `(m, d, g, E)`.

## References

* L. S. Chandran, *A High Girth Graph Construction*, SIAM J. Discrete Math. 16(3), 366–370, 2003.
* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### Executable greedy high-girth graph construction -/

section GreedyDefs

/-- Number of edges in `edges` incident to vertex `v`. -/
@[expose] def edgeListDeg (edges : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  edges.countP fun e => e.1 == v || e.2 == v

/-- One breadth-first expansion step of a vertex indicator word `cur` of length `m` along
`edges`. -/
@[expose] def edgeListBallStep (m : ℕ) (edges : List (ℕ × ℕ)) (cur : List Bool) : List Bool :=
  (List.range m).map fun v =>
    cur.getD v false ||
      edges.any fun e =>
        (e.1 == v && cur.getD e.2 false) || (e.2 == v && cur.getD e.1 false)

/-- Indicator bit-list of length `m` for the closed ball of radius `r` around `u` in `edges`. -/
@[expose] def edgeListBall (m : ℕ) (edges : List (ℕ × ℕ)) (u r : ℕ) : List Bool :=
  (List.range r).foldl (fun cur _ => edgeListBallStep m edges cur)
    ((List.range m).map fun v => v == u)

/-- One greedy high-girth edge-addition step on `m` vertices with degree cap `2 * d` and target
girth `g`. -/
@[expose] def greedyHighGirthStep (m d g : ℕ) (edges : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let u := ((List.range m).find? fun v => decide (edgeListDeg edges v < 2 * d)).getD 0
  let ball := edgeListBall m edges u (g - 2)
  let v := ((List.range m).find? fun w =>
    decide (edgeListDeg edges w < 2 * d) && !ball.getD w false).getD 0
  edges ++ [(u, v)]

/-- Deterministic greedy list of `E` high-girth edges on vertex set `{0, …, m - 1}`. -/
@[expose] def greedyHighGirthEdges (m d g E : ℕ) : List (ℕ × ℕ) :=
  (List.range E).foldl (fun edges _ => greedyHighGirthStep m d g edges) []

/-- `edgeListBallStep` preserves length `m`. -/
@[simp, scoped grind =]
theorem length_edgeListBallStep (m : ℕ) (edges : List (ℕ × ℕ)) (cur : List Bool) :
    (edgeListBallStep m edges cur).length = m := by
  simp [edgeListBallStep]

/-- `edgeListBall` outputs a bit-list of length `m`. -/
@[simp, scoped grind =]
theorem length_edgeListBall (m : ℕ) (edges : List (ℕ × ℕ)) (u r : ℕ) :
    (edgeListBall m edges u r).length = m := by
  induction r with
  | zero => simp [edgeListBall]
  | succ r ih =>
    simpa only [edgeListBall, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      using length_edgeListBallStep m edges _

/-- `greedyHighGirthEdges m d g E` always has length `E`. -/
@[simp, scoped grind =]
theorem length_greedyHighGirthEdges (m d g E : ℕ) :
    (greedyHighGirthEdges m d g E).length = E := by
  induction E with
  | zero => rfl
  | succ E ih =>
    simp only [greedyHighGirthEdges, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, greedyHighGirthStep, List.length_append, List.length_singleton]
    exact congrArg (· + 1) ih

private theorem find?_range_getD_le (m : ℕ) (p : ℕ → Bool) :
    ((List.range m).find? p).getD 0 ≤ m := by
  cases hf : (List.range m).find? p with
  | none => simp
  | some x =>
    have hx := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    simp only [Option.getD_some]
    omega

private theorem greedyHighGirthEdges_mem_le (m d g E : ℕ) :
    ∀ e ∈ greedyHighGirthEdges m d g E, e.1 ≤ m ∧ e.2 ≤ m := by
  induction E with
  | zero => simp [greedyHighGirthEdges]
  | succ E ih =>
    intro e he
    simp only [greedyHighGirthEdges, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, greedyHighGirthStep, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ih e he
    · exact ⟨find?_range_getD_le m _, find?_range_getD_le m _⟩

end GreedyDefs

/-! ### Graph semantics and correctness invariant -/

section GreedySpec

/-- Simple graph on `Fin m` induced by an edge list `edges : List (ℕ × ℕ)`. -/
@[expose] def graphOfEdgeList (m : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin m) where
  Adj x y := x ≠ y ∧ ∃ e ∈ edges, (e.1 = x.val ∧ e.2 = y.val) ∨ (e.1 = y.val ∧ e.2 = x.val)
  symm := { symm := fun _ _ ⟨hne, e, he, h⟩ => ⟨hne.symm, e, he, h.symm⟩ }
  loopless := { irrefl := fun _ ⟨h, _⟩ => h rfl }

private theorem graphOfEdgeList_nil (m : ℕ) : graphOfEdgeList m [] = ⊥ := by
  ext x y
  simp [graphOfEdgeList]

private theorem graphOfEdgeList_append_singleton {m : ℕ} (edges : List (ℕ × ℕ))
    {u v : Fin m} (huv : u ≠ v) :
    graphOfEdgeList m (edges ++ [(u.val, v.val)]) =
      graphOfEdgeList m edges ⊔ SimpleGraph.edge u v := by
  ext x y
  simp only [graphOfEdgeList, SimpleGraph.sup_adj, SimpleGraph.edge, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨hxy, e, he | rfl, hdir⟩
    · exact Or.inl ⟨hxy, e, he, hdir⟩
    · refine Or.inr ⟨?_, hxy⟩
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
      · exact Or.inr ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩
  · rintro (⟨hxy, e, he, hdir⟩ | ⟨hpair, hxy⟩)
    · exact ⟨hxy, e, Or.inl he, hdir⟩
    · refine ⟨hxy, (u.val, v.val), Or.inr rfl, ?_⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

private def ValidEdgeList (m : ℕ) (edges : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ edges, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) ∧
  (∀ i j (hi : i < edges.length) (hj : j < edges.length),
    s(edges[i].1, edges[i].2) = s(edges[j].1, edges[j].2) → i = j)

open Classical in
private theorem edgeListDeg_eq_degree {m : ℕ} {edges : List (ℕ × ℕ)} (hV : ValidEdgeList m edges)
    (v : Fin m) : edgeListDeg edges v.val = (graphOfEdgeList m edges).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, edgeListDeg]
  have hcount : edges.countP (fun e => e.1 == v.val || e.2 == v.val) =
      (Finset.univ.filter fun i : Fin edges.length =>
        edges[i.val].1 = v.val ∨ edges[i.val].2 = v.val).card := by
    rw [List.countP_eq_length_filter]
    have hbij : (Finset.univ.filter fun i : Fin edges.length =>
        edges[i.val].1 = v.val ∨ edges[i.val].2 = v.val).card =
        ((List.finRange edges.length).filter fun i =>
          edges[i.val].1 == v.val || edges[i.val].2 == v.val).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1
      ext i
      simp
    rw [hbij]
    have hmap : edges.filter (fun e => e.1 == v.val || e.2 == v.val) =
        ((List.finRange edges.length).filter fun i =>
          edges[i.val].1 == v.val || edges[i.val].2 == v.val).map fun i => edges[i.val] := by
      conv_lhs => rw [← List.ofFn_get edges, List.ofFn_eq_map]
      rw [List.filter_map]
      rfl
    rw [hmap, List.length_map]
  rw [hcount]
  refine Finset.card_bij
    (fun i hi =>
      let e := edges[i.val]
      if e.1 = v.val then ⟨e.2, (hV.1 e (List.getElem_mem i.isLt)).2.1⟩
      else ⟨e.1, (hV.1 e (List.getElem_mem i.isLt)).1⟩)
    ?_ ?_ ?_
  · intro i hi
    have hmem := List.getElem_mem i.isLt
    have ⟨h1, h2, hne⟩ := hV.1 edges[i.val] hmem
    have hinc := (mem_filter.mp hi).2
    rw [SimpleGraph.mem_neighborFinset]
    dsimp only
    split_ifs with he1
    · exact ⟨fun h => hne (he1.trans (congrArg Fin.val h)), _, hmem, Or.inl ⟨he1, rfl⟩⟩
    · have he2 : edges[i.val].2 = v.val := hinc.resolve_left he1
      exact ⟨fun h => hne ((congrArg Fin.val h).symm.trans he2.symm), _, hmem, Or.inr ⟨rfl, he2⟩⟩
  · intro i hi j hj heq
    have hi_inc := (mem_filter.mp hi).2
    have hj_inc := (mem_filter.mp hj).2
    have hsym : s(edges[i.val].1, edges[i.val].2) = s(edges[j.val].1, edges[j.val].2) := by
      dsimp only at heq
      split_ifs at heq with h1 h2 h2 <;>
        (have hval : _ := congrArg Fin.val heq; dsimp only at hval)
      · rw [h1, h2, hval]
      · rw [h1, hj_inc.resolve_left h2, hval, Sym2.eq_swap]
      · rw [hi_inc.resolve_left h1, h2, hval, Sym2.eq_swap]
      · rw [hi_inc.resolve_left h1, hj_inc.resolve_left h2, hval]
    exact Fin.ext (hV.2 i.val j.val i.isLt j.isLt hsym)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨hvw, e, he, hdir⟩ := hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    refine ⟨⟨i, hi⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · dsimp only
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : edges[i].1 = v.val := h1
        simp only [h1', ↓reduceIte]
        exact Fin.ext h2
      · have hne : edges[i].1 ≠ v.val := fun h => hvw (Fin.ext (h1.symm.trans h)).symm
        simp only [hne, ↓reduceIte]
        exact Fin.ext h1

private theorem edgeListBall_spec {m : ℕ} {edges : List (ℕ × ℕ)} (hV : ValidEdgeList m edges)
    (u : Fin m) (r : ℕ) (v : Fin m) :
    (edgeListBall m edges u.val r).getD v.val false = true ↔
      (graphOfEdgeList m edges).edist u v ≤ (r : ℕ∞) := by
  induction r generalizing v with
  | zero =>
    rw [edgeListBall, List.range_zero, List.foldl_nil, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_map, List.getElem_range]
    simp only [beq_iff_eq, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
    exact ⟨fun h => (Fin.ext h).symm, fun h => congrArg Fin.val h.symm⟩
  | succ r ih =>
    let prev := edgeListBall m edges u.val r
    have hstep : (edgeListBall m edges u.val (r + 1)).getD v.val false =
        (prev.getD v.val false ||
          edges.any fun e =>
            (e.1 == v.val && prev.getD e.2 false) || (e.2 == v.val && prev.getD e.1 false)) := by
      simp only [edgeListBall, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        edgeListBallStep, prev]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        List.getElem_map, List.getElem_range]
    rw [hstep, Bool.or_eq_true, List.any_eq_true, ih v]
    constructor
    · rintro (hle | ⟨e, he, hdir⟩)
      · exact hle.trans (by exact_mod_cast Nat.le_succ r)
      · have ⟨h1, h2, hne⟩ := hV.1 e he
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdir
        rcases hdir with ⟨hv1, hp⟩ | ⟨hv2, hp⟩
        · have hw := (ih ⟨e.2, h2⟩).mp hp
          have hadj : (graphOfEdgeList m edges).Adj ⟨e.2, h2⟩ v :=
            ⟨fun h => hne (hv1.trans (congrArg Fin.val h).symm), e, he, Or.inr ⟨hv1, rfl⟩⟩
          exact ((graphOfEdgeList m edges).edist_triangle (v := ⟨e.2, h2⟩)).trans
            (add_le_add hw ((graphOfEdgeList m edges).edist_le hadj.toWalk))
        · have hw := (ih ⟨e.1, h1⟩).mp hp
          have hadj : (graphOfEdgeList m edges).Adj ⟨e.1, h1⟩ v :=
            ⟨fun h => hne ((congrArg Fin.val h).trans hv2.symm), e, he, Or.inl ⟨rfl, hv2⟩⟩
          exact ((graphOfEdgeList m edges).edist_triangle (v := ⟨e.1, h1⟩)).trans
            (add_le_add hw ((graphOfEdgeList m edges).edist_le hadj.toWalk))
    · intro hle
      obtain ⟨p, hp⟩ := (graphOfEdgeList m edges).exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (by simp) hle)
      have hplen : p.length ≤ r + 1 := by
        rw [← hp] at hle
        exact_mod_cast hle
      cases hrev : p.reverse with
      | nil =>
        exact Or.inl (by simp)
      | @cons _ w _ hadj q =>
        have hqlen : q.reverse.length ≤ r := by
          have hlen := congrArg SimpleGraph.Walk.length hrev
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hlen
          rw [SimpleGraph.Walk.length_reverse]
          omega
        have hw_dist : (graphOfEdgeList m edges).edist u w ≤ (r : ℕ∞) :=
          ((graphOfEdgeList m edges).edist_le q.reverse).trans (by exact_mod_cast hqlen)
        obtain ⟨_, e, he, hdir⟩ := hadj
        refine Or.inr ⟨e, he, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, by rw [h2]; exact (ih w).mpr hw_dist⟩
        · exact Or.inr ⟨h2, by rw [h1]; exact (ih w).mpr hw_dist⟩

open Classical in
private theorem card_edgeFinset_graphOfEdgeList {m : ℕ} {edges : List (ℕ × ℕ)}
    (hV : ValidEdgeList m edges) :
    (graphOfEdgeList m edges).edgeFinset.card = edges.length := by
  rw [← Fintype.card_fin edges.length]
  symm
  refine Finset.card_bij
    (fun (i : Fin edges.length) _ =>
      let e := edges[i.val]
      s(⟨e.1, (hV.1 e (List.getElem_mem i.isLt)).1⟩,
        ⟨e.2, (hV.1 e (List.getElem_mem i.isLt)).2.1⟩))
    ?_ ?_ ?_
  · intro i _
    have hmem := List.getElem_mem i.isLt
    have ⟨h1, h2, hne⟩ := hV.1 edges[i.val] hmem
    rw [SimpleGraph.mem_edgeFinset]
    exact ⟨fun h => hne (congrArg Fin.val h), edges[i.val], hmem, Or.inl ⟨rfl, rfl⟩⟩
  · intro i _ j _ heq
    have hsym : s(edges[i.val].1, edges[i.val].2) = s(edges[j.val].1, edges[j.val].2) := by
      rw [Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
      · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    exact Fin.ext (hV.2 i.val j.val i.isLt j.isLt hsym)
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨_, edge, hedge, hdir⟩ := he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hedge
      refine ⟨⟨i, hi⟩, mem_univ _, ?_⟩
      rw [Sym2.eq_iff]
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩

open Classical in
private theorem greedyHighGirthStep_invariant {m d g : ℕ} (hg : 3 ≤ g)
    (hball : (2 * d + 1) ^ (g - 2) ≤ m / 2) {edges : List (ℕ × ℕ)}
    (hV : ValidEdgeList m edges) (hE : edges.length < d * m / 2)
    (hdeg : ∀ v, (graphOfEdgeList m edges).degree v ≤ 2 * d)
    (hcyc : (g : ℕ∞) ≤ (graphOfEdgeList m edges).egirth) :
    let edges' := greedyHighGirthStep m d g edges
    ValidEdgeList m edges' ∧
      (∀ v, (graphOfEdgeList m edges').degree v ≤ 2 * d) ∧
      (g : ℕ∞) ≤ (graphOfEdgeList m edges').egirth := by
  let G := graphOfEdgeList m edges
  have hcard : G.edgeFinset.card = edges.length := card_edgeFinset_graphOfEdgeList hV
  obtain ⟨u₀, _, _, hu₀, _, _⟩ := exists_lowDeg_pair G hdeg (hcard ▸ hE) hball
  obtain ⟨uNat, hu_find⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun w => decide (edgeListDeg edges w < 2 * d))).mpr
      ⟨u₀.val, List.mem_range.mpr u₀.isLt, decide_eq_true (by rwa [edgeListDeg_eq_degree hV u₀])⟩)
  let u : Fin m := ⟨uNat, List.mem_range.mp (List.mem_of_find?_eq_some hu_find)⟩
  have hdu : G.degree u < 2 * d := by
    rw [← edgeListDeg_eq_degree hV u]
    exact of_decide_eq_true (List.find?_some (p := fun v => decide (edgeListDeg edges v < 2 * d))
      hu_find)
  obtain ⟨v₀, hv₀_deg, hv₀_ball⟩ := exists_lowDeg_outside_ball G hdeg (hcard ▸ hE) hball u
  obtain ⟨vNat, hv_find⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun w => decide (edgeListDeg edges w < 2 * d) &&
      !(edgeListBall m edges uNat (g - 2)).getD w false)).mpr
      ⟨v₀.val, List.mem_range.mpr v₀.isLt, (Bool.and_eq_true _ _).mpr
        ⟨decide_eq_true (by rwa [edgeListDeg_eq_degree hV v₀]),
          by
            rw [Bool.not_eq_true', Bool.eq_false_iff]
            exact fun h => hv₀_ball ((edgeListBall_spec hV u (g - 2) v₀).mp h)⟩⟩)
  let v : Fin m := ⟨vNat, List.mem_range.mp (List.mem_of_find?_eq_some hv_find)⟩
  have hv_prop := Bool.and_eq_true _ _ |>.mp (List.find?_some
    (p := fun w => decide (edgeListDeg edges w < 2 * d) &&
      !(edgeListBall m edges uNat (g - 2)).getD w false) hv_find)
  have hdv : G.degree v < 2 * d := by
    rw [← edgeListDeg_eq_degree hV v]
    exact of_decide_eq_true hv_prop.1
  have hdist : v ∉ SimpleGraph.closedBall G u (g - 2) := fun hmem => by
    have htrue := (edgeListBall_spec hV u (g - 2) v).mpr hmem
    have hfalse : (edgeListBall m edges uNat (g - 2)).getD vNat false = false := by
      simpa using hv_prop.2
    rw [htrue] at hfalse
    cases hfalse
  have huv : u ≠ v := fun he => hdist (by
    rw [← he]
    simp [SimpleGraph.closedBall])
  have hnot_adj : ¬ G.Adj u v := fun hadj =>
    hdist ((G.edist_le hadj.toWalk).trans (by exact_mod_cast (by omega : 1 ≤ g - 2)))
  have hstep_eq : greedyHighGirthStep m d g edges = edges ++ [(u.val, v.val)] := by
    simp only [greedyHighGirthStep, hu_find, hv_find, Option.getD_some, u, v]
  have hgraph_eq : graphOfEdgeList m (greedyHighGirthStep m d g edges) =
      G ⊔ SimpleGraph.edge u v := hstep_eq ▸ graphOfEdgeList_append_singleton edges huv
  refine ⟨?_, fun w => ?_, hgraph_eq ▸ noShortCycle_sup_edge G hcyc hdist⟩
  · rw [hstep_eq]
    refine ⟨fun e he => (List.mem_append.mp he).elim (hV.1 e) fun h =>
      (List.mem_singleton.mp h) ▸ ⟨u.isLt, v.isLt, fun h' => huv (Fin.ext h')⟩,
      fun i j hi hj hsym => ?_⟩
    wlog hle : i ≤ j generalizing i j
    · exact (this j i hj hi hsym.symm (by omega)).symm
    rw [List.length_append, List.length_singleton] at hi hj
    by_cases hj' : j < edges.length
    · simp only [List.getElem_append_left (by omega : i < edges.length),
        List.getElem_append_left hj'] at hsym
      exact hV.2 i j (by omega) hj' hsym
    · by_cases hi' : i < edges.length
      · have hjeq : j = edges.length := by omega
        subst hjeq
        simp only [List.getElem_append_left hi', List.getElem_append_right (le_refl _),
          Nat.sub_self, List.getElem_singleton] at hsym
        exact (hnot_adj ⟨huv, edges[i], List.getElem_mem hi', Sym2.eq_iff.mp hsym⟩).elim
      · omega
  · rw [hgraph_eq]
    convert degree_sup_edge_le G hdeg huv hdu hdv w

/-- Edge map `Fin E → Sym2 (Fin m)` read directly from `greedyHighGirthEdges m d g E`. -/
@[expose] def greedyHighGirthEdgeMap (m d g E : ℕ) (hm : 0 < m) (i : Fin E) : Sym2 (Fin m) :=
  let e := (greedyHighGirthEdges m d g E).getD i.val (0, 0)
  s(⟨e.1 % m, Nat.mod_lt _ hm⟩, ⟨e.2 % m, Nat.mod_lt _ hm⟩)

open Classical in
/-- **Correctness of `greedyHighGirthEdges`:** whenever `3 ≤ g`, `(2 * d + 1) ^ (g - 2) ≤ m / 2`,
and `E ≤ d * m / 2`, the deterministic edge list `greedyHighGirthEdges m d g E` induces a simple
graph on `Fin m` with `E` edges, maximum degree `≤ 2 * d`, girth `≥ g`, and an injective edge map
`greedyHighGirthEdgeMap`. -/
theorem greedyHighGirthEdges_spec {m d g E : ℕ} (hm : 0 < m) (hg : 3 ≤ g)
    (hball : (2 * d + 1) ^ (g - 2) ≤ m / 2) (hE : E ≤ d * m / 2) :
    let edges := greedyHighGirthEdges m d g E
    let G := graphOfEdgeList m edges
    (∀ e ∈ edges, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) ∧
    G.edgeFinset.card = E ∧
    (∀ v, G.degree v ≤ 2 * d) ∧
    (g : ℕ∞) ≤ G.egirth ∧
    Function.Injective (greedyHighGirthEdgeMap m d g E hm) ∧
    (∀ i : Fin E, greedyHighGirthEdgeMap m d g E hm i ∈ G.edgeSet) := by
  have hinv : ∀ k ≤ E,
      let edges := greedyHighGirthEdges m d g k
      ValidEdgeList m edges ∧ (∀ v, (graphOfEdgeList m edges).degree v ≤ 2 * d) ∧
        (g : ℕ∞) ≤ (graphOfEdgeList m edges).egirth := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨⟨by simp [greedyHighGirthEdges], by simp [greedyHighGirthEdges]⟩,
        fun v => by
          rw [greedyHighGirthEdges, List.range_zero, List.foldl_nil, graphOfEdgeList_nil]
          simp, ?_⟩
      rw [greedyHighGirthEdges, List.range_zero, List.foldl_nil, graphOfEdgeList_nil]
      refine SimpleGraph.le_egirth.mpr fun u p hp => ?_
      cases p with
      | nil => have h3 := hp.three_le_length; simp at h3
      | cons hadj _ => exact hadj.elim
    | succ k ih =>
      obtain ⟨hV, hdeg, hcyc⟩ := ih (Nat.le_of_succ_le hk)
      have hlen : (greedyHighGirthEdges m d g k).length < d * m / 2 := by
        rw [length_greedyHighGirthEdges]; omega
      have hnext : greedyHighGirthEdges m d g (k + 1) =
          greedyHighGirthStep m d g (greedyHighGirthEdges m d g k) := by
        simp [greedyHighGirthEdges, List.range_succ]
      rw [hnext]
      exact greedyHighGirthStep_invariant hg hball hV hlen hdeg hcyc
  obtain ⟨hV, hdeg, hcyc⟩ := hinv E le_rfl
  let edges := greedyHighGirthEdges m d g E
  have hlen : edges.length = E := length_greedyHighGirthEdges m d g E
  have hget : ∀ i : Fin E,
      greedyHighGirthEdgeMap m d g E hm i =
        s(⟨edges[i.val]'(hlen.symm ▸ i.isLt) |>.1,
            (hV.1 _ (List.getElem_mem (hlen.symm ▸ i.isLt))).1⟩,
          ⟨edges[i.val]'(hlen.symm ▸ i.isLt) |>.2,
            (hV.1 _ (List.getElem_mem (hlen.symm ▸ i.isLt))).2.1⟩) := fun i => by
    have hi : i.val < edges.length := hlen.symm ▸ i.isLt
    have ⟨h1, h2, _⟩ := hV.1 edges[i.val] (List.getElem_mem hi)
    have hd : (greedyHighGirthEdges m d g E).getD i.val (0, 0) = edges[i.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [greedyHighGirthEdgeMap, hd, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  refine ⟨hV.1, (card_edgeFinset_graphOfEdgeList hV).trans hlen, hdeg, hcyc, fun i j heq => ?_,
    fun i => ?_⟩
  · rw [hget i, hget j, Sym2.eq_iff] at heq
    have hsym : s(edges[i.val]'(hlen.symm ▸ i.isLt) |>.1,
        edges[i.val]'(hlen.symm ▸ i.isLt) |>.2) =
        s(edges[j.val]'(hlen.symm ▸ j.isLt) |>.1,
          edges[j.val]'(hlen.symm ▸ j.isLt) |>.2) := by
      rw [Sym2.eq_iff]
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
      · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    exact Fin.ext (hV.2 i.val j.val (hlen.symm ▸ i.isLt) (hlen.symm ▸ j.isLt) hsym)
  · rw [hget i]
    have hi : i.val < edges.length := hlen.symm ▸ i.isLt
    have hmem : edges[i.val]'hi ∈ edges := List.getElem_mem hi
    exact ⟨fun h => (hV.1 _ hmem).2.2 (congrArg Fin.val h), _, hmem, Or.inl ⟨rfl, rfl⟩⟩

end GreedySpec

/-! ### Polynomial-time certificate for `greedyHighGirthEdges` -/

section GreedyPolyTime

@[local fun_prop]
private theorem polyTime_edgeListDeg {α : Type} {encIn : α ↪ List Bool}
    {es : α → List (ℕ × ℕ)} {v : α → ℕ}
    (hes : ComputableInPolyTime es encIn (encList (encProd encUnary encUnary)))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a => edgeListDeg (es a) (v a)) encIn encUnary := by
  unfold edgeListDeg
  polytime

private theorem polyTime_edgeListBallStep :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × List Bool => edgeListBallStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList (encProd encUnary encUnary))) encBits) encBits := by
  unfold edgeListBallStep
  polytime

private theorem polyTime_edgeListBall_core :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => edgeListBall p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary (encList (encProd encUnary encUnary))) (encProd encUnary encUnary))
      encBits := by
  let EIn := encProd (encProd encUnary (encList (encProd encUnary encUnary)))
    (encProd encUnary encUnary)
  let EPar := encProd encUnary (encList (encProd encUnary encUnary))
  have hpar : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1) EIn EPar := fst _ _
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => (List.range p.1.1).map fun v => v == p.2.1)
      EIn encBits := by polytime
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ =>
        edgeListBallStep q.1.1.1 q.1.1.2 q.1.2)
      (encProd (encProd EPar encBits) encUnary) encBits :=
    polyTime_edgeListBallStep.comp (fst _ _)
  have hbound : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1) EIn encUnary := by polytime
  unfold edgeListBall
  refine foldlWith (encA := encUnary) (encB := encBits) (encL := encList encUnary)
    (encP := EPar) (step := fun par cur _ => edgeListBallStep par.1 par.2 cur)
    hpar (range.comp (by polytime)) hinit hstep hbound.polyBounded
    fun p i hi => ?_
  rw [List.length_range] at hi
  rw [List.take_range, Nat.min_eq_left hi]
  change (edgeListBall p.1.1 p.1.2 p.2.1 i).length ≤ p.1.1
  rw [length_edgeListBall]

@[local fun_prop]
private theorem polyTime_edgeListBall {α : Type} {encIn : α ↪ List Bool}
    {m u r : α → ℕ} {es : α → List (ℕ × ℕ)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hes : ComputableInPolyTime es encIn (encList (encProd encUnary encUnary)))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun a => edgeListBall (m a) (es a) (u a) (r a)) encIn encBits :=
  polyTime_edgeListBall_core.comp
    (by polytime : ComputableInPolyTime (fun a => ((m a, es a), (u a, r a))) encIn _)

private theorem polyTime_greedyHighGirthStep :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) =>
        greedyHighGirthStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary)
        (encList (encProd encUnary encUnary)))
      (encList (encProd encUnary encUnary)) := by
  unfold greedyHighGirthStep
  polytime

/-- `greedyHighGirthEdges` is computable in uniform polynomial time on unary `(m, d, g, E)`. -/
@[fun_prop]
theorem computableInPolyTime_greedyHighGirthEdges :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => greedyHighGirthEdges p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
      (encList (encProd encUnary encUnary)) := by
  let EEdge := encProd encUnary encUnary
  let EPar := encProd (encProd encUnary encUnary) encUnary
  let EIn := encProd (encProd encUnary encUnary) (encProd encUnary encUnary)
  have hpar : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ((p.1.1, p.1.2), p.2.1)) EIn EPar := by polytime
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ =>
        greedyHighGirthStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2)
      (encProd (encProd EPar (encList EEdge)) encUnary) (encList EEdge) :=
    polyTime_greedyHighGirthStep.comp (fst _ _)
  have hbound : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2 * (2 * (2 * p.1.1 + 1 + p.1.1) + 1)) EIn encUnary := by
    polytime
  unfold greedyHighGirthEdges
  refine foldlWith (encA := encUnary) (encB := encList EEdge) (encL := encList encUnary)
    (encP := EPar) (step := fun par edges _ => greedyHighGirthStep par.1.1 par.1.2 par.2 edges)
    hpar (range.comp (by polytime)) (const []) hstep hbound.polyBounded
    fun p i hi => ?_
  rw [List.length_range] at hi
  rw [List.take_range, Nat.min_eq_left hi]
  refine length_encList_le_mul EEdge ?_ fun e he => ?_
  · change (greedyHighGirthEdges p.1.1 p.1.2 p.2.1 i).length ≤ p.2.2
    rw [length_greedyHighGirthEdges]
    exact hi
  · obtain ⟨h1, h2⟩ := greedyHighGirthEdges_mem_le p.1.1 p.1.2 p.2.1 i e he
    dsimp only [EEdge]
    enc_len

end GreedyPolyTime

end Cslib.MCSP.SharpMagnification
