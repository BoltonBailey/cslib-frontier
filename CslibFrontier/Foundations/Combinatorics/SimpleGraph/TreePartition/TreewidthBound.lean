/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreePartition.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding tree-partition-width by maximum degree and treewidth

Ding and Oporowski [DingOporowski1995] proved that finite simple graphs of bounded treewidth and
bounded maximum degree have bounded tree-partition-width. Specifically, an anonymous referee of
[DingOporowski1995] (recounted in [Wood, Section 1][Wood2009]) established the bilinear bound
`tpw(G) ≤ 24 · tw(G) · Δ(G)` for `tw(G) ≥ 3` and `Δ(G) ≥ 1`. Wood refined this bound and removed
the `tw(G) ≥ 3` restriction in [Wood, Section 1, Theorem 1][Wood2009] to
`tpw(G) < (5 / 2) (tw(G) + 1) ((7 / 2) Δ(G) - 1)` for `tw(G) ≥ 1` and `Δ(G) ≥ 1` (via the
inductive bound with `γ = 1 + √2` in [Wood, Section 2, Lemma 2][Wood2009]), while showing that the
`Θ(tw(G) · Δ(G))` order is optimal up to a constant factor even on chordal graphs
[Wood, Section 1, Theorem 2][Wood2009].

Rather than following Wood's Robertson–Seymour edge-separator recursion, this module gives a
self-contained rooted-tree LCA-closure and bottom-up greedy-cut induction directly on a tree
decomposition, achieving the explicit bound

`treePartitionWidth G ≤ max 1 (8 * G.maxDegree * (G.treewidth + 1))`

for every finite simple graph `G` (without restrictions on `G.treewidth` or `G.maxDegree`), and
consequently `treePartitionWidth G ≤ 8 * G.maxDegree * (G.treewidth + 1)` (strictly tighter than
Wood's `(35 / 4) Δ (tw + 1) - (5 / 2) (tw + 1)` for all `Δ ≥ 4`) and
`treePartitionWidth G ≤ 16 * G.maxDegree * G.treewidth` (strictly tighter than Ding–Oporowski's
`24 · tw · Δ` for all `Δ ≥ 1`) whenever `1 ≤ G.maxDegree` (since `1 ≤ G.maxDegree` forces an edge
and hence `1 ≤ G.treewidth`).

## Proof outline

Given a tree decomposition `D` of `G` with bag sizes at most `k + 1` and degree bound `Δ ≥ 1`, we
construct for every nonempty `U ⊆ V` and root-requirement set `A ⊆ U` of size at most
`4 * Δ * (k + 1)` a tree partition of `G.induce U` of width at most `8 * Δ * (k + 1)` whose root
bag contains `A`, by strong induction on `|U|`:

1. A bottom-up greedy tree cut selects at most `|A| / (2k + 3) ≤ 2Δ` nodes `Q₀` of `D.tree` such
   that every connected subset of `D.tree - Q₀` meets at most `2(k + 1)` vertices of
   `A \ ⋃_{q ∈ Q₀} D.bag q`.
2. Closing `Q₀` under rooted lowest common ancestors yields a set `Q ⊇ Q₀` of size at most
   `2 |Q₀| ≤ 4Δ` such that every connected component of `D.tree - Q` is adjacent to at most two
   nodes of `Q`.
3. Taking the root bag `B_r = A ∪ (U ∩ ⋃_{q ∈ Q} D.bag q)` (of size at most `8Δ(k + 1)`), each
   connected component `U_c` of `G.induce (U \ B_r)` has its bag fiber inside a single component of
   `D.tree - Q`, so at most `2(k + 1) + 2(k + 1) = 4(k + 1)` vertices of `B_r` have neighbors in
   `U_c`, giving a child root-requirement set `A_c ⊆ U_c` of size at most `4Δ(k + 1)`.
4. Star-gluing the recursively constructed child tree partitions to `B_r` (verified to form a tree
   via `SimpleGraph.parentGraph_isTree_of_rank`) completes the induction.

## Main results

All main results live in `Cslib.ForMathlib.SimpleGraph`:

* `treePartitionWidth_le_of_treeDecomposition`: general bound
  `treePartitionWidth G ≤ 8 * Δ * (D.width + 1)` from any finite tree decomposition `D` and degree
  bound `Δ ≥ 1`.
* `treePartitionWidth_le_max_one_eight_mul_maxDegree_mul_treewidth_add_one`:
  `treePartitionWidth G ≤ max 1 (8 * G.maxDegree * (G.treewidth + 1))`.
* `treePartitionWidth_le_eight_mul_maxDegree_mul_treewidth_add_one`:
  `treePartitionWidth G ≤ 8 * G.maxDegree * (G.treewidth + 1)` when `1 ≤ G.maxDegree`.
* `treePartitionWidth_le_sixteen_mul_maxDegree_mul_treewidth`:
  `treePartitionWidth G ≤ 16 * G.maxDegree * G.treewidth` when `1 ≤ G.maxDegree`.

## References

* [G. Ding and B. Oporowski, *Some results on tree decomposition of graphs*][DingOporowski1995]
* [D. R. Wood, *On tree-partition-width*][Wood2009], Section 1 (Theorems 1–2) and Section 2
  (Lemma 2)
-/

public section

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

variable {V : Type*}

/-! ### Rooted-tree ancestry, LCA closure, and boundary bound -/

section RootedLca

variable {I : Type*} {T : SimpleGraph I}

private theorem mem_of_preconnected_induce (hT : T.IsTree) {F : Set I}
    (hconn : (T.induce F).Preconnected) {u v : I} (hu : u ∈ F) (hv : v ∈ F)
    {p : T.Walk u v} (hp : p.IsPath) {w : I} (hw : w ∈ p.support) : w ∈ F := by
  classical
  obtain ⟨q⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
  let emb := Embedding.induce (G := T) F
  let q' : T.Walk u v := q.toPath.val.map emb.toHom
  have hpq : p = q' := (hT.existsUnique_path u v).unique hp (q.toPath.property.map emb.injective)
  rw [hpq, show q'.support = q.toPath.val.support.map emb.toHom from Walk.support_map _ _] at hw
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
  exact x.property

/-- The unique path in `T` from `r` to `x`, using `IsTree.pathTo`. -/
private noncomputable abbrev rootPath (hT : T.IsTree) (r x : I) : T.Walk r x :=
  hT.pathTo x r

private noncomputable def tpDepth (hT : T.IsTree) (r x : I) : ℕ :=
  (rootPath hT r x).length

private def TpAnc (hT : T.IsTree) (r a x : I) : Prop :=
  a ∈ (rootPath hT r x).support

private theorem tpAnc_refl (hT : T.IsTree) (r x : I) : TpAnc hT r x x :=
  (rootPath hT r x).end_mem_support

open scoped Classical in
private theorem takeUntil_rootPath (hT : T.IsTree) {r a x : I} (ha : TpAnc hT r a x) :
    (rootPath hT r x).takeUntil a ha = rootPath hT r a :=
  hT.eq_pathTo a ((hT.isPath_pathTo x r).takeUntil ha)

open scoped Classical in
private theorem dropUntil_rootPath (hT : T.IsTree) {r a x : I} (ha : TpAnc hT r a x) :
    (rootPath hT r x).dropUntil a ha = rootPath hT a x :=
  hT.eq_pathTo x ((hT.isPath_pathTo x r).dropUntil ha)

private theorem tpAnc_trans (hT : T.IsTree) {r a b c : I}
    (hab : TpAnc hT r a b) (hbc : TpAnc hT r b c) : TpAnc hT r a c := by
  classical
  exact ((rootPath hT r c).isSubwalk_takeUntil hbc).support_subset
    ((takeUntil_rootPath hT hbc).symm ▸ hab)

private theorem tpDepth_add_eq (hT : T.IsTree) {r a x : I} (ha : TpAnc hT r a x) :
    tpDepth hT r a + (rootPath hT a x).length = tpDepth hT r x := by
  classical
  have hlen := congrArg Walk.length ((rootPath hT r x).take_spec ha)
  rwa [Walk.length_append, takeUntil_rootPath hT ha, dropUntil_rootPath hT ha] at hlen

private theorem tpDepth_le (hT : T.IsTree) {r a x : I} (ha : TpAnc hT r a x) :
    tpDepth hT r a ≤ tpDepth hT r x :=
  Nat.le.intro (tpDepth_add_eq hT ha)

private theorem eq_of_tpAnc_of_depth_eq (hT : T.IsTree) {r a x : I}
    (ha : TpAnc hT r a x) (hdep : tpDepth hT r a = tpDepth hT r x) : a = x :=
  Walk.eq_of_length_eq_zero
    (show (rootPath hT a x).length = 0 by have := tpDepth_add_eq hT ha; omega)

private theorem tpDepth_lt_of_ne (hT : T.IsTree) {r a x : I}
    (ha : TpAnc hT r a x) (hne : a ≠ x) : tpDepth hT r a < tpDepth hT r x :=
  lt_of_le_of_ne (tpDepth_le hT ha) fun heq => hne (eq_of_tpAnc_of_depth_eq hT ha heq)

private theorem tpAnc_antisymm (hT : T.IsTree) {r a b : I}
    (hab : TpAnc hT r a b) (hba : TpAnc hT r b a) : a = b :=
  eq_of_tpAnc_of_depth_eq hT hab (le_antisymm (tpDepth_le hT hab) (tpDepth_le hT hba))

private theorem getVert_rootPath_depth (hT : T.IsTree) {r a x : I} (ha : TpAnc hT r a x) :
    (rootPath hT r x).getVert (tpDepth hT r a) = a := by
  classical
  have hlen : ((rootPath hT r x).takeUntil a ha).length = tpDepth hT r a :=
    congrArg Walk.length (takeUntil_rootPath hT ha)
  rw [← (rootPath hT r x).take_spec ha, Walk.getVert_append, hlen,
    ite_eq_right (lt_irrefl _), Nat.sub_self, Walk.getVert_zero]

private theorem tpAnc_of_depth_le (hT : T.IsTree) {r a b x : I}
    (ha : TpAnc hT r a x) (hb : TpAnc hT r b x) (hle : tpDepth hT r a ≤ tpDepth hT r b) :
    TpAnc hT r a b := by
  classical
  rcases hle.eq_or_lt with heq | hlt
  · have h1 := getVert_rootPath_depth hT ha
    rw [heq, getVert_rootPath_depth hT hb] at h1
    exact h1.symm ▸ tpAnc_refl hT r b
  · have hga := getVert_rootPath_depth hT ha
    have htake := takeUntil_rootPath hT hb
    rw [← (rootPath hT r x).take_spec hb, Walk.getVert_append,
      ite_eq_left (by rwa [htake]), htake] at hga
    exact hga ▸ Walk.getVert_mem_support _ _

private theorem tpAnc_total (hT : T.IsTree) {r a b x : I}
    (ha : TpAnc hT r a x) (hb : TpAnc hT r b x) : TpAnc hT r a b ∨ TpAnc hT r b a :=
  (le_total (tpDepth hT r a) (tpDepth hT r b)).imp
    (tpAnc_of_depth_le hT ha hb) (tpAnc_of_depth_le hT hb ha)

private theorem tpDepth_eq_length_pathTo (hT : T.IsTree) (r x : I) :
    tpDepth hT r x = (hT.pathTo r x).length := by
  rw [tpDepth, rootPath, ← hT.eq_pathTo x (hT.isPath_pathTo r x).reverse, Walk.length_reverse]

private theorem tpAnc_parent (hT : T.IsTree) (r x : I) : TpAnc hT r (hT.parent r x) x := by
  rcases eq_or_ne x r with rfl | hx
  · rw [hT.parent_self]
    exact tpAnc_refl hT x x
  · have hcat : (rootPath hT r (hT.parent r x)).concat (hT.adj_parent r hx).symm =
        rootPath hT r x :=
      hT.eq_pathTo x ((hT.isPath_pathTo _ r).concat (fun hmem => by
        have h1 := tpDepth_le hT (a := x) (x := hT.parent r x) hmem
        have h2 := hT.length_pathTo_parent r hx
        rw [tpDepth_eq_length_pathTo, tpDepth_eq_length_pathTo] at h1
        omega) _)
    rw [TpAnc, ← hcat, Walk.support_concat]
    exact List.mem_append_left _ (Walk.end_mem_support _)

private theorem tpAnc_parent_of_ne (hT : T.IsTree) {r a x : I}
    (ha : TpAnc hT r a x) (hne : a ≠ x) : TpAnc hT r a (hT.parent r x) := by
  have hx : x ≠ r := by rintro rfl; exact hne (by simpa [TpAnc, rootPath] using ha)
  have hlt := tpDepth_lt_of_ne hT ha hne
  have hdp := hT.length_pathTo_parent r hx
  rw [← tpDepth_eq_length_pathTo, ← tpDepth_eq_length_pathTo] at hdp
  exact tpAnc_of_depth_le hT ha (tpAnc_parent hT r x) (by omega)

private theorem mem_dropUntil_of_anc_between (hT : T.IsTree) {r a z x : I}
    (hax : TpAnc hT r a x) (haz : TpAnc hT r a z) (hzx : TpAnc hT r z x) :
    z ∈ (rootPath hT a x).support := by
  classical
  by_cases hza : z = a
  · exact hza ▸ Walk.start_mem_support _
  · have hlt := tpDepth_lt_of_ne hT haz (Ne.symm hza)
    have hget := getVert_rootPath_depth hT hzx
    have htl : ((rootPath hT r x).takeUntil a hax).length = tpDepth hT r a :=
      congrArg Walk.length (takeUntil_rootPath hT hax)
    rw [← (rootPath hT r x).take_spec hax, Walk.getVert_append, htl,
      ite_eq_right (by omega), dropUntil_rootPath hT hax] at hget
    exact hget ▸ Walk.getVert_mem_support _ _

open scoped Classical in
private noncomputable def tpLca (hT : T.IsTree) (r a b : I) : I :=
  let p := rootPath hT r a
  let q := rootPath hT r b
  let S : Finset ℕ := (Finset.range (p.length + 1)).filter fun i => p.getVert i ∈ q.support
  p.getVert (S.max' ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp [p, q]⟩⟩)

private theorem tpLca_mem_path_aux (hT : T.IsTree) {r a b : I} {k : ℕ}
    (hmem_q : (rootPath hT r a).getVert k ∈ (rootPath hT r b).support)
    (hmax : ∀ j ≤ (rootPath hT r a).length,
      (rootPath hT r a).getVert j ∈ (rootPath hT r b).support → j ≤ k) :
    (rootPath hT r a).getVert k ∈ (rootPath hT a b).support := by
  classical
  set p := rootPath hT r a
  set q := rootPath hT r b
  set m := p.getVert k
  let q_mb : T.Walk m b := q.dropUntil m hmem_q
  have h_ab : ((p.drop k).reverse.append q_mb).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨((hT.isPath_pathTo a r).drop k).reverse,
      ((hT.isPath_pathTo b r).dropUntil hmem_q).tail, fun x hx_p hx_q => ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hx_p
    have hx_q_supp : x ∈ q.support :=
      (q.isSubwalk_dropUntil hmem_q).support_subset (List.mem_of_mem_tail hx_q)
    have hxm_ne : x ≠ m := by
      rintro rfl
      have hnd_q := ((hT.isPath_pathTo b r).dropUntil hmem_q).support_nodup
      have hcons : ∀ {s t : I} (w : T.Walk s t), w.support = s :: w.support.tail
        | _, _, .nil | _, _, .cons _ _ => rfl
      rw [hcons q_mb] at hnd_q
      exact (List.nodup_cons.mp hnd_q).1 hx_q
    obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_p
    have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 => hxm_ne (by simp [m, hj0])
    have := hmax (k + j) (by rw [Walk.drop_length] at hj_le; omega)
      (Walk.drop_getVert p k j ▸ hx_q_supp)
    omega
  change m ∈ (hT.pathTo b a).support
  rw [← hT.eq_pathTo b h_ab]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inr q_mb.start_mem_support)

private theorem tpLca_spec (hT : T.IsTree) (r a b : I) :
    TpAnc hT r (tpLca hT r a b) a ∧ TpAnc hT r (tpLca hT r a b) b ∧
      tpLca hT r a b ∈ (rootPath hT a b).support ∧
      ∀ z : I, TpAnc hT r z a → TpAnc hT r z b → TpAnc hT r z (tpLca hT r a b) := by
  classical
  let p := rootPath hT r a
  let q := rootPath hT r b
  let S : Finset ℕ := (Finset.range (p.length + 1)).filter fun i => p.getVert i ∈ q.support
  have h0S : 0 ∈ S := by simp [S, p, q, Walk.start_mem_support]
  let k : ℕ := S.max' ⟨0, h0S⟩
  obtain ⟨hk_lt, hmem_q⟩ := Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)
  have hk_le : k ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_lt)
  have hmax : ∀ j ≤ p.length, p.getVert j ∈ q.support → j ≤ k := fun j hj hjm =>
    S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hjm⟩)
  let m : I := p.getVert k
  change TpAnc hT r m a ∧ TpAnc hT r m b ∧ m ∈ (rootPath hT a b).support ∧
    ∀ z, TpAnc hT r z a → TpAnc hT r z b → TpAnc hT r z m
  have hm_a : TpAnc hT r m a := Walk.getVert_mem_support p k
  have hdep_m : tpDepth hT r m = k := by
    have hlen_supp : p.support.length = p.length + 1 := Walk.length_support p
    have hm_le : tpDepth hT r m ≤ p.length := tpDepth_le hT hm_a
    exact (List.Nodup.getElem_inj_iff (hT.isPath_pathTo a r).support_nodup).mp (by
      rw [← Walk.getVert_eq_support_getElem p hm_le, getVert_rootPath_depth hT hm_a,
        ← Walk.getVert_eq_support_getElem p hk_le])
  refine ⟨hm_a, hmem_q, tpLca_mem_path_aux hT hmem_q hmax, fun z hza hzb =>
    tpAnc_of_depth_le hT hza hm_a (hdep_m.symm ▸
      hmax (tpDepth hT r z) (tpDepth_le hT hza) ((getVert_rootPath_depth hT hza).symm ▸ hzb))⟩

private theorem tpLca_anc_left (hT : T.IsTree) (r a b : I) : TpAnc hT r (tpLca hT r a b) a :=
  (tpLca_spec hT r a b).1

private theorem tpLca_anc_right (hT : T.IsTree) (r a b : I) : TpAnc hT r (tpLca hT r a b) b :=
  (tpLca_spec hT r a b).2.1

private theorem tpLca_mem_path (hT : T.IsTree) (r a b : I) :
    tpLca hT r a b ∈ (rootPath hT a b).support :=
  (tpLca_spec hT r a b).2.2.1

private theorem tpAnc_lca_iff (hT : T.IsTree) (r a b z : I) :
    TpAnc hT r z (tpLca hT r a b) ↔ TpAnc hT r z a ∧ TpAnc hT r z b :=
  ⟨fun h => ⟨tpAnc_trans hT h (tpLca_anc_left hT r a b),
      tpAnc_trans hT h (tpLca_anc_right hT r a b)⟩,
   fun ⟨ha, hb⟩ => (tpLca_spec hT r a b).2.2.2 z ha hb⟩

private theorem tpLca_comm (hT : T.IsTree) (r a b : I) : tpLca hT r a b = tpLca hT r b a :=
  tpAnc_antisymm hT
    ((tpAnc_lca_iff hT r b a _).mpr ⟨tpLca_anc_right hT r a b, tpLca_anc_left hT r a b⟩)
    ((tpAnc_lca_iff hT r a b _).mpr ⟨tpLca_anc_right hT r b a, tpLca_anc_left hT r b a⟩)

private theorem tpLca_eq_left (hT : T.IsTree) {r a b : I} (hab : TpAnc hT r a b) :
    tpLca hT r a b = a :=
  tpAnc_antisymm hT (tpLca_anc_left hT r a b)
    ((tpAnc_lca_iff hT r a b a).mpr ⟨tpAnc_refl hT r a, hab⟩)

private theorem tpLca_self (hT : T.IsTree) (r a : I) : tpLca hT r a a = a :=
  tpLca_eq_left hT (tpAnc_refl hT r a)

private theorem mem_rootPath_of_anc_not_anc (hT : T.IsTree) {r t w w' : I}
    (htw' : TpAnc hT r t w') (hntw : ¬ TpAnc hT r t w) : t ∈ (rootPath hT w w').support := by
  classical
  have hm_mem := tpLca_mem_path hT r w w'
  have hmt : TpAnc hT r (tpLca hT r w w') t :=
    (tpAnc_total hT (tpLca_anc_right hT r w w') htw').resolve_right
      fun h => hntw (tpAnc_trans hT h (tpLca_anc_left hT r w w'))
  rw [← (rootPath hT w w').take_spec hm_mem, Walk.mem_support_append_iff,
    dropUntil_rootPath hT hm_mem]
  exact Or.inr (mem_dropUntil_of_anc_between hT (tpLca_anc_right hT r w w') hmt htw')

/-- Every nonempty connected finset `K` in a rooted tree has a unique shallowest vertex `x₀ ∈ K`,
which is an ancestor of every vertex of `K`. -/
private theorem exists_shallowest_anc (hT : T.IsTree) (r : I) {K : Finset I} (hKne : K.Nonempty)
    (hKconn : (T.induce (K : Set I)).Preconnected) :
    ∃ x₀ ∈ K, ∀ w ∈ K, TpAnc hT r x₀ w := by
  obtain ⟨x₀, hx₀K, hx₀Min⟩ := Finset.exists_min_image K (tpDepth hT r) hKne
  refine ⟨x₀, hx₀K, fun w hwK => ?_⟩
  have hmK : tpLca hT r x₀ w ∈ K :=
    mem_of_preconnected_induce hT hKconn hx₀K hwK (hT.isPath_pathTo w x₀) (tpLca_mem_path hT r x₀ w)
  have heq := eq_of_tpAnc_of_depth_eq hT (tpLca_anc_left hT r x₀ w)
    (le_antisymm (tpDepth_le hT (tpLca_anc_left hT r x₀ w)) (hx₀Min _ hmK))
  exact heq ▸ tpLca_anc_right hT r x₀ w

private theorem lcaClosure_insert_closed [DecidableEq I] (hT : T.IsTree) (r x y : I) {Q : Finset I}
    (hQclosed : ∀ a ∈ Q, ∀ b ∈ Q, tpLca hT r a b ∈ Q) (hyx : TpAnc hT r y x)
    (hlca_xq : ∀ q ∈ Q, tpLca hT r x q ∈ insert x (insert y Q))
    (hlca_yq : ∀ q ∈ Q, tpLca hT r y q ∈ insert x (insert y Q)) :
    ∀ a ∈ insert x (insert y Q), ∀ b ∈ insert x (insert y Q),
      tpLca hT r a b ∈ insert x (insert y Q) := by
  intro a ha b hb
  simp only [Finset.mem_insert] at ha hb
  rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
  · simp [tpLca_self]
  · exact ((tpLca_comm hT r a b).trans (tpLca_eq_left hT hyx)).symm ▸
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact hlca_xq b hb
  · simp [tpLca_eq_left hT hyx]
  · simp [tpLca_self]
  · exact hlca_yq b hb
  · exact tpLca_comm hT r a b ▸ hlca_xq a ha
  · exact tpLca_comm hT r a b ▸ hlca_yq a ha
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hQclosed a ha b hb))

/-- Every finite subset `Q₀` of a rooted tree embeds into an LCA-closed superset `Q` of size at
most `2 * Q₀.card`. -/
private theorem exists_tpLcaClosure (hT : T.IsTree) (r : I) (Q₀ : Finset I) :
    ∃ Q : Finset I, Q₀ ⊆ Q ∧ Q.card ≤ 2 * Q₀.card ∧
      ∀ a ∈ Q, ∀ b ∈ Q, tpLca hT r a b ∈ Q := by
  classical
  induction Q₀ using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert x S hxS ih =>
    obtain ⟨Q, hSQ, hQcard, hQclosed⟩ := ih
    rcases Q.eq_empty_or_nonempty with rfl | hQne
    · refine ⟨{x}, by simp [Finset.subset_empty.mp hSQ],
        by rw [Finset.card_singleton, Finset.card_insert_of_notMem hxS]; omega,
        by simp [tpLca_self]⟩
    · obtain ⟨y, hyL, hyMax⟩ :=
        Finset.exists_max_image (Q.image fun q => tpLca hT r x q) (tpDepth hT r) (hQne.image _)
      obtain ⟨q₀, hq₀Q, hy_eq⟩ := Finset.mem_image.mp hyL
      let Q' : Finset I := insert x (insert y Q)
      have hy_x : TpAnc hT r y x := hy_eq ▸ tpLca_anc_left hT r x q₀
      have hy_q₀ : TpAnc hT r y q₀ := hy_eq ▸ tpLca_anc_right hT r x q₀
      have hlca_mem : ∀ z, TpAnc hT r y z → (∀ q ∈ Q, TpAnc hT r (tpLca hT r z q) y) →
          ∀ q ∈ Q, tpLca hT r z q ∈ Q' := fun z hyz hzy q hqQ => by
        rcases tpAnc_total hT hy_q₀ (tpLca_anc_left hT r q₀ q) with h | h
        · have heq : tpLca hT r z q = y := tpAnc_antisymm hT (hzy q hqQ)
            ((tpAnc_lca_iff hT r z q y).mpr ⟨hyz, tpAnc_trans hT h (tpLca_anc_right hT r q₀ q)⟩)
          exact heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y Q)
        · have heq : tpLca hT r z q = tpLca hT r q₀ q := tpAnc_antisymm hT
            ((tpAnc_lca_iff hT r q₀ q _).mpr
              ⟨tpAnc_trans hT (hzy q hqQ) hy_q₀, tpLca_anc_right hT r z q⟩)
            ((tpAnc_lca_iff hT r z q _).mpr
              ⟨tpAnc_trans hT h hyz, tpLca_anc_right hT r q₀ q⟩)
          exact heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hQclosed q₀ hq₀Q q hqQ))
      refine ⟨Q', Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self x _,
          hSQ.trans ((Finset.subset_insert y Q).trans (Finset.subset_insert x _))⟩,
        by dsimp only [Q']; finset_card,
        lcaClosure_insert_closed hT r x y hQclosed hy_x
          (hlca_mem x hy_x fun q hqQ => tpAnc_of_depth_le hT (tpLca_anc_left hT r x q) hy_x
            (hyMax _ (Finset.mem_image_of_mem _ hqQ)))
          (hlca_mem y (tpAnc_refl hT r y) fun q _ => tpLca_anc_left hT r y q)⟩

open scoped Classical in
/-- Every nonempty connected subset `K` disjoint from an LCA-closed set `Q` is adjacent to at most
two vertices of `Q`: the parent of the shallowest vertex of `K` and at most one child in `Q`. -/
private theorem tpLcaClosure_boundary_le_two (hT : T.IsTree) (r : I) (Q : Finset I)
    (hQclosed : ∀ a ∈ Q, ∀ b ∈ Q, tpLca hT r a b ∈ Q)
    (K : Finset I) (hKne : K.Nonempty) (hKdisj : Disjoint K Q)
    (hKconn : (T.induce (K : Set I)).Preconnected) :
    (Q.filter fun q => ∃ x ∈ K, T.Adj q x).card ≤ 2 := by
  classical
  obtain ⟨x₀, hx₀K, hx₀_anc⟩ := exists_shallowest_anc hT r hKne hKconn
  have hmem_K {z x : I} (hxK : x ∈ K) (hx₀z : TpAnc hT r x₀ z) (hzx : TpAnc hT r z x) : z ∈ K :=
    mem_of_preconnected_induce hT hKconn hx₀K hxK (hT.isPath_pathTo x x₀)
      (mem_dropUntil_of_anc_between hT (hx₀_anc x hxK) hx₀z hzx)
  let bd := Q.filter fun q => ∃ x ∈ K, T.Adj q x
  let bdDown := bd.filter fun q => q ≠ r ∧ hT.parent r q ∈ K
  have hsub : bd ⊆ insert (hT.parent r x₀) bdDown := fun q hq => by
    obtain ⟨hqQ, x, hxK, hadj⟩ := Finset.mem_filter.mp hq
    rcases (hT.adj_iff_parent r).mp hadj with ⟨hq_ne, hq_par⟩ | ⟨_, hx_par⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq, hq_ne, hq_par.symm ▸ hxK⟩)
    · by_cases hxx₀ : x = x₀
      · exact hxx₀ ▸ hx_par ▸ Finset.mem_insert_self _ _
      · exact (Finset.disjoint_left.mp hKdisj (hmem_K hxK
          (hx_par ▸ tpAnc_parent_of_ne hT (hx₀_anc x hxK) (Ne.symm hxx₀))
          (hx_par ▸ tpAnc_parent hT r x)) hqQ).elim
  have hdown : bdDown.card ≤ 1 := Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => by
    obtain ⟨hq₁bd, _, hx₁K⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂bd, _, hx₂K⟩ := Finset.mem_filter.mp hq₂
    have hq₁Q : q₁ ∈ Q := (Finset.mem_filter.mp hq₁bd).1
    have hq₂Q : q₂ ∈ Q := (Finset.mem_filter.mp hq₂bd).1
    by_contra hne
    have hx₀_q₁ := tpAnc_trans hT (hx₀_anc _ hx₁K) (tpAnc_parent hT r q₁)
    have hx₀_q₂ := tpAnc_trans hT (hx₀_anc _ hx₂K) (tpAnc_parent hT r q₂)
    have hm_ne : tpLca hT r q₁ q₂ ≠ q₁ := fun heq => Finset.disjoint_left.mp hKdisj
      (hmem_K hx₂K hx₀_q₁ (tpAnc_parent_of_ne hT (heq ▸ tpLca_anc_right hT r q₁ q₂) hne)) hq₁Q
    exact Finset.disjoint_left.mp hKdisj (hmem_K hx₁K
      ((tpAnc_lca_iff hT r q₁ q₂ x₀).mpr ⟨hx₀_q₁, hx₀_q₂⟩)
      (tpAnc_parent_of_ne hT (tpLca_anc_left hT r q₁ q₂) hm_ne)) (hQclosed q₁ hq₁Q q₂ hq₂Q)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hdown))

/-! ### Greedy bottom-up tree cut and star-gluing of trees -/

open scoped Classical in
/-- Inductive step invariant for `exists_tpGreedyCut`: choosing a deepest heavy node `t₀` and
recursing on the pruned tree `R' = {w ∈ R | ¬ TpAnc t₀ w}` preserves the `≤ s` bound on every
connected component `K ⊆ R \ insert t₀ Q'`. -/
private theorem tpGreedyCut_step_bound {G : SimpleGraph V} (D : G.TreeDecomposition I) (r : I)
    {s : ℕ} {R Q' : Finset I} {A : Finset V} {t₀ : I}
    (ht₀Max : ∀ y ∈ R.filter fun t =>
        s < (A.filter fun v => ∃ w ∈ R, TpAnc D.isTree r t w ∧ v ∈ D.bag w).card,
      tpDepth D.isTree r y ≤ tpDepth D.isTree r t₀)
    (hQ'bound : ∀ K : Finset I, K.Nonempty → K ⊆ R.filter (fun w => ¬ TpAnc D.isTree r t₀ w) →
      Disjoint K Q' → (D.tree.induce (K : Set I)).Preconnected →
      ((A \ (A.filter fun v => ∃ w ∈ R, TpAnc D.isTree r t₀ w ∧ v ∈ D.bag w)).filter fun v =>
        (∀ q ∈ Q', v ∉ D.bag q) ∧ ∃ w ∈ K, v ∈ D.bag w).card ≤ s)
    {K : Finset I} (hKne : K.Nonempty) (hKR : K ⊆ R) (hKdisj : Disjoint K (insert t₀ Q'))
    (hKconn : (D.tree.induce (K : Set I)).Preconnected) :
    (A.filter fun v => (∀ q ∈ insert t₀ Q', v ∉ D.bag q) ∧ ∃ w ∈ K, v ∈ D.bag w).card ≤ s := by
  have hT := D.isTree
  have ht₀_not_K : t₀ ∉ K := fun h =>
    Finset.disjoint_left.mp hKdisj h (Finset.mem_insert_self t₀ Q')
  by_cases hbelow : ∃ w₁ ∈ K, TpAnc hT r t₀ w₁
  · obtain ⟨w₁, hw₁K, ht₀w₁⟩ := hbelow
    obtain ⟨x₀, hx₀K, hx₀_anc⟩ := exists_shallowest_anc hT r hKne hKconn
    have ht₀_x₀ : TpAnc hT r t₀ x₀ := by_contra fun hnt =>
      ht₀_not_K (mem_of_preconnected_induce hT hKconn hx₀K hw₁K
        (hT.isPath_pathTo w₁ x₀) (mem_rootPath_of_anc_not_anc hT ht₀w₁ hnt))
    have hle_s : (A.filter fun v => ∃ w ∈ R, TpAnc hT r x₀ w ∧ v ∈ D.bag w).card ≤ s :=
      le_of_not_gt fun hgt => not_lt_of_ge (ht₀Max x₀ (Finset.mem_filter.mpr ⟨hKR hx₀K, hgt⟩))
        (tpDepth_lt_of_ne hT ht₀_x₀ fun h => ht₀_not_K (h ▸ hx₀K))
    refine (Finset.card_le_card fun v hv => ?_).trans hle_s
    obtain ⟨hvA, _, w, hwK, hvw⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvA, w, hKR hwK, hx₀_anc w hwK, hvw⟩
  · push Not at hbelow
    refine (Finset.card_le_card fun v hv => ?_).trans
      (hQ'bound K hKne (fun w hw => Finset.mem_filter.mpr ⟨hKR hw, hbelow w hw⟩)
        (hKdisj.mono_right (Finset.subset_insert t₀ Q')) hKconn)
    obtain ⟨hvA, hvNotQ₀, w, hwK, hvw⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvA, fun hvsub => ?_⟩,
      fun q hq => hvNotQ₀ q (Finset.mem_insert_of_mem hq), w, hwK, hvw⟩
    obtain ⟨_, w', _, ht₀w', hvw'⟩ := Finset.mem_filter.mp hvsub
    exact hvNotQ₀ t₀ (Finset.mem_insert_self t₀ Q')
      (mem_of_preconnected_induce hT (D.preconnected_bag v) hvw hvw'
        (hT.isPath_pathTo w' w) (mem_rootPath_of_anc_not_anc hT ht₀w' (hbelow w hwK)))

open scoped Classical in
/-- Bottom-up greedy cut on a tree decomposition `D`: for any threshold `s`, selects a set
`Q₀ ⊆ R` of at most `|A| / (s + 1)` nodes such that every nonempty connected `K ⊆ R \ Q₀`
intersects the bags of at most `s` vertices of `A` avoiding `⋃_{q ∈ Q₀} D.bag q`. -/
private theorem exists_tpGreedyCut {G : SimpleGraph V} (D : G.TreeDecomposition I) (r : I) (s : ℕ) :
    ∀ (m : ℕ) (R : Finset I) (A : Finset V),
      A.card ≤ m →
      (∀ w ∈ R, ∀ a : I, TpAnc D.isTree r a w → a ∈ R) →
      ∃ Q₀ : Finset I, Q₀ ⊆ R ∧ Q₀.card * (s + 1) ≤ A.card ∧
        ∀ K : Finset I, K.Nonempty → K ⊆ R → Disjoint K Q₀ →
          (D.tree.induce (K : Set I)).Preconnected →
          (A.filter fun v => (∀ q ∈ Q₀, v ∉ D.bag q) ∧ ∃ w ∈ K, v ∈ D.bag w).card ≤ s := by
  classical
  have hT := D.isTree
  intro m
  induction m with
  | zero =>
    exact fun R A hA _ => Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA) ▸
      ⟨∅, Finset.empty_subset R, by simp, fun _ _ _ _ _ => by simp⟩
  | succ m ih =>
    intro R A hAm hRclosed
    let subA (t : I) : Finset V := A.filter fun v => ∃ w ∈ R, TpAnc hT r t w ∧ v ∈ D.bag w
    by_cases hheavy : ∃ t ∈ R, s < (subA t).card
    · obtain ⟨t, htR, htgt⟩ := hheavy
      obtain ⟨t₀, ht₀H, ht₀Max⟩ := Finset.exists_max_image (R.filter fun t => s < (subA t).card)
        (tpDepth hT r) ⟨t, Finset.mem_filter.mpr ⟨htR, htgt⟩⟩
      obtain ⟨ht₀R, ht₀gt⟩ := Finset.mem_filter.mp ht₀H
      have hA' : (A \ subA t₀).card + (subA t₀).card = A.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A)
      obtain ⟨Q', hQ'R', hQ'card, hQ'bound⟩ :=
        ih (R.filter fun w => ¬ TpAnc hT r t₀ w) (A \ subA t₀)
        (by omega) fun w hw a haw => Finset.mem_filter.mpr
          ⟨hRclosed w (Finset.mem_filter.mp hw).1 a haw,
            fun ht₀a => (Finset.mem_filter.mp hw).2 (tpAnc_trans hT ht₀a haw)⟩
      have ht₀_not_Q' : t₀ ∉ Q' := fun h => (Finset.mem_filter.mp (hQ'R' h)).2 (tpAnc_refl hT r t₀)
      refine ⟨insert t₀ Q', Finset.insert_subset_iff.mpr
          ⟨ht₀R, hQ'R'.trans (Finset.filter_subset _ R)⟩, ?_,
        fun _ => tpGreedyCut_step_bound D r ht₀Max hQ'bound⟩
      rw [Finset.card_insert_of_notMem ht₀_not_Q', Nat.add_mul, one_mul]
      omega
    · push Not at hheavy
      refine ⟨∅, Finset.empty_subset R, by simp, fun K hKne hKR _ hKconn => ?_⟩
      obtain ⟨x₀, hx₀K, hx₀_anc⟩ := exists_shallowest_anc hT r hKne hKconn
      refine (Finset.card_le_card fun v hv => ?_).trans (hheavy x₀ (hKR hx₀K))
      obtain ⟨hvA, _, w, hwK, hvw⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvA, w, hKR hwK, hx₀_anc w hwK, hvw⟩

/-- Star-gluing of a family of trees `T_c` to a fresh root `none`, joining `none` to the designated
root `r_c c` of each `T_c`. -/
private def glueTrees {C : Type*} {Ic : C → Type*}
    (Tc : ∀ c, SimpleGraph (Ic c)) (rc : ∀ c, Ic c) :
    SimpleGraph (Option (Σ c : C, Ic c)) where
  Adj
    | none, some ⟨c, i⟩ => i = rc c
    | some ⟨c, i⟩, none => i = rc c
    | some ⟨c₁, i₁⟩, some ⟨c₂, i₂⟩ => ∃ h : c₁ = c₂, (Tc c₂).Adj (h ▸ i₁) i₂
    | none, none => False
  symm := ⟨by
    rintro (_ | ⟨c₁, i₁⟩) (_ | ⟨c₂, i₂⟩) h
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨rfl, hadj⟩
      exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨c, i⟩) h
    · exact h
    · rcases h with ⟨_, hadj⟩
      exact (Tc c).loopless.irrefl i hadj⟩

/-- Star-gluing a finite family of finite trees produces a tree (via
`SimpleGraph.parentGraph_isTree_of_rank`). -/
private theorem glueTrees_isTree {C : Type*} {Ic : C → Type*} [Finite C] [∀ c, Finite (Ic c)]
    (Tc : ∀ c, SimpleGraph (Ic c)) (rc : ∀ c, Ic c) (hTree : ∀ c, (Tc c).IsTree) :
    (glueTrees Tc rc).IsTree := by
  classical
  let p : Option (Σ c : C, Ic c) → Option (Σ c : C, Ic c)
    | none => none
    | some ⟨c, i⟩ => if i = rc c then none else some ⟨c, (hTree c).parent (rc c) i⟩
  let rk : Option (Σ c : C, Ic c) → ℕ
    | none => 0
    | some ⟨c, i⟩ => ((hTree c).pathTo (rc c) i).length + 1
  have hrk : ∀ x, x ≠ none → rk (p x) < rk x := by
    rintro (_ | ⟨c, i⟩) hx
    · exact (hx rfl).elim
    · dsimp only [p, rk]
      split_ifs with hi
      · exact Nat.succ_pos _
      · have := (hTree c).length_pathTo_parent (rc c) hi
        dsimp only [rk]
        omega
  have heq : glueTrees Tc rc = parentGraph p := by
    ext (_ | ⟨c₁, i₁⟩) (_ | ⟨c₂, i₂⟩) <;> rw [parentGraph_adj_of_rank rfl hrk]
    · simp [glueTrees]
    · by_cases hi : i₂ = rc c₂ <;> simp [glueTrees, p, hi]
    · by_cases hi : i₁ = rc c₁ <;> simp [glueTrees, p, hi]
    · by_cases hcc : c₁ = c₂
      · subst hcc
        simp only [glueTrees, exists_true_left, (hTree c₁).adj_iff_parent (rc c₁), p, ne_eq,
          reduceCtorEq, not_false_eq_true, true_and]
        by_cases h1 : i₁ = rc c₁ <;> by_cases h2 : i₂ = rc c₁ <;>
          simp [h1, h2, eq_comm]
      · simp only [glueTrees, hcc, IsEmpty.exists_iff, p, ne_eq, reduceCtorEq, not_false_eq_true,
          true_and, false_iff, not_or]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · split_ifs at h
          exact hcc (Sigma.mk.inj (Option.some.inj h)).1
        · split_ifs at h
          exact hcc (Sigma.mk.inj (Option.some.inj h)).1.symm
  exact heq ▸ parentGraph_isTree_of_rank rfl hrk

private def walkLiftInduce {G : SimpleGraph V} {S S' : Set V} {a b : S} :
    (w : (G.induce S).Walk a b) → (hw : ∀ x ∈ w.support, x.val ∈ S') →
      (G.induce S').Walk ⟨a.val, hw a w.start_mem_support⟩ ⟨b.val, hw b w.end_mem_support⟩
  | .nil, _ => Walk.nil
  | @Walk.cons _ _ _ v _ huv w', hw =>
    @Walk.cons _ (G.induce S')
      ⟨_, hw _ (Walk.start_mem_support (Walk.cons huv w'))⟩
      ⟨v.val, hw v (List.mem_cons_of_mem _ w'.start_mem_support)⟩
      ⟨_, hw _ (Walk.end_mem_support (Walk.cons huv w'))⟩
      huv (walkLiftInduce w' fun x hx => hw x (List.mem_cons_of_mem _ hx))

/-- The set of tree-decomposition nodes whose bags intersect a connected vertex set `S` induces a
connected subgraph of `D.tree`. -/
private theorem preconnected_bagFiber {G : SimpleGraph V} (D : G.TreeDecomposition I)
    {S : Set V} (hS : (G.induce S).Preconnected) :
    (D.tree.induce {t : I | ∃ v ∈ S, v ∈ D.bag t}).Preconnected := by
  have hsame (a : S) {t₁ t₂ : I} (h₁ : a.val ∈ D.bag t₁) (h₂ : a.val ∈ D.bag t₂) :
      (D.tree.induce {t : I | ∃ v ∈ S, v ∈ D.bag t}).Reachable
        ⟨t₁, a.val, a.property, h₁⟩ ⟨t₂, a.val, a.property, h₂⟩ :=
    (D.preconnected_bag a.val ⟨t₁, h₁⟩ ⟨t₂, h₂⟩).map
      (D.tree.induceHomOfLE (s' := {t : I | ∃ v ∈ S, v ∈ D.bag t})
        fun _ ht => ⟨a.val, a.property, ht⟩).toHom
  have hwalk : ∀ {a b : S} (_ : (G.induce S).Walk a b) {ta tb : I}
      (ha : a.val ∈ D.bag ta) (hb : b.val ∈ D.bag tb),
      (D.tree.induce {t : I | ∃ v ∈ S, v ∈ D.bag t}).Reachable
        ⟨ta, a.val, a.property, ha⟩ ⟨tb, b.val, b.property, hb⟩ := by
    intro a b p
    induction p with
    | nil => exact fun ha hb => hsame _ ha hb
    | cons hab _ ih =>
      intro _ _ ha hc
      obtain ⟨tab, ha_ab, hb_ab⟩ := D.exists_adj_mem_bag hab
      exact (hsame _ ha ha_ab).trans (ih hb_ab hc)
  rintro ⟨t₁, v₁, hv₁S, hv₁t⟩ ⟨t₂, v₂, hv₂S, hv₂t⟩
  obtain ⟨w⟩ := hS ⟨v₁, hv₁S⟩ ⟨v₂, hv₂S⟩
  exact hwalk w hv₁t hv₂t

end RootedLca

/-! ### Component boundary bound and star-gluing of child tree partitions -/

section InductiveStep

variable {I : Type*}

open scoped Classical in
/-- Along the tree path from `t₀ ∉ Q` (in a connected component `K` of `D.tree - Q`) to `q ∈ Q`,
the first vertex in `Q` lies on the boundary of `K` and contains every vertex `u` belonging to both
`D.bag t₀` and `D.bag q`. -/
private theorem exists_boundary_bag_mem {G : SimpleGraph V} (D : G.TreeDecomposition I)
    {Q : Finset I} {t₀ t q : I} {ht₀ : t₀ ∉ Q} {u : V}
    (ht : ∃ ht' : t ∉ Q, (D.tree.induce (Q : Set I)ᶜ).Reachable ⟨t₀, ht₀⟩ ⟨t, ht'⟩)
    (hqQ : q ∈ Q) (hut : u ∈ D.bag t) (huq : u ∈ D.bag q) :
    ∃ q' ∈ Q, (∃ w : I,
      (∃ hw : w ∉ Q, (D.tree.induce (Q : Set I)ᶜ).Reachable ⟨t₀, ht₀⟩ ⟨w, hw⟩) ∧
      D.tree.Adj q' w) ∧ u ∈ D.bag q' := by
  classical
  obtain ⟨htNotQ, hreach_t⟩ := ht
  let p := rootPath D.isTree t q
  let hit : Finset ℕ := (Finset.range (p.length + 1)).filter fun j => p.getVert j ∈ Q
  have hhit : hit.Nonempty := ⟨p.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), (Walk.getVert_length p).symm ▸ hqQ⟩⟩
  set j := hit.min' hhit
  obtain ⟨hj_rng, hqj_Q⟩ := Finset.mem_filter.mp (hit.min'_mem hhit)
  change p.getVert j ∈ Q at hqj_Q
  have hj_le : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_rng)
  have hj_pos : 0 < j := Nat.pos_of_ne_zero fun h0 => htNotQ (by simpa [h0] using hqj_Q)
  have hprev : ∀ i < j, p.getVert i ∉ Q := fun i hi hiQ =>
    not_lt_of_ge (hit.min'_le i (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hiQ⟩)) hi
  have hpref : ∀ m (hm : m < j),
      (D.tree.induce (Q : Set I)ᶜ).Reachable ⟨t, htNotQ⟩ ⟨p.getVert m, hprev m hm⟩ := by
    intro m
    induction m with
    | zero => exact fun hm =>
        (Subtype.ext (Walk.getVert_zero p) :
          (⟨p.getVert 0, hprev 0 hm⟩ : ↥((Q : Set I)ᶜ)) = ⟨t, htNotQ⟩).symm ▸ .refl _
    | succ m ih => exact fun hm =>
      (ih (by omega)).trans (Adj.reachable (Walk.adj_getVert_succ p (by omega)))
  have hadj : D.tree.Adj (p.getVert j) (p.getVert (j - 1)) :=
    (Nat.sub_add_cancel hj_pos ▸ Walk.adj_getVert_succ p (i := j - 1) (by omega)).symm
  exact ⟨p.getVert j, hqj_Q,
    ⟨p.getVert (j - 1), ⟨hprev _ (by omega), hreach_t.trans (hpref _ (by omega))⟩, hadj⟩,
    mem_of_preconnected_induce D.isTree (D.preconnected_bag u) hut huq
      (D.isTree.isPath_pathTo q t) (Walk.getVert_mem_support p j)⟩

open scoped Classical in
/-- Given a nonempty connected vertex set `Uc` avoiding all bags of `Q`, its bag fiber lies inside
a connected component `Kcomp` of `D.tree - Q` anchored at some `t₀ ∉ Q`. -/
private theorem exists_bagFiber_component [Fintype I] {G : SimpleGraph V}
    (D : G.TreeDecomposition I) {Uc : Finset V} {Q : Finset I}
    (hUc_ne : Uc.Nonempty) (hUc_conn : (G.induce (Uc : Set V)).Preconnected)
    (hUc_avoid : ∀ v ∈ Uc, ∀ q ∈ Q, v ∉ D.bag q) :
    ∃ (t₀ : I) (ht₀ : t₀ ∉ Q),
      let Kcomp : Finset I := Finset.univ.filter fun t =>
        ∃ ht : t ∉ Q, (D.tree.induce (Q : Set I)ᶜ).Reachable ⟨t₀, ht₀⟩ ⟨t, ht⟩
      (∀ t, (∃ v ∈ Uc, v ∈ D.bag t) → t ∈ Kcomp) ∧
      Kcomp.Nonempty ∧ Disjoint Kcomp Q ∧ (D.tree.induce (Kcomp : Set I)).Preconnected := by
  classical
  let Kc : Finset I := Finset.univ.filter fun t => ∃ v ∈ Uc, v ∈ D.bag t
  have hKc_disj : Disjoint Kc Q := Finset.disjoint_left.mpr fun t ht htQ => by
    obtain ⟨_, v, hv, hvt⟩ := Finset.mem_filter.mp ht
    exact hUc_avoid v hv t htQ hvt
  have hKc_conn : (D.tree.induce (Kc : Set I)).Preconnected :=
    (show (Kc : Set I) = {t : I | ∃ v ∈ (Uc : Set V), v ∈ D.bag t} by ext t; simp [Kc]) ▸
      preconnected_bagFiber D hUc_conn
  obtain ⟨v₀, hv₀⟩ := hUc_ne
  obtain ⟨t₀, ht₀_bag⟩ := D.exists_mem_bag v₀
  have ht₀Kc : t₀ ∈ Kc := Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, v₀, hv₀, ht₀_bag⟩
  have ht₀NotQ : t₀ ∉ Q := Finset.disjoint_left.mp hKc_disj ht₀Kc
  let Kcomp : Finset I := Finset.univ.filter fun t =>
    ∃ ht : t ∉ Q, (D.tree.induce (Q : Set I)ᶜ).Reachable ⟨t₀, ht₀NotQ⟩ ⟨t, ht⟩
  have hsub_comp : Kc ⊆ Kcomp := fun t ht => Finset.mem_filter.mpr
    ⟨Finset.mem_univ t, Finset.disjoint_left.mp hKc_disj ht,
      (hKc_conn ⟨t₀, ht₀Kc⟩ ⟨t, ht⟩).map
        (D.tree.induceHomOfLE fun _ hz => Finset.disjoint_left.mp hKc_disj hz).toHom⟩
  refine ⟨t₀, ht₀NotQ, fun t ht => hsub_comp (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩),
    ⟨t₀, hsub_comp ht₀Kc⟩,
    Finset.disjoint_left.mpr fun _ ht htQ => (Finset.mem_filter.mp ht).2.choose htQ, ?_⟩
  have hto (x : I) (hx : x ∈ Kcomp) :
      (D.tree.induce (Kcomp : Set I)).Reachable ⟨t₀, hsub_comp ht₀Kc⟩ ⟨x, hx⟩ := by
    obtain ⟨_, ⟨p⟩⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨walkLiftInduce p fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ z.val, z.property, ⟨p.takeUntil z hz⟩⟩⟩
  exact fun ⟨a, ha⟩ ⟨b, hb⟩ => (hto a ha).symm.trans (hto b hb)

private theorem card_biUnion_bag_le [DecidableEq V] {G : SimpleGraph V} {k m : ℕ}
    (D : G.TreeDecomposition I) (hXcard : ∀ t : I, (D.bag t).card ≤ k + 1)
    {S : Finset I} (hS : S.card ≤ m) :
    (S.biUnion D.bag).card ≤ m * (k + 1) :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun q _ => hXcard q).trans
    (by simpa using Nat.mul_le_mul_right (k + 1) hS))

open scoped Classical in
/-- Given a greedy cut `Q₀` of threshold `2(k + 1)` and its LCA-closure `Q ⊇ Q₀`, any nonempty
connected subset `Uc ⊆ U \ (A ∪ (U ∩ ⋃_{q ∈ Q} D.bag q))` has at most `4(k + 1)` neighbors inside
`A ∪ (U ∩ ⋃_{q ∈ Q} D.bag q)`. -/
private theorem card_rootNeighbors_le [Fintype I] {G : SimpleGraph V} {k : ℕ}
    (D : G.TreeDecomposition I) (hXcard : ∀ t : I, (D.bag t).card ≤ k + 1) (r : I)
    {U A Uc : Finset V} {Q₀ Q : Finset I}
    (hQ₀Q : Q₀ ⊆ Q) (hQclosed : ∀ a ∈ Q, ∀ b ∈ Q, tpLca D.isTree r a b ∈ Q)
    (hQ₀bound : ∀ K : Finset I, K.Nonempty → K ⊆ Finset.univ → Disjoint K Q₀ →
      (D.tree.induce (K : Set I)).Preconnected →
      (A.filter fun v => (∀ q ∈ Q₀, v ∉ D.bag q) ∧ ∃ w ∈ K, v ∈ D.bag w).card ≤ 2 * (k + 1))
    (hUc_ne : Uc.Nonempty) (hUc_conn : (G.induce (Uc : Set V)).Preconnected)
    (hUc_avoid : ∀ v ∈ Uc, ∀ q ∈ Q, v ∉ D.bag q) :
    ((A ∪ (U ∩ Q.biUnion D.bag)).filter fun u => ∃ v ∈ Uc, G.Adj u v).card ≤ 4 * (k + 1) := by
  classical
  obtain ⟨t₀, ht₀NotQ, hsub_comp, hKcomp_ne, hKcomp_disj, hKcomp_conn⟩ :=
    exists_bagFiber_component D hUc_ne hUc_conn hUc_avoid
  let Kcomp : Finset I := Finset.univ.filter fun t =>
    ∃ ht : t ∉ Q, (D.tree.induce (Q : Set I)ᶜ).Reachable ⟨t₀, ht₀NotQ⟩ ⟨t, ht⟩
  let bd : Finset I := Q.filter fun q => ∃ x ∈ Kcomp, D.tree.Adj q x
  have hbd_card : (bd.biUnion D.bag).card ≤ 2 * (k + 1) :=
    card_biUnion_bag_le D hXcard
      (tpLcaClosure_boundary_le_two D.isTree r Q hQclosed Kcomp hKcomp_ne hKcomp_disj hKcomp_conn)
  let naz : Finset V := A.filter fun u => (∀ q ∈ Q₀, u ∉ D.bag q) ∧ ∃ w ∈ Kcomp, u ∈ D.bag w
  have hnaz_card : naz.card ≤ 2 * (k + 1) :=
    hQ₀bound Kcomp hKcomp_ne (Finset.subset_univ _) (hKcomp_disj.mono_right hQ₀Q) hKcomp_conn
  have hsub : ((A ∪ (U ∩ Q.biUnion D.bag)).filter fun u => ∃ v ∈ Uc, G.Adj u v) ⊆
      bd.biUnion D.bag ∪ naz := fun u hu => by
    obtain ⟨huB, v, hvUc, hadj⟩ := Finset.mem_filter.mp hu
    obtain ⟨tuv, huX, hvX⟩ := D.exists_adj_mem_bag hadj
    have htuv : tuv ∈ Kcomp := hsub_comp tuv ⟨v, hvUc, hvX⟩
    by_cases huQ : ∃ q ∈ Q, u ∈ D.bag q
    · obtain ⟨q, hqQ, huq⟩ := huQ
      obtain ⟨q', hq'Q, ⟨w, hw, hadj'⟩, huq'⟩ :=
        exists_boundary_bag_mem D (Finset.mem_filter.mp htuv).2 hqQ huX huq
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨q', Finset.mem_filter.mpr ⟨hq'Q, w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩, hadj'⟩,
          huq'⟩)
    · push Not at huQ
      have huA : u ∈ A := (Finset.mem_union.mp huB).resolve_right fun h =>
        let ⟨q, hqQ, huq⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h).2
        huQ q hqQ huq
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨huA, fun q hq => huQ q (hQ₀Q hq), tuv, htuv, huX⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

open scoped Classical in
/-- Vertex finset of a connected component `c` of `G.induce (U \ Br)`. -/
private noncomputable def compVerts (G : SimpleGraph V) (U Br : Finset V)
    (c : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent) : Finset V :=
  (U \ Br).filter fun v =>
    ∃ hv : v ∈ U \ Br, (G.induce ((U \ Br : Finset V) : Set V)).connectedComponentMk ⟨v, hv⟩ = c

open scoped Classical in
/-- Each component `compVerts G U Br c` is nonempty, strictly smaller than `U` when `Br ⊆ U` is
nonempty, and induces a connected subgraph of `G`. -/
private theorem compVerts_spec {G : SimpleGraph V} {U Br : Finset V}
    (hBr_ne : Br.Nonempty) (hBr_sub : Br ⊆ U)
    (c : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent) :
    (compVerts G U Br c).Nonempty ∧ (compVerts G U Br c).card < U.card ∧
      (G.induce (compVerts G U Br c : Set V)).Preconnected := by
  set Uc := compVerts G U Br c
  refine ⟨let ⟨⟨v, hv⟩, hvc⟩ := c.nonempty_supp; ⟨v, Finset.mem_filter.mpr ⟨hv, hv, hvc⟩⟩,
    ?_, fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  · have hdisj : Disjoint Uc Br :=
      (Finset.disjoint_sdiff (s := Br) (t := U)).symm.mono_left (Finset.filter_subset _ _)
    have hunion : Uc.card + Br.card ≤ U.card :=
      (Finset.card_union_of_disjoint hdisj).symm ▸ Finset.card_le_card
        (Finset.union_subset ((Finset.filter_subset _ _).trans Finset.sdiff_subset) hBr_sub)
    have := Finset.card_pos.mpr hBr_ne
    omega
  · obtain ⟨_, hac⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨_, hbc⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨w⟩ := ConnectedComponent.exact (hac.trans hbc.symm)
    exact ⟨walkLiftInduce w fun x hx => Finset.mem_filter.mpr
      ⟨x.property, x.property, (ConnectedComponent.sound ⟨w.takeUntil x hx⟩).symm.trans hac⟩⟩

open scoped Classical in
/-- Embedding a component's vertices into `{v : V // v ∈ U}`. -/
private noncomputable def compVertsEmb {G : SimpleGraph V} {U Br : Finset V}
    (c : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent) :
    {v : V // v ∈ compVerts G U Br c} ↪ {v : V // v ∈ U} :=
  ⟨fun x => ⟨x.val, (Finset.mem_sdiff.mp (Finset.filter_subset _ _ x.property)).1⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : {v : V // v ∈ U} => z.val) h)⟩

open scoped Classical in
private theorem mem_map_compVertsEmb {G : SimpleGraph V} {U Br : Finset V}
    {c : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent}
    {S : Finset {v : V // v ∈ compVerts G U Br c}} {v : {v : V // v ∈ U}} :
    v ∈ S.map (compVertsEmb c) ↔ ∃ hv : v.val ∈ compVerts G U Br c, ⟨v.val, hv⟩ ∈ S := by
  rcases v with ⟨v, hvU⟩
  simp only [compVertsEmb, Finset.mem_map]
  refine ⟨fun ⟨⟨x, hx⟩, hxS, hxv⟩ => ?_, fun ⟨hv, hvS⟩ => ⟨⟨v, hv⟩, hvS, rfl⟩⟩
  cases congrArg Subtype.val hxv
  exact ⟨hx, hxS⟩

open scoped Classical in
private noncomputable abbrev gluedTreePartitionBag {G : SimpleGraph V} {U Br : Finset V}
    (nc : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent → ℕ)
    (Pc : ∀ c, TreePartition (G.induce (compVerts G U Br c : Set V)) (Fin (nc c))) :
    Option (Σ c : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent, Fin (nc c)) →
      Finset {v : V // v ∈ U}
  | none => Finset.univ.filter fun v => v.val ∈ Br
  | some ⟨c, i⟩ => ((Pc c).bag i).map (compVertsEmb c)

open scoped Classical in
private theorem gluedTreePartition_exists_mem_bag {G : SimpleGraph V} {U Br : Finset V}
    (nc : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent → ℕ)
    (Pc : ∀ c, TreePartition (G.induce (compVerts G U Br c : Set V)) (Fin (nc c)))
    (v : {v : V // v ∈ U}) :
    ∃ a, v ∈ gluedTreePartitionBag nc Pc a := by
  rcases v with ⟨v, hvU⟩
  by_cases hvBr : v ∈ Br
  · exact ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvBr⟩⟩
  · have hvr : v ∈ U \ Br := Finset.mem_sdiff.mpr ⟨hvU, hvBr⟩
    let c := (G.induce ((U \ Br : Finset V) : Set V)).connectedComponentMk ⟨v, hvr⟩
    have hvc : v ∈ compVerts G U Br c := Finset.mem_filter.mpr ⟨hvr, hvr, rfl⟩
    obtain ⟨i, hi⟩ := (Pc c).exists_mem_bag ⟨v, hvc⟩
    exact ⟨some ⟨c, i⟩, mem_map_compVertsEmb.mpr ⟨hvc, hi⟩⟩

open scoped Classical in
private theorem gluedTreePartition_pairwise_disjoint {G : SimpleGraph V}
    {U Br : Finset V}
    (nc : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent → ℕ)
    (Pc : ∀ c, TreePartition (G.induce (compVerts G U Br c : Set V)) (Fin (nc c)))
    {a b : Option (Σ c : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent, Fin (nc c))}
    (hab : a ≠ b) :
    Disjoint (gluedTreePartitionBag nc Pc a) (gluedTreePartitionBag nc Pc b) :=
  Finset.disjoint_left.mpr fun _ hva hvb => by
    rcases a with _ | ⟨c₁, i₁⟩ <;> rcases b with _ | ⟨c₂, i₂⟩
    · exact hab rfl
    · exact (Finset.mem_sdiff.mp (Finset.filter_subset _ _ (mem_map_compVertsEmb.mp hvb).1)).2
        (Finset.mem_filter.mp hva).2
    · exact (Finset.mem_sdiff.mp (Finset.filter_subset _ _ (mem_map_compVertsEmb.mp hva).1)).2
        (Finset.mem_filter.mp hvb).2
    · obtain ⟨hv₁, hi₁⟩ := mem_map_compVertsEmb.mp hva
      obtain ⟨hv₂, hi₂⟩ := mem_map_compVertsEmb.mp hvb
      obtain rfl : c₁ = c₂ := (Finset.mem_filter.mp hv₁).2.choose_spec.symm.trans
        (Finset.mem_filter.mp hv₂).2.choose_spec
      exact Finset.disjoint_left.mp
        ((Pc c₁).pairwise_disjoint fun h => hab (by rw [h])) hi₁ hi₂

open scoped Classical in
private theorem gluedTreePartition_adj_or_eq {G : SimpleGraph V} {U Br : Finset V}
    (nc : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent → ℕ)
    (Pc : ∀ c, TreePartition (G.induce (compVerts G U Br c : Set V)) (Fin (nc c)))
    (rc : ∀ c, Fin (nc c))
    (hrootc : ∀ c (v : {v : V // v ∈ compVerts G U Br c}),
      (∃ u ∈ Br, G.Adj u v.val) → v ∈ (Pc c).bag (rc c))
    {u v : {v : V // v ∈ U}} (hadj : (G.induce (U : Set V)).Adj u v)
    (a b : Option (Σ c : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent, Fin (nc c)))
    (hua : u ∈ gluedTreePartitionBag nc Pc a) (hvb : v ∈ gluedTreePartitionBag nc Pc b) :
    a = b ∨ (glueTrees (fun c => (Pc c).tree) rc).Adj a b := by
  have hroot_eq {c} {i : Fin (nc c)} {x y : V} (hy : y ∈ compVerts G U Br c)
      (hyi : ⟨y, hy⟩ ∈ (Pc c).bag i) (hx : x ∈ Br) (hxy : G.Adj x y) : i = rc c :=
    by_contra fun hne => Finset.disjoint_left.mp ((Pc _).pairwise_disjoint hne) hyi
      (hrootc _ ⟨_, hy⟩ ⟨_, hx, hxy⟩)
  rcases a with _ | ⟨c₁, i₁⟩ <;> rcases b with _ | ⟨c₂, i₂⟩
  · exact Or.inl rfl
  · obtain ⟨hv, hvi⟩ := mem_map_compVertsEmb.mp hvb
    exact Or.inr (hroot_eq hv hvi (Finset.mem_filter.mp hua).2 hadj)
  · obtain ⟨hu, hui⟩ := mem_map_compVertsEmb.mp hua
    exact Or.inr (hroot_eq hu hui (Finset.mem_filter.mp hvb).2 hadj.symm)
  · obtain ⟨hu₁, hui₁⟩ := mem_map_compVertsEmb.mp hua
    obtain ⟨hv₂, hvi₂⟩ := mem_map_compVertsEmb.mp hvb
    obtain ⟨hur, hc₁⟩ := (Finset.mem_filter.mp hu₁).2
    obtain ⟨hvr, hc₂⟩ := (Finset.mem_filter.mp hv₂).2
    have hadjr : (G.induce ((U \ Br : Finset V) : Set V)).Adj ⟨u.val, hur⟩ ⟨v.val, hvr⟩ := hadj
    obtain rfl : c₁ = c₂ := hc₁.symm.trans ((ConnectedComponent.sound hadjr.reachable).trans hc₂)
    exact ((Pc c₁).adj_or_eq (u := ⟨u.val, hu₁⟩) (v := ⟨v.val, hv₂⟩) hadj i₁ i₂ hui₁ hvi₂).imp
      (congrArg (some ∘ Sigma.mk c₁)) fun hadjT => ⟨rfl, hadjT⟩

open scoped Classical in
/-- Star-glued tree partition on `Option (Σ c, Fin (nc c))` assembling a root bag `Br` with child
tree partitions `Pc` on the connected components of `U \ Br`. -/
private noncomputable def gluedTreePartition [Fintype V] {G : SimpleGraph V} {U Br : Finset V}
    (nc : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent → ℕ)
    (Pc : ∀ c, TreePartition (G.induce (compVerts G U Br c : Set V)) (Fin (nc c)))
    (rc : ∀ c, Fin (nc c))
    (hrootc : ∀ c (v : {v : V // v ∈ compVerts G U Br c}),
      (∃ u ∈ Br, G.Adj u v.val) → v ∈ (Pc c).bag (rc c)) :
    TreePartition (G.induce (U : Set V))
      (Option (Σ c : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent, Fin (nc c))) where
  tree := glueTrees (fun c => (Pc c).tree) rc
  isTree := glueTrees_isTree (fun c => (Pc c).tree) rc fun c => (Pc c).isTree
  bag := gluedTreePartitionBag nc Pc
  exists_mem_bag := gluedTreePartition_exists_mem_bag nc Pc
  pairwise_disjoint := fun _ _ hab => gluedTreePartition_pairwise_disjoint nc Pc hab
  adj_or_eq := fun _ _ hadj a b hua hvb =>
    gluedTreePartition_adj_or_eq nc Pc rc hrootc hadj a b hua hvb

open scoped Classical in
/-- Star-glue a root bag `Br ⊆ U` of size at most `W` with child tree partitions of width at most
`W` on every connected component of `G.induce (U \ Br)` whose root bags absorb all neighbors of
`Br`, producing a finite tree partition of `G.induce U` of width at most `W` with `A ⊆ bag r'`. -/
private theorem glueComponentPartitions [Finite V] {G : SimpleGraph V} {U A Br : Finset V} {W : ℕ}
    (hA : A ⊆ Br) (hBr_card : Br.card ≤ W)
    (hchild : ∀ c : (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent,
      ∃ (nc : ℕ) (Pc : TreePartition (G.induce (compVerts G U Br c : Set V)) (Fin nc))
        (rc : Fin nc),
        Pc.width ≤ W ∧
        ∀ v : {v : V // v ∈ compVerts G U Br c}, (∃ u ∈ Br, G.Adj u v.val) → v ∈ Pc.bag rc) :
    ∃ (n : ℕ) (P : TreePartition (G.induce (U : Set V)) (Fin n)) (r' : Fin n),
      P.width ≤ W ∧ ∀ v : {v : V // v ∈ U}, v.val ∈ A → v ∈ P.bag r' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Comp := (G.induce ((U \ Br : Finset V) : Set V)).ConnectedComponent
  choose nc Pc rc hWc hrootc using hchild
  let Pnew := gluedTreePartition nc Pc rc hrootc
  have : Fintype Comp := Fintype.ofFinite Comp
  have : Fintype (Option (Σ c : Comp, Fin (nc c))) := Fintype.ofFinite _
  have hwidth : Pnew.width ≤ W := Pnew.width_le_iff.mpr fun
    | none => (Finset.card_le_card_of_injOn Subtype.val
        (fun _ hx => (Finset.mem_filter.mp hx).2) Subtype.val_injective.injOn).trans hBr_card
    | some ⟨c, i⟩ => by
        simpa only [Pnew, gluedTreePartition, gluedTreePartitionBag, Finset.card_map] using
          ((Pc c).card_bag_le i).trans (hWc c)
  let e := Fintype.equivFin (Option (Σ c : Comp, Fin (nc c)))
  refine ⟨_, Pnew.reindex e, e none, (Pnew.width_reindex e).trans_le hwidth, fun v hvA => ?_⟩
  rw [TreePartition.reindex_bag, Equiv.symm_apply_apply]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hA hvA⟩

open scoped Classical in
/-- Bounds the child root-requirement set `Ac = {v ∈ Uc | ∃ u ∈ Br, G.Adj u v}` by
`4 * Δ * (k + 1)` from the root-neighbor bound `card_rootNeighbors_le` and maximum degree `Δ`. -/
private theorem card_child_rootReq_le [Fintype V] [Fintype I] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k Δ : ℕ} (D : G.TreeDecomposition I)
    (hXcard : ∀ t : I, (D.bag t).card ≤ k + 1) (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ)
    (r : I) {U A Br Uc : Finset V} {Q₀ Q : Finset I} {u₀ : V}
    (hBr_def : Br = if (A ∪ (U ∩ Q.biUnion D.bag)).Nonempty then A ∪ (U ∩ Q.biUnion D.bag)
      else {u₀})
    (hQ₀Q : Q₀ ⊆ Q) (hQclosed : ∀ a ∈ Q, ∀ b ∈ Q, tpLca D.isTree r a b ∈ Q)
    (hQ₀bound : ∀ K : Finset I, K.Nonempty → K ⊆ Finset.univ → Disjoint K Q₀ →
      (D.tree.induce (K : Set I)).Preconnected →
      (A.filter fun v => (∀ q ∈ Q₀, v ∉ D.bag q) ∧ ∃ w ∈ K, v ∈ D.bag w).card ≤ 2 * (k + 1))
    (hUc_sub : Uc ⊆ U \ Br) (hUc_ne : Uc.Nonempty)
    (hUc_conn : (G.induce (Uc : Set V)).Preconnected) :
    (Uc.filter fun v => ∃ u ∈ Br, G.Adj u v).card ≤ 4 * Δ * (k + 1) := by
  let B₀ : Finset V := A ∪ (U ∩ Q.biUnion D.bag)
  have hNBr : (Br.filter fun u => ∃ v ∈ Uc, G.Adj u v).card ≤ 4 * (k + 1) := by
    by_cases hB₀ : B₀.Nonempty
    · rw [hBr_def, ite_eq_left hB₀]
      convert card_rootNeighbors_le D hXcard r (U := U) (A := A) hQ₀Q hQclosed
        (fun K h1 h2 h3 h4 => by convert hQ₀bound K h1 h2 h3 h4) hUc_ne hUc_conn
        fun v hv q hq hvq => by
          obtain ⟨hvU, hvNot⟩ := Finset.mem_sdiff.mp (hUc_sub hv)
          exact hvNot (hBr_def.trans (ite_eq_left hB₀) ▸ Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hvU, Finset.mem_biUnion.mpr ⟨q, hq, hvq⟩⟩))
    · have := (Finset.card_filter_le Br fun u => ∃ v ∈ Uc, G.Adj u v).trans
        (by rw [hBr_def, ite_eq_right hB₀, Finset.card_singleton])
      omega
  have h1 := Finset.card_le_card_mul_of_forall_exists (fun u => G.neighborFinset u)
    (s := Uc.filter fun v => ∃ u ∈ Br, G.Adj u v)
    (t := Br.filter fun u => ∃ v ∈ Uc, G.Adj u v) (fun v hv => by
      obtain ⟨hvUc, u, huBr, hadj⟩ := Finset.mem_filter.mp hv
      exact ⟨u, Finset.mem_filter.mpr ⟨huBr, v, hvUc, hadj⟩, (mem_neighborFinset G u v).mpr hadj⟩)
    fun u _ => hdeg u
  exact (h1.trans (Nat.mul_le_mul_right Δ hNBr)).trans_eq (by ring)

private theorem exists_treePartition_induce [Fintype V] [Finite I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k Δ : ℕ}
    (D : G.TreeDecomposition I) (hXcard : ∀ t : I, (D.bag t).card ≤ k + 1)
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ) (hΔ : 1 ≤ Δ) (r : I) :
    ∀ (m : ℕ) (U A : Finset V), U.Nonempty → U.card ≤ m → A ⊆ U → A.card ≤ 4 * Δ * (k + 1) →
      ∃ (n : ℕ) (P : TreePartition (G.induce (U : Set V)) (Fin n)) (r' : Fin n),
        P.width ≤ 8 * Δ * (k + 1) ∧ ∀ v : {v : V // v ∈ U}, v.val ∈ A → v ∈ P.bag r' := by
  classical
  have : Fintype I := Fintype.ofFinite I
  intro m
  induction m with
  | zero => exact fun U _ hUne hU0 => absurd (Finset.card_pos.mpr hUne) (by omega)
  | succ m ih =>
    intro U A hUne hUle hAU hAM
    obtain ⟨Q₀, _, hQ₀card, hQ₀bound⟩ := exists_tpGreedyCut D r (2 * (k + 1))
      A.card Finset.univ A le_rfl fun _ _ _ _ => Finset.mem_univ _
    have hQ₀le : Q₀.card ≤ 2 * Δ := le_of_not_gt fun hgt => by
      have := (Nat.mul_le_mul_right (2 * (k + 1) + 1) hgt).trans (hQ₀card.trans hAM)
      nlinarith
    obtain ⟨Q, hQ₀Q, hQcard, hQclosed⟩ := exists_tpLcaClosure D.isTree r Q₀
    let B₀ : Finset V := A ∪ (U ∩ Q.biUnion D.bag)
    let Br : Finset V := if B₀.Nonempty then B₀ else {hUne.choose}
    have hZcard : (Q.biUnion D.bag).card ≤ 4 * Δ * (k + 1) :=
      card_biUnion_bag_le D hXcard (by omega : Q.card ≤ 4 * Δ)
    have ⟨hBr_ne, hBr_sub, hA_Br, hBr_card⟩ :
        Br.Nonempty ∧ Br ⊆ U ∧ A ⊆ Br ∧ Br.card ≤ 8 * Δ * (k + 1) := by
      dsimp only [Br]
      split_ifs with h
      · refine ⟨h, Finset.union_subset hAU Finset.inter_subset_left, Finset.subset_union_left, ?_⟩
        have := (Finset.card_union_le A (U ∩ Q.biUnion D.bag)).trans
          (Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _)
        linarith
      · exact ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr hUne.choose_spec,
          fun v hv => absurd ⟨v, Finset.mem_union_left _ hv⟩ h,
          (Finset.card_singleton _).le.trans (by nlinarith)⟩
    refine glueComponentPartitions hA_Br hBr_card fun c => ?_
    set Uc := compVerts G U Br c
    obtain ⟨hUc_ne, hUc_lt, hUc_conn⟩ := compVerts_spec hBr_ne hBr_sub c
    have hAc_card := card_child_rootReq_le D hXcard hdeg r (u₀ := hUne.choose) rfl hQ₀Q hQclosed
      (fun K h1 h2 h3 h4 => by convert hQ₀bound K h1 h2 h3 h4)
      (Finset.filter_subset _ _) hUc_ne hUc_conn
    obtain ⟨nc, Pc, rc, hW, hroot⟩ := ih Uc (Uc.filter fun v => ∃ u ∈ Br, G.Adj u v)
      hUc_ne (Nat.lt_succ_iff.mp (hUc_lt.trans_le hUle)) (Finset.filter_subset _ _) hAc_card
    exact ⟨nc, Pc, rc, hW, fun v hv => hroot v (Finset.mem_filter.mpr ⟨v.property, hv⟩)⟩

end InductiveStep

/-! ### Main upper bounds on `treePartitionWidth` -/

/-- **Tree-partition-width from a tree decomposition and degree bound** (matching the `O(Δ · tw)`
order of [DingOporowski1995] and [Wood, Section 1, Theorem 1 and Section 2, Lemma 2][Wood2009]):
if `G` has a finite tree decomposition `D` and every vertex of `G` has degree at most `Δ ≥ 1`, then
`treePartitionWidth G ≤ 8 * Δ * (D.width + 1)`. -/
theorem treePartitionWidth_le_of_treeDecomposition {ι : Type*} [Fintype V] [Fintype ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : G.TreeDecomposition ι) {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (hΔ : 1 ≤ Δ) :
    treePartitionWidth G ≤ 8 * Δ * (D.width + 1) := by
  classical
  rw [treePartitionWidth_le_iff]
  rcases isEmpty_or_nonempty V with hE | _
  · exact ⟨1, .singleBag G, by rw [TreePartition.width_singleBag, Fintype.card_eq_zero]; omega⟩
  · obtain ⟨r⟩ := D.isTree.connected.nonempty
    obtain ⟨n, P, _, hW, _⟩ := exists_treePartition_induce D D.card_bag_le
      (fun v => (card_neighborFinset_eq_degree (G := G) v).trans_le (hdeg v)) hΔ r
      (Fintype.card V) Finset.univ ∅ Finset.univ_nonempty le_rfl (Finset.empty_subset _) (by simp)
    let eU : G →g G.induce ((Finset.univ : Finset V) : Set V) :=
      ⟨fun v => ⟨v, Finset.mem_univ v⟩, id⟩
    have hinj : Function.Injective eU := fun _ _ h => congrArg Subtype.val h
    exact ⟨n, P.comap eU hinj, (P.width_comap_le eU hinj).trans hW⟩

/-- **Ding–Oporowski / Wood upper bound on tree-partition-width** (following [DingOporowski1995]
and [Wood, Section 1, Theorem 1][Wood2009]): every finite simple graph `G` satisfies
`treePartitionWidth G ≤ max 1 (8 * G.maxDegree * (G.treewidth + 1))`. -/
theorem treePartitionWidth_le_max_one_eight_mul_maxDegree_mul_treewidth_add_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    treePartitionWidth G ≤ max 1 (8 * G.maxDegree * (G.treewidth + 1)) := by
  by_cases hΔ : G.maxDegree = 0
  · refine (treePartitionWidth_le_one_iff.mpr fun u p hp => ?_).trans (le_max_left _ _)
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ v _ huv _ =>
      have := (G.degree_pos_iff_exists_adj u).mpr ⟨v, huv⟩
      have := G.degree_le_maxDegree u
      omega
  · obtain ⟨_, D, hD⟩ := exists_width_eq_treewidth (G := G)
    exact (treePartitionWidth_le_of_treeDecomposition D G.degree_le_maxDegree
      (Nat.pos_of_ne_zero hΔ)).trans (hD ▸ le_max_right _ _)

/-- For every finite simple graph `G` with `1 ≤ G.maxDegree`,
`treePartitionWidth G ≤ 8 * G.maxDegree * (G.treewidth + 1)` (cf. [DingOporowski1995];
[Wood, Section 1, Theorem 1][Wood2009]). -/
theorem treePartitionWidth_le_eight_mul_maxDegree_mul_treewidth_add_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    treePartitionWidth G ≤ 8 * G.maxDegree * (G.treewidth + 1) := by
  have h1 : 1 ≤ 8 * G.maxDegree * (G.treewidth + 1) := by nlinarith
  simpa only [max_eq_right h1] using
    treePartitionWidth_le_max_one_eight_mul_maxDegree_mul_treewidth_add_one G

/-- For every finite simple graph `G` with `1 ≤ G.maxDegree`,
`treePartitionWidth G ≤ 16 * G.maxDegree * G.treewidth` (strictly refining the `24 * tw * Δ` bound
of [DingOporowski1995] and removing its `3 ≤ G.treewidth` requirement; see
[Wood, Section 1, Theorem 1][Wood2009]). -/
theorem treePartitionWidth_le_sixteen_mul_maxDegree_mul_treewidth [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    treePartitionWidth G ≤ 16 * G.maxDegree * G.treewidth := by
  classical
  have : Nonempty V := by_contra fun h => by
    have := hΔ.trans (G.maxDegree_le_of_forall_degree_le 0 (not_nonempty_iff.mp h).elim)
    omega
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  obtain ⟨v, hadj⟩ := (G.degree_pos_iff_exists_adj u).mp (hu.symm ▸ hΔ)
  obtain ⟨_, D, hD⟩ := exists_width_eq_treewidth (G := G)
  obtain ⟨t, hut, hvt⟩ := D.exists_adj_mem_bag hadj
  have hpair : 2 ≤ (D.bag t).card := (Finset.card_pair hadj.ne) ▸
    Finset.card_le_card (Finset.insert_subset hut (Finset.singleton_subset_iff.mpr hvt))
  have htw : 1 ≤ G.treewidth := by have := hpair.trans (D.card_bag_le t); omega
  exact (treePartitionWidth_le_eight_mul_maxDegree_mul_treewidth_add_one G hΔ).trans (by nlinarith)

end Cslib.ForMathlib.SimpleGraph
