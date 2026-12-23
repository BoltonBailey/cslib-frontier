/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Acyclic.lean`)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic

/-!
# Splitting a tree along an edge by path length

For a tree `T` (`hT : T.IsTree`) on an arbitrary vertex type `ι` (without requiring `[Fintype ι]`),
`hT.treeSide u v` is the set of vertices strictly closer to `u` than to `v` along `hT.pathTo`.
Along an edge `T.Adj u v`, the two sides `hT.treeSide u v` and `hT.treeSide v u` are complements
(`treeSide_compl_of_adj`), `(u, v)` is the unique edge crossing from `hT.treeSide u v` to its
complement (`eq_of_mem_treeSide_of_adj_notMem`), subtrees attached to distinct neighbours of `t`
are disjoint (`disjoint_treeSide_of_adj`), and `hT.treeSide t p` decomposes as `insert t` of the
child subtrees `hT.treeSide c t` over all neighbours `c ≠ p` of `t`
(`treeSide_eq_insert_biUnion`).

## Main definitions

* `SimpleGraph.IsTree.treeSide`: the vertices of `T` strictly closer to `u` than to `v`.

## Main results

* `SimpleGraph.IsTree.treeSide_compl_of_adj`: along an edge `T.Adj u v`, `hT.treeSide v u` is the
  complement of `hT.treeSide u v`.
* `SimpleGraph.IsTree.self_mem_treeSide_of_adj`: `u ∈ hT.treeSide u v` when `T.Adj u v`.
* `SimpleGraph.IsTree.disjoint_treeSide_of_adj`: distinct neighbours `u ≠ v` of `t` have disjoint
  subtrees `hT.treeSide u t` and `hT.treeSide v t`.
* `SimpleGraph.IsTree.treeSide_eq_insert_biUnion`: child decomposition of `hT.treeSide t p`.
* `SimpleGraph.IsTree.treeSide_ssubset_of_adj`: for `T.Adj t p` and a neighbour `c ≠ p` of `t`,
  `hT.treeSide c t ⊂ hT.treeSide t p`.
* `SimpleGraph.IsTree.eq_of_mem_treeSide_of_adj_notMem`: along an edge `T.Adj v p`, `(v, p)` is the
  unique edge of `T` crossing from `hT.treeSide v p` to its complement.
* `Cslib.ForMathlib.SimpleGraph.mem_of_induce_walk_crosses_treeSide`: a walk within a vertex
  set `S` that crosses the edge `T.Adj u v` witnesses `u ∈ S` and `v ∈ S`.
-/

public section

open Set

namespace SimpleGraph.IsTree

variable {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree)

/-- The vertices of `T` strictly closer to `u` than to `v`. When `T.Adj u v`, this is the connected
component of `T - uv` containing `u`. -/
@[expose] def treeSide (u v : ι) : Set ι :=
  {w : ι | (hT.pathTo w u).length < (hT.pathTo w v).length}

@[simp] theorem mem_treeSide {u v w : ι} :
    w ∈ hT.treeSide u v ↔ (hT.pathTo w u).length < (hT.pathTo w v).length := Iff.rfl

/-- Along an edge `T.Adj u v`, the two sides `treeSide u v` and `treeSide v u` are complements. -/
theorem treeSide_compl_of_adj {u v : ι} (huv : T.Adj u v) :
    hT.treeSide v u = (hT.treeSide u v)ᶜ := by
  ext w
  simp only [treeSide, mem_ofPred_eq, mem_compl_iff, not_lt]
  rcases (hT.adj_iff_parent w).mp huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · have hlen := hT.length_pathTo_parent w hu
    omega
  · have hlen := hT.length_pathTo_parent w hv
    omega

/-- For an edge `T.Adj u v`, `u` lies on its own side `treeSide u v`. -/
theorem self_mem_treeSide_of_adj {u v : ι} (huv : T.Adj u v) : u ∈ hT.treeSide u v := by
  simp only [treeSide, mem_ofPred_eq, pathTo_self, Walk.length_nil]
  cases hT.pathTo u v with
  | nil => exact absurd rfl huv.ne'
  | cons _ _ => exact Nat.succ_pos _

/-- For an edge `T.Adj u v`, `v` does not lie on `u`'s side `treeSide u v`. -/
theorem not_mem_treeSide_other {u v : ι} (huv : T.Adj u v) : v ∉ hT.treeSide u v := by
  have hm := hT.self_mem_treeSide_of_adj huv.symm
  rwa [hT.treeSide_compl_of_adj huv] at hm

/-- Subtrees attached to distinct neighbours `u ≠ v` of `t` are disjoint. -/
theorem disjoint_treeSide_of_adj {t u v : ι} (hu : T.Adj t u) (hv : T.Adj t v) (huv : u ≠ v) :
    Disjoint (hT.treeSide u t) (hT.treeSide v t) := by
  refine Set.disjoint_left.mpr fun w hwu hwv => huv ?_
  have hp {c} (hc : T.Adj t c) (hw : w ∈ hT.treeSide c t) : hT.parent w t = c := by
    rcases (hT.adj_iff_parent w).mp hc with ⟨_, hp⟩ | ⟨hcw, hp⟩
    · exact hp
    · have := hp ▸ hT.length_pathTo_parent w hcw
      simp only [treeSide, mem_ofPred_eq] at hw
      omega
  exact (hp hu hwu).symm.trans (hp hv hwv)

/-- **Child decomposition of a tree side.** For any edge `T.Adj t p`, `treeSide t p` consists of
`t` together with the disjoint subtrees `treeSide c t` over all neighbours `c ≠ p` of `t`. -/
theorem treeSide_eq_insert_biUnion {t p : ι} (hp : T.Adj t p) :
    hT.treeSide t p = insert t (⋃ c ∈ {c : ι | T.Adj t c ∧ c ≠ p}, hT.treeSide c t) := by
  have hcompl : hT.treeSide t p = (hT.treeSide p t)ᶜ := by
    rw [hT.treeSide_compl_of_adj hp, compl_compl]
  ext w
  simp only [mem_insert_iff, mem_iUnion, mem_ofPred_eq]
  refine ⟨fun hw => ?_, ?_⟩
  · by_cases hwt : w = t
    · exact Or.inl hwt
    · have htw : t ≠ w := Ne.symm hwt
      have hlen := hT.length_pathTo_parent w htw
      refine Or.inr ⟨hT.parent w t, ⟨hT.adj_parent w htw, fun hcp => ?_⟩, ?_⟩
      · rw [hcp] at hlen
        rw [hcompl] at hw
        exact hw (by simp only [treeSide, mem_ofPred_eq]; omega)
      · simp only [treeSide, mem_ofPred_eq]; omega
  · rintro (rfl | ⟨c, ⟨htc, hcp⟩, hwc⟩)
    · exact hT.self_mem_treeSide_of_adj hp
    · rw [hcompl, mem_compl_iff]
      exact Set.disjoint_left.mp (hT.disjoint_treeSide_of_adj htc hp hcp) hwc

/-- For an edge `T.Adj t p` and another neighbour `c ≠ p` of `t`, the child subtree
`hT.treeSide c t` is a strict subset of `hT.treeSide t p`. -/
theorem treeSide_ssubset_of_adj {t p c : ι} (hp : T.Adj t p) (hc : T.Adj t c) (hcp : c ≠ p) :
    hT.treeSide c t ⊂ hT.treeSide t p :=
  ⟨fun _ hw =>
    hT.treeSide_eq_insert_biUnion hp ▸ mem_insert_of_mem t (mem_iUnion₂.mpr ⟨c, ⟨hc, hcp⟩, hw⟩),
   fun h => hT.not_mem_treeSide_other hc.symm (h (hT.self_mem_treeSide_of_adj hp))⟩

/-- An edge `T.Adj v p` separates `hT.treeSide v p` from its complement: the only edge of `T`
crossing from `z ∈ hT.treeSide v p` to `y ∉ hT.treeSide v p` is `(z, y) = (v, p)`. -/
theorem eq_of_mem_treeSide_of_adj_notMem {v p z y : ι} (hadj : T.Adj v p)
    (hz : z ∈ hT.treeSide v p) (hy : y ∉ hT.treeSide v p) (hzy : T.Adj z y) :
    z = v ∧ y = p := by
  induction v using (_root_.measure fun v => (hT.pathTo z v).length).wf.induction
      generalizing p
  rename_i v ih
  rcases mem_insert_iff.mp (hT.treeSide_eq_insert_biUnion hadj ▸ hz) with rfl | hzu
  · exact ⟨rfl, Classical.byContradiction fun hyp =>
      hy ((hT.treeSide_ssubset_of_adj hadj hzy hyp).subset
        (hT.self_mem_treeSide_of_adj hzy.symm))⟩
  · obtain ⟨c, ⟨hadj_vc, hcp⟩, hzc⟩ := mem_iUnion₂.mp hzu
    obtain ⟨_, rfl⟩ := @ih c hzc v hadj_vc.symm hzc
      fun hyc => hy ((hT.treeSide_ssubset_of_adj hadj hadj_vc hcp).subset hyc)
    exact (hy (hT.self_mem_treeSide_of_adj hadj)).elim

end SimpleGraph.IsTree

namespace Cslib.ForMathlib.SimpleGraph

/-- Any walk in `T.induce S` crossing from `hT.treeSide u v` to its complement witnesses
`u, v ∈ S`. -/
theorem mem_of_induce_walk_crosses_treeSide {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree)
    {S : Set ι} {u v : ι} (huv : T.Adj u v) {a b : S} (p : (T.induce S).Walk a b)
    (ha : a.val ∈ hT.treeSide u v) (hb : b.val ∉ hT.treeSide u v) :
    u ∈ S ∧ v ∈ S := by
  induction p with
  | nil => exact absurd ha hb
  | @cons x y _ hxy _ ih =>
    by_cases hy : y.val ∈ hT.treeSide u v
    · exact ih hy hb
    · obtain ⟨hxu, hyv⟩ := hT.eq_of_mem_treeSide_of_adj_notMem huv ha hy hxy
      exact ⟨hxu ▸ x.property, hyv ▸ y.property⟩

end Cslib.ForMathlib.SimpleGraph
