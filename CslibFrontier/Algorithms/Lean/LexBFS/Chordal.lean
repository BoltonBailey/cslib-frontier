/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.LexBFS.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.PerfectElimination
public import Mathlib.Data.Fintype.Card

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Walk.Chord
import CslibFrontier.Foundations.Data.Nat.LeastGreatest

/-!
# LexBFS recognizes chordal graphs

Rose, Tarjan and Lueker proved that reversing a LexBFS order of a chordal graph gives a perfect
elimination order [RoseTarjanLueker1976, §4.2, pp. 275–276]. The proof here uses only
the four-point property (`Cslib.Algorithms.Lean.LexBFS.HasLexBFSFourPointProperty`). It applies
to every distinct list with that property, assuming the induced graph is chordal.

Suppose `c` has two nonadjacent neighbors `a` and `b` before it, with `a` before `b`. Then `a, c, b`
is an induced path. The four-point property applied to `a, b, c` gives a vertex `d` before `a`,
adjacent to `b` but not to `c`; choosing the first vertex where `b` and `c` differ, every vertex
before `d` is adjacent to `b` exactly when it is adjacent to `c`. This makes `d` nonadjacent to the
interior of the path, so in a chordal graph `d` is not adjacent to `a`, and `d` followed by the
reversed path is again an induced path of the same shape, starting at an earlier vertex. Since
there is no infinite descent, there is no such `c`.

Consequently, a finite graph is chordal exactly when it has a perfect elimination order listing
every vertex [RoseTarjanLueker1976, Theorem A, p. 268, attributed to Rose and Dirac]. Running LexBFS
on distinct input vertices and checking its reversed order recognizes chordal graphs.

## Main results

* `Cslib.Algorithms.Lean.LexBFS.HasLexBFSFourPointProperty.isPerfectEliminationOrder_reverse`:
  on a chordal induced graph, reversing a distinct list with that property gives a perfect
  elimination order.
* `Cslib.Algorithms.Lean.LexBFS.isPerfectEliminationOrder_reverse_lexBFS`: **Rose–Tarjan–Lueker**,
  the reverse of a LexBFS order on distinct vertices of a chordal induced graph is a perfect
  elimination order.
* `Cslib.Algorithms.Lean.LexBFS.isChordal_induce_iff`: the subgraph induced by distinct vertices
  `vs` is chordal exactly when the reversed LexBFS order of `vs` is a perfect elimination order.
* `Cslib.Algorithms.Lean.LexBFS.isChordal_iff_exists_isPerfectEliminationOrder`:
  a finite graph is chordal exactly when it has a perfect elimination order listing every vertex.

## References

* [D. J. Rose, R. E. Tarjan and G. S. Lueker, *Algorithmic aspects of vertex elimination on
  graphs*][RoseTarjanLueker1976]
* [A. Brandstädt, F. F. Dragan and F. Nicolai, *LexBFS-orderings and powers of chordal
  graphs*][BrandstadtDraganNicolai1997], pp. 29–30.
-/

public section

namespace Cslib.Algorithms.Lean.LexBFS

open SimpleGraph Cslib.ForMathlib.SimpleGraph Cslib.ForMathlib.SimpleGraph.Walk

variable {α : Type*} {G : SimpleGraph α} {σ : List α}

/-- The four-point property with the first vertex where the two later vertices differ: every
vertex before it is adjacent to both or to neither. -/
private theorem HasLexBFSFourPointProperty.exists_first
    (h : HasLexBFSFourPointProperty G σ) {i j k : ℕ}
    (hk : k < σ.length) (hij : i < j) (hjk : j < k)
    (hik : G.Adj (σ[i]'(by omega)) σ[k]) (hij' : ¬G.Adj (σ[i]'(by omega)) (σ[j]'(by omega))) :
    ∃ l, ∃ hli : l < i, G.Adj σ[l] (σ[j]'(by omega)) ∧ ¬G.Adj σ[l] σ[k] ∧
      ∀ m (hml : m < l), (G.Adj σ[m] (σ[j]'(by omega)) ↔ G.Adj σ[m] σ[k]) := by
  obtain ⟨l₀, hli₀, hl₁₀, hl₂₀⟩ := h i j k hk hij hjk hik hij'
  obtain ⟨l, ⟨hlt, hdiff⟩, hmin'⟩ := Nat.exists_least
    (P := fun m => ∃ hm : m < i, ¬(G.Adj (σ[m]'(by omega)) (σ[j]'(by omega)) ↔
      G.Adj (σ[m]'(by omega)) σ[k]))
    ⟨l₀, hli₀, fun hiff => hl₂₀ (hiff.mp hl₁₀)⟩
  have hmin (m : ℕ) (hm : m < l) (hm' : m < i) :
      G.Adj (σ[m]'(by omega)) (σ[j]'(by omega)) ↔ G.Adj (σ[m]'(by omega)) σ[k] :=
    by_contra fun hcon => hmin' m hm ⟨hm', hcon⟩
  by_cases hck : G.Adj (σ[l]'(by omega)) σ[k]
  · exfalso
    have hcj : ¬G.Adj (σ[l]'(by omega)) (σ[j]'(by omega)) := fun hcj =>
      hdiff ⟨fun _ => hck, fun _ => hcj⟩
    obtain ⟨m, hm, hm₁, hm₂⟩ := h l j k hk (by omega) hjk hck hcj
    exact hm₂ ((hmin m hm (by omega)).mp hm₁)
  · refine ⟨l, hlt, ?_, hck, fun m hm => hmin m hm (by omega)⟩
    by_contra hcj
    exact hdiff ⟨fun h' => absurd h' hcj, fun h' => absurd h' hck⟩

variable [DecidableEq α]

/-- The descent follows chordless paths, using `Walk.IsPath` to exclude repeated vertices.
The first endpoint occurs earlier in `σ` than the last endpoint, which occurs earlier than the
second vertex. Earlier vertices see each interior vertex exactly as they see the second vertex. -/
private theorem HasLexBFSFourPointProperty.descent
    (h : HasLexBFSFourPointProperty G σ) (hnd : σ.Nodup)
    (hG : IsChordal (G.induce {v | v ∈ σ})) (n : ℕ) :
    ∀ (x y z : α) (p : G.Walk x y), σ.idxOf x = n →
      (∀ v ∈ p.support, v ∈ σ) → p.IsPath → p.IsChordless → 2 ≤ p.length → p.getVert 1 = z →
      σ.idxOf x < σ.idxOf y → σ.idxOf y < σ.idxOf z →
      (∀ v ∈ p.support, σ.idxOf x ≤ σ.idxOf v) →
      (∀ m (hm : m < σ.length), m < σ.idxOf x → ∀ v ∈ p.support, v ≠ x → v ≠ y →
        (G.Adj σ[m] v ↔ G.Adj σ[m] z)) → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z p hxn hpσ hp hc hlen hz hxy hyz hmin hinv
  have hxσ : x ∈ σ := hpσ x p.start_mem_support
  have hyσ : y ∈ σ := hpσ y p.end_mem_support
  have hzσ : z ∈ σ := hpσ z (hz ▸ p.getVert_mem_support 1)
  have hk : σ.idxOf z < σ.length := List.idxOf_lt_length_of_mem hzσ
  have hσx : σ[σ.idxOf x]'(List.idxOf_lt_length_of_mem hxσ) = x := List.getElem_idxOf _
  have hσy : σ[σ.idxOf y]'(List.idxOf_lt_length_of_mem hyσ) = y := List.getElem_idxOf _
  have hσz : σ[σ.idxOf z] = z := List.getElem_idxOf _
  have hxz : G.Adj x z := by
    simpa only [Walk.getVert_zero, hz] using p.adj_getVert_succ (i := 0) (by omega)
  have hnxy : ¬G.Adj x y := by
    intro hxy'
    have := hp.length_eq_one_of_mem_edges
      (hc.mem_edges p.start_mem_support p.end_mem_support hxy')
    omega
  obtain ⟨l, hli, hdy, hdz, hagree⟩ := h.exists_first hk hxy hyz (by rwa [hσx, hσz])
    (by rwa [hσx, hσy])
  simp only [hσy, hσz] at hdy hdz hagree
  have hl : l < σ.length := by omega
  set d := σ[l] with hd
  have hdσ : d ∈ σ := List.getElem_mem _
  have hdidx : σ.idxOf d = l := hnd.idxOf_getElem l hl
  have hdp : d ∉ p.support := fun hd' => by
    have := hmin d hd'
    omega
  have hdint (v : α) (hv : v ∈ p.support) (hvx : v ≠ x) (hvy : v ≠ y) :
      ¬G.Adj d v := fun hdv => hdz ((hinv l hl hli v hv hvx hvy).mp hdv)
  have hdx : ¬G.Adj d x := by
    intro hdx
    obtain ⟨v, hv, hvx, hvy, hdv⟩ :=
      hG.exists_adj_of_isPath_induce hp hc hlen hpσ hdσ hdp hdx hdy
    exact hdint v hv hvx hvy hdv
  have hcrev := Cslib.ForMathlib.SimpleGraph.Walk.IsChordless.reverse hc
  have hcons : (p.reverse.cons hdy).IsChordless := IsChordless.cons hcrev hdy fun v hv hdv => by
    have hvp : v ∈ p.support := by simpa only [Walk.support_reverse, List.mem_reverse] using hv
    by_contra hvy
    by_cases hvx : v = x
    · exact hdx (hvx ▸ hdv)
    · exact hdint v hvp hvx hvy hdv
  refine ih l (by omega) d x y (p.reverse.cons hdy) hdidx ?_
    (hp.reverse.cons (by simpa only [Walk.support_reverse, List.mem_reverse] using hdp)) hcons
    (by simp only [Walk.length_cons, Walk.length_reverse]; omega) (by simp) (by omega) hxy ?_ ?_
  · intro v hv
    simp only [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at hv
    rcases hv with rfl | hv
    · exact hdσ
    · exact hpσ v hv
  · intro v hv
    simp only [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at hv
    rcases hv with rfl | hv
    · exact le_refl _
    · have := hmin v hv
      omega
  · intro m hm hmd v hv hvd hvx
    have hvp : v ∈ p.support := by
      simp only [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at hv
      exact hv.resolve_left hvd
    by_cases hvy : v = y
    · rw [hvy]
    · exact (hinv m hm (by omega) v hvp hvx hvy).trans (hagree m (by omega)).symm

omit [DecidableEq α] in
/-- In a chordal graph whose vertex order has the four-point property, the neighbors of a vertex
that come before it are pairwise adjacent. -/
private theorem HasLexBFSFourPointProperty.adj_of_lt
    (h : HasLexBFSFourPointProperty G σ) (hnd : σ.Nodup)
    (hG : IsChordal (G.induce {v | v ∈ σ})) {a b c : ℕ} (hc : c < σ.length)
    (hbc : b < c) (hab : a < b) (hca : G.Adj σ[c] (σ[a]'(by omega)))
    (hcb : G.Adj σ[c] (σ[b]'(by omega))) : G.Adj (σ[a]'(by omega)) (σ[b]'(by omega)) := by
  classical
  by_contra hnab
  have hidx (t : ℕ) (ht : t < σ.length) : σ.idxOf σ[t] = t := hnd.idxOf_getElem t ht
  have hxz : G.Adj (σ[a]'(by omega)) σ[c] := hca.symm
  have hxy : σ[a]'(by omega) ≠ σ[b]'(by omega) := fun he =>
    absurd ((hnd.getElem_inj_iff).mp he) (by omega)
  let p : G.Walk σ[a] σ[b] := .cons hxz hcb.toWalk
  have hp : p.IsPath :=
    hcb.isPath_toWalk.cons (by simp [G.ne_of_adj hxz, hxy])
  have hpchordless : p.IsChordless := IsChordless.cons hcb.isChordless_toWalk hxz fun v hv h => by
    simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · rfl
    · exact (hnab h).elim
  refine h.descent hnd hG _ σ[a] σ[b] σ[c] p rfl ?_ hp hpchordless (by simp [p]) rfl
    (by rw [hidx, hidx]; omega) (by rw [hidx, hidx]; omega) ?_ ?_
  · intro v hv
    simp only [p, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact List.getElem_mem _
  · intro v hv
    simp only [p, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp only [hidx] <;> omega
  · intro m hm hmx v hv hvx hvy
    have hvz : v = σ[c] := by simpa [p, Adj.toWalk, hvx, hvy] using hv
    rw [hvz]

omit [DecidableEq α] in
/-- **Orders with the four-point property eliminate chordal graphs.** If `σ` lists distinct
vertices, has the four-point property and induces a chordal graph, then its reverse is a perfect
elimination order: the neighbors of each vertex that come before it in `σ` are pairwise
adjacent. -/
theorem HasLexBFSFourPointProperty.isPerfectEliminationOrder_reverse
    (h : HasLexBFSFourPointProperty G σ) (hnd : σ.Nodup)
    (hG : IsChordal (G.induce {v | v ∈ σ})) : IsPerfectEliminationOrder G σ.reverse := by
  apply isPerfectEliminationOrder_iff_fin.mpr
  refine ⟨List.nodup_reverse.mpr hnd, fun i j k hij hik hjk hcj hck => ?_⟩
  have hj := j.isLt
  have hk := k.isLt
  have hij : i.val < j.val := hij
  have hik : i.val < k.val := hik
  have hjk : j.val ≠ k.val := Fin.val_ne_of_ne hjk
  simp only [List.length_reverse] at hj hk
  simp only [Fin.getElem_fin, List.getElem_reverse] at hcj hck ⊢
  rcases Nat.lt_or_gt_of_ne (show σ.length - 1 - j ≠ σ.length - 1 - k by omega) with hlt | hlt
  · exact h.adj_of_lt hnd hG (by omega) (by omega) hlt hcj hck
  · exact (h.adj_of_lt hnd hG (by omega) (by omega) hlt hck hcj).symm

private theorem setOf_mem_lexBFS (adj : α → α → Bool) (vs : List α) :
    {v | v ∈ lexBFS adj vs} = {v | v ∈ vs} :=
  Set.ext fun _ => mem_lexBFS

/-- **Rose–Tarjan–Lueker.** The reverse of a LexBFS order of a chordal graph is a perfect
elimination order. Here LexBFS runs on the distinct vertices `vs`, and the graph they induce is
chordal; `adj` need agree with `G` only between vertices in `vs`
[RoseTarjanLueker1976, §4.2, pp. 275–276]. -/
theorem isPerfectEliminationOrder_reverse_lexBFS {adj : α → α → Bool}
    {vs : List α} (hadj : ∀ u ∈ vs, ∀ v ∈ vs, adj u v = true ↔ G.Adj u v) (hvs : vs.Nodup)
    (hG : IsChordal (G.induce {v | v ∈ vs})) :
    IsPerfectEliminationOrder G (lexBFS adj vs).reverse :=
  (hasLexBFSFourPointProperty_lexBFS vs hadj).isPerfectEliminationOrder_reverse (nodup_lexBFS hvs)
    (by rwa [setOf_mem_lexBFS])

/-- **LexBFS recognizes chordal graphs.** The subgraph induced by the distinct vertices `vs` is
chordal exactly when the reverse of the LexBFS order of `vs` is a perfect elimination order.
Adjacency agreement is needed only on pairs from `vs`
[RoseTarjanLueker1976, §5.2, p. 280]. -/
theorem isChordal_induce_iff {adj : α → α → Bool} {vs : List α}
    (hadj : ∀ u ∈ vs, ∀ v ∈ vs, adj u v = true ↔ G.Adj u v) (hvs : vs.Nodup) :
    IsChordal (G.induce {v | v ∈ vs}) ↔ IsPerfectEliminationOrder G (lexBFS adj vs).reverse :=
  ⟨isPerfectEliminationOrder_reverse_lexBFS hadj hvs, fun h => by
    have hset : {v | v ∈ (lexBFS adj vs).reverse} = {v | v ∈ vs} :=
      Set.ext fun _ => by simp [mem_lexBFS]
    exact hset ▸ h.isChordal_induce⟩

omit [DecidableEq α] in
/-- A finite graph is chordal exactly when it has a perfect elimination order listing every
vertex [RoseTarjanLueker1976, Theorem A, p. 268, attributed to Rose and Dirac]. -/
theorem isChordal_iff_exists_isPerfectEliminationOrder [Finite α] :
    IsChordal G ↔ ∃ σ : List α, IsPerfectEliminationOrder G σ ∧ ∀ v, v ∈ σ := by
  classical
  have := Fintype.ofFinite α
  refine ⟨fun hG => ⟨(lexBFS (fun u v => decide (G.Adj u v)) Finset.univ.toList).reverse,
    isPerfectEliminationOrder_reverse_lexBFS (fun _ _ _ _ => decide_eq_true_iff)
      (Finset.nodup_toList _) (hG.induce _), fun v => by simp [mem_lexBFS]⟩,
    fun ⟨σ, h, hσ⟩ => h.isChordal hσ⟩

end Cslib.Algorithms.Lean.LexBFS
