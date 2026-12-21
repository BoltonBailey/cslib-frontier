/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.PerfectElimination
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Separator
public import CslibFrontier.Init

/-!
# Dirac's Chordal Characterizations and Fulkerson–Gross PEO Equivalence

Zero-`Real`, zero-`Complex` formalization of G. A. Dirac's (1961) minimal-vertex-separator clique
characterization, two-simplicial-vertices theorems, and D. R. Fulkerson and O. A. Gross's (1965)
three-way perfect elimination ordering equivalence atop `SimpleGraph.IsVertexSeparator`
(`Separator.lean`), `Cslib.ForMathlib.SimpleGraph.IsChordal`, and
`Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder` (`PerfectElimination.lean`).

## Main definitions

* `Cslib.Combinatorics.ChordalAndPerfectGraphs.IsSimplicialIn`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.IsSimplicialVertex`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.IsMinVertexSeparator`

## Main results

* `Cslib.Combinatorics.ChordalAndPerfectGraphs.dirac_isChordal_iff_minSep_isClique`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.dirac_two_nonadj_simplicial_in`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.dirac_two_simplicial_vertices`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.dirac_fulkerson_gross_chordal_iff`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.ChordalAndPerfectGraphs

open Cslib.ForMathlib.SimpleGraph (IsChordal IsPerfectEliminationOrder
  cycleGraph_adj_iff_val isChordal_iff_not_cycleGraph_isIndContained)

universe u

/-- `v` is simplicial in the induced subgraph `G[S]`: `v ∈ S` and its `S`-neighbors form a
clique. -/
@[expose] def IsSimplicialIn {V : Type u} (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  v ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y

/-- `v` is a simplicial vertex of `G`: its neighborhood is a clique. -/
@[expose] def IsSimplicialVertex {V : Type u} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ x y : V, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y

/-- Inclusion-minimal `u`–`v` vertex separator in `G`, built directly atop
`SimpleGraph.IsVertexSeparator`. -/
@[expose] def IsMinVertexSeparator {V : Type u} (G : SimpleGraph V) (u v : V)
    (K : Finset V) : Prop :=
  G.IsVertexSeparator u v K ∧ ∀ K' : Finset V, K' ⊂ K → ¬ G.IsVertexSeparator u v K'

/-! #### Dirac's minimal-separator clique characterization -/

private theorem mem_reachAvoiding_iff_reachable {V : Type u} {G : SimpleGraph V} {u w : V}
    {K : Finset V} (hu : u ∉ K) (hw : w ∉ K) :
    w ∈ G.reachAvoiding {u} (K : Set V) ↔ (G.induce (K : Set V)ᶜ).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  have h := (SimpleGraph.isVertexSeparator_iff_isSeparator (G := G) (u := u) (v := w)
    (T := K)).symm.trans SimpleGraph.isVertexSeparator_iff_not_reachable_induce
  simp only [SimpleGraph.isSeparator_iff_forall_notMem_reachAvoiding, Set.mem_singleton_iff,
    forall_eq] at h
  exact not_iff_not.1 ⟨fun hnot => (h.1 ⟨hu, hw, hnot⟩).2.2, fun hnr => (h.2 ⟨hu, hw, hnr⟩).2.2⟩

private theorem isVertexSeparator_symm {V : Type u} {G : SimpleGraph V} {u v : V}
    {K : Finset V} (h : G.IsVertexSeparator u v K) : G.IsVertexSeparator v u K :=
  let ⟨hu, hv, hnr⟩ := SimpleGraph.isVertexSeparator_iff_not_reachable_induce.1 h
  SimpleGraph.isVertexSeparator_iff_not_reachable_induce.2 ⟨hv, hu, fun hr => hnr hr.symm⟩

private theorem reachAvoiding_disjoint_of_isVertexSeparator {V : Type u} {G : SimpleGraph V}
    {u v w : V} {K : Finset V} (hsep : G.IsVertexSeparator u v K)
    (hw₁ : w ∈ G.reachAvoiding {u} (K : Set V)) : w ∉ G.reachAvoiding {v} (K : Set V) := fun hw₂ =>
  let ⟨hu, hv, hnr⟩ := SimpleGraph.isVertexSeparator_iff_not_reachable_induce.1 hsep
  let hwK := SimpleGraph.notMem_of_mem_reachAvoiding hw₁
  hnr (((mem_reachAvoiding_iff_reachable hu hwK).1 hw₁).trans
    ((mem_reachAvoiding_iff_reachable hv hwK).1 hw₂).symm)

private theorem not_adj_reachAvoiding_of_isVertexSeparator {V : Type u} {G : SimpleGraph V}
    {u v x y : V} {K : Finset V} (hsep : G.IsVertexSeparator u v K)
    (hx : x ∈ G.reachAvoiding {u} (K : Set V)) (hy : y ∈ G.reachAvoiding {v} (K : Set V)) :
    ¬ G.Adj x y := fun hadj =>
  reachAvoiding_disjoint_of_isVertexSeparator hsep
    (SimpleGraph.mem_reachAvoiding_of_adj hx hadj (SimpleGraph.notMem_of_mem_reachAvoiding hy)) hy

private theorem exists_adj_reachAvoiding_of_minSep {V : Type u} {G : SimpleGraph V} {u v x : V}
    {K : Finset V} (hmin : IsMinVertexSeparator G u v K) (hx : x ∈ K) :
    ∃ a : V, a ∈ G.reachAvoiding {u} (K : Set V) ∧ G.Adj a x := by
  classical
  by_contra! hno
  have hstep {a b : V} (hab : G.Adj a b) (ha : a ∈ G.reachAvoiding {u} (K : Set V))
      (hb : b ∉ ((K.erase x : Finset V) : Set V)) : b ∈ G.reachAvoiding {u} (K : Set V) :=
    SimpleGraph.mem_reachAvoiding_of_adj ha hab fun hbK =>
      hno a ha ((Finset.mem_erase.not.1 hb |> fun h => by grind : b = x) ▸ hab)
  exact hmin.2 (K.erase x) (Finset.erase_ssubset hx) <|
    SimpleGraph.isVertexSeparator_iff_isSeparator.2
      ⟨fun h => hmin.1.1 (Finset.mem_of_mem_erase h),
       fun h => hmin.1.2.1 (Finset.mem_of_mem_erase h),
       SimpleGraph.isSeparator_of_forall_adj (fun z => decide (z ∈ G.reachAvoiding {u} (K : Set V)))
         (fun _ _ hab ha hb => decide_eq_decide.2 ⟨(hstep hab · hb), (hstep hab.symm · ha)⟩)
         (fun _ h _ => (Set.mem_singleton_iff.1 h).symm ▸
           decide_eq_true (SimpleGraph.mem_reachAvoiding_of_mem rfl hmin.1.1))
         (fun _ h _ => decide_eq_false <| (SimpleGraph.isSeparator_iff_forall_notMem_reachAvoiding.1
           (SimpleGraph.isVertexSeparator_iff_isSeparator.1 hmin.1).2.2) _ h)⟩

private theorem exists_isMinVertexSeparator_of_not_adj {V : Type u} [Finite V]
    {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (hnotadj : ¬ G.Adj u v) :
    ∃ K : Finset V, IsMinVertexSeparator G u v K := by
  classical
  cases nonempty_fintype V
  have hsep0 : G.IsVertexSeparator u v ((Finset.univ.erase u).erase v) :=
    SimpleGraph.isVertexSeparator_iff_forall_walk.2 ⟨by simp, by simp, fun p => match p with
      | .nil => (huv rfl).elim
      | .cons huw .nil => (hnotadj huw).elim
      | .cons _ (.cons _ _) =>
          ⟨_, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _), by grind⟩⟩
  obtain ⟨K, hK, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (G.IsVertexSeparator u v)) Finset.card
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsep0⟩⟩
  exact ⟨K, (Finset.mem_filter.1 hK).2, fun K' hsub hsep' => not_le_of_gt (Finset.card_lt_card hsub)
    (hmin K' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsep'⟩))⟩

/-- Two non-adjacent vertices `s, t` in a minimal `w`–`w'` separator are joined by a chordless
path of length `≥ 2` whose internal vertices all lie in `G.reachAvoiding {w} K`. -/
private theorem exists_chordless_path_in_reachAvoiding {V : Type u} {G : SimpleGraph V}
    {w w' s t : V} {K : Finset V} (hmin : IsMinVertexSeparator G w w' K) (hs : s ∈ K) (ht : t ∈ K)
    (hst : s ≠ t) (hnotadj : ¬ G.Adj s t) :
    ∃ p : G.Walk s t, p.IsPath ∧ p.IsChordless ∧ 2 ≤ p.length ∧
      ∀ z ∈ p.support, z ≠ s → z ≠ t → z ∈ G.reachAvoiding {w} (K : Set V) := by
  classical
  obtain ⟨a, haR, has⟩ := exists_adj_reachAvoiding_of_minSep hmin hs
  obtain ⟨b, hbR, hbt⟩ := exists_adj_reachAvoiding_of_minSep hmin ht
  have ha := (mem_reachAvoiding_iff_reachable hmin.1.1
    (SimpleGraph.notMem_of_mem_reachAvoiding haR)).1 haR
  let P (len : ℕ) : Prop :=
    ∃ p : G.Walk s t, p.length = len ∧
      ∀ z ∈ p.support, z ≠ s → z ≠ t → z ∈ G.reachAvoiding {w} (K : Set V)
  have hP : ∃ len, P len := by
    obtain ⟨q⟩ := ha.symm.trans <|
      (mem_reachAvoiding_iff_reachable hmin.1.1 (SimpleGraph.notMem_of_mem_reachAvoiding hbR)).1 hbR
    let q' : G.Walk a b := q.map (SimpleGraph.Embedding.induce _).toHom
    refine ⟨_, .cons has.symm (q'.concat hbt), rfl, fun z hz hzs hzt => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false] at hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (SimpleGraph.Walk.support_map _ q ▸
      (hz.resolve_left hzs).resolve_right hzt)
    exact (mem_reachAvoiding_iff_reachable hmin.1.1 x.prop).2 (ha.trans ⟨q.takeUntil x hx⟩)
  obtain ⟨p₀, hp₀len, hp₀C⟩ := Nat.find_spec hP
  let p := p₀.bypass
  have hpC : ∀ z ∈ p.support, z ≠ s → z ≠ t → z ∈ G.reachAvoiding {w} (K : Set V) :=
    fun z hz => hp₀C z (p₀.support_bypass_subset_support hz)
  have hplen : p.length = Nat.find hP :=
    le_antisymm (hp₀len ▸ p₀.length_bypass_le_length) (Nat.find_min' hP ⟨p, rfl, hpC⟩)
  have hcut {u v : V} (hu : u ∈ p.support) (hv : v ∈ p.support) (huv : G.Adj u v)
      (hlt : p.support.idxOf u < p.support.idxOf v) : s(u, v) ∈ p.edges := by
    have hidx_v := p.length_support ▸ List.idxOf_lt_length_of_mem hv
    rcases eq_or_lt_of_le (Nat.add_one_le_iff.2 hlt) with heq | hgap
    · exact p.mk_mem_edges_iff_exists.mpr ⟨p.support.idxOf u, by omega, by
        rw [← p.support_getElem_eq_getVert (List.idxOf_lt_length_of_mem hu), heq,
          ← p.support_getElem_eq_getVert (List.idxOf_lt_length_of_mem hv),
          List.getElem_idxOf, List.getElem_idxOf]⟩
    · have hmin' := Nat.find_min' hP ⟨(p.takeUntil u hu).append (.cons huv (p.dropUntil v hv)), rfl,
        fun z hz => hpC z <| ((SimpleGraph.Walk.mem_support_append_iff _ _).1 hz).elim
          (fun h => p.support_takeUntil_subset_support hu h) fun h =>
            (List.mem_cons.1 h).elim (· ▸ hu) (fun h => p.support_dropUntil_subset_support hv h)⟩
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_takeUntil, SimpleGraph.Walk.length_dropUntil] at hmin'
      omega
  refine ⟨p, p₀.bypass_isPath, SimpleGraph.Walk.isChordless_iff_forall_mem_edges.mpr
    fun u v hu hv huv => (lt_or_gt_of_ne fun h => huv.ne ((List.idxOf_inj hu).1 h)).elim
      (hcut hu hv huv) fun hgt => by simpa only [Sym2.eq_swap] using hcut hv hu huv.symm hgt,
    by_contra fun hlt => (by omega : p.length = 0 ∨ p.length = 1).elim
      (fun h0 => hst (p.getVert_zero.symm.trans (h0 ▸ p.getVert_length)))
      (fun h1 => hnotadj (by simpa [← h1] using p.adj_getVert_succ (i := 0) (by omega))), hpC⟩

/-- **G. A. Dirac's (1961) Minimal-Vertex-Separator Clique Theorem (`iff`).** A finite graph `G`
is chordal iff every inclusion-minimal `u`–`v` vertex separator of `G` is a clique. -/
theorem dirac_isChordal_iff_minSep_isClique {V : Type u} [Finite V] (G : SimpleGraph V) :
    IsChordal G ↔
      ∀ u v : V, ∀ K : Finset V, IsMinVertexSeparator G u v K → G.IsClique (K : Set V) := by
  classical
  constructor
  · intro hG u v K hmin x hx y hy hxy
    by_contra hnotadj
    obtain ⟨p₁, hp₁_path, hp₁_ch, hp₁_len, hp₁_in⟩ :=
      exists_chordless_path_in_reachAvoiding hmin hx hy hxy hnotadj
    obtain ⟨p₂, hp₂_path, hp₂_ch, hp₂_len, hp₂_in⟩ := exists_chordless_path_in_reachAvoiding
      ⟨isVertexSeparator_symm hmin.1, fun K' hsub h => hmin.2 K' hsub (isVertexSeparator_symm h)⟩
      hy hx hxy.symm (fun h => hnotadj h.symm)
    have hne {a b : V} {p : G.Walk a b} (hp : p.IsPath) {w} (hw : w ∈ p.support.tail) : w ≠ a :=
      fun h => (List.nodup_cons.1 ((show p.support = a :: p.support.tail by cases p <;> rfl) ▸
        hp.support_nodup)).1 (h ▸ hw)
    have hdisj : p₁.support.tail.Disjoint p₂.support.tail := fun z h1 h2 =>
      reachAvoiding_disjoint_of_isVertexSeparator hmin.1
        (hp₁_in z (List.mem_of_mem_tail h1) (hne hp₁_path h1) (hne hp₂_path h2))
        (hp₂_in z (List.mem_of_mem_tail h2) (hne hp₂_path h2) (hne hp₁_path h1))
    have hcross {a b : V} (ha1 : a ∈ p₁.support) (hb2 : b ∈ p₂.support) (hab : G.Adj a b) :
        s(a, b) ∈ p₁.edges ∨ s(a, b) ∈ p₂.edges :=
      if ha2 : a ∈ p₂.support then Or.inr (hp₂_ch.mem_edges ha2 hb2 hab)
      else if hb1 : b ∈ p₁.support then Or.inl (hp₁_ch.mem_edges ha1 hb1 hab)
      else (not_adj_reachAvoiding_of_isVertexSeparator hmin.1
        (hp₁_in _ ha1 (fun h => ha2 (h ▸ p₂.end_mem_support))
          (fun h => ha2 (h ▸ p₂.start_mem_support)))
        (hp₂_in _ hb2 (fun h => hb1 (h ▸ p₁.end_mem_support))
          (fun h => hb1 (h ▸ p₁.start_mem_support))) hab).elim
    exact hG (p₁.append p₂) (hp₁_path.isCycle_append hp₂_path hdisj (Or.inl (by omega)))
      ((SimpleGraph.Walk.length_append p₁ p₂).symm ▸ Nat.add_le_add hp₁_len hp₂_len) <|
      SimpleGraph.Walk.isChordless_iff_forall_mem_edges.2 fun a b ha hb hab => by
        rw [SimpleGraph.Walk.edges_append, List.mem_append]
        exact ((SimpleGraph.Walk.mem_support_append_iff p₁ p₂).1 ha).elim
          (fun ha1 => ((SimpleGraph.Walk.mem_support_append_iff p₁ p₂).1 hb).elim
            (fun hb1 => Or.inl (hp₁_ch.mem_edges ha1 hb1 hab)) (hcross ha1 · hab))
          (fun ha2 => ((SimpleGraph.Walk.mem_support_append_iff p₁ p₂).1 hb).elim
            (fun hb1 => by simpa only [Sym2.eq_swap] using hcross hb1 ha2 hab.symm)
            (fun hb2 => Or.inr (hp₂_ch.mem_edges ha2 hb2 hab)))
  · rw [isChordal_iff_not_cycleGraph_isIndContained]
    intro hclique n hn ⟨f⟩
    have hcy (a b : Fin n) :=
      cycleGraph_adj_iff_val (by omega : 2 ≤ n) (u := a) (v := b)
    have hs {a b : Fin n} (h : a.val + 1 = b.val) : G.Adj (f a) (f b) :=
      f.map_adj_iff.2 ((hcy a b).2 (Or.inl h))
    obtain ⟨K, hmin⟩ := exists_isMinVertexSeparator_of_not_adj
      (u := f ⟨0, by omega⟩) (v := f ⟨2, by omega⟩)
      (f.injective.ne (by simp [Fin.ext_iff])) (f.map_adj_iff.not.2 ((hcy _ _).not.2 (by grind)))
    have h1K : f ⟨1, by omega⟩ ∈ K := by_contra fun h1 =>
      reachAvoiding_disjoint_of_isVertexSeparator hmin.1
        (SimpleGraph.mem_reachAvoiding_of_adj (SimpleGraph.mem_reachAvoiding_of_adj
          (SimpleGraph.mem_reachAvoiding_of_mem rfl hmin.1.1) (hs rfl) h1) (hs rfl) hmin.1.2.1)
        (SimpleGraph.mem_reachAvoiding_of_mem rfl hmin.1.2.1)
    obtain ⟨j, hj3, hjK⟩ : ∃ j : Fin n, 3 ≤ j.val ∧ f j ∈ K := by
      by_contra! hno
      have hreach : ∀ k (h2 : 2 ≤ k) (hk : k < n),
          f ⟨k, hk⟩ ∈ G.reachAvoiding {f ⟨2, by omega⟩} (K : Set V) :=
        fun k h2 => Nat.le_induction (fun _ => SimpleGraph.mem_reachAvoiding_of_mem rfl hmin.1.2.1)
          (fun m _ ih hm1 => SimpleGraph.mem_reachAvoiding_of_adj (ih (by omega)) (hs rfl)
            (hno ⟨m + 1, hm1⟩ (show 3 ≤ m + 1 by omega))) k h2
      exact reachAvoiding_disjoint_of_isVertexSeparator hmin.1
        (SimpleGraph.mem_reachAvoiding_of_mem rfl hmin.1.1)
        (SimpleGraph.mem_reachAvoiding_of_adj (hreach (n - 1) (by omega) (by omega))
          (f.map_adj_iff.2 ((hcy _ _).2 (by grind))) hmin.1.1)
    have := (hcy ⟨1, by omega⟩ j).1 <| f.map_adj_iff.1 <|
      hclique _ _ K hmin h1K hjK (f.injective.ne (Fin.ne_of_val_ne (by grind)))
    grind

/-! #### Dirac's two-simplicial theorems and Fulkerson–Gross PEO equivalence -/

/-- **Dirac's Induced Two-Non-Adjacent-Simplicial Lemma (1961).** In any chordal graph `G`, every
vertex subset `S` that is not a clique contains two distinct non-adjacent vertices simplicial in
`G[S]`. -/
theorem dirac_two_nonadj_simplicial_in {V : Type u} {G : SimpleGraph V}
    (hG : IsChordal G) {S : Finset V} (hnotclique : ¬ G.IsClique (S : Set V)) :
    ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ IsSimplicialIn G S x ∧ IsSimplicialIn G S y := by
  classical
  induction S using Finset.strongInduction with | H S ih =>
  obtain ⟨a, haS, b, hbS, hab, hnotadj⟩ : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
    simpa only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall,
      exists_prop] using hnotclique
  let H := G.induce (S : Set V)
  obtain ⟨K, hmin⟩ := exists_isMinVertexSeparator_of_not_adj (G := H)
    (u := ⟨a, haS⟩) (v := ⟨b, hbS⟩) (Subtype.coe_ne_coe.1 hab) hnotadj
  have hKclq : H.IsClique (K : Set ↥S) :=
    (dirac_isChordal_iff_minSep_isClique H).1 (hG.induce _) _ _ K hmin
  have hside (u v : ↥S) (hsep : H.IsVertexSeparator u v K) :
      ∃ x : ↥S, x ∈ H.reachAvoiding {u} (K : Set ↥S) ∧ IsSimplicialIn G S x.val := by
    let A : Finset ↥S := Finset.univ.filter (· ∈ H.reachAvoiding {u} (K : Set ↥S))
    let T : Finset V := (A ∪ K).map (.subtype _)
    have huA : u ∈ A :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.mem_reachAvoiding_of_mem rfl hsep.1⟩
    have hT_sub : T ⊂ S := (Finset.ssubset_iff_of_subset fun _ hx =>
      (Finset.mem_map.1 hx).elim fun y hy => hy.2 ▸ y.prop).2 ⟨v.val, v.prop, fun hv =>
        (Finset.mem_map.1 hv).elim fun y hy => (Finset.mem_union.1 (Subtype.ext hy.2 ▸ hy.1)).elim
          (fun hvA => reachAvoiding_disjoint_of_isVertexSeparator hsep (Finset.mem_filter.1 hvA).2
            (SimpleGraph.mem_reachAvoiding_of_mem rfl hsep.2.1)) hsep.2.1⟩
    have hwin {x : ↥S} (hxA : x ∈ A) (hs : IsSimplicialIn G T x.val) :
        ∃ y : ↥S, y ∈ H.reachAvoiding {u} (K : Set ↥S) ∧ IsSimplicialIn G S y.val :=
      let hnbr {z} (hzS : z ∈ S) (hxz : G.Adj x.val z) : z ∈ T := Finset.mem_map.2
        ⟨⟨z, hzS⟩, if hzK : ⟨z, hzS⟩ ∈ K then Finset.mem_union_right _ hzK else
          Finset.mem_union_left _ <| Finset.mem_filter.2 ⟨Finset.mem_univ _,
            SimpleGraph.mem_reachAvoiding_of_adj (Finset.mem_filter.1 hxA).2 hxz hzK⟩, rfl⟩
      ⟨x, (Finset.mem_filter.1 hxA).2, x.prop, fun _ ha _ hb h1 h2 =>
        hs.2 _ (hnbr ha h1) _ (hnbr hb h2) h1 h2⟩
    by_cases hclq : G.IsClique (T : Set V)
    · exact hwin huA ⟨Finset.mem_map.2 ⟨u, Finset.mem_union_left _ huA, rfl⟩,
        fun _ hx _ hy _ _ => hclq hx hy⟩
    · obtain ⟨_, _, hxne, hxnadj, hs₁, hs₂⟩ := ih T hT_sub hclq
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.1 hs₁.1
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_map.1 hs₂.1
      exact if h1 : y₁ ∈ A then hwin h1 hs₁ else hwin (by_contra fun h2 => hxnadj
        (hKclq ((Finset.mem_union.1 hy₁).resolve_left h1) ((Finset.mem_union.1 hy₂).resolve_left h2)
          (Subtype.coe_ne_coe.1 hxne))) hs₂
  obtain ⟨x, hxR, hxs⟩ := hside ⟨a, haS⟩ ⟨b, hbS⟩ hmin.1
  obtain ⟨y, hyR, hys⟩ := hside ⟨b, hbS⟩ ⟨a, haS⟩ (isVertexSeparator_symm hmin.1)
  exact ⟨x.val, y.val, fun h => reachAvoiding_disjoint_of_isVertexSeparator hmin.1 hxR
    (Subtype.ext h ▸ hyR), not_adj_reachAvoiding_of_isVertexSeparator (G := H) hmin.1 hxR hyR,
    hxs, hys⟩

/-- **G. A. Dirac's (1961) Two-Simplicial-Vertices Theorem.** Every chordal graph on at least `2`
vertices has two distinct simplicial vertices, and if not complete (`G ≠ ⊤`), two non-adjacent
simplicial vertices. -/
theorem dirac_two_simplicial_vertices {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : IsChordal G) (hcard : 2 ≤ Fintype.card V) :
    (∃ x y : V, x ≠ y ∧ IsSimplicialVertex G x ∧ IsSimplicialVertex G y) ∧
      (G ≠ ⊤ →
        ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ IsSimplicialVertex G x ∧ IsSimplicialVertex G y) := by
  classical
  have hnc : G ≠ ⊤ →
      ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ IsSimplicialVertex G x ∧ IsSimplicialVertex G y := fun hne =>
    let ⟨x, y, hxy, hna, hx, hy⟩ := dirac_two_nonadj_simplicial_in hG (S := Finset.univ)
      fun h => hne <| SimpleGraph.ext <| funext₂ fun a b =>
        propext ⟨G.ne_of_adj, fun hab => h (Finset.mem_univ a) (Finset.mem_univ b) hab⟩
    ⟨x, y, hxy, hna, fun _ _ => hx.2 _ (Finset.mem_univ _) _ (Finset.mem_univ _),
      fun _ _ => hy.2 _ (Finset.mem_univ _) _ (Finset.mem_univ _)⟩
  exact ⟨if htop : G = ⊤ then
      let ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
      ⟨x, y, hxy, fun _ _ _ _ h => htop ▸ h, fun _ _ _ _ h => htop ▸ h⟩
    else let ⟨x, y, hxy, _, hx, hy⟩ := hnc htop
      ⟨x, y, hxy, hx, hy⟩, hnc⟩

/-- **Dirac (1961) — Fulkerson–Gross (1965) 3-Way Chordal Equivalence (`iff`).** A finite graph is
chordal iff it admits a full-vertex `Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder` iff
every nonempty induced subgraph contains a simplicial vertex. -/
theorem dirac_fulkerson_gross_chordal_iff {V : Type u} [Finite V] (G : SimpleGraph V) :
    (IsChordal G ↔ ∃ σ : List V, IsPerfectEliminationOrder G σ ∧ ∀ v, v ∈ σ) ∧
      (IsChordal G ↔ ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, IsSimplicialIn G S v) := by
  classical
  cases nonempty_fintype V
  have h1_to_3 : IsChordal G → ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, IsSimplicialIn G S v :=
    fun hG S ⟨w, hw⟩ => if hcl : G.IsClique (S : Set V) then
        ⟨w, hw, hw, fun _ hx _ hy _ _ hxy => hcl hx hy hxy⟩
      else
        let ⟨x, _, _, _, hx, _⟩ := dirac_two_nonadj_simplicial_in hG hcl
        ⟨x, hx.1, hx⟩
  have hbuild (hall : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, IsSimplicialIn G S v) (S : Finset V) :
      ∃ σ : List V, IsPerfectEliminationOrder G σ ∧ ∀ x, x ∈ σ ↔ x ∈ S := by
    induction S using Finset.strongInduction with | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], ⟨List.nodup_nil, fun i => i.elim0⟩, fun _ => by simp⟩
    · obtain ⟨v, hvS, hvsimp⟩ := hall S hne
      obtain ⟨σ', hσ', hmem'⟩ := ih (S.erase v) (Finset.erase_ssubset hvS)
      refine ⟨v :: σ', ⟨List.nodup_cons.2
        ⟨fun h => (Finset.mem_erase.1 ((hmem' v).1 h)).1 rfl, hσ'.nodup⟩, fun i => ?_⟩,
        fun x => by simp only [List.mem_cons, hmem', Finset.mem_erase]; grind⟩
      rintro _ ⟨j, hj, rfl, ha⟩ _ ⟨k, hk, rfl, hb⟩ hab
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hj))
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hk))
      induction i using Fin.cases with
      | zero =>
        exact hvsimp.2 _ (Finset.mem_of_mem_erase ((hmem' _).1 (List.getElem_mem _)))
          _ (Finset.mem_of_mem_erase ((hmem' _).1 (List.getElem_mem _))) ha hb hab
      | succ i' =>
        exact hσ'.clique i' ⟨j', Fin.succ_lt_succ_iff.1 hj, rfl, ha⟩
          ⟨k', Fin.succ_lt_succ_iff.1 hk, rfl, hb⟩ hab
  exact ⟨⟨fun h => (hbuild (h1_to_3 h) Finset.univ).imp fun _ ⟨hσ, hm⟩ =>
        ⟨hσ, fun v => (hm v).2 (Finset.mem_univ v)⟩,
      fun ⟨_, hσ, hmem⟩ => hσ.isChordal hmem⟩,
    ⟨h1_to_3, fun h => (hbuild h Finset.univ).elim fun _ ⟨hσ, hm⟩ =>
      hσ.isChordal fun v => (hm v).2 (Finset.mem_univ v)⟩⟩

end Cslib.Combinatorics.ChordalAndPerfectGraphs
