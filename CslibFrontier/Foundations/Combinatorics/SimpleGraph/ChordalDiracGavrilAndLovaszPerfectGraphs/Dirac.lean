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

open Cslib.ForMathlib.SimpleGraph (IsChordal IsPerfectEliminationOrder)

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

private theorem mem_reachAvoiding_singleton_iff {V : Type u} {G : SimpleGraph V} {u w : V}
    {K : Finset V} :
    w ∈ G.reachAvoiding {u} (K : Set V) ↔ ∃ p : G.Walk u w, ∀ z ∈ p.support, z ∉ K := by
  by_cases hu : u ∈ K
  · exact ⟨fun h => ((SimpleGraph.isSeparator_iff_forall_notMem_reachAvoiding.1
        (SimpleGraph.isSeparator_of_subset_left (B := {w}) (Set.singleton_subset_iff.2 hu)))
        w rfl h).elim,
      fun ⟨p, hp⟩ => (hp u p.start_mem_support hu).elim⟩
  · by_cases hw : w ∈ K
    · exact ⟨fun h => (SimpleGraph.notMem_of_mem_reachAvoiding h hw).elim,
        fun ⟨p, hp⟩ => (hp w p.end_mem_support hw).elim⟩
    · have h1 := SimpleGraph.isVertexSeparator_iff_isSeparator (G := G) (u := u) (v := w) (T := K)
      have h2 := SimpleGraph.isVertexSeparator_iff_forall_walk (G := G) (u := u) (v := w) (T := K)
      have h3 := SimpleGraph.isSeparator_iff_forall_notMem_reachAvoiding
        (G := G) (A := {u}) (B := {w}) (Y := (K : Set V))
      simp only [hu, hw, not_false_eq_true, true_and, Set.mem_singleton_iff, forall_eq] at h1 h2 h3
      rw [← not_iff_not, ← h3, ← h1, h2]
      push Not
      rfl

private theorem isVertexSeparator_symm {V : Type u} {G : SimpleGraph V} {u v : V}
    {K : Finset V} (h : G.IsVertexSeparator u v K) : G.IsVertexSeparator v u K := by
  rw [SimpleGraph.isVertexSeparator_iff_forall_walk] at h ⊢
  exact ⟨h.2.1, h.1, fun p => let ⟨z, hz, hzK⟩ := h.2.2 p.reverse
    ⟨z, by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hz, hzK⟩⟩

private theorem reachAvoiding_disjoint_of_isVertexSeparator {V : Type u} {G : SimpleGraph V}
    {u v w : V} {K : Finset V} (hsep : G.IsVertexSeparator u v K)
    (hw₁ : w ∈ G.reachAvoiding {u} (K : Set V)) : w ∉ G.reachAvoiding {v} (K : Set V) := by
  intro hw₂
  obtain ⟨p₁, hp₁⟩ := mem_reachAvoiding_singleton_iff.1 hw₁
  obtain ⟨p₂, hp₂⟩ := mem_reachAvoiding_singleton_iff.1 hw₂
  obtain ⟨z, hz, hzK⟩ :=
    (SimpleGraph.isVertexSeparator_iff_forall_walk.1 hsep).2.2 (p₁.append p₂.reverse)
  exact ((SimpleGraph.Walk.mem_support_append_iff _ _).1 hz).elim (hp₁ z · hzK) fun h2 =>
    hp₂ z (by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using h2) hzK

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
  have hex : ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ K.erase x := by
    by_contra! hall
    exact hmin.2 (K.erase x) (Finset.erase_ssubset hx) <|
      SimpleGraph.isVertexSeparator_iff_forall_walk.2
        ⟨fun h => hmin.1.1 (Finset.mem_of_mem_erase h),
         fun h => hmin.1.2.1 (Finset.mem_of_mem_erase h), hall⟩
  obtain ⟨p₀, hp₀⟩ := hex
  let p := p₀.bypass
  have hp : ∀ w ∈ p.support, w ∉ K.erase x :=
    fun w hw => hp₀ w (p₀.support_bypass_subset_support hw)
  have hx_mem : x ∈ p.support := by
    obtain ⟨w, hwp, hwK⟩ := (SimpleGraph.isVertexSeparator_iff_forall_walk.1 hmin.1).2.2 p
    by_cases hwx : w = x
    · exact hwx ▸ hwp
    · exact absurd (Finset.mem_erase.2 ⟨hwx, hwK⟩) (hp w hwp)
  let q := p.takeUntil x hx_mem
  have hqr_nodup : q.reverse.support.Nodup :=
    (p₀.bypass_isPath.takeUntil hx_mem).reverse.support_nodup
  generalize hqr : q.reverse = qr
  rw [hqr] at hqr_nodup
  cases qr with
  | nil => exact absurd hx hmin.1.1
  | @cons _ a _ hxa r' =>
    have hx_not : x ∉ r'.support := (List.nodup_cons.1 hqr_nodup).1
    refine ⟨a, mem_reachAvoiding_singleton_iff.2 ⟨r'.reverse, fun z hz hzK => ?_⟩, hxa.symm⟩
    have hzr : z ∈ r'.support := by
      simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hz
    have hzq : z ∈ q.support := by
      rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hqr]
      exact List.mem_cons_of_mem x hzr
    exact hp z (p.support_takeUntil_subset_support hx_mem hzq)
      (Finset.mem_erase.2 ⟨fun h => hx_not (h ▸ hzr), hzK⟩)

private theorem exists_isMinVertexSeparator_of_not_adj {V : Type u} [Finite V]
    {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (hnotadj : ¬ G.Adj u v) :
    ∃ K : Finset V, IsMinVertexSeparator G u v K := by
  classical
  cases nonempty_fintype V
  let K₀ : Finset V := (Finset.univ.erase u).erase v
  have hex : ∃ m : ℕ, ∃ K : Finset V, K.card = m ∧ G.IsVertexSeparator u v K := by
    refine ⟨K₀.card, K₀, rfl, SimpleGraph.isVertexSeparator_iff_forall_walk.2
      ⟨by simp [K₀], by simp [K₀], fun p => ?_⟩⟩
    rcases p with _ | ⟨huw, _ | ⟨_, _⟩⟩
    · exact (huv rfl).elim
    · exact (hnotadj huw).elim
    · exact ⟨_, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _),
        Finset.mem_erase.2 ⟨fun h => hnotadj (h ▸ huw),
          Finset.mem_erase.2 ⟨huw.ne', Finset.mem_univ _⟩⟩⟩
  obtain ⟨K, hKcard, hKsep⟩ := Nat.find_spec hex
  exact ⟨K, hKsep, fun K' hsub hsep' =>
    Nat.find_min hex (hKcard ▸ Finset.card_lt_card hsub) ⟨K', rfl, hsep'⟩⟩

/-- Shortest internal walk between non-adjacent `u, v` through `C` is a chordless path of length
at least `2`. -/
private theorem exists_chordless_internal_path {V : Type u} {G : SimpleGraph V} {u v : V}
    {C : Set V} (huv : u ≠ v) (hnotadj : ¬ G.Adj u v)
    (hex : ∃ a b : V, G.Adj u a ∧ G.Adj b v ∧ ∃ q : G.Walk a b, ∀ w ∈ q.support, w ∈ C) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.IsChordless ∧ 2 ≤ p.length ∧
      ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∈ C := by
  classical
  let P (len : ℕ) : Prop :=
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = len ∧ ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∈ C
  have hP : ∃ len, P len := by
    obtain ⟨a, b, ha, hb, q, hqC⟩ := hex
    let r : G.Walk u v := .cons ha (q.concat hb)
    refine ⟨r.bypass.length, r.bypass, r.bypass_isPath, rfl, fun w hw hwu hwv => ?_⟩
    have hr := r.support_bypass_subset_support hw
    simp only [r, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false] at hr
    exact hr.elim (absurd · hwu) fun h => h.elim (hqC w) (absurd · hwv)
  obtain ⟨p, hppath, hplen, hpC⟩ := Nat.find_spec hP
  have hcut {a b : V} (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : G.Adj a b)
      (hlt : p.support.idxOf a < p.support.idxOf b) : s(a, b) ∈ p.edges := by
    by_contra hnot
    have hidx_b : p.support.idxOf b ≤ p.length :=
      Nat.lt_succ_iff.1 (by
        simpa only [SimpleGraph.Walk.length_support] using List.idxOf_lt_length_of_mem hb)
    have hgap : p.support.idxOf a + 1 < p.support.idxOf b := by
      by_contra hle
      refine hnot (p.mk_mem_edges_iff_exists.mpr ⟨p.support.idxOf a, by omega, ?_⟩)
      rw [← p.support_getElem_eq_getVert (List.idxOf_lt_length_of_mem ha),
        show p.support.idxOf a + 1 = p.support.idxOf b by omega,
        ← p.support_getElem_eq_getVert (List.idxOf_lt_length_of_mem hb),
        List.getElem_idxOf, List.getElem_idxOf]
    let p' : G.Walk u v := (p.takeUntil a ha).append (.cons hab (p.dropUntil b hb))
    have hmin := Nat.find_min' hP ⟨p'.bypass, p'.bypass_isPath, rfl, fun w hw hwu hwv => by
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1
          (p'.support_bypass_subset_support hw) with h1 | h2
      · exact hpC w (p.support_takeUntil_subset_support ha h1) hwu hwv
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
        exact h2.elim (fun h => hpC w (h ▸ ha) hwu hwv) fun h =>
          hpC w (p.support_dropUntil_subset_support hb h) hwu hwv⟩
    have := p'.length_bypass_le_length
    simp only [p', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_takeUntil, SimpleGraph.Walk.length_dropUntil] at this hmin
    omega
  refine ⟨p, hppath, SimpleGraph.Walk.isChordless_iff_forall_mem_edges.mpr fun a b ha hb hab => ?_,
    ?_, hpC⟩
  · rcases lt_or_gt_of_ne (fun h => hab.ne ((List.idxOf_inj ha).1 h)) with hlt | hgt
    · exact hcut ha hb hab hlt
    · simpa only [Sym2.eq_swap] using hcut hb ha hab.symm hgt
  · rcases p with _ | ⟨h1, _ | ⟨_, _⟩⟩
    · exact (huv rfl).elim
    · exact (hnotadj h1).elim
    · simp only [SimpleGraph.Walk.length_cons]
      omega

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
  obtain ⟨p₁, hp₁⟩ := mem_reachAvoiding_singleton_iff.1 haR
  obtain ⟨p₂, hp₂⟩ := mem_reachAvoiding_singleton_iff.1 hbR
  have hsub {c} (p : G.Walk w c) (hp : ∀ z ∈ p.support, z ∉ K) {z} (hz : z ∈ p.support) :
      z ∈ G.reachAvoiding {w} (K : Set V) :=
    mem_reachAvoiding_singleton_iff.2 ⟨p.takeUntil z hz, fun d hd =>
      hp d (p.support_takeUntil_subset_support hz hd)⟩
  exact exists_chordless_internal_path hst hnotadj
    ⟨a, b, has.symm, hbt, p₁.reverse.append p₂, fun z hz =>
      ((SimpleGraph.Walk.mem_support_append_iff _ _).1 hz).elim
        (fun h1 => hsub p₁ hp₁ (List.mem_reverse.1 (p₁.support_reverse ▸ h1))) (hsub p₂ hp₂)⟩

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
    have hne_start {a b : V} {p : G.Walk a b} (hp : p.IsPath) {w} (hw : w ∈ p.support.tail) :
        w ≠ a := fun h => (List.nodup_cons.1
      ((show p.support = a :: p.support.tail by cases p <;> rfl) ▸ hp.support_nodup)).1 (h ▸ hw)
    have hdisj_tail : p₁.support.tail.Disjoint p₂.support.tail := fun z hz1 hz2 =>
      reachAvoiding_disjoint_of_isVertexSeparator hmin.1
        (hp₁_in z (List.mem_of_mem_tail hz1) (hne_start hp₁_path hz1) (hne_start hp₂_path hz2))
        (hp₂_in z (List.mem_of_mem_tail hz2) (hne_start hp₂_path hz2) (hne_start hp₁_path hz1))
    have hch : (p₁.append p₂).IsChordless :=
      SimpleGraph.Walk.isChordless_iff_forall_mem_edges.2 fun a b ha hb hab => by
        rw [SimpleGraph.Walk.edges_append, List.mem_append]
        have hcross {a b : V} (ha1 : a ∈ p₁.support) (hb2 : b ∈ p₂.support) (hab : G.Adj a b) :
            s(a, b) ∈ p₁.edges ∨ s(a, b) ∈ p₂.edges :=
          by_cases (fun h => Or.inr (hp₂_ch.mem_edges h hb2 hab)) fun ha2 =>
          by_cases (fun h => Or.inl (hp₁_ch.mem_edges ha1 h hab)) fun hb1 =>
            (not_adj_reachAvoiding_of_isVertexSeparator hmin.1
              (hp₁_in _ ha1 (fun h => ha2 (h ▸ p₂.end_mem_support))
                (fun h => ha2 (h ▸ p₂.start_mem_support)))
              (hp₂_in _ hb2 (fun h => hb1 (h ▸ p₁.end_mem_support))
                (fun h => hb1 (h ▸ p₁.start_mem_support))) hab).elim
        rcases (SimpleGraph.Walk.mem_support_append_iff p₁ p₂).1 ha with ha1 | ha2 <;>
          rcases (SimpleGraph.Walk.mem_support_append_iff p₁ p₂).1 hb with hb1 | hb2
        · exact Or.inl (hp₁_ch.mem_edges ha1 hb1 hab)
        · exact hcross ha1 hb2 hab
        · simpa only [Sym2.eq_swap] using hcross hb1 ha2 hab.symm
        · exact Or.inr (hp₂_ch.mem_edges ha2 hb2 hab)
    exact hG (p₁.append p₂) (hp₁_path.isCycle_append hp₂_path hdisj_tail (Or.inl (by omega)))
      ((SimpleGraph.Walk.length_append p₁ p₂).symm ▸ Nat.add_le_add hp₁_len hp₂_len) hch
  · rw [SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained]
    intro hclique n hn ⟨f⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    let i1 : Fin (m + 3) := ⟨1, by omega⟩
    let i2 : Fin (m + 3) := ⟨2, by omega⟩
    obtain ⟨K, hmin⟩ := exists_isMinVertexSeparator_of_not_adj (u := f 0) (v := f i2)
      (f.injective.ne (by simp [Fin.ext_iff, i2])) (by
        rw [f.map_adj_iff, SimpleGraph.cycleGraph_adj_iff_val (by omega)]
        grind)
    have hKwalk := (SimpleGraph.isVertexSeparator_iff_forall_walk.1 hmin.1).2.2
    have h1K : f i1 ∈ K := by
      have hs (a b : Fin (m + 3)) (h : a.val + 1 = b.val) : G.Adj (f a) (f b) :=
        f.map_adj_iff.2 ((SimpleGraph.cycleGraph_adj_iff_val (by omega)).2 (Or.inl h))
      obtain ⟨z, hz, hzK⟩ := hKwalk (.cons (hs 0 i1 rfl) (.cons (hs i1 i2 rfl) .nil))
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      exact hz.elim (fun h => (hmin.1.1 (h ▸ hzK)).elim) fun h =>
        h.elim (· ▸ hzK) fun h => (hmin.1.2.1 (h ▸ hzK)).elim
    let c := SimpleGraph.cycleGraph.cycle m
    have hi2 := SimpleGraph.cycleGraph.mem_support_cycle (n := m) i2
    have htake_le : (c.takeUntil i2 hi2).length ≤ m + 1 := Nat.le_of_not_lt fun hgt =>
      SimpleGraph.Walk.getVert_lt_length_takeUntil_ne hi2 hgt <| by
        rw [SimpleGraph.cycleGraph.getVert_cycle (by omega)]
        exact Fin.ext (by simp [i2, Nat.mod_eq_of_lt (by omega : 2 < m + 3)])
    obtain ⟨_, hz, hzK⟩ := hKwalk ((c.takeUntil i2 hi2).map f.toHom)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (SimpleGraph.Walk.support_map f.toHom _ ▸ hz)
    obtain ⟨t, hjt, ht⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hj
    have hj_val : j.val = (m + 3 - t) % (m + 3) := by
      rw [← hjt, SimpleGraph.Walk.getVert_takeUntil hi2 ht,
        SimpleGraph.cycleGraph.getVert_cycle (by omega)]
    have hj_ge : 3 ≤ j.val := by
      have hj0 : j.val ≠ 0 := fun h => hmin.1.1 ((Fin.ext h : j = 0) ▸ hzK)
      have hj2 : j.val ≠ 2 := fun h => hmin.1.2.1 ((Fin.ext h : j = i2) ▸ hzK)
      have ht0 : t ≠ 0 := fun h => hj0 (by simpa [h] using hj_val)
      rw [Nat.mod_eq_of_lt (by omega)] at hj_val
      omega
    have hadj := (SimpleGraph.cycleGraph_adj_iff_val (by omega)).1 <| f.map_adj_iff.1 <|
      hclique (f 0) (f i2) K hmin h1K hzK
        (f.injective.ne (Fin.ne_of_val_ne (show (1 : ℕ) ≠ j.val by omega)))
    dsimp only [i1] at hadj
    omega

/-! #### Dirac's two-simplicial theorems and Fulkerson–Gross PEO equivalence -/

/-- Every finite non-complete chordal graph has two distinct non-adjacent simplicial vertices. -/
private theorem exists_two_nonadj_simplicial_of_ne_top :
    ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → IsChordal H → H ≠ ⊤ →
      ∃ x y : W, x ≠ y ∧ ¬ H.Adj x y ∧ IsSimplicialVertex H x ∧ IsSimplicialVertex H y := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hcard hH hne
    have hpair : ∃ a b : W, a ≠ b ∧ ¬ H.Adj a b := by
      by_contra! hall
      apply hne
      ext a b
      simp only [SimpleGraph.top_adj]
      exact ⟨H.ne_of_adj, hall a b⟩
    obtain ⟨a, b, hab, hnotadj⟩ := hpair
    obtain ⟨K, hmin⟩ := exists_isMinVertexSeparator_of_not_adj hab hnotadj
    have hKclq : H.IsClique (K : Set W) :=
      (dirac_isChordal_iff_minSep_isClique H).1 hH a b K hmin
    have hside (u v : W) (hsep : H.IsVertexSeparator u v K) :
        ∃ x : W, x ∈ H.reachAvoiding {u} (K : Set W) ∧ IsSimplicialVertex H x := by
      let A : Finset W := Finset.univ.filter (· ∈ H.reachAvoiding {u} (K : Set W))
      have huA : u ∈ A := Finset.mem_filter.2
        ⟨Finset.mem_univ _, SimpleGraph.mem_reachAvoiding_of_mem rfl hsep.1⟩
      have hv_not : v ∉ A ∪ K := by
        intro hmem
        rcases Finset.mem_union.1 hmem with hA | hK
        · exact (SimpleGraph.isSeparator_iff_forall_notMem_reachAvoiding.1
            (SimpleGraph.isVertexSeparator_iff_isSeparator.1 hsep).2.2) v rfl
            (Finset.mem_filter.1 hA).2
        · exact hsep.2.1 hK
      have hAK_lt : (A ∪ K).card < n := hcard ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.2
          ⟨Finset.subset_univ _, fun h => hv_not (h ▸ Finset.mem_univ _)⟩)
      have hnbr {x z : W} (hxA : x ∈ A) (hxz : H.Adj x z) : z ∈ A ∪ K :=
        if hzK : z ∈ K then Finset.mem_union_right _ hzK else Finset.mem_union_left _ <|
          Finset.mem_filter.2 ⟨Finset.mem_univ _,
            SimpleGraph.mem_reachAvoiding_of_adj (Finset.mem_filter.1 hxA).2 hxz hzK⟩
      have hwin {x : W} (hxA : x ∈ A)
          (hs : IsSimplicialVertex (H.induce ((A ∪ K : Finset W) : Set W))
            ⟨x, Finset.mem_union_left _ hxA⟩) :
          ∃ y : W, y ∈ H.reachAvoiding {u} (K : Set W) ∧ IsSimplicialVertex H y :=
        ⟨x, (Finset.mem_filter.1 hxA).2, fun z₁ z₂ h1 h2 hne' =>
          hs ⟨z₁, hnbr hxA h1⟩ ⟨z₂, hnbr hxA h2⟩ h1 h2 fun h => hne' (congrArg Subtype.val h)⟩
      by_cases htop : H.induce ((A ∪ K : Finset W) : Set W) = ⊤
      · exact hwin huA fun _ _ _ _ hne' => htop ▸ hne'
      · obtain ⟨x₁, x₂, hxne, hxnadj, hs₁, hs₂⟩ :=
          ih (A ∪ K).card hAK_lt (H.induce ((A ∪ K : Finset W) : Set W)) (Fintype.card_coe _)
            (hH.induce _) htop
        by_cases hx₁A : x₁.val ∈ A
        · exact hwin hx₁A hs₁
        · have hx₁K : x₁.val ∈ K := (Finset.mem_union.1 x₁.prop).resolve_left hx₁A
          have hx₂A : x₂.val ∈ A := by_contra fun hx₂nA =>
            hxnadj (hKclq hx₁K ((Finset.mem_union.1 x₂.prop).resolve_left hx₂nA)
              (fun h => hxne (Subtype.ext h)))
          exact hwin hx₂A hs₂
    obtain ⟨x, hxR, hxs⟩ := hside a b hmin.1
    obtain ⟨y, hyR, hys⟩ := hside b a (isVertexSeparator_symm hmin.1)
    exact ⟨x, y, fun h => reachAvoiding_disjoint_of_isVertexSeparator hmin.1 hxR (h ▸ hyR),
      not_adj_reachAvoiding_of_isVertexSeparator hmin.1 hxR hyR, hxs, hys⟩

/-- **Dirac's Induced Two-Non-Adjacent-Simplicial Lemma (1961).** In any chordal graph `G`, every
vertex subset `S` that is not a clique contains two distinct non-adjacent vertices simplicial in
`G[S]`. -/
theorem dirac_two_nonadj_simplicial_in {V : Type u} {G : SimpleGraph V}
    (hG : IsChordal G) {S : Finset V} (hnotclique : ¬ G.IsClique (S : Set V)) :
    ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ IsSimplicialIn G S x ∧ IsSimplicialIn G S y := by
  have hne : G.induce (S : Set V) ≠ ⊤ := fun h => hnotclique (G.induce_eq_top.1 h)
  obtain ⟨x, y, hxy, hna, hx, hy⟩ :=
    exists_two_nonadj_simplicial_of_ne_top S.card (G.induce (S : Set V)) (Fintype.card_coe S)
      (hG.induce _) hne
  exact ⟨x.val, y.val, fun h => hxy (Subtype.ext h), hna,
    ⟨x.prop, fun a ha b hb h1 h2 hab =>
      hx ⟨a, ha⟩ ⟨b, hb⟩ h1 h2 (fun h => hab (congrArg Subtype.val h))⟩,
    ⟨y.prop, fun a ha b hb h1 h2 hab =>
      hy ⟨a, ha⟩ ⟨b, hb⟩ h1 h2 (fun h => hab (congrArg Subtype.val h))⟩⟩

/-- **G. A. Dirac's (1961) Two-Simplicial-Vertices Theorem.** Every chordal graph on at least `2`
vertices has two distinct simplicial vertices, and if not complete (`G ≠ ⊤`), two non-adjacent
simplicial vertices. -/
theorem dirac_two_simplicial_vertices {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : IsChordal G) (hcard : 2 ≤ Fintype.card V) :
    (∃ x y : V, x ≠ y ∧ IsSimplicialVertex G x ∧ IsSimplicialVertex G y) ∧
      (G ≠ ⊤ →
        ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ IsSimplicialVertex G x ∧ IsSimplicialVertex G y) := by
  have hnoncomplete : G ≠ ⊤ →
      ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ IsSimplicialVertex G x ∧ IsSimplicialVertex G y :=
    exists_two_nonadj_simplicial_of_ne_top (Fintype.card V) G rfl hG
  refine ⟨?_, hnoncomplete⟩
  by_cases htop : G = ⊤
  · subst htop
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    exact ⟨x, y, hxy, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  · obtain ⟨x, y, hxy, _, hx, hy⟩ := hnoncomplete htop
    exact ⟨x, y, hxy, hx, hy⟩

/-- **Dirac (1961) — Fulkerson–Gross (1965) 3-Way Chordal Equivalence (`iff`).** A finite graph is
chordal iff it admits a full-vertex `Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder` iff
every nonempty induced subgraph contains a simplicial vertex. -/
theorem dirac_fulkerson_gross_chordal_iff {V : Type u} [Finite V] (G : SimpleGraph V) :
    (IsChordal G ↔ ∃ σ : List V, IsPerfectEliminationOrder G σ ∧ ∀ v, v ∈ σ) ∧
      (IsChordal G ↔ ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, IsSimplicialIn G S v) := by
  classical
  cases nonempty_fintype V
  have h1_to_3 : IsChordal G → ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, IsSimplicialIn G S v := by
    intro hG S ⟨w, hw⟩
    by_cases hcl : G.IsClique (S : Set V)
    · exact ⟨w, hw, hw, fun x hx y hy _ _ hxy => hcl hx hy hxy⟩
    · obtain ⟨x, _, _, _, hx, _⟩ := dirac_two_nonadj_simplicial_in hG hcl
      exact ⟨x, hx.1, hx⟩
  have h3_to_2 : (∀ S : Finset V, S.Nonempty → ∃ v ∈ S, IsSimplicialIn G S v) →
      ∃ σ : List V, IsPerfectEliminationOrder G σ ∧ ∀ v, v ∈ σ := by
    intro hall
    have hbuild : ∀ (n : ℕ) (S : Finset V), S.card = n →
        ∃ σ : List V, IsPerfectEliminationOrder G σ ∧ ∀ x, x ∈ σ ↔ x ∈ S := by
      intro n
      induction n with
      | zero =>
        intro S hS
        exact ⟨[], SimpleGraph.isPerfectEliminationOrder_iff_fin.2 ⟨List.nodup_nil,
          fun i => i.elim0⟩, fun x => by simp [Finset.card_eq_zero.1 hS]⟩
      | succ n ih =>
        intro S hS
        obtain ⟨v, hvS, hvsimp⟩ := hall S (Finset.card_pos.1 (by omega))
        obtain ⟨σ', hσ', hmem'⟩ := ih (S.erase v) <| by
          rw [Finset.card_erase_of_mem hvS, hS]
          omega
        refine ⟨v :: σ', SimpleGraph.isPerfectEliminationOrder_iff_fin.2 ⟨List.nodup_cons.2
          ⟨fun h => (Finset.mem_erase.1 ((hmem' v).1 h)).1 rfl, hσ'.nodup⟩, ?_⟩, fun x => ?_⟩
        · intro i j k hij hik hjk hadj1 hadj2
          obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij))
          obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hik))
          cases i using Fin.cases with
          | zero =>
            exact hvsimp.2 _ (Finset.mem_of_mem_erase ((hmem' _).1 (List.getElem_mem _)))
              _ (Finset.mem_of_mem_erase ((hmem' _).1 (List.getElem_mem _))) hadj1 hadj2
              fun h => hjk (congrArg Fin.succ (Fin.ext (hσ'.nodup.getElem_inj_iff.1 h)))
          | succ i' =>
            exact hσ'.adj i'.val j'.val k'.val j'.isLt k'.isLt (Fin.succ_lt_succ_iff.1 hij)
              (Fin.succ_lt_succ_iff.1 hik) (fun h => hjk (congrArg Fin.succ (Fin.ext h)))
              hadj1 hadj2
        · simp only [List.mem_cons, hmem', Finset.mem_erase]
          exact ⟨fun h => h.elim (· ▸ hvS) And.right,
            fun hx => (eq_or_ne x v).imp id fun hne => ⟨hne, hx⟩⟩
    obtain ⟨σ, hσ, hmem⟩ := hbuild (Fintype.card V) Finset.univ Finset.card_univ
    exact ⟨σ, hσ, fun v => (hmem v).2 (Finset.mem_univ v)⟩
  have h2_to_1 : (∃ σ : List V, IsPerfectEliminationOrder G σ ∧ ∀ v, v ∈ σ) → IsChordal G :=
    fun ⟨_, hσ, hmem⟩ => hσ.isChordal hmem
  exact ⟨⟨fun h => h3_to_2 (h1_to_3 h), h2_to_1⟩, ⟨h1_to_3, fun h => h2_to_1 (h3_to_2 h)⟩⟩

end Cslib.Combinatorics.ChordalAndPerfectGraphs
