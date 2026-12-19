/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.PerfectElimination
public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChordalDiracGavrilAndLovaszPerfectGraphs.Dirac

/-!
# Tree Helly Property and Gavril's Subtree-Intersection Theorem

Zero-`Real`, zero-`Complex` formalization of the Helly property for finite families of connected
subtrees of a tree (`helly_subtrees_of_isTree`) and F. Gavril's (1974) subtree-intersection
characterization of finite chordal graphs (`gavril_chordal_iff_subtree_intersection`).

## Main definitions

* `Cslib.Combinatorics.ChordalAndPerfectGraphs.IsSubtreeFinset`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.HasSubtreeIntersectionRep`

## Main results

* `Cslib.Combinatorics.ChordalAndPerfectGraphs.helly_subtrees_of_isTree`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.gavril_chordal_iff_subtree_intersection`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.ChordalAndPerfectGraphs

open Cslib.ForMathlib.SimpleGraph (IsChordal)

universe u

/-- A finite vertex set `U` forms a nonempty connected subtree of `T`. -/
@[expose] def IsSubtreeFinset {W : Type*} (T : SimpleGraph W) (U : Finset W) : Prop :=
  U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, ∃ p : T.Walk x y, ∀ z ∈ p.support, z ∈ U

/-- F. Gavril (1974) representation of `G` as the intersection graph of nonempty connected subtrees
of a finite tree `T` on `Fin m`. -/
@[expose] def HasSubtreeIntersectionRep {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)),
    T.IsTree ∧ ∃ S : V → Finset (Fin m),
      (∀ v : V, IsSubtreeFinset T (S v)) ∧
      (∀ u v : V, u ≠ v → (G.Adj u v ↔ (S u ∩ S v).Nonempty))

private theorem exists_first_mem_walk {W : Type*} [DecidableEq W] {T : SimpleGraph W}
    {P : W → Prop} : ∀ {u v : W} (p : T.Walk u v), P v →
    ∃ (x : W) (hx : x ∈ p.support), P x ∧ ∀ z ∈ (p.takeUntil x hx).support, z ≠ x → ¬ P z
  | _, _, .nil, hv => ⟨_, .head _, hv, fun _ hz hne => by
      simp only [SimpleGraph.Walk.takeUntil_first, SimpleGraph.Walk.support_nil,
        List.mem_singleton] at hz
      exact (hne hz).elim⟩
  | u, _, .cons _ q, hv => by
      classical
      by_cases hu : P u
      · exact ⟨u, .head _, hu, fun _ hz hne => by
          simp only [SimpleGraph.Walk.takeUntil_first, SimpleGraph.Walk.support_nil,
            List.mem_singleton] at hz
          exact (hne hz).elim⟩
      · obtain ⟨x, hx, hPx, hmin⟩ := exists_first_mem_walk q hv
        have hxu : x ≠ u := fun heq => hu (heq ▸ hPx)
        refine ⟨x, .tail _ hx, hPx, fun z hz hzx => ?_⟩
        rw [SimpleGraph.Walk.takeUntil_cons hx hxu.symm, SimpleGraph.Walk.support_cons,
          List.mem_cons] at hz
        exact hz.elim (· ▸ hu) (hmin z · hzx)

private theorem pathTo_subset_of_isSubtree {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {U : Finset W} (hU : IsSubtreeFinset T U) {x y : W} (hx : x ∈ U) (hy : y ∈ U) :
    ∀ z ∈ (hT.pathTo y x).support, z ∈ U := by
  classical
  obtain ⟨p, hp⟩ := hU.2 x hx y hy
  intro z hz
  rw [← hT.eq_pathTo y p.bypass_isPath] at hz
  exact hp z (p.support_bypass_subset_support hz)

/-- In any tree, three vertices `a, b, c` admit a median vertex lying on all three pairwise unique
paths. -/
private theorem exists_tree_median {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (a b c : W) :
    ∃ w : W, w ∈ (hT.pathTo a b).support ∧ w ∈ (hT.pathTo a c).support ∧
      w ∈ (hT.pathTo b c).support := by
  classical
  let pab := hT.pathTo a b
  let pac := hT.pathTo a c
  obtain ⟨w, hw_ab, hw_ac, hfirst⟩ :=
    exists_first_mem_walk pab (P := (· ∈ pac.support)) pac.end_mem_support
  let q₁ : T.Walk c w := pac.takeUntil w hw_ac
  let q₂ : T.Walk w b := (pab.takeUntil w hw_ab).reverse
  have hq₁_path : q₁.IsPath := (hT.isPath_pathTo a c).takeUntil hw_ac
  have hq₂_path : q₂.IsPath := ((hT.isPath_pathTo a b).takeUntil hw_ab).reverse
  have happ_path : (q₁.append q₂).IsPath :=
    (SimpleGraph.Walk.isPath_append q₁ q₂).2 ⟨hq₁_path, hq₂_path.tail, fun z hz1 hz2 => by
      have hzw : z ≠ w := fun h => (List.nodup_cons.1
        ((show q₂.support = w :: q₂.support.tail by cases q₂ <;> rfl) ▸ hq₂_path.support_nodup)).1
        (h ▸ hz2)
      exact hfirst z
        (by simpa only [q₂, SimpleGraph.Walk.support_reverse, List.mem_reverse] using
          List.mem_of_mem_tail hz2)
        hzw (pac.support_takeUntil_subset_support hw_ac hz1)⟩
  refine ⟨w, hw_ab, hw_ac, ?_⟩
  rw [← hT.eq_pathTo b happ_path, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl q₁.end_mem_support

private theorem isSubtree_inter {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {U₁ U₂ : Finset W} (h₁ : IsSubtreeFinset T U₁) (h₂ : IsSubtreeFinset T U₂)
    (hne : (U₁ ∩ U₂).Nonempty) : IsSubtreeFinset T (U₁ ∩ U₂) :=
  ⟨hne, fun x hx y hy => ⟨hT.pathTo y x, fun z hz => Finset.mem_inter.2
    ⟨pathTo_subset_of_isSubtree hT h₁ (Finset.mem_inter.1 hx).1 (Finset.mem_inter.1 hy).1 z hz,
     pathTo_subset_of_isSubtree hT h₂ (Finset.mem_inter.1 hx).2 (Finset.mem_inter.1 hy).2 z hz⟩⟩⟩

private theorem helly_three_subtrees {W : Type*} [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree) {U₁ U₂ U₃ : Finset W}
    (h₁ : IsSubtreeFinset T U₁) (h₂ : IsSubtreeFinset T U₂) (h₃ : IsSubtreeFinset T U₃)
    (h12 : (U₁ ∩ U₂).Nonempty) (h13 : (U₁ ∩ U₃).Nonempty) (h23 : (U₂ ∩ U₃).Nonempty) :
    ∃ w : W, w ∈ U₁ ∧ w ∈ U₂ ∧ w ∈ U₃ := by
  obtain ⟨a, ha⟩ := h12
  obtain ⟨b, hb⟩ := h13
  obtain ⟨c, hc⟩ := h23
  obtain ⟨w, hw1, hw2, hw3⟩ := exists_tree_median hT a b c
  exact ⟨w,
    pathTo_subset_of_isSubtree hT h₁ (Finset.mem_inter.1 hb).1 (Finset.mem_inter.1 ha).1 w hw1,
    pathTo_subset_of_isSubtree hT h₂ (Finset.mem_inter.1 hc).1 (Finset.mem_inter.1 ha).2 w hw2,
    pathTo_subset_of_isSubtree hT h₃ (Finset.mem_inter.1 hc).2 (Finset.mem_inter.1 hb).2 w hw3⟩

/-- **Helly Property for Subtrees of a Tree.** Every nonempty finite family of
pairwise-intersecting connected subtrees of a tree shares a common vertex. -/
theorem helly_subtrees_of_isTree {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {ι : Type*} [Finite ι] [Nonempty ι] (U : ι → Finset W)
    (hsub : ∀ i : ι, IsSubtreeFinset T (U i))
    (hpair : ∀ i j : ι, (U i ∩ U j).Nonempty) :
    ∃ w : W, ∀ i : ι, w ∈ U i := by
  classical
  cases nonempty_fintype ι
  have hfin : ∀ (s : Finset ι) (U : ι → Finset W), s.Nonempty →
      (∀ i ∈ s, IsSubtreeFinset T (U i)) → (∀ i ∈ s, ∀ j ∈ s, (U i ∩ U j).Nonempty) →
      ∃ w : W, ∀ i ∈ s, w ∈ U i := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _ h
      exact (Finset.not_nonempty_empty h).elim
    | @insert a t _ ih =>
      intro U _ hU hp
      have ha : a ∈ insert a t := Finset.mem_insert_self a t
      by_cases ht : t.Nonempty
      · obtain ⟨w, hw⟩ := ih (fun j => U a ∩ U j) ht
          (fun j hj => isSubtree_inter hT (hU a ha) (hU j (Finset.mem_insert_of_mem hj))
            (hp a ha j (Finset.mem_insert_of_mem hj)))
          (fun j₁ hj₁ j₂ hj₂ => by
            obtain ⟨z, hz1, hz2, hz3⟩ := helly_three_subtrees hT (hU a ha)
              (hU j₁ (Finset.mem_insert_of_mem hj₁)) (hU j₂ (Finset.mem_insert_of_mem hj₂))
              (hp a ha j₁ (Finset.mem_insert_of_mem hj₁))
              (hp a ha j₂ (Finset.mem_insert_of_mem hj₂))
              (hp j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂))
            exact ⟨z, Finset.mem_inter.2
              ⟨Finset.mem_inter.2 ⟨hz1, hz2⟩, Finset.mem_inter.2 ⟨hz1, hz3⟩⟩⟩)
        obtain ⟨j₀, hj₀⟩ := ht
        exact ⟨w, fun i hi => (Finset.mem_insert.1 hi).elim
          (· ▸ (Finset.mem_inter.1 (hw j₀ hj₀)).1) fun h => (Finset.mem_inter.1 (hw i h)).2⟩
      · obtain ⟨w, hw⟩ := (hU a ha).1
        exact ⟨w, fun i hi => (Finset.mem_insert.1 hi).elim (· ▸ hw) fun h => (ht ⟨i, h⟩).elim⟩
  obtain ⟨w, hw⟩ := hfin Finset.univ U Finset.univ_nonempty (fun i _ => hsub i)
    (fun i _ j _ => hpair i j)
  exact ⟨w, fun i => hw i (Finset.mem_univ i)⟩

private theorem isSubtreeFinset_image {W₁ W₂ : Type*} [DecidableEq W₂] {T₁ : SimpleGraph W₁}
    {T₂ : SimpleGraph W₂} (f : T₁ →g T₂) {U : Finset W₁} (hU : IsSubtreeFinset T₁ U) :
    IsSubtreeFinset T₂ (U.image f) := by
  refine ⟨hU.1.image f, fun _ hx _ hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨q, hq⟩ := hU.2 a ha b hb
  refine ⟨q.map f, fun z hz => ?_⟩
  obtain ⟨z', hz', rfl⟩ := List.mem_map.1 (SimpleGraph.Walk.support_map f q ▸ hz)
  exact Finset.mem_image_of_mem f (hq z' hz')

private theorem isSubtreeFinset_insert_adj {W : Type*} [DecidableEq W] {T : SimpleGraph W}
    {U : Finset W} (hU : IsSubtreeFinset T U) {x w : W} (hw : w ∈ U) (hxw : T.Adj x w) :
    IsSubtreeFinset T (insert x U) := by
  have hfrom (b : W) (hb : b ∈ U) :
      ∃ p : T.Walk x b, ∀ z ∈ p.support, z ∈ insert x U := by
    obtain ⟨q, hq⟩ := hU.2 w hw b hb
    exact ⟨.cons hxw q, fun z hz => by
      rcases List.mem_cons.1 (SimpleGraph.Walk.support_cons _ _ ▸ hz) with rfl | h
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hq z h)⟩
  refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
  rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
  · exact ⟨.nil, fun z hz => by simp [Finset.mem_insert, show z = b by simpa using hz]⟩
  · exact hfrom b hb'
  · obtain ⟨p, hp⟩ := hfrom a ha'
    exact ⟨p.reverse, fun z hz =>
      hp z (by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hz)⟩
  · obtain ⟨p, hp⟩ := hU.2 a ha' b hb'
    exact ⟨p, fun z hz => Finset.mem_insert_of_mem (hp z hz)⟩

/-- Attaching a fresh leaf `Fin.last m` adjacent to `w₀.castSucc` in a tree `T'` on `Fin m`
yields a tree on `Fin (m + 1)` into which `T'` embeds via `Fin.castSucc`. -/
private theorem exists_tree_attach_leaf {m : ℕ} {T' : SimpleGraph (Fin m)} (hT' : T'.IsTree)
    (w₀ : Fin m) :
    ∃ T : SimpleGraph (Fin (m + 1)), T.IsTree ∧
      (∃ emb : T' →g T, ∀ x, emb x = x.castSucc) ∧ T.Adj (Fin.last m) w₀.castSucc := by
  let p : Fin (m + 1) → Fin (m + 1) :=
    Fin.lastCases w₀.castSucc fun x => (hT'.parent w₀ x).castSucc
  let rk : Fin (m + 1) → ℕ := Fin.lastCases 1 fun x => (hT'.pathTo w₀ x).length
  have hr : p w₀.castSucc = w₀.castSucc := by simp [p]
  have hrk : ∀ x, x ≠ w₀.castSucc → rk (p x) < rk x := fun x =>
    Fin.lastCases (fun _ => by simp [p, rk]) (fun x' hx' => by
      have := hT'.length_pathTo_parent w₀ fun h => hx' (congrArg Fin.castSucc h)
      simp only [p, rk, Fin.lastCases_castSucc]
      omega) x
  exact ⟨SimpleGraph.parentGraph p, SimpleGraph.parentGraph_isTree_of_rank hr hrk,
    ⟨⟨Fin.castSucc, fun {a b} hab => (SimpleGraph.parentGraph_adj_of_rank hr hrk).2 <| by
      simpa only [p, Fin.lastCases_castSucc, ne_eq, Fin.castSucc_inj] using
        (hT'.adj_iff_parent w₀).1 hab⟩, fun _ => rfl⟩,
    (SimpleGraph.parentGraph_adj_of_rank hr hrk).2
      (Or.inl ⟨(Fin.castSucc_ne_last _).symm, by simp [p]⟩)⟩

/-- **F. Gavril's (1974) Subtree-Intersection Characterization (`iff`).** A finite graph `G` is
chordal iff it is the intersection graph of nonempty connected subtrees of a finite tree. -/
theorem gavril_chordal_iff_subtree_intersection {V : Type u} [Finite V] (G : SimpleGraph V) :
    IsChordal G ↔ HasSubtreeIntersectionRep G := by
  classical
  cases nonempty_fintype V
  constructor
  · have hmain : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
        Fintype.card W = n → IsChordal H → HasSubtreeIntersectionRep H := by
      intro n
      induction n with
      | zero =>
        intro W _ H hcard _
        have hempty : IsEmpty W := Fintype.card_eq_zero_iff.1 hcard
        exact ⟨1, ⊥, SimpleGraph.isTree_iff_connected_and_card.2
          ⟨⟨fun a b => by rw [Subsingleton.elim a b]⟩, by simp⟩,
          fun v => hempty.elim v, fun v => hempty.elim v, fun u => hempty.elim u⟩
      | succ n ih =>
        intro W _ H hcard hH
        obtain ⟨v₀, _, hv₀_simp⟩ := (dirac_fulkerson_gross_chordal_iff H).2.1 hH Finset.univ
          (Finset.card_pos.1 (by simp [hcard]))
        let W' := {u : W // u ≠ v₀}
        have hcard' : Fintype.card W' = n := by
          have h1 := Fintype.card_subtype_compl (fun u : W => u = v₀)
          simp only [Fintype.card_unique] at h1
          dsimp only [W']
          rw [h1, hcard]
          omega
        obtain ⟨m, T', hT', S', hS'_sub, hS'_adj⟩ :=
          ih W' (H.induce {u : W | u ≠ v₀}) hcard' (hH.induce _)
        obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin m, ∀ u : W', H.Adj v₀ u.val → w₀ ∈ S' u := by
          by_cases hN : Nonempty {u : W' // H.Adj v₀ u.val}
          · obtain ⟨w₀, hw₀⟩ := helly_subtrees_of_isTree hT' (fun u : {u : W' // H.Adj v₀ u.val} =>
              S' u.val) (fun u => hS'_sub u.val) fun u₁ u₂ => by
              rcases eq_or_ne u₁.val u₂.val with heq | heq
              · rw [heq, Finset.inter_self]
                exact (hS'_sub u₂.val).1
              · exact (hS'_adj u₁.val u₂.val heq).1 <| hv₀_simp.2 _ (Finset.mem_univ _) _
                  (Finset.mem_univ _) u₁.prop u₂.prop (fun h => heq (Subtype.ext h))
            exact ⟨w₀, fun u hu => hw₀ ⟨u, hu⟩⟩
          · obtain ⟨w⟩ := hT'.connected.nonempty
            exact ⟨w, fun u hu => (hN ⟨⟨u, hu⟩⟩).elim⟩
        obtain ⟨T, hT, ⟨emb, hemb⟩, hadj_leaf⟩ := exists_tree_attach_leaf hT' w₀
        let S : W → Finset (Fin (m + 1)) := fun v =>
          if hv : v = v₀ then {Fin.last m}
          else if H.Adj v₀ v then insert (Fin.last m) ((S' ⟨v, hv⟩).image emb)
          else (S' ⟨v, hv⟩).image emb
        have hmem_last (x : W) : Fin.last m ∈ S x ↔ x = v₀ ∨ H.Adj v₀ x := by
          dsimp only [S]
          split_ifs with hx hadj
          · simp [hx]
          · simp [hx, hadj]
          · simp [hx, hadj, hemb, Fin.castSucc_ne_last]
        have hcast_iff (x : W) (hx : x ≠ v₀) (a : Fin m) : a.castSucc ∈ S x ↔ a ∈ S' ⟨x, hx⟩ := by
          dsimp only [S]
          simp only [hx, ↓reduceDIte]
          split_ifs <;> simp [hemb, Fin.castSucc_ne_last, Fin.castSucc_inj]
        have hv₀_iff (x : W) (hx : x ≠ v₀) : H.Adj v₀ x ↔ (S v₀ ∩ S x).Nonempty :=
          ⟨fun h => ⟨Fin.last m, Finset.mem_inter.2
              ⟨(hmem_last _).2 (Or.inl rfl), (hmem_last _).2 (Or.inr h)⟩⟩,
           fun ⟨w, hw⟩ =>
            have hwl : w = Fin.last m := by simpa [S] using (Finset.mem_inter.1 hw).1
            ((hmem_last x).1 (hwl ▸ (Finset.mem_inter.1 hw).2)).resolve_left hx⟩
        refine ⟨m + 1, T, hT, S, fun v => ?_, fun u v huv => ?_⟩
        · dsimp only [S]
          split_ifs with hv hadj
          · exact ⟨Finset.singleton_nonempty _, fun x hx y hy => by
              rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
              exact ⟨.nil, fun z hz => by simpa using hz⟩⟩
          · exact isSubtreeFinset_insert_adj (isSubtreeFinset_image emb (hS'_sub ⟨v, hv⟩))
              (hemb w₀ ▸ Finset.mem_image_of_mem emb (hw₀ ⟨v, hv⟩ hadj)) hadj_leaf
          · exact isSubtreeFinset_image emb (hS'_sub ⟨v, hv⟩)
        · rcases eq_or_ne u v₀ with rfl | hu
          · exact hv₀_iff v huv.symm
          · rcases eq_or_ne v v₀ with rfl | hv
            · rw [H.adj_comm, Finset.inter_comm]
              exact hv₀_iff u hu
            · have hne' : (⟨u, hu⟩ : W') ≠ ⟨v, hv⟩ := fun h => huv (congrArg Subtype.val h)
              refine ⟨fun h => let ⟨w, hw⟩ := (hS'_adj ⟨u, hu⟩ ⟨v, hv⟩ hne').1 h
                ⟨w.castSucc, Finset.mem_inter.2 ⟨(hcast_iff u hu w).2 (Finset.mem_inter.1 hw).1,
                  (hcast_iff v hv w).2 (Finset.mem_inter.1 hw).2⟩⟩, fun ⟨w, hw⟩ => ?_⟩
              refine Fin.lastCases (fun hw' => ?_) (fun w' hw' => ?_) w hw
              · exact hv₀_simp.2 u (Finset.mem_univ _) v (Finset.mem_univ _)
                  (((hmem_last u).1 (Finset.mem_inter.1 hw').1).resolve_left hu)
                  (((hmem_last v).1 (Finset.mem_inter.1 hw').2).resolve_left hv) huv
              · exact (hS'_adj ⟨u, hu⟩ ⟨v, hv⟩ hne').2 ⟨w', Finset.mem_inter.2
                  ⟨(hcast_iff u hu w').1 (Finset.mem_inter.1 hw').1,
                   (hcast_iff v hv w').1 (Finset.mem_inter.1 hw').2⟩⟩
    exact fun hG => hmain (Fintype.card V) V G rfl hG
  · rintro ⟨m, T, hT, S, hS_sub, hS_adj⟩
    rw [(dirac_fulkerson_gross_chordal_iff G).2]
    obtain ⟨r⟩ := hT.connected.nonempty
    let depth (w : Fin m) : ℕ := (hT.pathTo r w).length
    choose top htop_mem htop_min using fun v => Finset.exists_min_image (S v) depth (hS_sub v).1
    have htop_on_path (v : V) {z : Fin m} (hz : z ∈ S v) : top v ∈ (hT.pathTo r z).support := by
      obtain ⟨w, hwz, hwt, hw_tz⟩ := exists_tree_median hT r z (top v)
      have hwS : w ∈ S v := pathTo_subset_of_isSubtree hT (hS_sub v) (htop_mem v) hz w hw_tz
      have hwt_eq : w = top v := by_contra fun hne => not_le_of_gt
        (show depth w < depth (top v) by
          dsimp only [depth]
          rw [← hT.eq_pathTo r ((hT.isPath_pathTo r (top v)).dropUntil hwt)]
          exact (hT.pathTo r (top v)).length_dropUntil_lt_length hwt hne)
        (htop_min v w hwS)
      exact hwt_eq ▸ hwz
    intro U hUne
    obtain ⟨v, hvU, hvmax⟩ := Finset.exists_max_image U (fun u => depth (top u)) hUne
    have htop_in_nbr (u : V) (huU : u ∈ U) (hvu : G.Adj v u) : top v ∈ S u := by
      obtain ⟨z, hz⟩ := (hS_adj v u (G.ne_of_adj hvu)).1 hvu
      have hzv := htop_on_path v (Finset.mem_inter.1 hz).1
      have hzu := htop_on_path u (Finset.mem_inter.1 hz).2
      have hsp := (hT.pathTo r z).take_spec hzu
      rw [← hsp, SimpleGraph.Walk.mem_support_append_iff] at hzv
      rcases hzv with htake | hdrop
      · exact pathTo_subset_of_isSubtree hT (hS_sub u) (Finset.mem_inter.1 hz).2 (htop_mem u)
          (top v) (by rwa [← hT.eq_pathTo (top u) ((hT.isPath_pathTo r z).takeUntil hzu)])
      · rcases eq_or_ne (top v) (top u) with heq | hne
        · exact heq ▸ htop_mem u
        · exact absurd (hvmax u huU) <| not_le_of_gt <| show depth (top v) < depth (top u) by
            dsimp only [depth]
            rw [← hT.eq_pathTo r ((hT.isPath_pathTo r z).dropUntil hzu),
              ← hT.eq_pathTo r (((hT.isPath_pathTo r z).dropUntil hzu).dropUntil hdrop)]
            exact SimpleGraph.Walk.length_dropUntil_lt_length hdrop hne
    exact ⟨v, hvU, hvU, fun x hx y hy hvx hvy hxy =>
      (hS_adj x y hxy).2 ⟨top v, Finset.mem_inter.2 ⟨htop_in_nbr x hx hvx, htop_in_nbr y hy hvy⟩⟩⟩

end Cslib.Combinatorics.ChordalAndPerfectGraphs
