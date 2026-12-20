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

/-- If `t₁` and `t₂` minimize distance to `r` in intersecting subtrees `U₁` and `U₂`, and `t₁` is
at least as deep as `t₂`, then `t₁ ∈ U₂`. -/
private theorem min_depth_mem_of_inter {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r : W)
    {U₁ U₂ : Finset W} (h₁ : IsSubtreeFinset T U₁) (h₂ : IsSubtreeFinset T U₂)
    {t₁ t₂ : W} (ht₁ : t₁ ∈ U₁)
    (hmin₁ : ∀ x ∈ U₁, (hT.pathTo r t₁).length ≤ (hT.pathTo r x).length)
    (ht₂ : t₂ ∈ U₂) (hmin₂ : ∀ x ∈ U₂, (hT.pathTo r t₂).length ≤ (hT.pathTo r x).length)
    (hle : (hT.pathTo r t₂).length ≤ (hT.pathTo r t₁).length)
    {z : W} (hz₁ : z ∈ U₁) (hz₂ : z ∈ U₂) : t₁ ∈ U₂ := by
  classical
  have hstep {x : W} (hx : x ≠ r) :
      (hT.pathTo r x).support = x :: (hT.pathTo r (hT.parent r x)).support :=
    congrArg SimpleGraph.Walk.support (hT.eq_pathTo r ((hT.isPath_pathTo r _).cons (fun hmem => by
      have hlen := congrArg SimpleGraph.Walk.length ((hT.pathTo r _).take_spec hmem)
      rw [SimpleGraph.Walk.length_append,
        hT.eq_pathTo r ((hT.isPath_pathTo r _).dropUntil hmem)] at hlen
      have := hT.length_pathTo_parent r hx
      omega) (h := hT.adj_parent r hx))).symm
  have htop_on_path {U : Finset W} (hU : IsSubtreeFinset T U) {t : W} (ht : t ∈ U)
      (hmin : ∀ x ∈ U, (hT.pathTo r t).length ≤ (hT.pathTo r x).length) {w : W} (hw : w ∈ U) :
      t ∈ (hT.pathTo r w).support := by
    obtain ⟨q, hq⟩ := hU.2 w hw t ht
    clear ht hw
    induction q with
    | nil => exact SimpleGraph.Walk.start_mem_support _
    | @cons a b _ hadj _ ih =>
      have hb := ih hmin fun x hx => hq x (.tail _ hx)
      rcases (hT.adj_iff_parent r).1 hadj with ⟨ha, rfl⟩ | ⟨hbr, rfl⟩
      · exact hstep ha ▸ .tail _ hb
      · exact (List.mem_cons.1 (hstep hbr ▸ hb)).resolve_left fun h =>
          Nat.not_lt.2 (h ▸ hmin _ (hq _ (.head _)))
            (hT.length_pathTo_parent r hbr ▸ Nat.lt_succ_self _)
  have h2 := htop_on_path h₂ ht₂ hmin₂ hz₂
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1
      (((hT.pathTo r z).take_spec h2).symm ▸ htop_on_path h₁ ht₁ hmin₁ hz₁) with htake | hdrop
  · obtain ⟨q, hq⟩ := h₂.2 z hz₂ t₂ ht₂
    exact hq t₁ (q.support_bypass_subset_support
      (hT.eq_pathTo t₂ q.bypass_isPath ▸
        hT.eq_pathTo t₂ ((hT.isPath_pathTo r z).takeUntil h2) ▸ htake))
  · exact (eq_or_ne t₁ t₂).elim (· ▸ ht₂) fun hne => absurd hle (Nat.not_le.2
      (hT.eq_pathTo r ((hT.isPath_pathTo r t₂).dropUntil _) ▸
        SimpleGraph.Walk.length_dropUntil_lt_length
          (hT.eq_pathTo r ((hT.isPath_pathTo r z).dropUntil h2) ▸ hdrop) hne))

/-- **Helly Property for Subtrees of a Tree.** Every nonempty finite family of
pairwise-intersecting connected subtrees of a tree shares a common vertex. -/
theorem helly_subtrees_of_isTree {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {ι : Type*} [Finite ι] [Nonempty ι] (U : ι → Finset W)
    (hsub : ∀ i : ι, IsSubtreeFinset T (U i))
    (hpair : ∀ i j : ι, (U i ∩ U j).Nonempty) :
    ∃ w : W, ∀ i : ι, w ∈ U i := by
  classical
  cases nonempty_fintype ι
  obtain ⟨r⟩ := hT.connected.nonempty
  choose top hmem hmin using fun i =>
    Finset.exists_min_image (U i) (fun w => (hT.pathTo r w).length) (hsub i).1
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => (hT.pathTo r (top i)).length) Finset.univ_nonempty
  exact ⟨top i₀, fun j =>
    let ⟨_, hz⟩ := hpair i₀ j
    min_depth_mem_of_inter hT r (hsub i₀) (hsub j) (hmem i₀) (hmin i₀) (hmem j) (hmin j)
      (hi₀ j (Finset.mem_univ j)) (Finset.mem_inter.1 hz).1 (Finset.mem_inter.1 hz).2⟩

private theorem isSubtreeFinset_image {W₁ W₂ : Type*} [DecidableEq W₂] {T₁ : SimpleGraph W₁}
    {T₂ : SimpleGraph W₂} (f : T₁ →g T₂) {U : Finset W₁} (hU : IsSubtreeFinset T₁ U) :
    IsSubtreeFinset T₂ (U.image f) :=
  ⟨hU.1.image f, fun _ hx _ hy => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨q, hq⟩ := hU.2 a ha b hb
    exact ⟨q.map f, fun z hz => Finset.mem_image.2 <|
      (List.mem_map.1 (q.support_map f ▸ hz)).imp fun z' ⟨h1, h2⟩ => ⟨hq z' h1, h2⟩⟩⟩

private theorem isSubtreeFinset_insert_adj {W : Type*} [DecidableEq W] {T : SimpleGraph W}
    {U : Finset W} (hU : IsSubtreeFinset T U) {x w : W} (hw : w ∈ U) (hxw : T.Adj x w) :
    IsSubtreeFinset T (insert x U) := by
  have hfrom {b : W} (hb : b ∈ insert x U) : ∃ p : T.Walk x b, ∀ z ∈ p.support, z ∈ insert x U :=
    (Finset.mem_insert.1 hb).elim (fun h => h ▸ ⟨.nil, by simp⟩) fun hb' =>
      let ⟨q, hq⟩ := hU.2 w hw b hb'
      ⟨.cons hxw q, fun z hz => (List.mem_cons.1 hz).elim (· ▸ Finset.mem_insert_self _ _)
        fun h => Finset.mem_insert_of_mem (hq z h)⟩
  exact ⟨Finset.insert_nonempty _ _, fun a ha b hb =>
    let ⟨pa, hpa⟩ := hfrom ha
    let ⟨pb, hpb⟩ := hfrom hb
    ⟨pa.reverse.append pb, fun z hz => ((pa.reverse.mem_support_append_iff pb).1 hz).elim
      (fun h => hpa z (by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using h))
      (hpb z)⟩⟩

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
  have hrk : ∀ x, x ≠ w₀.castSucc → rk (p x) < rk x := Fin.lastCases (fun _ => by simp [p, rk])
    fun x' hx' => by
      simpa only [p, rk, Fin.lastCases_castSucc,
        ← hT'.length_pathTo_parent w₀ (mt (congrArg Fin.castSucc) hx')] using Nat.lt_succ_self _
  have hadj := @SimpleGraph.parentGraph_adj_of_rank _ p w₀.castSucc rk hr hrk
  exact ⟨SimpleGraph.parentGraph p, SimpleGraph.parentGraph_isTree_of_rank hr hrk,
    ⟨⟨Fin.castSucc, fun hab => hadj.2 <| by
      simpa only [p, Fin.lastCases_castSucc, ne_eq, Fin.castSucc_inj] using
        (hT'.adj_iff_parent w₀).1 hab⟩, fun _ => rfl⟩,
    hadj.2 (Or.inl ⟨(Fin.castSucc_ne_last _).symm, by simp [p]⟩)⟩

/-- **F. Gavril's (1974) Subtree-Intersection Characterization (`iff`).** A finite graph `G` is
chordal iff it is the intersection graph of nonempty connected subtrees of a finite tree. -/
theorem gavril_chordal_iff_subtree_intersection {V : Type u} [Finite V] (G : SimpleGraph V) :
    IsChordal G ↔ HasSubtreeIntersectionRep G := by
  classical
  cases nonempty_fintype V
  constructor
  · have hmain : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
        Fintype.card W = n → IsChordal H → HasSubtreeIntersectionRep H := fun n => by
      induction n with
      | zero =>
        intro W _ H hcard _
        have : IsEmpty W := Fintype.card_eq_zero_iff.1 hcard
        exact ⟨1, ⊥, SimpleGraph.isTree_iff_connected_and_card.2
          ⟨⟨fun a b => by rw [Subsingleton.elim a b]⟩, by simp⟩,
          isEmptyElim, isEmptyElim, isEmptyElim⟩
      | succ n ih =>
        intro W _ H hcard hH
        obtain ⟨v₀, _, hv₀_simp⟩ := (dirac_fulkerson_gross_chordal_iff H).2.1 hH Finset.univ
          (Finset.card_pos.1 (by simp [hcard]))
        have hcard' : Fintype.card {u : W // u ≠ v₀} = n := by
          grind [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        obtain ⟨m, T', hT', S', hS'_sub, hS'_adj⟩ :=
          ih {u : W // u ≠ v₀} (H.induce {u : W | u ≠ v₀}) hcard' (hH.induce _)
        obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin m, ∀ u : {u : W // u ≠ v₀}, H.Adj v₀ u.val → w₀ ∈ S' u :=
          (isEmpty_or_nonempty {u : {u : W // u ≠ v₀} // H.Adj v₀ u.val}).elim
            (fun hE => hT'.connected.nonempty.elim fun w => ⟨w, fun u hu => hE.elim ⟨u, hu⟩⟩)
            fun hN => by
              obtain ⟨w₀, hw₀⟩ := helly_subtrees_of_isTree hT'
                (fun u : {u : {u : W // u ≠ v₀} // H.Adj v₀ u.val} => S' u.val)
                (fun u => hS'_sub u.val) fun u₁ u₂ => (eq_or_ne u₁.val u₂.val).elim
                  (fun h => by simpa only [h, Finset.inter_self] using (hS'_sub u₂.val).1)
                  fun h => (hS'_adj _ _ h).1 <| hv₀_simp.2 _ (Finset.mem_univ _) _
                    (Finset.mem_univ _) u₁.prop u₂.prop (mt Subtype.ext h)
              exact ⟨w₀, fun u hu => hw₀ ⟨u, hu⟩⟩
        obtain ⟨T, hT, ⟨emb, hemb⟩, hadj_leaf⟩ := exists_tree_attach_leaf hT' w₀
        let S (v : W) : Finset (Fin (m + 1)) :=
          if hv : v = v₀ then {Fin.last m}
          else if H.Adj v₀ v then insert (Fin.last m) ((S' ⟨v, hv⟩).image emb)
          else (S' ⟨v, hv⟩).image emb
        have hmem_last (x : W) : Fin.last m ∈ S x ↔ x = v₀ ∨ H.Adj v₀ x := by
          dsimp only [S]
          split_ifs <;> grind [Fin.castSucc_ne_last]
        have hcast_iff {x : W} (hx : x ≠ v₀) (a : Fin m) : a.castSucc ∈ S x ↔ a ∈ S' ⟨x, hx⟩ := by
          simp only [S, hx, ↓reduceDIte]
          split_ifs <;> simp [hemb, Fin.castSucc_ne_last, Fin.castSucc_inj]
        refine ⟨m + 1, T, hT, S, fun v => ?_, fun u v huv => ?_⟩
        · dsimp only [S]
          split_ifs with hv hadj
          · refine ⟨Finset.singleton_nonempty _, fun x hx y hy => ?_⟩
            rcases Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy with ⟨rfl, rfl⟩
            exact ⟨.nil, fun z hz => by simpa using hz⟩
          · exact isSubtreeFinset_insert_adj (isSubtreeFinset_image emb (hS'_sub ⟨v, hv⟩))
              (hemb w₀ ▸ Finset.mem_image_of_mem emb (hw₀ ⟨v, hv⟩ hadj)) hadj_leaf
          · exact isSubtreeFinset_image emb (hS'_sub ⟨v, hv⟩)
        · refine ⟨fun h => ?_, fun ⟨w, hw⟩ => ?_⟩
          · by_cases hu : u = v₀
            · exact ⟨Fin.last m, by simp [hmem_last, hu, hu ▸ h]⟩
            · by_cases hv : v = v₀
              · exact ⟨Fin.last m, by simp [hmem_last, hv, (hv ▸ h).symm]⟩
              · obtain ⟨a, ha⟩ := (hS'_adj ⟨u, hu⟩ ⟨v, hv⟩ (mt (congrArg Subtype.val) huv)).1 h
                exact ⟨a.castSucc, Finset.mem_inter.2 ⟨(hcast_iff hu a).2 (Finset.mem_inter.1 ha).1,
                  (hcast_iff hv a).2 (Finset.mem_inter.1 ha).2⟩⟩
          · refine Fin.lastCases (fun hw' => ?_) (fun a ha => ?_) w (Finset.mem_inter.1 hw)
            · rcases (hmem_last u).1 hw'.1, (hmem_last v).1 hw'.2 with ⟨rfl | hu, rfl | hv⟩ <;>
                first | exact absurd rfl huv | exact hv | exact hu.symm
                      | exact hv₀_simp.2 _ (Finset.mem_univ _) _ (Finset.mem_univ _) hu hv huv
            · have hne {x : W} (hx : a.castSucc ∈ S x) : x ≠ v₀ := fun h => by
                simp [S, h, Fin.castSucc_ne_last] at hx
              exact (hS'_adj ⟨u, hne ha.1⟩ ⟨v, hne ha.2⟩ (mt (congrArg Subtype.val) huv)).2
                ⟨a, Finset.mem_inter.2 ⟨(hcast_iff _ a).1 ha.1, (hcast_iff _ a).1 ha.2⟩⟩
    exact hmain (Fintype.card V) V G rfl
  · rintro ⟨m, T, hT, S, hS_sub, hS_adj⟩
    rw [(dirac_fulkerson_gross_chordal_iff G).2]
    obtain ⟨r⟩ := hT.connected.nonempty
    choose top hmem hmin using fun v =>
      Finset.exists_min_image (S v) (fun w => (hT.pathTo r w).length) (hS_sub v).1
    intro U hUne
    obtain ⟨v, hvU, hvmax⟩ := Finset.exists_max_image U (fun u => (hT.pathTo r (top u)).length) hUne
    have hnbr {u : V} (huU : u ∈ U) (hvu : G.Adj v u) : top v ∈ S u :=
      let ⟨_, hz⟩ := (hS_adj v u (G.ne_of_adj hvu)).1 hvu
      min_depth_mem_of_inter hT r (hS_sub v) (hS_sub u) (hmem v) (hmin v)
        (hmem u) (hmin u) (hvmax u huU) (Finset.mem_inter.1 hz).1 (Finset.mem_inter.1 hz).2
    exact ⟨v, hvU, hvU, fun x hx y hy hvx hvy hxy =>
      (hS_adj x y hxy).2 ⟨top v, Finset.mem_inter.2 ⟨hnbr hx hvx, hnbr hy hvy⟩⟩⟩

end Cslib.Combinatorics.ChordalAndPerfectGraphs
