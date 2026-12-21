/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice

/-!
# Bounded-treewidth vertex separators

Proves directly from `SimpleGraph.NiceTreeDecomposition` that every finite simple graph `G` of
canonical `SimpleGraph.treewidth` at most `tw` and threshold `L` admits a vertex separator `Cut`
of cardinality at most `(Fintype.card V / (L + 1)) * (tw + 1)` splitting `V \ Cut` into connected
components of cardinality at most `2 * L`
(`Cslib.ForMathlib.SimpleGraph.exists_treewidth_separator_cut`).

## Main results

* `Cslib.ForMathlib.SimpleGraph.exists_treewidth_separator_cut`: greedy bottom-up vertex separator
  bound on finite graphs of bounded treewidth.
-/

public section

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

section TreewidthSeparatorRec

variable {V : Type*} [DecidableEq V]

/-- Every edge of `G` with an endpoint forgotten strictly below `T` is covered by some bag of
`T`. -/
private def EdgeLocal (G : SimpleGraph V) (T : NiceTree V) : Prop :=
  ∀ ⦃u w : V⦄, G.Adj u w → u ∈ T.subtreeVerts \ T.bag → T.CoversFinset {u, w}

private theorem edgeLocal_introduce {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (hvalid : (NiceTree.introduce v child).LocalValid)
    (hloc : EdgeLocal G (.introduce v child)) : EdgeLocal G child := fun u _ huv hu =>
  let ⟨h1, h2⟩ := Finset.mem_sdiff.mp hu
  let hnv : u ≠ v := fun h => hvalid.1 (h ▸ h1)
  (hloc huv (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem h1,
    fun h => (Finset.mem_insert.mp h).elim hnv h2⟩)).resolve_left
    fun h => (Finset.mem_insert.mp (h (by simp))).elim hnv h2

private theorem edgeLocal_forget {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (hloc : EdgeLocal G (.forget v child)) : EdgeLocal G child := fun _ _ huv hu =>
  let ⟨h1, h2⟩ := Finset.mem_sdiff.mp hu
  (hloc huv (Finset.mem_sdiff.mpr ⟨h1, fun h => h2 (Finset.erase_subset v _ h)⟩)).resolve_left
    fun h => h2 (Finset.erase_subset v _ (h (by simp)))

private theorem edgeLocal_join_left {G : SimpleGraph V} {left right : NiceTree V}
    (hvalid : (NiceTree.join left right).LocalValid)
    (hloc : EdgeLocal G (.join left right)) : EdgeLocal G left := fun _ _ huv hu =>
  let ⟨h1, h2⟩ := Finset.mem_sdiff.mp hu
  ((hloc huv (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h1, h2⟩)).resolve_left
    fun h => h2 (h (by simp))).resolve_right
    fun hR => Finset.disjoint_left.mp hvalid.2.1 hu
      (NiceTree.coversFinset_subset_subtreeVerts hR (by simp))

private theorem edgeLocal_join_right {G : SimpleGraph V} {left right : NiceTree V}
    (hvalid : (NiceTree.join left right).LocalValid)
    (hloc : EdgeLocal G (.join left right)) : EdgeLocal G right := fun _ _ huv hu =>
  let ⟨h1, h2⟩ := Finset.mem_sdiff.mp hu
  ((hloc huv (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h1, hvalid.1 ▸ h2⟩)).resolve_left
    fun h => h2 (hvalid.1 ▸ h (by simp))).resolve_left
    fun hL => Finset.disjoint_left.mp (NiceTree.disjoint_join_right hvalid.1 hvalid.2.1) hu
      (NiceTree.coversFinset_subset_subtreeVerts hL (by simp))

variable [Fintype V]

open Classical in
/-- The connected component of `u` in `G` after deleting `Cut`. -/
private noncomputable def cutComp (G : SimpleGraph V) (Cut : Finset V) (u : V) : Finset V :=
  Finset.univ.filter fun w : V => ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∉ Cut

omit [DecidableEq V] in
private theorem cutComp_weaken {G : SimpleGraph V} {C₁ C₂ A B : Finset V} {m : ℕ} {u : V}
    (hC : C₁ ⊆ C₂) (hAB : A ⊆ B) (h : cutComp G C₁ u ⊆ A ∧ (cutComp G C₁ u).card ≤ m) :
    cutComp G C₂ u ⊆ B ∧ (cutComp G C₂ u).card ≤ m := by
  classical
  have hm : cutComp G C₂ u ⊆ cutComp G C₁ u := fun _ hw => by
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, fun x hx hc => hp x hx (hC hc)⟩
  exact ⟨hm.trans (h.1.trans hAB), (Finset.card_le_card hm).trans h.2⟩

/-- Bottom-up separator invariant maintained across a `NiceTree` (with remainder bound `b`). -/
private def SepInv (G : SimpleGraph V) (tw L b : ℕ) (T : NiceTree V) (k : ℕ)
    (Cut Rem : Finset V) : Prop :=
  Cut.card ≤ k * (tw + 1) ∧
  k * (L + 1) + Rem.card ≤ (T.subtreeVerts \ T.bag).card ∧
  Rem ⊆ T.subtreeVerts \ T.bag ∧
  Rem.card ≤ b ∧
  ∀ u ∈ T.subtreeVerts \ T.bag, u ∉ Cut →
    u ∈ Rem ∨ (cutComp G Cut u ⊆ (T.subtreeVerts \ T.bag) \ Rem ∧ (cutComp G Cut u).card ≤ 2 * L)

/-- Adding `T.bag` to `Cut` confines the component of every vertex of `Rem` to `Rem`. -/
private theorem cutComp_subset_rem {G : SimpleGraph V} {L : ℕ} {T : NiceTree V}
    {Cut Rem : Finset V} (hloc : EdgeLocal G T) (hRem_sub : Rem ⊆ T.subtreeVerts \ T.bag)
    (hcov : ∀ u ∈ T.subtreeVerts \ T.bag, u ∉ Cut →
      u ∈ Rem ∨ (cutComp G Cut u ⊆ (T.subtreeVerts \ T.bag) \ Rem ∧ (cutComp G Cut u).card ≤ 2 * L))
    {u : V} (hu : u ∈ Rem) : cutComp G (Cut ∪ T.bag) u ⊆ Rem := fun w hw => by
  classical
  obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
  have hstay : ∀ {a b : V} (q : G.Walk a b), a ∈ T.subtreeVerts \ T.bag →
      (∀ x ∈ q.support, x ∉ T.bag) → b ∈ T.subtreeVerts \ T.bag := by
    intro _ _ q
    induction q with
    | nil => exact fun ha _ => ha
    | @cons _ y _ hxy _ ih =>
      exact fun hx hq => ih (Finset.mem_sdiff.mpr
        ⟨NiceTree.coversFinset_subset_subtreeVerts (hloc hxy hx) (by simp), hq y (by simp)⟩)
        fun z hz => hq z (by simp [hz])
  exact (hcov w (hstay p (hRem_sub hu) fun x hx h => hp x hx (Finset.mem_union_right _ h))
    fun h => hp w (by simp) (Finset.mem_union_left _ h)).resolve_right fun h =>
    (Finset.mem_sdiff.mp (h.1 <| Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.reverse,
      fun x hx hc => hp x (by simpa only [Walk.support_reverse, List.mem_reverse] using hx)
        (Finset.mem_union_left _ hc)⟩)).2 hu

/-- Shared greedy flush step: when the accumulated remainder `R'` exceeds `L` (while staying
`≤ 2 * L`), add `T.bag` to `Cut` and clear the remainder. -/
private theorem sepInv_flush {G : SimpleGraph V} {tw L : ℕ} {T : NiceTree V}
    (hmax : T.maxBagCard ≤ tw + 1) (hloc : EdgeLocal G T)
    {k : ℕ} {Cut R' : Finset V} (h : SepInv G tw L (2 * L) T k Cut R') :
    ∃ (k' : ℕ) (Cut' Rem' : Finset V), SepInv G tw L L T k' Cut' Rem' := by
  obtain ⟨hCut_card, hchg, hR'_sub, hR'_two, hcov⟩ := h
  by_cases hle : R'.card ≤ L
  · exact ⟨k, Cut, R', hCut_card, hchg, hR'_sub, hle, hcov⟩
  · have hB_card : T.bag.card ≤ tw + 1 := (NiceTree.card_bag_le_maxBagCard T).trans hmax
    refine ⟨k + 1, Cut ∪ T.bag, ∅,
      (Finset.card_union_le Cut T.bag).trans (by simp only [Nat.add_mul, one_mul]; omega),
      by simp only [Finset.card_empty, add_zero, Nat.add_mul, one_mul]; omega,
      Finset.empty_subset _, Nat.zero_le _, fun u hu huc => Or.inr ?_⟩
    rcases hcov u hu fun h => huc (Finset.mem_union_left _ h) with hr | hcomp
    · have hsub := cutComp_subset_rem hloc hR'_sub hcov hr
      exact ⟨by simpa only [Finset.sdiff_empty] using hsub.trans hR'_sub,
        (Finset.card_le_card hsub).trans hR'_two⟩
    · exact cutComp_weaken Finset.subset_union_left
        (by simpa only [Finset.sdiff_empty] using Finset.sdiff_subset) hcomp

private theorem niceTree_separator_join {G : SimpleGraph V} {tw L : ℕ}
    {left right : NiceTree V} (hvalid : (NiceTree.join left right).LocalValid)
    (hmax : (NiceTree.join left right).maxBagCard ≤ tw + 1)
    (hloc : EdgeLocal G (NiceTree.join left right))
    {kL kR : ℕ} {CutL CutR RemL RemR : Finset V}
    (hL : SepInv G tw L L left kL CutL RemL) (hR : SepInv G tw L L right kR CutR RemR) :
    ∃ (k : ℕ) (Cut Rem : Finset V), SepInv G tw L L (NiceTree.join left right) k Cut Rem := by
  obtain ⟨hCutL_card, hchgL, hRemL_sub, hRemL_card, hcovL⟩ := hL
  obtain ⟨hCutR_card, hchgR, hRemR_sub, hRemR_card, hcovR⟩ := hR
  have hdisjLR : Disjoint (left.subtreeVerts \ left.bag) (right.subtreeVerts \ right.bag) :=
    hvalid.2.1.mono_right Finset.sdiff_subset
  have hsdiff : (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag =
      (left.subtreeVerts \ left.bag) ∪ (right.subtreeVerts \ right.bag) := by
    ext u
    simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_union,
      hvalid.1]
    tauto
  refine sepInv_flush (k := kL + kR) hmax hloc
    ⟨(Finset.card_union_le CutL CutR).trans (by simp only [Nat.add_mul]; omega),
      by simp only [Nat.add_mul, hsdiff, Finset.card_union_of_disjoint hdisjLR,
        Finset.card_union_of_disjoint (hdisjLR.mono hRemL_sub hRemR_sub)]; omega,
      hsdiff ▸ Finset.union_subset_union hRemL_sub hRemR_sub,
      by simp only [Finset.card_union_of_disjoint (hdisjLR.mono hRemL_sub hRemR_sub)]; omega,
      fun u hu huc => ?_⟩
  rcases Finset.mem_union.mp (hsdiff ▸ hu) with huL | huR
  · exact (hcovL u huL fun h => huc (Finset.mem_union_left _ h)).imp (Finset.mem_union_left _)
      (cutComp_weaken Finset.subset_union_left <| Finset.subset_sdiff.mpr
        ⟨Finset.sdiff_subset.trans (hsdiff ▸ Finset.subset_union_left),
          Finset.disjoint_union_right.mpr
            ⟨Finset.sdiff_disjoint, hdisjLR.mono Finset.sdiff_subset hRemR_sub⟩⟩)
  · exact (hcovR u huR fun h => huc (Finset.mem_union_right _ h)).imp (Finset.mem_union_right _)
      (cutComp_weaken Finset.subset_union_right <| Finset.subset_sdiff.mpr
        ⟨Finset.sdiff_subset.trans (hsdiff ▸ Finset.subset_union_right),
          Finset.disjoint_union_right.mpr
            ⟨hdisjLR.symm.mono Finset.sdiff_subset hRemL_sub, Finset.sdiff_disjoint⟩⟩)

/-- Inductive bottom-up greedy separator decomposition on a valid `NiceTree` for `L ≥ 1`. -/
private theorem niceTree_separator_rec (G : SimpleGraph V) (tw L : ℕ) (hL : 1 ≤ L)
    (T : NiceTree V) (hvalid : T.LocalValid) (hmax : T.maxBagCard ≤ tw + 1)
    (hloc : EdgeLocal G T) :
    ∃ (k : ℕ) (Cut Rem : Finset V), SepInv G tw L L T k Cut Rem := by
  induction T with
  | leaf =>
    exact ⟨0, ∅, ∅, by simp, by simp, Finset.Subset.rfl, Nat.zero_le _,
      fun _ hu _ => by simp [NiceTree.subtreeVerts] at hu⟩
  | introduce v child ih =>
    obtain ⟨k, Cut, Rem, hCut_card, hchg, hRem_sub, hRem_card, hcov⟩ :=
      ih hvalid.2 (by simp only [NiceTree.maxBagCard] at hmax; omega)
        (edgeLocal_introduce hvalid hloc)
    have hsdiff : (NiceTree.introduce v child).subtreeVerts \ (NiceTree.introduce v child).bag =
        child.subtreeVerts \ child.bag := by
      ext u
      simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_insert]
      grind [hvalid.1]
    exact ⟨k, Cut, Rem, hCut_card, hsdiff.symm ▸ hchg, hsdiff.symm ▸ hRem_sub, hRem_card,
      hsdiff.symm ▸ hcov⟩
  | forget v child ih =>
    obtain ⟨k, Cut, Rem, hCut_card, hchg, hRem_sub, hRem_card, hcov⟩ :=
      ih hvalid.2 (by simp only [NiceTree.maxBagCard] at hmax; omega) (edgeLocal_forget hloc)
    have hsdiff : (NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag =
        insert v (child.subtreeVerts \ child.bag) := by
      ext u
      simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_insert]; grind [child.bag_subset_subtreeVerts hvalid.1]
    have hv_not : v ∉ child.subtreeVerts \ child.bag := fun h => (Finset.mem_sdiff.mp h).2 hvalid.1
    refine sepInv_flush hmax hloc
      ⟨hCut_card,
        by simp only [hsdiff, Finset.card_insert_of_notMem hv_not,
          Finset.card_insert_of_notMem fun h => hv_not (hRem_sub h)]; omega,
        hsdiff ▸ Finset.insert_subset_insert v hRem_sub,
        by simp only [Finset.card_insert_of_notMem fun h => hv_not (hRem_sub h)]; omega,
        fun u hu huc => ?_⟩
    exact (Finset.mem_insert.mp (hsdiff ▸ hu)).elim (fun h => Or.inl (by simp [h])) fun hu' =>
      (hcov u hu' huc).imp (Finset.mem_insert_of_mem ·)
        (cutComp_weaken Finset.Subset.rfl <| Finset.subset_sdiff.mpr
          ⟨Finset.sdiff_subset.trans (hsdiff ▸ Finset.subset_insert v _),
            Finset.disjoint_insert_right.mpr
              ⟨fun h => hv_not (Finset.sdiff_subset h), Finset.sdiff_disjoint⟩⟩)
  | join left right ihL ihR =>
    obtain ⟨_, _, _, hL_inv⟩ := ihL hvalid.2.2.1
      (by simp only [NiceTree.maxBagCard] at hmax; omega) (edgeLocal_join_left hvalid hloc)
    obtain ⟨_, _, _, hR_inv⟩ := ihR hvalid.2.2.2
      (by simp only [NiceTree.maxBagCard] at hmax; omega) (edgeLocal_join_right hvalid hloc)
    exact niceTree_separator_join hvalid hmax hloc hL_inv hR_inv

end TreewidthSeparatorRec

open Classical in
/-- **Bounded-treewidth graph separator lemma** (proved directly from `NiceTreeDecomposition`):
every finite graph `G` of canonical `SimpleGraph.treewidth` at most `tw` and threshold `L` admits
a vertex cut `Cut` of size at most `(Fintype.card V / (L + 1)) * (tw + 1)` such that every
connected component of `G` with `Cut` deleted has cardinality at most `2 * L`. -/
theorem exists_treewidth_separator_cut {V : Type*} [Fintype V] (G : SimpleGraph V) {tw : ℕ}
    (htw : G.treewidth ≤ tw) (L : ℕ) :
    ∃ Cut : Finset V,
      Cut.card ≤ (Fintype.card V / (L + 1)) * (tw + 1) ∧
      ∀ v : V, v ∉ Cut →
        (Finset.univ.filter fun u : V =>
          ∃ p : G.Walk v u, ∀ w ∈ p.support, w ∉ Cut).card ≤ 2 * L := by
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨Finset.univ, by simp [Nat.le_mul_of_pos_right],
      fun v hv => absurd (Finset.mem_univ v) hv⟩
  · obtain ⟨_, D, hD⟩ := treewidth_le_iff.mp htw
    obtain ⟨N, hN_width, -⟩ := D.exists_niceTreeDecomposition
    have hloc : EdgeLocal G N.tree := fun _ _ huv _ => N.exists_adj_mem_bag huv
    obtain ⟨k, Cut, Rem, hCut_card, hchg, hRem_sub, hRem_card, hcov⟩ :=
      niceTree_separator_rec G tw L hL N.tree N.localValid
        ((NiceTreeDecomposition.width_le_iff N).mp (hN_width.trans hD)) hloc
    have huniv : N.tree.subtreeVerts \ N.tree.bag = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun v => by simp [N.bag_root, N.exists_mem_bag v]
    rw [huniv, Finset.card_univ] at hchg
    refine ⟨Cut, hCut_card.trans (Nat.mul_le_mul_right (tw + 1)
      ((Nat.le_div_iff_mul_le (by omega : 0 < L + 1)).mpr (by omega))), fun v hv => ?_⟩
    rcases hcov v (huniv ▸ Finset.mem_univ v) hv with hvR | ⟨-, hcard⟩
    · have hsub := cutComp_subset_rem hloc hRem_sub hcov hvR
      rw [N.bag_root, Finset.union_empty] at hsub
      exact (Finset.card_le_card hsub).trans (by omega)
    · exact hcard

/-! ### Non-vacuity and boundary witnesses -/

open Classical in
private example :
    ∃ Cut : Finset (Fin 3), Cut.card ≤ (Fintype.card (Fin 3) / (0 + 1)) * (2 + 1) ∧
      ∀ v : Fin 3, v ∉ Cut →
        (Finset.univ.filter fun u : Fin 3 =>
          ∃ p : (⊤ : SimpleGraph (Fin 3)).Walk v u, ∀ w ∈ p.support, w ∉ Cut).card ≤ 2 * 0 :=
  exists_treewidth_separator_cut (⊤ : SimpleGraph (Fin 3)) (by rw [treewidth_top]; simp) 0

open Classical in
private example :
    ∃ Cut : Finset (Fin 5), Cut.card ≤ (Fintype.card (Fin 5) / (2 + 1)) * (0 + 1) ∧
      ∀ v : Fin 5, v ∉ Cut →
        (Finset.univ.filter fun u : Fin 5 =>
          ∃ p : (⊥ : SimpleGraph (Fin 5)).Walk v u, ∀ w ∈ p.support, w ∉ Cut).card ≤ 2 * 2 :=
  exists_treewidth_separator_cut (⊥ : SimpleGraph (Fin 5)) (by rw [treewidth_bot]) 2

end Cslib.ForMathlib.SimpleGraph
