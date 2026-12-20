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
import Mathlib.Tactic.Ring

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
    (hloc : EdgeLocal G (.introduce v child)) : EdgeLocal G child := by
  intro u w huv hu
  rw [Finset.mem_sdiff] at hu
  have hu' : u ∈ (NiceTree.introduce v child).subtreeVerts \ (NiceTree.introduce v child).bag := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_insert_of_mem hu.1, fun hm =>
      (Finset.mem_insert.mp hm).elim (fun h => hvalid.1 (h ▸ hu.1)) hu.2⟩
  rcases hloc huv hu' with hbag | hchild
  · have hu_in : u ∈ insert v child.bag := hbag (by simp)
    rcases Finset.mem_insert.mp hu_in with rfl | hcb
    · exact absurd hu.1 hvalid.1
    · exact absurd hcb hu.2
  · exact hchild

private theorem edgeLocal_forget {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (hloc : EdgeLocal G (.forget v child)) : EdgeLocal G child := by
  intro u w huv hu
  rw [Finset.mem_sdiff] at hu
  have hu' : u ∈ (NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag :=
    Finset.mem_sdiff.mpr ⟨hu.1, fun hm => hu.2 (Finset.erase_subset v _ hm)⟩
  rcases hloc huv hu' with hbag | hchild
  · exact absurd (Finset.erase_subset v _ (hbag (by simp))) hu.2
  · exact hchild

private theorem edgeLocal_join_left {G : SimpleGraph V} {left right : NiceTree V}
    (hvalid : (NiceTree.join left right).LocalValid)
    (hloc : EdgeLocal G (.join left right)) : EdgeLocal G left := by
  intro u w huv hu
  rw [Finset.mem_sdiff] at hu
  have hu' : u ∈ (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hu.1, hu.2⟩
  rcases hloc huv hu' with hbag | hL | hR
  · exact absurd (hbag (by simp)) hu.2
  · exact hL
  · exact absurd (NiceTree.coversFinset_subset_subtreeVerts hR (by simp))
      (Finset.disjoint_left.mp hvalid.2.1 (Finset.mem_sdiff.mpr hu))

private theorem edgeLocal_join_right {G : SimpleGraph V} {left right : NiceTree V}
    (hvalid : (NiceTree.join left right).LocalValid)
    (hloc : EdgeLocal G (.join left right)) : EdgeLocal G right := by
  intro u w huv hu
  rw [Finset.mem_sdiff] at hu
  have hu' : u ∈ (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hu.1, hvalid.1 ▸ hu.2⟩
  rcases hloc huv hu' with hbag | hL | hR
  · exact absurd (hvalid.1 ▸ hbag (by simp)) hu.2
  · exact absurd (NiceTree.coversFinset_subset_subtreeVerts hL (by simp))
      (Finset.disjoint_left.mp (NiceTree.disjoint_join_right hvalid.1 hvalid.2.1)
        (Finset.mem_sdiff.mpr hu))
  · exact hR

/-- Bottom-up separator invariant maintained across a `NiceTree`. -/
private def SepInv (G : SimpleGraph V) (tw L : ℕ) (T : NiceTree V) (k : ℕ)
    (Cut Rem : Finset V) (Pieces : List (Finset V)) : Prop :=
  Cut ⊆ T.subtreeVerts ∧
  Cut.card ≤ k * (tw + 1) ∧
  k * (L + 1) + Rem.card ≤ (T.subtreeVerts \ T.bag).card ∧
  Rem ⊆ T.subtreeVerts \ T.bag ∧
  Disjoint Rem Cut ∧
  Rem.card ≤ L ∧
  (∀ P ∈ Pieces, P ⊆ T.subtreeVerts \ T.bag ∧ Disjoint P Cut ∧ P.card ≤ 2 * L ∧
    Disjoint Rem P ∧ ∀ u ∈ P, ∀ w : V, G.Adj u w → w ∉ Cut → w ∈ P) ∧
  (∀ u ∈ T.subtreeVerts \ T.bag, u ∉ Cut → u ∈ Rem ∨ ∃ P ∈ Pieces, u ∈ P)

/-- Shared greedy flush step: when the accumulated remainder `R'` exceeds `L` (while staying
`≤ 2 * L`), add `T.bag` to `Cut` and flush `R'` into `Pieces`. -/
private theorem sepInv_flush {G : SimpleGraph V} {tw L : ℕ} {T : NiceTree V}
    (hmax : T.maxBagCard ≤ tw + 1) (hloc : EdgeLocal G T)
    {k : ℕ} {Cut R' : Finset V} {Pieces : List (Finset V)}
    (hCut_sub : Cut ⊆ T.subtreeVerts) (hCut_card : Cut.card ≤ k * (tw + 1))
    (hchg : k * (L + 1) + R'.card ≤ (T.subtreeVerts \ T.bag).card)
    (hR'_sub : R' ⊆ T.subtreeVerts \ T.bag) (hR'_disj : Disjoint R' Cut)
    (hR'_two : R'.card ≤ 2 * L)
    (hPieces : ∀ P ∈ Pieces, P ⊆ T.subtreeVerts \ T.bag ∧ Disjoint P Cut ∧ P.card ≤ 2 * L ∧
      Disjoint R' P ∧ ∀ u ∈ P, ∀ w : V, G.Adj u w → w ∉ Cut → w ∈ P)
    (hcov : ∀ u ∈ T.subtreeVerts \ T.bag, u ∉ Cut → u ∈ R' ∨ ∃ P ∈ Pieces, u ∈ P) :
    ∃ (k' : ℕ) (Cut' Rem' : Finset V) (Pieces' : List (Finset V)),
      SepInv G tw L T k' Cut' Rem' Pieces' := by
  by_cases hle : R'.card ≤ L
  · exact ⟨k, Cut, R', Pieces, hCut_sub, hCut_card, hchg, hR'_sub, hR'_disj, hle, hPieces, hcov⟩
  · let B := T.bag
    have hB_card : B.card ≤ tw + 1 := (NiceTree.card_bag_le_maxBagCard T).trans hmax
    have hdisjB : ∀ {S : Finset V}, S ⊆ T.subtreeVerts \ B → Disjoint S B := fun hS =>
      Finset.disjoint_left.mpr fun u hu hB => (Finset.mem_sdiff.mp (hS hu)).2 hB
    refine ⟨k + 1, Cut ∪ B, ∅, R' :: Pieces,
      Finset.union_subset hCut_sub (NiceTree.bag_subset_subtreeVerts T), ?_, ?_,
      Finset.empty_subset _, Finset.disjoint_empty_left _, Nat.zero_le _, ?_, ?_⟩
    · calc (Cut ∪ B).card ≤ Cut.card + B.card := Finset.card_union_le _ _
        _ ≤ k * (tw + 1) + (tw + 1) := Nat.add_le_add hCut_card hB_card
        _ = (k + 1) * (tw + 1) := by ring
    · rw [Finset.card_empty, add_zero, Nat.add_mul, one_mul]; omega
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hP
      · refine ⟨hR'_sub, Finset.disjoint_union_right.mpr ⟨hR'_disj, hdisjB hR'_sub⟩,
          hR'_two, Finset.disjoint_empty_left _, fun u hu w huw hw_not => ?_⟩
        have hw_sdiff : w ∈ T.subtreeVerts \ B := Finset.mem_sdiff.mpr
          ⟨NiceTree.coversFinset_subset_subtreeVerts (hloc huw (hR'_sub hu)) (by simp),
            fun h => hw_not (Finset.mem_union_right _ h)⟩
        rcases hcov w hw_sdiff (fun h => hw_not (Finset.mem_union_left _ h)) with hr | ⟨Q, hQ, hwQ⟩
        · exact hr
        · have huQ := (hPieces Q hQ).2.2.2.2 w hwQ u huw.symm (Finset.disjoint_left.mp hR'_disj hu)
          exact absurd huQ (Finset.disjoint_left.mp (hPieces Q hQ).2.2.2.1 hu)
      · obtain ⟨hPsub, hPdisj, hPcard, -, hPcl⟩ := hPieces P hP
        exact ⟨hPsub, Finset.disjoint_union_right.mpr ⟨hPdisj, hdisjB hPsub⟩, hPcard,
          Finset.disjoint_empty_left _, fun u hu w huw hw_not =>
            hPcl u hu w huw fun h => hw_not (Finset.mem_union_left _ h)⟩
    · intro u hu hu_cut
      rcases hcov u hu (fun h => hu_cut (Finset.mem_union_left _ h)) with hr | ⟨Q, hQ, huQ⟩
      · exact Or.inr ⟨R', List.mem_cons_self, hr⟩
      · exact Or.inr ⟨Q, List.mem_cons_of_mem _ hQ, huQ⟩

private theorem niceTree_separator_join {G : SimpleGraph V} {tw L : ℕ}
    {left right : NiceTree V} (hvalid : (NiceTree.join left right).LocalValid)
    (hmax : (NiceTree.join left right).maxBagCard ≤ tw + 1)
    (hloc : EdgeLocal G (NiceTree.join left right))
    {kL kR : ℕ} {CutL CutR RemL RemR : Finset V} {PiecesL PiecesR : List (Finset V)}
    (hL : SepInv G tw L left kL CutL RemL PiecesL)
    (hR : SepInv G tw L right kR CutR RemR PiecesR) :
    ∃ (k : ℕ) (Cut Rem : Finset V) (Pieces : List (Finset V)),
      SepInv G tw L (NiceTree.join left right) k Cut Rem Pieces := by
  obtain ⟨hCutL_sub, hCutL_card, hchgL, hRemL_sub, hRemL_disj, hRemL_card, hPiecesL, hcovL⟩ := hL
  obtain ⟨hCutR_sub, hCutR_card, hchgR, hRemR_sub, hRemR_disj, hRemR_card, hPiecesR, hcovR⟩ := hR
  have hdisjLR : Disjoint (left.subtreeVerts \ left.bag) (right.subtreeVerts \ right.bag) :=
    hvalid.2.1.mono_right Finset.sdiff_subset
  have hdisjRL := NiceTree.disjoint_join_right hvalid.1 hvalid.2.1
  have hsdiff : (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag =
      (left.subtreeVerts \ left.bag) ∪ (right.subtreeVerts \ right.bag) := by
    ext u; simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_union]
    rw [hvalid.1]; tauto
  have hcard : ((NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag).card =
      (left.subtreeVerts \ left.bag).card + (right.subtreeVerts \ right.bag).card := by
    rw [hsdiff, Finset.card_union_of_disjoint hdisjLR]
  have hR'_card : (RemL ∪ RemR).card = RemL.card + RemR.card :=
    Finset.card_union_of_disjoint (hdisjLR.mono hRemL_sub hRemR_sub)
  refine sepInv_flush (Pieces := PiecesL ++ PiecesR) hmax hloc
    (Finset.union_subset (hCutL_sub.trans Finset.subset_union_left)
      (hCutR_sub.trans Finset.subset_union_right))
    (by calc (CutL ∪ CutR).card ≤ CutL.card + CutR.card := Finset.card_union_le _ _
          _ ≤ kL * (tw + 1) + kR * (tw + 1) := Nat.add_le_add hCutL_card hCutR_card
          _ = (kL + kR) * (tw + 1) := by ring)
    (by rw [Nat.add_mul, hR'_card, hcard]; omega)
    (hsdiff ▸ Finset.union_subset_union hRemL_sub hRemR_sub)
    (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
          ⟨hRemL_disj, (hvalid.2.1.mono_left hRemL_sub).mono_right hCutR_sub⟩,
       Finset.disjoint_union_right.mpr
          ⟨(hdisjRL.mono_left hRemR_sub).mono_right hCutL_sub, hRemR_disj⟩⟩)
    (by omega) (fun P hP => ?_) (fun u hu huc => ?_)
  · rcases List.mem_append.mp hP with hPL | hPR
    · obtain ⟨a, b, c, d, e⟩ := hPiecesL P hPL
      exact ⟨a.trans (hsdiff ▸ Finset.subset_union_left),
        Finset.disjoint_union_right.mpr ⟨b, (hvalid.2.1.mono_left a).mono_right hCutR_sub⟩, c,
        Finset.disjoint_union_left.mpr ⟨d, (hdisjLR.symm.mono_left hRemR_sub).mono_right a⟩,
        fun u hu w huw hw => e u hu w huw fun h => hw (Finset.mem_union_left _ h)⟩
    · obtain ⟨a, b, c, d, e⟩ := hPiecesR P hPR
      exact ⟨a.trans (hsdiff ▸ Finset.subset_union_right),
        Finset.disjoint_union_right.mpr ⟨(hdisjRL.mono_left a).mono_right hCutL_sub, b⟩, c,
        Finset.disjoint_union_left.mpr ⟨(hdisjLR.mono_left hRemL_sub).mono_right a, d⟩,
        fun u hu w huw hw => e u hu w huw fun h => hw (Finset.mem_union_right _ h)⟩
  · rcases Finset.mem_union.mp (hsdiff ▸ hu) with huL | huR
    · exact (hcovL u huL fun h => huc (Finset.mem_union_left _ h)).imp
        (Finset.mem_union_left _) fun ⟨P, hP, h⟩ => ⟨P, List.mem_append_left _ hP, h⟩
    · exact (hcovR u huR fun h => huc (Finset.mem_union_right _ h)).imp
        (Finset.mem_union_right _) fun ⟨P, hP, h⟩ => ⟨P, List.mem_append_right _ hP, h⟩

/-- Inductive bottom-up greedy separator decomposition on a valid `NiceTree` for `L ≥ 1`. -/
private theorem niceTree_separator_rec (G : SimpleGraph V) (tw L : ℕ) (hL : 1 ≤ L)
    (T : NiceTree V) (hvalid : T.LocalValid) (hmax : T.maxBagCard ≤ tw + 1)
    (hloc : EdgeLocal G T) :
    ∃ (k : ℕ) (Cut Rem : Finset V) (Pieces : List (Finset V)),
      SepInv G tw L T k Cut Rem Pieces := by
  induction T with
  | leaf =>
    exact ⟨0, ∅, ∅, [], Finset.Subset.rfl, by simp, by simp, Finset.Subset.rfl,
      Finset.disjoint_empty_left _, Nat.zero_le _, (fun _ h => nomatch h),
      fun u hu _ => by simp [NiceTree.subtreeVerts] at hu⟩
  | introduce v child ih =>
    obtain ⟨k, Cut, Rem, Pieces, hCut_sub, hCut_card, hchg, hRem_sub, hRem_disj, hRem_card,
      hPieces, hcov⟩ := ih hvalid.2 (by simp only [NiceTree.maxBagCard] at hmax; omega)
        (edgeLocal_introduce hvalid hloc)
    have hsdiff : (NiceTree.introduce v child).subtreeVerts \ (NiceTree.introduce v child).bag =
        child.subtreeVerts \ child.bag := by
      ext u; simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun h => h2 (Or.inl h)), fun h => h2 (Or.inr h)⟩,
        fun ⟨h1, h2⟩ => ⟨Or.inr h1, fun h => h.elim (fun he => hvalid.1 (he ▸ h1)) h2⟩⟩
    exact ⟨k, Cut, Rem, Pieces, hCut_sub.trans (Finset.subset_insert v _), hCut_card,
      hsdiff.symm ▸ hchg, hsdiff.symm ▸ hRem_sub, hRem_disj, hRem_card,
      fun P hP => hsdiff.symm ▸ hPieces P hP, fun u hu => hcov u (hsdiff ▸ hu)⟩
  | forget v child ih =>
    obtain ⟨k, Cut, Rem, Pieces, hCut_sub, hCut_card, hchg, hRem_sub, hRem_disj, hRem_card,
      hPieces, hcov⟩ := ih hvalid.2 (by simp only [NiceTree.maxBagCard] at hmax; omega)
        (edgeLocal_forget hloc)
    have hsdiff : (NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag =
        insert v (child.subtreeVerts \ child.bag) := by
      ext u; simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_insert]
      by_cases huv : u = v
      · subst huv; simp [child.bag_subset_subtreeVerts hvalid.1]
      · simp [huv]
    have hv_not : v ∉ child.subtreeVerts \ child.bag := fun h => (Finset.mem_sdiff.mp h).2 hvalid.1
    have hcard : ((NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag).card =
        (child.subtreeVerts \ child.bag).card + 1 := by
      rw [hsdiff, Finset.card_insert_of_notMem hv_not]
    by_cases hv_cut : v ∈ Cut
    · refine ⟨k, Cut, Rem, Pieces, hCut_sub, hCut_card, by omega,
        hRem_sub.trans (hsdiff ▸ Finset.subset_insert v _), hRem_disj, hRem_card,
        fun P hP => let ⟨a, b, c, d, e⟩ := hPieces P hP
          ⟨a.trans (hsdiff ▸ Finset.subset_insert v _), b, c, d, e⟩,
        fun u hu huc => (Finset.mem_insert.mp (hsdiff ▸ hu)).elim (fun h => absurd (h ▸ hv_cut) huc)
          (fun h => hcov u h huc)⟩
    · have hR'_card : (insert v Rem).card = Rem.card + 1 :=
        Finset.card_insert_of_notMem fun h => hv_not (hRem_sub h)
      refine sepInv_flush (Pieces := Pieces) hmax hloc hCut_sub hCut_card (by omega)
        (hsdiff ▸ Finset.insert_subset_insert v hRem_sub)
        (Finset.disjoint_insert_left.mpr ⟨hv_cut, hRem_disj⟩) (by omega) (fun P hP => ?_) ?_
      · obtain ⟨a, b, c, d, e⟩ := hPieces P hP
        exact ⟨a.trans (hsdiff ▸ Finset.subset_insert v _), b, c,
          Finset.disjoint_insert_left.mpr ⟨fun h => hv_not (a h), d⟩, e⟩
      · intro u hu huc
        rcases Finset.mem_insert.mp (hsdiff ▸ hu) with rfl | hu'
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact (hcov u hu' huc).imp (Finset.mem_insert_of_mem ·) id
  | join left right ihL ihR =>
    obtain ⟨_, _, _, _, hL_inv⟩ := ihL hvalid.2.2.1
      (by simp only [NiceTree.maxBagCard] at hmax; omega) (edgeLocal_join_left hvalid hloc)
    obtain ⟨_, _, _, _, hR_inv⟩ := ihR hvalid.2.2.2
      (by simp only [NiceTree.maxBagCard] at hmax; omega) (edgeLocal_join_right hvalid hloc)
    exact niceTree_separator_join hvalid hmax hloc hL_inv hR_inv

end TreewidthSeparatorRec

private theorem mem_of_walk_closed {V : Type*} {G : SimpleGraph V} {Cut P : Finset V}
    (hcl : ∀ u ∈ P, ∀ w : V, G.Adj u w → w ∉ Cut → w ∈ P) {a b : V} (p : G.Walk a b)
    (ha : a ∈ P) (hp : ∀ w ∈ p.support, w ∉ Cut) : b ∈ P := by
  induction p with
  | nil => exact ha
  | @cons x y z hxy p ih =>
    exact ih (hcl x ha y hxy (hp y (by simp))) fun w hw => hp w (by simp [hw])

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
  · refine ⟨Finset.univ, ?_, fun v hv => absurd (Finset.mem_univ v) hv⟩
    simp only [Finset.card_univ, zero_add, Nat.div_one]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos tw)
  · obtain ⟨_, D, hD⟩ := treewidth_le_iff.mp htw
    obtain ⟨N, hN_width, -⟩ := D.exists_niceTreeDecomposition
    have hmax : N.tree.maxBagCard ≤ tw + 1 :=
      (NiceTreeDecomposition.width_le_iff N).mp (hN_width.trans hD)
    obtain ⟨k, Cut, Rem, Pieces, -, hCut_card, hchg, -, hRem_disj, hRem_card, hPieces, hcov⟩ :=
      niceTree_separator_rec G tw L hL N.tree N.localValid hmax fun _ _ huv _ =>
        N.exists_adj_mem_bag huv
    have huniv : N.tree.subtreeVerts \ N.tree.bag = Finset.univ := by
      ext v; simp [N.bag_root, N.exists_mem_bag v]
    rw [huniv, Finset.card_univ] at hchg
    have hk_le : k ≤ Fintype.card V / (L + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < L + 1)).mpr (by omega)
    refine ⟨Cut, hCut_card.trans (Nat.mul_le_mul_right (tw + 1) hk_le), fun v hv => ?_⟩
    have hRem_cl : ∀ u ∈ Rem, ∀ w : V, G.Adj u w → w ∉ Cut → w ∈ Rem := fun u hu w huw hwc =>
      (hcov w (huniv ▸ Finset.mem_univ w) hwc).resolve_right fun ⟨Q, hQ, hwQ⟩ =>
        absurd ((hPieces Q hQ).2.2.2.2 w hwQ u huw.symm (Finset.disjoint_left.mp hRem_disj hu))
          (Finset.disjoint_left.mp (hPieces Q hQ).2.2.2.1 hu)
    rcases hcov v (huniv ▸ Finset.mem_univ v) hv with hvR | ⟨P, hP, hvP⟩
    · refine (Finset.card_le_card (t := Rem) fun u hu => ?_).trans (hRem_card.trans (by omega))
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hu).2
      exact mem_of_walk_closed hRem_cl p hvR hp
    · obtain ⟨-, -, hPcard, -, hPcl⟩ := hPieces P hP
      refine (Finset.card_le_card (t := P) fun u hu => ?_).trans hPcard
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hu).2
      exact mem_of_walk_closed hPcl p hvP hp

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
