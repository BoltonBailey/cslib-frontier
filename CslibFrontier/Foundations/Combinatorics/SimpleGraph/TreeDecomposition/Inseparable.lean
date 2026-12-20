/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeSide
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice

/-!
# Treewidth inseparability and weighted tree centroids

Graph-theoretic separator infrastructure for finite simple graphs and trees, following
[RobertsonSeymour1986], [CyganEtAl2015], and [ItsyksonSmirnov2026]:

1. **Treewidth–inseparability duality (`SimpleGraph.exists_isInseparable_of_lt_treewidth`):**
   Every finite simple graph with `4 * k < G.treewidth` contains a vertex subset `W` of size
   `3 * k + 1` (`SimpleGraph.IsInseparable`) such that removing any set `S` of at most `k`
   vertices leaves a connected component of `G - S` (`SimpleGraph.induceComp`) meeting `W` in more
   than `2 * k` vertices. Proved elementarily by strong induction constructing a
   `SimpleGraph.RootedTreeDecomposition` of width `≤ 4 * k` from balanced separators.
2. **Weighted tree centroid (`SimpleGraph.exists_weighted_tree_centroid`):**
   Every finite tree `T` with nonnegative integer vertex weights `w` has a centroid vertex `c`
   whose incident branches `hT.treeSide u c` each carry at most half of the total weight.

## Main definitions

* `SimpleGraph.induceComp`: connected component of a vertex in an induced subgraph `G[U]`.
* `SimpleGraph.IsInseparable`: `(k, 3k + 1)`-inseparable vertex subset.

## Main results

* `SimpleGraph.mem_induceComp`: membership characterization for `induceComp`.
* `SimpleGraph.exists_isInseparable_of_lt_treewidth`: `4 * k < G.treewidth` yields a
  `k`-inseparable vertex subset.
* `SimpleGraph.exists_weighted_tree_centroid`: every finite weighted tree has a balanced centroid.

## References

* [N. Robertson, P. D. Seymour, *Graph Minors. II. Algorithmic Aspects of
  Tree-Width*][RobertsonSeymour1986]
* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
-/

public section

open Finset

namespace SimpleGraph

section SubRooted

variable {V : Type*} [DecidableEq V]

open scoped Classical in
/-- Connected component of `v` in the induced subgraph `G.induce (U : Set V)`. -/
@[expose] noncomputable def induceComp (G : SimpleGraph V) (U : Finset V) (v : V) :
    Finset V :=
  if hv : v ∈ U then
    U.filter fun w => ∃ hw : w ∈ U, (G.induce (U : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩
  else ∅

/-- `w ∈ induceComp G U v` iff `w ∈ U` and `v` can reach `w` in `G[U]`. -/
theorem mem_induceComp {G : SimpleGraph V} {U : Finset V} {v w : V}
    (hv : v ∈ U) :
    w ∈ induceComp G U v ↔ ∃ hw : w ∈ U, (G.induce (U : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
  classical
  simp only [induceComp, hv, ↓reduceDIte, Finset.mem_filter]
  exact ⟨fun h => h.2, fun ⟨hw, hr⟩ => ⟨hw, hw, hr⟩⟩

private theorem induceComp_adj {G : SimpleGraph V} {U : Finset V} {v x y : V}
    (hv : v ∈ U) (hx : x ∈ induceComp G U v) (hy : y ∈ U) (hxy : G.Adj x y) :
    y ∈ induceComp G U v :=
  (mem_induceComp hv).2 ⟨hy, ((mem_induceComp hv).1 hx).2.trans
    (Adj.reachable (G := G.induce (U : Set V)) hxy)⟩

private theorem induceComp_mono {G : SimpleGraph V} {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂)
    {v : V} (hv : v ∈ U₁) : induceComp G U₁ v ⊆ induceComp G U₂ v := fun _ hw =>
  let ⟨hw₁, ⟨p⟩⟩ := (mem_induceComp hv).1 hw
  (mem_induceComp (hsub hv)).2
    ⟨hsub hw₁, ⟨p.map (G.induceHomOfLE (Finset.coe_subset.2 hsub)).toHom⟩⟩

end SubRooted

section Inseparable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite vertex set `W` of size `3 * k + 1` is `k`-**inseparable** in `G` if every vertex
separator `S` of size at most `k` leaves a connected component of `G - S` meeting `W` in more than
`2 * k` vertices. -/
@[expose] def IsInseparable (G : SimpleGraph V) (k : ℕ) (W : Finset V) : Prop :=
  W.card = 3 * k + 1 ∧
    ∀ S : Finset V, S.card ≤ k →
      ∃ v ∈ (Finset.univ \ S), 2 * k < (induceComp G (Finset.univ \ S) v ∩ W).card

omit [Fintype V] in
private theorem exists_niceTree_rebag (B : Finset V) (T : NiceTree V) (hvalid : T.LocalValid)
    (hdisj : Disjoint (B \ T.bag) T.subtreeVerts) :
    ∃ T' : NiceTree V, T'.LocalValid ∧ T'.bag = B ∧ T'.subtreeVerts = T.subtreeVerts ∪ B ∧
      T'.maxBagCard ≤ max B.card T.maxBagCard ∧ ∀ K, T.CoversFinset K → T'.CoversFinset K := by
  have hforget (F : Finset V) (hF : F ⊆ T.bag) :
      ∃ T₁ : NiceTree V, T₁.LocalValid ∧ T₁.bag = T.bag \ F ∧ T₁.subtreeVerts = T.subtreeVerts ∧
        T₁.maxBagCard ≤ T.maxBagCard ∧ ∀ K, T.CoversFinset K → T₁.CoversFinset K := by
    induction F using Finset.induction with
    | empty => exact ⟨T, hvalid, by simp, rfl, le_rfl, fun _ h => h⟩
    | @insert a s has ih =>
      obtain ⟨T₁, hv, hb, hs, hm, hc⟩ := ih ((Finset.subset_insert a s).trans hF)
      exact ⟨.forget a T₁, ⟨hb ▸ Finset.mem_sdiff.2 ⟨hF (Finset.mem_insert_self a s), has⟩, hv⟩,
        by rw [NiceTree.bag, hb, Finset.sdiff_insert], hs,
        max_le ((Finset.card_le_card (Finset.erase_subset a T₁.bag)).trans
          (T₁.card_bag_le_maxBagCard.trans hm)) hm, fun _ => .inr ∘ hc _⟩
  obtain ⟨T₁, hv₁, hb₁, hs₁, hm₁, hc₁⟩ := hforget (T.bag \ B) Finset.sdiff_subset
  have hT₁B : T₁.bag ⊆ B := hb₁ ▸ fun _ hx => by_contra fun h =>
    (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hx).1, h⟩)
  have hintro (A : Finset V) (hAB : A ⊆ B) (hA : Disjoint A T₁.subtreeVerts) :
      ∃ T' : NiceTree V, T'.LocalValid ∧ T'.bag = A ∪ T₁.bag ∧
        T'.subtreeVerts = A ∪ T₁.subtreeVerts ∧ T'.maxBagCard ≤ max B.card T.maxBagCard ∧
        ∀ K, T₁.CoversFinset K → T'.CoversFinset K := by
    induction A using Finset.induction with
    | empty => exact ⟨T₁, hv₁, by simp, by simp, hm₁.trans (le_max_right _ _), fun _ h => h⟩
    | @insert a s has ih =>
      obtain ⟨T', hv, hb, hs, hm, hc⟩ :=
        ih ((Finset.subset_insert a s).trans hAB) (hA.mono_left (Finset.subset_insert a s))
      exact ⟨.introduce a T',
        ⟨hs ▸ by simp [has, Finset.disjoint_left.1 hA (Finset.mem_insert_self a s)], hv⟩,
        by simp [NiceTree.bag, hb], by simp [NiceTree.subtreeVerts, hs],
        max_le ((Finset.card_le_card (hb ▸ Finset.insert_subset (hAB (Finset.mem_insert_self a s))
          (Finset.union_subset ((Finset.subset_insert a s).trans hAB) hT₁B))).trans
          (le_max_left _ _)) hm, fun _ => .inr ∘ hc _⟩
  obtain ⟨T', hv', hb', hs', hm', hc'⟩ := hintro (B \ T.bag) Finset.sdiff_subset (hs₁ ▸ hdisj)
  exact ⟨T', hv', hb'.trans (Finset.ext fun _ => by
      simp only [hb₁, Finset.mem_union, Finset.mem_sdiff]
      tauto),
    hs'.trans (Finset.ext fun x => by
      have := T.bag_subset_subtreeVerts (x := x)
      simp only [hs₁, Finset.mem_union, Finset.mem_sdiff]
      tauto), hm', fun _ => hc' _ ∘ hc₁ _⟩

/-- **Treewidth–inseparability duality**: every finite simple graph with `4 * k < G.treewidth`
contains a `(k, 3k + 1)`-inseparable vertex subset `W`. -/
theorem exists_isInseparable_of_lt_treewidth {G : SimpleGraph V} {k : ℕ}
    (hk : 4 * k < G.treewidth) : ∃ W : Finset V, G.IsInseparable k W := by
  classical
  by_contra! hno
  let P (U W : Finset V) : Prop :=
    ∃ T : NiceTree V, T.LocalValid ∧ T.bag = W ∧ T.subtreeVerts = U ∧
      T.maxBagCard ≤ 4 * k + 1 ∧ T.EdgesCovered G
  let Good (U B : Finset V) : Prop :=
    B ⊆ U ∧ B.card ≤ 4 * k + 1 ∧ ∀ v ∈ U \ B, 3 * k + 1 ≤ B.card ∧
      ∃ WC ⊆ B, WC.card ≤ 3 * k ∧ ∀ a ∈ induceComp G (U \ B) v, ∀ b ∈ B, G.Adj a b → b ∈ WC
  suffices ∀ U, (∀ B, Good U B → P U B) ∧ (∀ W, W ⊆ U → W.card ≤ 3 * k + 1 → P U W) by
    obtain ⟨T, hv, -, hsub, hmax, hedge⟩ := (this Finset.univ).2 ∅ (Finset.empty_subset _) (by simp)
    exact hk.not_ge <| treewidth_le_iff_exists_rooted.2
      ⟨_, T.toRootedTreeDecomposition hv (fun v => hsub ▸ Finset.mem_univ v)
        fun _ _ h => hedge h (hsub ▸ Finset.mem_univ _) (hsub ▸ Finset.mem_univ _),
        (T.toRootedTreeDecomposition_width ..).trans_le (NiceTree.width_le_iff.2 hmax)⟩
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind m ih =>
  have hGood (B : Finset V) : Good U B → P U B
    | ⟨hBU, hBcard, hsep⟩ => by
      rcases (U \ B).eq_empty_or_nonempty with hemp | ⟨v, hvUB⟩
      · obtain ⟨T₀, hv₀, hb₀, hs₀, hm₀, -⟩ :=
          exists_niceTree_rebag B .leaf trivial (by simp [NiceTree.subtreeVerts])
        have hsub : T₀.subtreeVerts = B := by simpa [NiceTree.subtreeVerts] using hs₀
        exact ⟨T₀, hv₀, hb₀, hsub.trans (hBU.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hemp)),
          (by simpa [NiceTree.maxBagCard] using hm₀ : T₀.maxBagCard ≤ B.card).trans hBcard,
          fun _ _ _ hu hv => NiceTree.coversFinset_of_subset_bag <| hb₀.symm ▸
            Finset.insert_subset (hsub ▸ hu) (Finset.singleton_subset_iff.2 (hsub ▸ hv))⟩
      let C := induceComp G (U \ B) v
      have hCU : C ⊆ U \ B := fun _ hx => ((mem_induceComp hvUB).1 hx).1
      have hCU' : C ⊆ U := hCU.trans Finset.sdiff_subset
      obtain ⟨hBge, WC, hWCB, hWCcard, hWCadj⟩ := hsep v hvUB
      have hUB : (U \ C) \ B ⊆ U \ B := Finset.sdiff_subset_sdiff Finset.sdiff_subset Subset.rfl
      obtain ⟨T₁, hv₁, hb₁, hs₁, hm₁, he₁⟩ := (ih (U \ C).card
        (hcard ▸ Finset.card_lt_card
          (Finset.sdiff_ssubset hCU' ⟨v, (mem_induceComp hvUB).2 ⟨hvUB, .refl _⟩⟩))
        (U \ C) rfl).1 B ⟨Finset.subset_sdiff.2 ⟨hBU, Finset.disjoint_sdiff.mono_right hCU⟩,
        hBcard, fun u hu => let ⟨hge, W', hW'B, hW'c, hW'a⟩ := hsep u (hUB hu)
          ⟨hge, W', hW'B, hW'c, fun a ha => hW'a a (induceComp_mono hUB hu ha)⟩⟩
      have hUC_lt : (C ∪ WC).card < U.card := (Finset.card_union_le _ _).trans_lt <|
        (Nat.add_le_add (Finset.card_le_card hCU) hWCcard).trans_lt <|
          (Finset.card_sdiff_add_card_eq_card hBU).symm ▸ by omega
      obtain ⟨TC, hvC, hbC, hsC, hmC, heC⟩ :=
        (ih (C ∪ WC).card (hcard ▸ hUC_lt) (C ∪ WC) rfl).2 WC Finset.subset_union_right (by omega)
      obtain ⟨T₂, hv₂, hb₂, hs₂, hm₂, hc₂⟩ := exists_niceTree_rebag B TC hvC
        (hbC ▸ hsC ▸ Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_union.1 hx').elim
          (fun h => (Finset.mem_sdiff.1 (hCU h)).2 (Finset.mem_sdiff.1 hx).1)
          (Finset.mem_sdiff.1 hx).2)
      have hs₂_eq : T₂.subtreeVerts = C ∪ B := by
        rw [hs₂, hsC, Finset.union_assoc, Finset.union_eq_right.2 hWCB]
      have hst : (NiceTree.join T₁ T₂).subtreeVerts = U := by
        rw [NiceTree.subtreeVerts, hs₁, hs₂_eq, ← Finset.union_assoc,
          Finset.sdiff_union_of_subset hCU', Finset.union_eq_left.2 hBU]
      refine ⟨.join T₁ T₂, ⟨hb₁.trans hb₂.symm, Finset.disjoint_left.2 fun _ h1 h2 => by
          simp only [hs₁, hb₁, hs₂_eq, Finset.mem_sdiff, Finset.mem_union] at h1 h2
          tauto, hv₁, hv₂⟩, hb₁, hst,
        max_le (hb₁ ▸ hBcard) (max_le hm₁ (hm₂.trans (max_le hBcard hmC))), fun u w huw hu hw => ?_⟩
      have hcov {a b : V} (hab : G.Adj a b) (ha : a ∈ C) (hb : b ∈ U) : T₂.CoversFinset {a, b} :=
        hc₂ _ <| heC hab (hsC ▸ Finset.mem_union_left _ ha) <| hsC ▸
          if hbB : b ∈ B then Finset.mem_union_right _ (hWCadj a ha b hbB hab)
          else Finset.mem_union_left _ (induceComp_adj hvUB ha (Finset.mem_sdiff.2 ⟨hb, hbB⟩) hab)
      exact if huC : u ∈ C then .inr (.inr (hcov huw huC (hst ▸ hw)))
        else if hwC : w ∈ C then .inr (.inr (Finset.pair_comm u w ▸ hcov huw.symm hwC (hst ▸ hu)))
        else .inr (.inl (he₁ huw (hs₁ ▸ Finset.mem_sdiff.2 ⟨hst ▸ hu, huC⟩)
          (hs₁ ▸ Finset.mem_sdiff.2 ⟨hst ▸ hw, hwC⟩)))
  refine ⟨hGood, fun W hWU hWcard => ?_⟩
  obtain ⟨B, hWB, hG⟩ : ∃ B, W ⊆ B ∧ Good U B := by
    by_cases hsmall : U.card ≤ 4 * k + 1
    · exact ⟨U, hWU, Subset.rfl, hsmall, fun _ hv => by simp at hv⟩
    obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq (s := U \ W) (n := 3 * k + 1 - W.card)
      (Nat.sub_le_iff_le_add.2 ((Finset.card_sdiff_add_card_eq_card hWU).symm ▸ by omega))
    have hW'card : (W ∪ T).card = 3 * k + 1 :=
      (Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hTU)).trans (by omega)
    obtain ⟨S, hScard, hSsep⟩ := by simpa [IsInseparable, hW'card] using hno (W ∪ T)
    let B := W ∪ T ∪ (S ∩ U)
    have hBU : B ⊆ U := Finset.union_subset
      (Finset.union_subset hWU (hTU.trans Finset.sdiff_subset)) Finset.inter_subset_right
    have hSU : (S ∩ U).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans hScard
    have hsub : U \ B ⊆ Finset.univ \ S := fun x hx => Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
      fun h => (Finset.mem_sdiff.1 hx).2 (by simp [B, h, (Finset.mem_sdiff.1 hx).1])⟩
    refine ⟨B, Finset.subset_union_left.trans Finset.subset_union_left, hBU,
      (Finset.card_union_le _ _).trans (by omega), fun v hvUB =>
      ⟨hW'card ▸ Finset.card_le_card Finset.subset_union_left,
        (induceComp G (Finset.univ \ S) v ∩ (W ∪ T)) ∪ (S ∩ U),
        Finset.union_subset_union_left Finset.inter_subset_right,
        (Finset.card_union_le _ _).trans <|
          (Nat.add_le_add (hSsep v (Finset.mem_sdiff.1 (hsub hvUB)).2) hSU).trans_eq (by omega),
        fun a ha b hbB hab =>
          if hbS : b ∈ S then Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hbS, hBU hbB⟩) else
            Finset.mem_union_left _ <| Finset.mem_inter.2
              ⟨induceComp_adj (hsub hvUB) (induceComp_mono hsub hvUB ha) (by simp [hbS]) hab,
               (Finset.mem_union.1 hbB).resolve_right fun h => hbS (Finset.mem_inter.1 h).1⟩⟩⟩
  obtain ⟨T_all, hvA, hbA, hsA, hmA, heA⟩ := hGood B hG
  obtain ⟨T', hv', hb', hs', hm', hc'⟩ := exists_niceTree_rebag W T_all hvA
    (Finset.disjoint_left.2 fun _ hx =>
      absurd (hWB (Finset.mem_sdiff.1 hx).1) (hbA ▸ (Finset.mem_sdiff.1 hx).2))
  have hsub : T'.subtreeVerts = U := hs'.trans (by rw [hsA, Finset.union_eq_left.2 hWU])
  exact ⟨T', hv', hb', hsub, hm'.trans (max_le (by omega) hmA),
    fun _ _ h hu hv => hc' _ (heA h (hsA.symm ▸ hsub ▸ hu) (hsA.symm ▸ hsub ▸ hv))⟩

end Inseparable

open scoped Classical in
/-- **Weighted tree centroid**: on any finite tree `T` with nonnegative integer vertex weights `w`,
there exists a centroid vertex `c` such that every branch `hT.treeSide u c` at a neighbor `u` of `c`
has total weight at most half the total weight `∑ x, w x`. -/
theorem exists_weighted_tree_centroid {ι : Type*} [Fintype ι]
    {T : SimpleGraph ι} (hT : T.IsTree) (w : ι → ℕ) :
    ∃ c : ι, ∀ u : ι, T.Adj c u →
      2 * (∑ x ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide u c), w x) ≤ ∑ x : ι, w x := by
  classical
  let Φ (t : ι) : ℕ := ∑ x : ι, w x * (hT.pathTo x t).length
  obtain ⟨c, -, hmin⟩ := Finset.exists_min_image Finset.univ Φ
    (Finset.univ_nonempty_iff.2 hT.connected.nonempty)
  refine ⟨c, fun u hcu => ?_⟩
  have hsum : Φ u + ∑ x ∈ Finset.univ.filter (· ∈ hT.treeSide u c), w x =
      Φ c + ∑ x ∈ Finset.univ.filter (· ∉ hT.treeSide u c), w x := by
    simp only [Φ, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases (hT.adj_iff_parent x).1 hcu with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    · have hlen := hT.length_pathTo_parent x h
      simp only [IsTree.mem_treeSide, ← hlen, Nat.lt_add_one, Nat.not_lt.2 (Nat.le_succ _),
        not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero, mul_add, mul_one]
  have := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ hT.treeSide u c) w
  have := hmin u (Finset.mem_univ u)
  omega

end SimpleGraph
