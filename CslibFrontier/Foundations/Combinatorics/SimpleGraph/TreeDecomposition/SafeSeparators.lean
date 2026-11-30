/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Safe Separators of Size 0, 1, and 2 for Treewidth

A vertex separator `S` of a finite simple graph `G` is *safe for treewidth* if the **maximum**
treewidth of the completed pieces `G[S ∪ C] + clique(S)` over all connected components `C` of
`G \ S` equals `G.treewidth` (Bodlaender and Koster, *Safe Separators for Treewidth*, Technical
Report UU-CS-2003-027, §2 Definition 4 and Lemma 5).

## Scope and Provenance

* `IsSafeForTreewidth` follows Bodlaender–Koster UU-CS-2003-027, §2 Definition 4.
* `treewidth_le_sup_inducedPlusClique` formalizes the clique-separator gluing upper bound
  (UU-CS-2003-027, §2 Lemma 5).
* `isSafeForTreewidth_of_card_le_one` proves every separator of size `0` or `1` is safe.
* `isSafeForTreewidth_of_card_eq_two` proves every inclusion-minimal 2-separator
  (`∀ x ∈ S, ¬ IsGraphSeparator G {x}`, which for a 2-separator also excludes `∅`) is safe for
  treewidth (Bodlaender–Koster UU-CS-2003-027, §3 Corollary 14), via the helper
  `exists_path_across_component`.

## Main definitions

* `IsGraphSeparator`: `S` disconnects `G` (its complement is nonempty and disconnected).
* `inducedPlusClique`: the induced subgraph on `S ∪ V'` with a clique added on `S`.
* `IsSafeForTreewidth`: the supremum over components `C` of `G \ S` of
  `(inducedPlusClique G S C).treewidth` equals `G.treewidth`.

## Main results

* `treewidth_le_sup_inducedPlusClique`: gluing clique-separator tree decompositions bounds
  `G.treewidth` by the maximum treewidth of `inducedPlusClique G S C` over components `C`.
* `isSafeForTreewidth_of_card_le_one`: every separator of size `0` or `1` is safe for treewidth.
* `isSafeForTreewidth_of_card_eq_two`: every inclusion-minimal separator of size `2` is safe for
  treewidth.
-/
public section

namespace Cslib.SimpleGraph.TreeDecomposition

open _root_.SimpleGraph

section Definitions

variable {V : Type*}

/-- A vertex subset `S` is a **separator** of `G` if `G \ S` is nonempty and not connected. -/
@[expose] def IsGraphSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  (Sᶜ : Set V).Nonempty ∧ ¬ (G.induce Sᶜ).Connected

/-- The graph `G[S ∪ V'] + clique(S)` on vertex subtype `S ∪ V'`: edges of `G` inside `S ∪ V'`
together with all pairs of distinct vertices in `S`. -/
@[expose] def inducedPlusClique (G : SimpleGraph V) (S V' : Set V) : SimpleGraph ↑(S ∪ V') where
  Adj u v := G.Adj u.val v.val ∨ (u.val ∈ S ∧ v.val ∈ S ∧ u.val ≠ v.val)
  symm := ⟨by
    intro u v h
    rcases h with h | ⟨hu, hv, hne⟩
    · exact .inl h.symm
    · exact .inr ⟨hv, hu, hne.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨_, _, hne⟩
    · exact G.loopless.irrefl u.val h
    · exact hne rfl⟩

/-- A separator `S` of a finite graph `G` is **safe for treewidth** if the maximum treewidth
over all connected components `C` of `G \ S` of `G[S ∪ C] + clique(S)` equals `G.treewidth`. -/
@[expose] def IsSafeForTreewidth [Finite V] (G : SimpleGraph V) (S : Set V) : Prop :=
  let _ := Fintype.ofFinite (G.induce Sᶜ).ConnectedComponent
  (Finset.univ : Finset (G.induce Sᶜ).ConnectedComponent).sup
    (fun C => (inducedPlusClique G S (Subtype.val '' C.supp)).treewidth) = G.treewidth

end Definitions

section SafeSeparators

variable {V : Type*} [Finite V]

/-- Gluing clique-separator tree decompositions: if `S` is a separator of `G`, then
`G.treewidth` is at most the maximum treewidth over components `C` of `G \ S` of
`inducedPlusClique G S C`. -/
theorem treewidth_le_sup_inducedPlusClique (G : SimpleGraph V) (S : Finset V)
    (hsep : IsGraphSeparator G (S : Set V)) :
    G.treewidth ≤
      let _ := Fintype.ofFinite (G.induce (S : Set V)ᶜ).ConnectedComponent
      (Finset.univ : Finset (G.induce (S : Set V)ᶜ).ConnectedComponent).sup
        (fun C => (inducedPlusClique G (S : Set V) (Subtype.val '' C.supp)).treewidth) := by
  classical
  have := Fintype.ofFinite V
  let _ := Fintype.ofFinite (G.induce (S : Set V)ᶜ).ConnectedComponent
  dsimp only
  have hSc_ne : ((S : Set V)ᶜ).Nonempty := hsep.1
  have hcomp_ne : Nonempty (G.induce (S : Set V)ᶜ).ConnectedComponent :=
    ⟨(G.induce (S : Set V)ᶜ).connectedComponentMk ⟨hSc_ne.some, hSc_ne.some_mem⟩⟩
  let Comp := (G.induce (S : Set V)ᶜ).ConnectedComponent
  let H (C : Comp) : SimpleGraph ↑((S : Set V) ∪ Subtype.val '' C.supp) :=
    inducedPlusClique G (S : Set V) (Subtype.val '' C.supp)
  have hdecomp : ∀ C : Comp, ∃ (n : ℕ) (D : (H C).TreeDecomposition (Fin n)),
      D.width = (H C).treewidth := fun C => exists_width_eq_treewidth
  let n : Comp → ℕ := fun C => (hdecomp C).choose
  let D : ∀ C : Comp, (H C).TreeDecomposition (Fin (n C)) :=
    fun C => (hdecomp C).choose_spec.choose
  have hDw : ∀ C : Comp, (D C).width = (H C).treewidth :=
    fun C => (hdecomp C).choose_spec.choose_spec
  have hS_clique : ∀ C : Comp,
      (H C).IsClique ((Finset.univ.filter fun u : ↑((S : Set V) ∪ Subtype.val '' C.supp) =>
        u.val ∈ S : Finset _) : Set _) := by
    intro C u hu v hv huv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    exact .inr ⟨hu, hv, fun h => huv (Subtype.ext h)⟩
  have hroot_ex : ∀ C : Comp, ∃ r : Fin (n C),
      (Finset.univ.filter fun u : ↑((S : Set V) ∪ Subtype.val '' C.supp) => u.val ∈ S) ⊆
        (D C).bag r := fun C => (D C).exists_subset_bag_of_isClique (hS_clique C)
  let root : ∀ C : Comp, Fin (n C) := fun C => (hroot_ex C).choose
  have hroot : ∀ C : Comp,
      (Finset.univ.filter fun u : ↑((S : Set V) ∪ Subtype.val '' C.supp) => u.val ∈ S) ⊆
        (D C).bag (root C) := fun C => (hroot_ex C).choose_spec
  let Idx := Unit ⊕ (Σ C : Comp, Fin (n C))
  let T : SimpleGraph Idx :=
    { Adj
        | .inl (), .inr ⟨C, t⟩ => t = root C
        | .inr ⟨C, t⟩, .inl () => t = root C
        | .inr ⟨C₁, t₁⟩, .inr ⟨C₂, t₂⟩ => ∃ h : C₁ = C₂, (D C₂).tree.Adj (h ▸ t₁) t₂
        | .inl (), .inl () => False
      symm := ⟨by
        rintro (⟨⟩ | ⟨C₁, t₁⟩) (⟨⟩ | ⟨C₂, t₂⟩) h
        · exact h
        · exact h
        · exact h
        · rcases h with ⟨rfl, hadj⟩
          exact ⟨rfl, hadj.symm⟩⟩
      loopless := ⟨fun x h => by
        rcases x with ⟨⟩ | ⟨C, t⟩
        · exact h
        · rcases h with ⟨hC, hadj⟩
          have hC' : hC = rfl := rfl
          rw [hC'] at hadj
          exact (D C).tree.loopless.irrefl t hadj⟩ }
  have hT_conn : T.Connected := by
    refine { preconnected := fun x y => ?_, nonempty := ⟨.inl ()⟩ }
    have hto : ∀ z : Idx, T.Reachable z (.inl ()) := by
      rintro (⟨⟩ | ⟨C, t⟩)
      · exact .refl _
      · obtain ⟨w⟩ := (D C).isTree.connected t (root C)
        let emb : (D C).tree →g T := ⟨fun u => .inr ⟨C, u⟩, fun h => ⟨rfl, h⟩⟩
        have hw : T.Reachable (.inr ⟨C, t⟩) (.inr ⟨C, root C⟩) := (w.map emb).reachable
        have hadj : T.Adj (.inr ⟨C, root C⟩) (.inl ()) := rfl
        exact hw.trans hadj.reachable
    exact (hto x).trans (hto y).symm
  have hT_tree : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hT_conn, ?_⟩
    let EdgeSrc := Comp ⊕ (Σ C : Comp, (D C).tree.edgeSet)
    let fE : EdgeSrc → T.edgeSet := fun x => match x with
      | .inl C => ⟨s(.inl (), .inr ⟨C, root C⟩), rfl⟩
      | .inr ⟨C, e⟩ => ⟨e.val.map fun t => .inr ⟨C, t⟩, by
          obtain ⟨a, b, hab⟩ : ∃ a b, e.val = s(a, b) :=
            Sym2.ind (f := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) e.val
          rw [hab, Sym2.map_mk]
          exact T.mem_edgeSet.mpr ⟨rfl, (D C).tree.mem_edgeSet.mp (hab ▸ e.property)⟩⟩
    have hbij : Function.Bijective fE := by
      refine ⟨?_, ?_⟩
      · have hnot_inl : ∀ {x : Idx} {C : Comp} {e : Sym2 (Fin (n C))},
            s((Sum.inl () : Idx), x) ≠ Sym2.map (fun t => (Sum.inr ⟨C, t⟩ : Idx)) e := by
          intro x C e heq
          rcases Sym2.mem_map.mp (heq ▸ Sym2.mem_mk_left _ _) with ⟨_, _, habs⟩
          cases habs
        rintro (C₁ | ⟨C₁, e₁⟩) (C₂ | ⟨C₂, e₂⟩) h
        · have h1 := congrArg Subtype.val h
          dsimp only [fE] at h1
          rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨_, h2⟩ | ⟨h1', _⟩
          · exact congrArg Sum.inl (congrArg Sigma.fst (Sum.inr.inj h2))
          · cases h1'
        · exact (hnot_inl (congrArg Subtype.val h)).elim
        · exact (hnot_inl (congrArg Subtype.val h).symm).elim
        · have h1 := congrArg Subtype.val h
          dsimp only [fE] at h1
          obtain ⟨a₁, b₁, h₁⟩ : ∃ a b, e₁.val = s(a, b) :=
            Sym2.ind (f := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) e₁.val
          obtain ⟨a₂, b₂, h₂⟩ : ∃ a b, e₂.val = s(a, b) :=
            Sym2.ind (f := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) e₂.val
          rw [h₁, h₂, Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h1
          have hStep : ∀ {u₁ v₁ : Fin (n C₁)} {u₂ v₂ : Fin (n C₂)},
              (Sum.inr ⟨C₁, u₁⟩ : Idx) = Sum.inr ⟨C₂, u₂⟩ →
              (Sum.inr ⟨C₁, v₁⟩ : Idx) = Sum.inr ⟨C₂, v₂⟩ →
              e₁.val = s(u₁, v₁) → e₂.val = s(u₂, v₂) →
              (Sum.inr ⟨C₁, e₁⟩ : EdgeSrc) = Sum.inr ⟨C₂, e₂⟩ := by
            intro u₁ v₁ u₂ v₂ hu hv he₁ he₂
            have heqC : C₁ = C₂ := congrArg Sigma.fst (Sum.inr.inj hu)
            subst heqC
            have hu' : u₁ = u₂ := eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj hu)).2
            have hv' : v₁ = v₂ := eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj hv)).2
            subst hu' hv'
            exact congrArg Sum.inr (congrArg (Sigma.mk C₁) (Subtype.ext (he₁.trans he₂.symm)))
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hStep ha hb h₁ h₂
          · exact hStep ha hb h₁ (h₂.trans Sym2.eq_swap)
      · rintro ⟨e, he⟩
        obtain ⟨x, y, hxy⟩ : ∃ x y, e = s(x, y) :=
          Sym2.ind (f := fun z => ∃ x y, z = s(x, y)) (fun x y => ⟨x, y, rfl⟩) e
        have hadj : T.Adj x y := T.mem_edgeSet.mp (hxy ▸ he)
        rcases x with ⟨⟩ | ⟨C₁, t₁⟩ <;> rcases y with ⟨⟩ | ⟨C₂, t₂⟩
        · exact hadj.elim
        · have ht : t₂ = root C₂ := hadj
          refine ⟨.inl C₂, Subtype.ext ?_⟩
          dsimp only [fE]; rw [hxy, ht]
        · have ht : t₁ = root C₁ := hadj
          refine ⟨.inl C₁, Subtype.ext ?_⟩
          dsimp only [fE]; rw [hxy, ht, Sym2.eq_swap]
        · rcases hadj with ⟨rfl, hadj'⟩
          refine ⟨.inr ⟨C₁, ⟨s(t₁, t₂), (D C₁).tree.mem_edgeSet.mpr hadj'⟩⟩, Subtype.ext ?_⟩
          dsimp only [fE]; rw [Sym2.map_mk, hxy]
    have hcardE : Nat.card T.edgeSet =
        Fintype.card Comp + ∑ C : Comp, (D C).tree.edgeFinset.card := by
      rw [(Nat.card_eq_of_bijective _ hbij).symm, Nat.card_sum, Nat.card_sigma,
        Nat.card_eq_fintype_card]
      congr 1
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (D C).tree.edgeFinset]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun _ => ?_)
      simp
    have hsum_V : Nat.card Idx = 1 + ∑ C : Comp, n C := by
      rw [Nat.card_eq_fintype_card]
      simp [Idx, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    have hcomp_card : ∑ C : Comp, (1 + (D C).tree.edgeFinset.card) = ∑ C : Comp, n C := by
      refine Finset.sum_congr rfl fun C _ => ?_
      have hce := (D C).isTree.card_edgeFinset
      rw [Fintype.card_fin] at hce
      have hpos : 0 < n C := by
        simpa [Fintype.card_fin] using Fintype.card_pos_iff.mpr (D C).isTree.connected.nonempty
      omega
    rw [hcardE, hsum_V, ← hcomp_card, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_univ]
    omega
  let bag : Idx → Finset V
    | .inl () => S
    | .inr ⟨C, t⟩ => ((D C).bag t).image Subtype.val
  have hex_mem : ∀ v : V, ∃ x : Idx, v ∈ bag x := by
    intro v
    by_cases hv : v ∈ S
    · exact ⟨.inl (), hv⟩
    · let C : Comp := (G.induce (S : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩
      have hv_mem : v ∈ (S : Set V) ∪ Subtype.val '' C.supp :=
        .inr ⟨⟨v, hv⟩, by rw [SimpleGraph.ConnectedComponent.mem_supp_iff], rfl⟩
      obtain ⟨t, ht⟩ := (D C).exists_mem_bag ⟨v, hv_mem⟩
      exact ⟨.inr ⟨C, t⟩, Finset.mem_image.mpr ⟨⟨v, hv_mem⟩, ht, rfl⟩⟩
  have hex_adj : ∀ ⦃u v : V⦄, G.Adj u v → ∃ x : Idx, u ∈ bag x ∧ v ∈ bag x := by
    intro u v huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact ⟨.inl (), hu, hv⟩
    · let C : Comp := (G.induce (S : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩
      have hu_mem : u ∈ (S : Set V) ∪ Subtype.val '' C.supp := .inl hu
      have hv_mem : v ∈ (S : Set V) ∪ Subtype.val '' C.supp :=
        .inr ⟨⟨v, hv⟩, by rw [SimpleGraph.ConnectedComponent.mem_supp_iff], rfl⟩
      obtain ⟨t, htu, htv⟩ := (D C).exists_adj_mem_bag (u := ⟨u, hu_mem⟩) (v := ⟨v, hv_mem⟩)
        (.inl huv)
      exact ⟨.inr ⟨C, t⟩, Finset.mem_image.mpr ⟨_, htu, rfl⟩,
        Finset.mem_image.mpr ⟨_, htv, rfl⟩⟩
    · let C : Comp := (G.induce (S : Set V)ᶜ).connectedComponentMk ⟨u, hu⟩
      have hu_mem : u ∈ (S : Set V) ∪ Subtype.val '' C.supp :=
        .inr ⟨⟨u, hu⟩, by rw [SimpleGraph.ConnectedComponent.mem_supp_iff], rfl⟩
      have hv_mem : v ∈ (S : Set V) ∪ Subtype.val '' C.supp := .inl hv
      obtain ⟨t, htu, htv⟩ := (D C).exists_adj_mem_bag (u := ⟨u, hu_mem⟩) (v := ⟨v, hv_mem⟩)
        (.inl huv)
      exact ⟨.inr ⟨C, t⟩, Finset.mem_image.mpr ⟨_, htu, rfl⟩,
        Finset.mem_image.mpr ⟨_, htv, rfl⟩⟩
    · let Cu : Comp := (G.induce (S : Set V)ᶜ).connectedComponentMk ⟨u, hu⟩
      have hCu : (G.induce (S : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩ = Cu :=
        (SimpleGraph.ConnectedComponent.sound (show (G.induce (S : Set V)ᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩
          from huv).reachable).symm
      have hu_mem : u ∈ (S : Set V) ∪ Subtype.val '' Cu.supp :=
        .inr ⟨⟨u, hu⟩, by rw [SimpleGraph.ConnectedComponent.mem_supp_iff], rfl⟩
      have hv_mem : v ∈ (S : Set V) ∪ Subtype.val '' Cu.supp :=
        .inr ⟨⟨v, hv⟩, by rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hCu, rfl⟩
      obtain ⟨t, htu, htv⟩ := (D Cu).exists_adj_mem_bag (u := ⟨u, hu_mem⟩) (v := ⟨v, hv_mem⟩)
        (.inl huv)
      exact ⟨.inr ⟨Cu, t⟩, Finset.mem_image.mpr ⟨_, htu, rfl⟩,
        Finset.mem_image.mpr ⟨_, htv, rfl⟩⟩
  have hpreconn : ∀ v : V, (T.induce {x : Idx | v ∈ bag x}).Preconnected := by
    intro v ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    by_cases hv : v ∈ S
    · have hto : ∀ (x : Idx) (hx : v ∈ bag x),
          (T.induce {z | v ∈ bag z}).Reachable ⟨x, hx⟩ ⟨.inl (), hv⟩ := by
        rintro (⟨⟩ | ⟨C, t⟩) hx
        · exact .refl _
        · have hv_mem : v ∈ (S : Set V) ∪ Subtype.val '' C.supp := .inl hv
          have hv_sub : ⟨v, hv_mem⟩ ∈ (D C).bag t := by
            obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hx
            have : w = ⟨v, hv_mem⟩ := Subtype.ext hwv
            rwa [← this]
          have hv_root : ⟨v, hv_mem⟩ ∈ (D C).bag (root C) :=
            hroot C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
          obtain ⟨p⟩ := (D C).preconnected_bag ⟨v, hv_mem⟩ ⟨t, hv_sub⟩ ⟨root C, hv_root⟩
          let emb : (D C).tree.induce {u : Fin (n C) | ⟨v, hv_mem⟩ ∈ (D C).bag u} →g
              T.induce {z : Idx | v ∈ bag z} :=
            ⟨fun u => ⟨.inr ⟨C, u.val⟩, Finset.mem_image.mpr ⟨_, u.property, rfl⟩⟩, fun h =>
              ⟨rfl, h⟩⟩
          have hp_lift : (T.induce {z | v ∈ bag z}).Reachable
              ⟨.inr ⟨C, t⟩, hx⟩
              ⟨.inr ⟨C, root C⟩, Finset.mem_image.mpr ⟨⟨v, hv_mem⟩, hv_root, rfl⟩⟩ :=
            (p.map emb).reachable
          have hadj_top : (T.induce {z | v ∈ bag z}).Adj
              ⟨.inr ⟨C, root C⟩, Finset.mem_image.mpr ⟨⟨v, hv_mem⟩, hv_root, rfl⟩⟩
              ⟨.inl (), hv⟩ := rfl
          exact hp_lift.trans hadj_top.reachable
      exact (hto x₁ hx₁).trans (hto x₂ hx₂).symm
    · let Cv : Comp := (G.induce (S : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩
      have hv_mem : v ∈ (S : Set V) ∪ Subtype.val '' Cv.supp :=
        .inr ⟨⟨v, hv⟩, by rw [SimpleGraph.ConnectedComponent.mem_supp_iff], rfl⟩
      have honly : ∀ (x : Idx), v ∈ bag x → ∃ t, x = .inr ⟨Cv, t⟩ ∧ ⟨v, hv_mem⟩ ∈ (D Cv).bag t := by
        rintro (⟨⟩ | ⟨C, t⟩) hx
        · exact absurd hx hv
        · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hx
          rcases w.property with hS | ⟨⟨u, hu⟩, huC, huv⟩
          · exact absurd (hwv ▸ hS) hv
          · have hCv : C = Cv := by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at huC
              have : u = v := huv.trans hwv
              subst this
              exact huC.symm
            subst hCv
            have : w = ⟨v, hv_mem⟩ := Subtype.ext hwv
            exact ⟨t, rfl, this ▸ hw⟩
      obtain ⟨t₁, rfl, ht₁⟩ := honly x₁ hx₁
      obtain ⟨t₂, rfl, ht₂⟩ := honly x₂ hx₂
      obtain ⟨p⟩ := (D Cv).preconnected_bag ⟨v, hv_mem⟩ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      let emb : (D Cv).tree.induce {u : Fin (n Cv) | ⟨v, hv_mem⟩ ∈ (D Cv).bag u} →g
          T.induce {z : Idx | v ∈ bag z} :=
        ⟨fun u => ⟨.inr ⟨Cv, u.val⟩, Finset.mem_image.mpr ⟨_, u.property, rfl⟩⟩, fun h => ⟨rfl, h⟩⟩
      exact (p.map emb).reachable
  let TD : G.TreeDecomposition Idx :=
    { tree := T
      isTree := hT_tree
      bag := bag
      exists_mem_bag := hex_mem
      exists_adj_mem_bag := hex_adj
      preconnected_bag := hpreconn }
  have hTD_le : TD.width ≤
      (Finset.univ : Finset Comp).sup (fun C => (H C).treewidth) := by
    rw [TreeDecomposition.width_le_iff]
    rintro (⟨⟩ | ⟨C, t⟩)
    · obtain ⟨C₀⟩ := hcomp_ne
      have hS_le : S.card ≤ ((D C₀).bag (root C₀)).card := by
        have hfin : (Finset.univ.filter fun u : ↑((S : Set V) ∪ Subtype.val '' C₀.supp) =>
            u.val ∈ S).card = S.card := by
          refine Finset.card_nbij Subtype.val ?_ Subtype.val_injective.injOn ?_
          · intro u hu; exact (Finset.mem_filter.mp hu).2
          · intro u hu; exact ⟨⟨u, .inl hu⟩, by simp [Finset.mem_coe.mp hu], rfl⟩
        rw [← hfin]
        exact Finset.card_le_card (hroot C₀)
      have hc1 := (D C₀).card_bag_le (root C₀)
      rw [hDw C₀] at hc1
      have hsup : (H C₀).treewidth ≤ (Finset.univ : Finset Comp).sup (fun C => (H C).treewidth) :=
        Finset.le_sup (f := fun C => (H C).treewidth) (Finset.mem_univ C₀)
      exact hS_le.trans (hc1.trans (by omega))
    · have hc1 := (Finset.card_image_le (f := Subtype.val) (s := (D C).bag t)).trans
        ((D C).card_bag_le t)
      rw [hDw C] at hc1
      have hsup : (H C).treewidth ≤ (Finset.univ : Finset Comp).sup (fun C => (H C).treewidth) :=
        Finset.le_sup (f := fun C => (H C).treewidth) (Finset.mem_univ C)
      exact hc1.trans (by omega)
  exact (G.treewidth_le_width TD).trans hTD_le

/-- Every separator of size `0` or `1` is safe for treewidth. -/
theorem isSafeForTreewidth_of_card_le_one (G : SimpleGraph V) (S : Finset V)
    (hcard : S.card ≤ 1) (hsep : IsGraphSeparator G (S : Set V)) :
    IsSafeForTreewidth G (S : Set V) := by
  classical
  have := Fintype.ofFinite (G.induce (S : Set V)ᶜ).ConnectedComponent
  have hle : ∀ C : (G.induce (S : Set V)ᶜ).ConnectedComponent,
      (inducedPlusClique G (S : Set V) (Subtype.val '' C.supp)).treewidth ≤ G.treewidth := by
    intro C
    let hom : inducedPlusClique G (S : Set V) (Subtype.val '' C.supp) →g G :=
      { toFun := Subtype.val
        map_rel' := fun {u v} huv => by
          rcases huv with h | ⟨hu, hv, hne⟩
          · exact h
          · exfalso
            have h1 : S.card ≤ 1 := hcard
            rw [Finset.card_le_one] at h1
            exact hne (h1 u.val hu v.val hv) }
    exact SimpleGraph.treewidth_le_of_hom hom Subtype.val_injective
  exact le_antisymm (Finset.sup_le fun C _ => hle C) (treewidth_le_sup_inducedPlusClique G S hsep)

private theorem mem_supp_of_mem_support_walk {W : Type*} {H : SimpleGraph W}
    {C : H.ConnectedComponent} {u v z : W}
    (w : H.Walk u v) (hu : H.connectedComponentMk u = C) (hz : z ∈ w.support) : z ∈ C.supp := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hu]
  exact SimpleGraph.ConnectedComponent.sound
    (SimpleGraph.Walk.reachable_of_mem_support w.start_mem_support hz).symm

omit [Finite V] in
/-- Given distinct vertices `a, b` with `S = {a, b}` such that neither `{a}` nor `{b}` is a
separator of `G`, and any connected component `C` of `G \ S`, there exists a path in `G` from `a`
to `b` whose internal vertices all lie in `C`. -/
theorem exists_path_across_component [DecidableEq V] (G : SimpleGraph V) (S : Finset V) {a b : V}
    (hab : a ≠ b) (hS : S = {a, b}) (C : (G.induce (S : Set V)ᶜ).ConnectedComponent)
    (hno_a : ¬ IsGraphSeparator G {a}) (hno_b : ¬ IsGraphSeparator G {b}) :
    ∃ p : G.Walk a b, p.IsPath ∧
      ∀ x ∈ p.support, x ≠ a → x ≠ b → x ∈ Subtype.val '' C.supp := by
  classical
  have hex_adj : ∀ s : V, s ∈ S → ∃ z ∈ C.supp, G.Adj s z.val := by
    intro s hs
    by_contra hnone
    push Not at hnone
    let other := if s = a then b else a
    have hother_in : other ∈ S := by
      dsimp only [other]; split_ifs <;> simp [hS]
    have hne_so : s ≠ other := by
      dsimp only [other]; split_ifs with hsa
      · rw [hsa]; exact hab
      · exact hsa
    have hs_not_other : s ∈ ({other} : Set V)ᶜ := hne_so
    obtain ⟨z₀, hz₀⟩ := C.nonempty_supp
    have hz₀_not_other : z₀.val ∈ ({other} : Set V)ᶜ := fun h => by
      rw [Set.mem_singleton_iff] at h
      exact z₀.property (h ▸ hother_in)
    have hno_sep : ¬ IsGraphSeparator G {other} := by
      dsimp only [other]; split_ifs <;> assumption
    rw [IsGraphSeparator, not_and, not_not] at hno_sep
    have hconn := hno_sep ⟨s, hs_not_other⟩
    obtain ⟨w⟩ := hconn ⟨z₀.val, hz₀_not_other⟩ ⟨s, hs_not_other⟩
    let w' : G.Walk z₀.val s := w.map (SimpleGraph.Embedding.induce ({other} : Set V)ᶜ).toHom
    have hw_not_other : ∀ x ∈ w'.support, x ≠ other := fun x hx =>
      w.mem_of_mem_support_map_induce hx
    have hnot_C : s ∉ Subtype.val '' C.supp := by
      rintro ⟨y, _, hy⟩
      exact y.property (hy ▸ hs)
    have hex_edge : ∃ x y, G.Adj x y ∧ x ∈ Subtype.val '' C.supp ∧
        y ∉ Subtype.val '' C.supp ∧ y ≠ other := by
      have hwalk : ∀ {u v : V} (p : G.Walk u v), u ∈ Subtype.val '' C.supp →
          v ∉ Subtype.val '' C.supp → (∀ z ∈ p.support, z ≠ other) →
          ∃ x y, G.Adj x y ∧ x ∈ Subtype.val '' C.supp ∧ y ∉ Subtype.val '' C.supp ∧ y ≠ other := by
        intro u v p hu hv hp_o
        induction p with
        | nil => exact absurd hu hv
        | @cons u m v hum rest ih =>
          by_cases hm : m ∈ Subtype.val '' C.supp
          · exact ih hm hv fun z hz => hp_o z (List.mem_cons_of_mem _ hz)
          · exact ⟨u, m, hum, hu, hm, hp_o m (by simp)⟩
      exact hwalk w' ⟨z₀, hz₀, rfl⟩ hnot_C hw_not_other
    obtain ⟨x, y, hxy, ⟨⟨zx, hzxC, rfl⟩, hyC, hy_not_other⟩⟩ := hex_edge
    by_cases hyS : y ∈ S
    · have hy_eq : y = s := by
        have hys' : y = a ∨ y = b := by simpa [hS] using hyS
        have hss' : s = a ∨ s = b := by simpa [hS] using hs
        dsimp only [other] at hy_not_other
        split_ifs at hy_not_other with hsa
        · exact hys'.resolve_right hy_not_other |>.trans hsa.symm
        · have hsb : s = b := hss'.resolve_left hsa
          exact hys'.resolve_left hy_not_other |>.trans hsb.symm
      exact hnone zx hzxC (hy_eq ▸ hxy.symm)
    · have hadj' : (G.induce (S : Set V)ᶜ).Adj zx ⟨y, hyS⟩ := hxy
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hzxC
      have hcomp_eq : (G.induce (S : Set V)ᶜ).connectedComponentMk ⟨y, hyS⟩ = C :=
        (SimpleGraph.ConnectedComponent.sound hadj'.symm.reachable).trans hzxC
      exact hyC ⟨⟨y, hyS⟩, by rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hcomp_eq, rfl⟩
  obtain ⟨za, hzaC, hadj_a⟩ := hex_adj a (by simp [hS])
  obtain ⟨zb, hzbC, hadj_b⟩ := hex_adj b (by simp [hS])
  have hreach_ab : (G.induce (S : Set V)ᶜ).Reachable za zb := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hzaC hzbC
    exact SimpleGraph.ConnectedComponent.exact (hzaC.trans hzbC.symm)
  obtain ⟨q⟩ := hreach_ab
  let q' : G.Walk za.val zb.val := q.map (SimpleGraph.Embedding.induce (S : Set V)ᶜ).toHom
  let w : G.Walk a b := .cons hadj_a (q'.concat hadj_b.symm)
  refine ⟨w.toPath, w.toPath.isPath, fun x hx hxa hxb => ?_⟩
  have hxw : x ∈ w.support := SimpleGraph.Walk.support_toPath_subset_support w hx
  rcases List.mem_cons.mp hxw with rfl | hx_tail
  · exact absurd rfl hxa
  · rw [SimpleGraph.Walk.support_concat] at hx_tail
    rcases List.mem_append.mp hx_tail with hxq | hxb'
    · have hxq' : x ∈ (q.map (SimpleGraph.Embedding.induce (S : Set V)ᶜ).toHom).support := hxq
      rw [SimpleGraph.Walk.support_map] at hxq'
      obtain ⟨y, hyq, rfl⟩ := List.mem_map.mp hxq'
      have hza_eq : (G.induce (S : Set V)ᶜ).connectedComponentMk za = C := by
        rwa [SimpleGraph.ConnectedComponent.mem_supp_iff] at hzaC
      exact ⟨y, mem_supp_of_mem_support_walk q hza_eq hyq, rfl⟩
    · simp only [List.mem_singleton] at hxb'
      exact absurd hxb' hxb

omit [Finite V] in
private theorem tree_induce_union_walk_preconnected {TIdx : Type*}
    {G : SimpleGraph V} (TD : G.TreeDecomposition TIdx) {u v : V} (w : G.Walk u v) :
    (TD.tree.induce {t : TIdx | ∃ y ∈ w.support, y ∈ TD.bag t}).Preconnected := by
  induction w with
  | @nil u =>
    intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    have ht₁' : u ∈ TD.bag t₁ := by
      simpa only [SimpleGraph.Walk.support_nil, List.mem_singleton, exists_eq_left,
        Set.mem_ofPred_eq] using ht₁
    have ht₂' : u ∈ TD.bag t₂ := by
      simpa only [SimpleGraph.Walk.support_nil, List.mem_singleton, exists_eq_left,
        Set.mem_ofPred_eq] using ht₂
    obtain ⟨p⟩ := TD.preconnected_bag u ⟨t₁, ht₁'⟩ ⟨t₂, ht₂'⟩
    let emb : TD.tree.induce {t : TIdx | u ∈ TD.bag t} →g
        TD.tree.induce
          {t : TIdx | ∃ y ∈ (SimpleGraph.Walk.nil (G := G) (u := u)).support, y ∈ TD.bag t} :=
      ⟨fun z => ⟨z.val, u, by simp, z.property⟩, fun h => h⟩
    exact (p.map emb).reachable
  | @cons u m v hum rest ih =>
    intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    obtain ⟨t₀, hu₀, hm₀⟩ := TD.exists_adj_mem_bag hum
    let P := {t : TIdx | ∃ y ∈ (SimpleGraph.Walk.cons hum rest).support, y ∈ TD.bag t}
    have ht₀ : t₀ ∈ P := ⟨u, by simp, hu₀⟩
    have hto : ∀ (t : TIdx) (ht : t ∈ P),
        (TD.tree.induce P).Reachable ⟨t, ht⟩ ⟨t₀, ht₀⟩ := by
      intro t ⟨y, hy_mem, hy_bag⟩
      rcases List.mem_cons.mp hy_mem with rfl | hy_rest
      · obtain ⟨p⟩ := TD.preconnected_bag y ⟨t, hy_bag⟩ ⟨t₀, hu₀⟩
        let emb : TD.tree.induce {z : TIdx | y ∈ TD.bag z} →g TD.tree.induce P :=
          ⟨fun z => ⟨z.val, y, by simp, z.property⟩, fun h => h⟩
        exact (p.map emb).reachable
      · have hrest_t : t ∈ {z : TIdx | ∃ y ∈ rest.support, y ∈ TD.bag z} := ⟨y, hy_rest, hy_bag⟩
        have hrest_t₀ : t₀ ∈ {z : TIdx | ∃ y ∈ rest.support, y ∈ TD.bag z} :=
          ⟨m, SimpleGraph.Walk.start_mem_support rest, hm₀⟩
        obtain ⟨p⟩ := ih ⟨t, hrest_t⟩ ⟨t₀, hrest_t₀⟩
        let emb : TD.tree.induce {z : TIdx | ∃ w ∈ rest.support, w ∈ TD.bag z} →g
            TD.tree.induce P :=
          ⟨fun z => ⟨z.val, let ⟨w, hw1, hw2⟩ := z.property; ⟨w, List.mem_cons_of_mem _ hw1, hw2⟩⟩,
            fun h => h⟩
        exact (p.map emb).reachable
    exact (hto t₁ ht₁).trans (hto t₂ ht₂).symm

/-- Every inclusion-minimal separator of size `2` (a 2-separator `S` containing no 1-separator) is
safe for treewidth (Bodlaender–Koster UU-CS-2003-027, §3 Corollary 14). -/
theorem isSafeForTreewidth_of_card_eq_two (G : SimpleGraph V) (S : Finset V)
    (hcard : S.card = 2) (hsep : IsGraphSeparator G (S : Set V))
    (hmin : ∀ x ∈ S, ¬ IsGraphSeparator G {x}) :
    IsSafeForTreewidth G (S : Set V) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (G.induce (S : Set V)ᶜ).ConnectedComponent
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have hle : ∀ C : (G.induce (({a, b} : Finset V) : Set V)ᶜ).ConnectedComponent,
      (inducedPlusClique G ({a, b} : Set V) (Subtype.val '' C.supp)).treewidth ≤ G.treewidth := by
    intro C
    have hnot_preconn : ¬ (G.induce (({a, b} : Finset V) : Set V)ᶜ).Preconnected := by
      intro hpre
      exact hsep.2 { preconnected := hpre, nonempty := hsep.1.to_subtype }
    obtain ⟨u₀, v₀, hnot_reach⟩ : ∃ u₀ v₀ : ↑(({a, b} : Finset V) : Set V)ᶜ,
        ¬ (G.induce (({a, b} : Finset V) : Set V)ᶜ).Reachable u₀ v₀ := by
      by_contra h
      push Not at h
      exact hnot_preconn h
    let Cu := (G.induce (({a, b} : Finset V) : Set V)ᶜ).connectedComponentMk u₀
    let Cv := (G.induce (({a, b} : Finset V) : Set V)ᶜ).connectedComponentMk v₀
    have hne_uv : Cu ≠ Cv := fun h => hnot_reach (SimpleGraph.ConnectedComponent.exact h)
    obtain ⟨C₁, hC₁_ne⟩ :
        ∃ C₁ : (G.induce (({a, b} : Finset V) : Set V)ᶜ).ConnectedComponent, C₁ ≠ C := by
      by_cases hCu : Cu = C
      · exact ⟨Cv, fun h => hne_uv (hCu.trans h.symm)⟩
      · exact ⟨Cu, hCu⟩
    obtain ⟨p, hp_path, hp_supp⟩ := exists_path_across_component G {a, b} hab rfl C₁
        (hmin a (by simp)) (hmin b (by simp))
    have hex_split : ∃ (u : V) (hbu : G.Adj b u) (r : G.Walk u a),
        p.reverse = .cons hbu r := by
      have hba : b ≠ a := hab.symm
      cases hq : p.reverse with
      | nil => exact absurd rfl hba
      | cons hbu r => exact ⟨_, hbu, r, rfl⟩
    obtain ⟨u, hbu, r, hq_eq⟩ := hex_split
    have hq_path : (SimpleGraph.Walk.cons hbu r).IsPath := hq_eq ▸ hp_path.reverse
    have hb_not_r : b ∉ r.support := by
      have hnd := hq_path.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hr_sub_p : ∀ x ∈ r.support, x ∈ p.support := by
      intro x hx
      rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hq_eq,
        SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ hx
    have ha_in_r : a ∈ r.support := SimpleGraph.Walk.end_mem_support r
    have hu_in_r : u ∈ r.support := SimpleGraph.Walk.start_mem_support r
    have hr_disj_C : ∀ x ∈ r.support, x ∉ Subtype.val '' C.supp := by
      intro x hx hxC
      have hxp : x ∈ p.support := hr_sub_p x hx
      have hxb : x ≠ b := fun h => hb_not_r (h ▸ hx)
      by_cases hxa : x = a
      · obtain ⟨y, _, hyx⟩ := hxC
        have hy_a : (y : V) = a := hyx.trans hxa
        exact y.property (by simp [hy_a])
      · obtain ⟨y₁, hy₁, hy₁x⟩ := hp_supp x hxp hxa hxb
        obtain ⟨y, hy, hyx⟩ := hxC
        have hy_eq : y₁ = y := Subtype.ext (hy₁x.trans hyx.symm)
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy₁ hy
        exact hC₁_ne (hy₁.symm.trans (hy_eq ▸ hy))
    obtain ⟨m, TD, hTD_w⟩ := exists_width_eq_treewidth (G := G)
    let VC := ↑(({a, b} : Set V) ∪ Subtype.val '' C.supp)
    let φ : V → V := fun x => if x ∈ r.support then a else x
    have hφ_fix : ∀ x : VC, φ x.val = x.val := by
      intro ⟨x, hx⟩
      dsimp only [φ]
      split_ifs with hxr
      · rcases hx with hxS | hxC
        · rcases hxS with rfl | rfl
          · rfl
          · exact absurd hxr hb_not_r
        · exact absurd hxC (hr_disj_C x hxr)
      · rfl
    let bagC : Fin m → Finset VC := fun t =>
      Finset.univ.filter fun x : VC => x.val ∈ (TD.bag t).image φ
    have hcard_le : ∀ t, (bagC t).card ≤ (TD.bag t).card := by
      intro t
      have hinj : (bagC t : Set VC).InjOn Subtype.val := fun _ _ _ _ h => Subtype.ext h
      calc (bagC t).card
          = ((bagC t).image Subtype.val).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((TD.bag t).image φ).card := Finset.card_le_card (by
            intro v hv
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
            exact (Finset.mem_filter.mp hx).2)
        _ ≤ (TD.bag t).card := Finset.card_image_le
    have hmemC : ∀ x : VC, ∃ t : Fin m, x ∈ bagC t := by
      intro x
      obtain ⟨t, ht⟩ := TD.exists_mem_bag x.val
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact Finset.mem_image.mpr ⟨x.val, ht, hφ_fix x⟩
    have hadjC : ∀ ⦃x y : VC⦄,
        (inducedPlusClique G ({a, b} : Set V) (Subtype.val '' C.supp)).Adj x y →
        ∃ t : Fin m, x ∈ bagC t ∧ y ∈ bagC t := by
      intro x y hxy
      rcases hxy with hxyG | ⟨hxS, hyS, _⟩
      · obtain ⟨t, htx, hty⟩ := TD.exists_adj_mem_bag hxyG
        refine ⟨t,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨x.val, htx, hφ_fix x⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨y.val, hty, hφ_fix y⟩⟩⟩
      · obtain ⟨t, htb, htu⟩ := TD.exists_adj_mem_bag hbu
        have ha_im : a ∈ (TD.bag t).image φ :=
          Finset.mem_image.mpr ⟨u, htu, by simp [φ, hu_in_r]⟩
        have hb_im : b ∈ (TD.bag t).image φ :=
          Finset.mem_image.mpr ⟨b, htb, by simp [φ, hb_not_r]⟩
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · rcases hxS with hx_eq | hx_eq <;> rw [hx_eq] <;> assumption
        · rcases hyS with hy_eq | hy_eq <;> rw [hy_eq] <;> assumption
    have hpreC : ∀ x : VC,
        (TD.tree.induce {t : Fin m | x ∈ bagC t}).Preconnected := by
      intro x
      by_cases hxa : x.val = a
      · have hset : {t : Fin m | x ∈ bagC t} = {t : Fin m | ∃ y ∈ r.support, y ∈ TD.bag t} := by
          ext t
          simp only [bagC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Set.mem_ofPred_eq, hxa]
          constructor
          · rintro ⟨y, hy, hφy⟩
            dsimp only [φ] at hφy
            split_ifs at hφy with hyr
            · exact ⟨y, hyr, hy⟩
            · exact ⟨a, ha_in_r, hφy ▸ hy⟩
          · rintro ⟨y, hyr, hy⟩
            exact ⟨y, hy, by simp [φ, hyr]⟩
        rw [hset]
        exact tree_induce_union_walk_preconnected TD r
      · have hset : {t : Fin m | x ∈ bagC t} = {t : Fin m | x.val ∈ TD.bag t} := by
          ext t
          simp only [bagC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Set.mem_ofPred_eq]
          constructor
          · rintro ⟨y, hy, hφy⟩
            dsimp only [φ] at hφy
            split_ifs at hφy with hyr
            · exact absurd hφy.symm hxa
            · exact hφy ▸ hy
          · intro hx
            exact ⟨x.val, hx, hφ_fix x⟩
        rw [hset]
        exact TD.preconnected_bag x.val
    let TDC : (inducedPlusClique G ({a, b} : Set V) (Subtype.val '' C.supp)).TreeDecomposition
        (Fin m) :=
      { tree := TD.tree
        isTree := TD.isTree
        bag := bagC
        exists_mem_bag := hmemC
        exists_adj_mem_bag := hadjC
        preconnected_bag := hpreC }
    have hTDC_le : TDC.width ≤ TD.width := by
      rw [TreeDecomposition.width_le_iff]
      intro t
      dsimp only [TDC]
      have h1 := hcard_le t
      have h2 := TD.card_bag_le t
      omega
    exact ((inducedPlusClique G _ _).treewidth_le_width TDC).trans (hTDC_le.trans hTD_w.le)
  have hle' : ∀ C : (G.induce (({a, b} : Finset V) : Set V)ᶜ).ConnectedComponent,
      (inducedPlusClique G (({a, b} : Finset V) : Set V) (Subtype.val '' C.supp)).treewidth ≤
        G.treewidth := fun C => by
    let iso : inducedPlusClique G (({a, b} : Finset V) : Set V) (Subtype.val '' C.supp) ≃g
        inducedPlusClique G ({a, b} : Set V) (Subtype.val '' C.supp) :=
      { toEquiv := Equiv.subtypeEquivRight fun x => by simp
        map_rel_iff' := by intro x y; simp [inducedPlusClique] }
    exact iso.treewidth_eq ▸ hle C
  exact le_antisymm (Finset.sup_le fun C _ => hle' C)
    (treewidth_le_sup_inducedPlusClique G ({a, b} : Finset V) hsep)

end SafeSeparators

end Cslib.SimpleGraph.TreeDecomposition
