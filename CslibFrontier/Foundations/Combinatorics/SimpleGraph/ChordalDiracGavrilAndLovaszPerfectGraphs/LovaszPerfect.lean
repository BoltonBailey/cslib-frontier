/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Comparability
public import CslibFrontier.Init

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepNum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Lovász's Replication Lemma and Perfect Graph Theorem

Zero-`Real`, zero-`Complex` formalization of L. Lovász's (1972) Replication Lemma
(`lovasz_replication_isPerfect`), product-inequality characterization `|S| ≤ ω(G[S]) α(G[S])`
(`lovasz_isPerfect_iff_card_le`, via G. S. Gasparian's 1996 pure-`ℚ` invertible `J - I`
incidence proof), and Perfect Graph Theorem `IsPerfect G ↔ IsPerfect Gᶜ`
(`lovasz_perfect_graph_theorem`).

## Main definitions

* `Cslib.Combinatorics.ChordalAndPerfectGraphs.replicateVertexGraph`

## Main results

* `Cslib.Combinatorics.ChordalAndPerfectGraphs.lovasz_replication_isPerfect`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.lovasz_isPerfect_iff_card_le`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.lovasz_perfect_graph_theorem`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.ChordalAndPerfectGraphs

open Cslib.ForMathlib.SimpleGraph
  (IsPerfect card_le_indepNum_mul_of_colorable induce_compl isPerfect_iff_forall_colorable)

universe u

private theorem colorable_succ_of_indep_compl {V : Type*} {G : SimpleGraph V}
    {I : Finset V} {k : ℕ} (hI : G.IsIndepSet (I : Set V))
    (hcol : (G.induce (I : Set V)ᶜ).Colorable k) : G.Colorable (k + 1) := by
  classical
  obtain ⟨c⟩ := hcol
  refine ⟨SimpleGraph.Coloring.mk (fun x =>
    if hx : x ∈ I then Fin.last k else (c ⟨x, hx⟩).castSucc) fun {x y} hadj heq => ?_⟩
  by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> simp only [hx, hy, ↓reduceDIte] at heq
  · exact hI hx hy (G.ne_of_adj hadj) hadj
  · exact Fin.castSucc_ne_last _ heq.symm
  · exact Fin.castSucc_ne_last _ heq
  · exact c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hadj (Fin.castSucc_injective k heq)

private theorem induce_induce_invariants {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (T : Finset (S : Set V)) :
    ((G.induce (S : Set V)).induce (T : Set (S : Set V))).cliqueNum =
      (G.induce ((T.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).cliqueNum ∧
    ((G.induce (S : Set V)).induce (T : Set (S : Set V))).indepNum =
      (G.induce ((T.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).indepNum := by
  let e : (G.induce (S : Set V)).induce (T : Set (S : Set V)) ≃g
      G.induce ((T.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) :=
    { toEquiv := Equiv.ofBijective
        (fun x => ⟨x.val.val, Finset.mem_map.2 ⟨x.val, x.prop, rfl⟩⟩)
        ⟨fun ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ h => by
           have : a = b := congrArg Subtype.val h
           subst this
           rfl,
         fun ⟨_, hy⟩ => by
           obtain ⟨a, haT, ha⟩ := Finset.mem_map.1 hy
           exact ⟨⟨a, haT⟩, Subtype.ext ha⟩⟩
      map_rel_iff' := Iff.rfl }
  exact ⟨e.cliqueNum_eq, e.indepNum_eq⟩

/-- L. Lovász's (1972) vertex replication of `v₀` in `G`, adjoining twin `none` adjacent to
`some v₀` and all neighbors `some u` of `v₀`. -/
@[expose] def replicateVertexGraph {V : Type u} (G : SimpleGraph V) (v₀ : V) :
    SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | some a, none => a = v₀ ∨ G.Adj a v₀
    | none, some b => b = v₀ ∨ G.Adj v₀ b
    | none, none => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h
    · exact h.imp id (fun hadj => hadj.symm)
    · exact h.imp id (fun hadj => hadj.symm)
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x
    · exact h
    · exact G.loopless.irrefl _ h⟩

/-- Computable adjacency decidability for `replicateVertexGraph G v₀`. -/
instance instDecidableRelReplicateVertexGraphAdj {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    DecidableRel (replicateVertexGraph G v₀).Adj :=
  fun x y => match x, y with
    | some a, some b => inferInstanceAs (Decidable (G.Adj a b))
    | some a, none => inferInstanceAs (Decidable (a = v₀ ∨ G.Adj a v₀))
    | none, some b => inferInstanceAs (Decidable (b = v₀ ∨ G.Adj v₀ b))
    | none, none => inferInstanceAs (Decidable False)

/-- **L. Lovász's (1972) Replication Lemma.** Replicating any vertex of a perfect graph preserves
perfection (`Cslib.ForMathlib.SimpleGraph.IsPerfect`). -/
theorem lovasz_replication_isPerfect {V : Type u} {G : SimpleGraph V}
    (hG : IsPerfect G) (v₀ : V) : IsPerfect (replicateVertexGraph G v₀) := by
  classical
  let G' := replicateVertexGraph G v₀
  rw [isPerfect_iff_forall_colorable]
  intro S
  let H' := G'.induce (S : Set (Option V))
  by_cases hboth : none ∈ S ∧ some v₀ ∈ S
  · obtain ⟨hnone, hv₀⟩ := hboth
    let S₀ : Finset V := S.preimage some (Option.some_injective V).injOn
    let H₀ := G.induce (S₀ : Set V)
    let ω := H₀.cliqueNum
    have hv₀S₀ : v₀ ∈ S₀ := Finset.mem_preimage.2 hv₀
    have hω_pos : 1 ≤ ω :=
      Nat.one_le_iff_ne_zero.2 (@SimpleGraph.cliqueNum_ne_zero_of_finite _ H₀ ⟨⟨v₀, hv₀S₀⟩⟩ _)
    obtain ⟨c₀⟩ := isPerfect_iff_forall_colorable.1 hG S₀
    let incl : H₀ ↪g H' := ⟨⟨fun x => ⟨some x.val, Finset.mem_preimage.1 x.prop⟩,
      fun _ _ h => Subtype.ext (Option.some_injective V (congrArg Subtype.val h))⟩, Iff.rfl⟩
    have hcolor_ext (I₀ : Finset (S₀ : Set V)) {k : ℕ}
        (hI : H'.IsIndepSet ((insert ⟨none, hnone⟩ (I₀.map incl.toEmbedding) : Finset _) : Set _))
        (hc : (H₀.induce (I₀ : Set (S₀ : Set V))ᶜ).Colorable k) : H'.Colorable (k + 1) :=
      colorable_succ_of_indep_compl hI <| hc.of_hom
        { toFun := fun ⟨⟨o, ho⟩, hx⟩ => match o, ho, hx with
            | none, _, hx => (hx (Finset.mem_insert_self _ _)).elim
            | some a, ha, hx => ⟨⟨a, Finset.mem_preimage.2 ha⟩, fun haI =>
                hx (Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨⟨a, _⟩, haI, rfl⟩))⟩
          map_rel' := by
            rintro ⟨⟨_ | a, _⟩, hx⟩ ⟨⟨_ | b, _⟩, hy⟩ hadj
            all_goals first
              | exact (hx (Finset.mem_insert_self _ _)).elim
              | exact (hy (Finset.mem_insert_self _ _)).elim
              | exact hadj }
    by_cases hex : ∃ C : Finset (S₀ : Set V), H₀.IsClique (C : Set (S₀ : Set V)) ∧ C.card = ω ∧
        ⟨v₀, hv₀S₀⟩ ∈ C
    · obtain ⟨C, hC, hcard, hv₀C⟩ := hex
      have hC' : H'.IsClique
          ((insert ⟨none, hnone⟩ (C.map incl.toEmbedding) : Finset _) : Set _) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert, Finset.coe_map]
        refine ⟨fun _ ⟨a, ha, h1⟩ _ ⟨b, hb, h2⟩ hne =>
            h1 ▸ h2 ▸ hC ha hb fun h => hne (h1 ▸ h2 ▸ congrArg incl h),
          fun _ ⟨b, hb, h2⟩ _ => h2 ▸ (eq_or_ne b.val v₀).imp id fun hbv =>
            hC hv₀C hb fun h => hbv (congrArg Subtype.val h).symm⟩
      have hnot : (⟨none, hnone⟩ : (S : Set _)) ∉ C.map incl.toEmbedding := by simp [incl]
      have hω1_le : ω + 1 ≤ H'.cliqueNum := by
        simpa only [Finset.card_insert_of_notMem hnot, Finset.card_map, hcard] using
          hC'.card_le_cliqueNum
      exact (hcolor_ext ∅ (by simp) ⟨c₀.comp (SimpleGraph.Embedding.induce _).toHom⟩).mono hω1_le
    · let col0 : Fin ω := c₀ ⟨v₀, hv₀S₀⟩
      let I₀ : Finset (S₀ : Set V) := (Finset.univ.filter (c₀ · = col0)).erase ⟨v₀, hv₀S₀⟩
      have hω_rem : (H₀.induce (I₀ : Set (S₀ : Set V))ᶜ).cliqueNum ≤ ω - 1 := by
        obtain ⟨C, hC⟩ := (H₀.induce (I₀ : Set (S₀ : Set V))ᶜ).exists_isNClique_cliqueNum
        have hC₀ := (SimpleGraph.isNClique_induce_iff _ C _).1 hC
        by_contra hgt
        have hCeq : (C.map (.subtype _)).card = ω :=
          hC₀.card_eq.trans (le_antisymm (H₀.cliqueNum_induce_le _) (by omega))
        obtain ⟨a, haC₀, hacol⟩ := c₀.surjOn_of_card_le_isClique hC₀.isClique
          (Fintype.card_fin ω ▸ hCeq.ge) (Set.mem_univ col0)
        obtain ⟨a', _, rfl⟩ := Finset.mem_map.1 haC₀
        exact a'.prop (Finset.mem_erase.2 ⟨fun h => hex ⟨_, hC₀.isClique, hCeq, h ▸ haC₀⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hacol⟩⟩)
      have hI : H'.IsIndepSet
          ((insert ⟨none, hnone⟩ (I₀.map incl.toEmbedding) : Finset _) : Set _) := by
        rw [← SimpleGraph.isClique_compl, Finset.coe_insert, SimpleGraph.isClique_insert,
          Finset.coe_map]
        have hI₀ {a} (ha : a ∈ I₀) : a ≠ ⟨v₀, hv₀S₀⟩ ∧ c₀ a = col0 :=
          ⟨(Finset.mem_erase.1 ha).1, (Finset.mem_filter.1 (Finset.mem_erase.1 ha).2).2⟩
        refine ⟨?_, ?_⟩
        · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
          exact ⟨hne, fun hadj => c₀.valid hadj ((hI₀ ha).2.trans (hI₀ hb).2.symm)⟩
        · rintro _ ⟨b, hb, rfl⟩ hne
          exact ⟨hne, fun hadj => hadj.elim (fun h => (hI₀ hb).1 (Subtype.ext h)) fun h =>
            c₀.valid (v := ⟨v₀, hv₀S₀⟩) (w := b) h (hI₀ hb).2.symm⟩
      refine (hcolor_ext I₀ hI (SimpleGraph.chromaticNumber_le_iff_colorable.1 ?_)).mono
        (Nat.le_trans (Nat.sub_add_cancel hω_pos).le incl.cliqueNum_le)
      rw [((hG.induce (S₀ : Set V)).induce (I₀ : Set (S₀ : Set V))ᶜ).chromaticNumber_eq_cliqueNum]
      exact_mod_cast hω_rem
  · let T : Finset V := S.image (Option.elim · v₀ id)
    let e : H' ≃g G.induce (T : Set V) :=
      { toEquiv := Equiv.ofBijective
          (fun x => ⟨Option.elim x.val v₀ id, Finset.mem_image.2 ⟨x.val, x.prop, rfl⟩⟩)
          ⟨by rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ heq
              · rfl
              · exact (hboth ⟨ha, (show v₀ = b from congrArg Subtype.val heq) ▸ hb⟩).elim
              · exact (hboth ⟨hb, (show a = v₀ from congrArg Subtype.val heq) ▸ ha⟩).elim
              · exact Subtype.ext (congrArg some (congrArg Subtype.val heq)),
           fun ⟨_, hy⟩ => (Finset.mem_image.1 hy).elim fun o ⟨ho, h⟩ => ⟨⟨o, ho⟩, Subtype.ext h⟩⟩
        map_rel_iff' := by
          rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩
          · exact iff_of_false (G.loopless.irrefl v₀) id
          · exact (or_iff_right fun h : b = v₀ => hboth ⟨ha, h ▸ hb⟩).symm
          · exact (or_iff_right fun h : a = v₀ => hboth ⟨hb, h ▸ ha⟩).symm
          · exact Iff.rfl }
    rw [SimpleGraph.colorable_congr e, e.cliqueNum_eq]
    exact isPerfect_iff_forall_colorable.1 hG T

/-- **L. Lovász's (1972) Product Inequality Characterization (`iff`, via G. S. Gasparian 1996).**
A graph `G` is perfect iff every finite `S : Finset V` satisfies
`S.card ≤ (G.induce (S : Set V)).cliqueNum * (G.induce (S : Set V)).indepNum`. Proved over `ℚ`
with zero `Real` imports. -/
theorem lovasz_isPerfect_iff_card_le {V : Type u} (G : SimpleGraph V) :
    IsPerfect G ↔
      ∀ S : Finset V,
        S.card ≤ (G.induce (S : Set V)).cliqueNum * (G.induce (S : Set V)).indepNum := by
  classical
  refine ⟨fun hG S => by
      simpa only [Finset.coe_sort_coe, Fintype.card_coe, Nat.mul_comm] using
        card_le_indepNum_mul_of_colorable (isPerfect_iff_forall_colorable.1 hG S),
    fun hbound => isPerfect_iff_forall_colorable.2 fun S => ?_⟩
  have hmain : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n →
      (∀ T : Finset W,
        T.card ≤ (H.induce (T : Set W)).cliqueNum * (H.induce (T : Set W)).indepNum) →
      H.Colorable H.cliqueNum := fun n => by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ H hWcard hHbound
      by_contra hnotcol
      let ω := H.cliqueNum
      let α := H.indepNum
      have : Nonempty W := not_isEmpty_iff.1 fun _ => hnotcol (SimpleGraph.Colorable.of_isEmpty _)
      have hω_pos : 1 ≤ ω := Nat.one_le_iff_ne_zero.2 H.cliqueNum_ne_zero_of_finite
      have hα_pos : 1 ≤ α := SimpleGraph.one_le_indepNum
      have hproper (T : Finset W) (hTlt : T.card < n) :
          (H.induce (T : Set W)).Colorable (H.induce (T : Set W)).cliqueNum :=
        ih T.card hTlt (T : Set W) (H.induce (T : Set W)) (Fintype.card_coe T) fun U => by
          obtain ⟨hω, hα⟩ := induce_induce_invariants H T U
          rw [hω, hα, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
          exact hHbound _
      let eUniv : H.induce ((Finset.univ : Finset W) : Set W) ≃g H :=
        ⟨⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
      have hcrit (I : Finset W) (hI : H.IsIndepSet (I : Set W)) :
          (H.induce (I : Set W)ᶜ).cliqueNum = ω := by
        have hcoe : ((Finset.univ \ I : Finset W) : Set W) = (I : Set W)ᶜ := by
          rw [Finset.coe_sdiff, Finset.coe_univ, Set.compl_eq_univ_sdiff]
        rw [← hcoe]
        by_cases hIne : I.Nonempty
        · have hle : (H.induce ((Finset.univ \ I : Finset W) : Set W)).cliqueNum ≤ ω :=
            H.cliqueNum_induce_le _
          by_contra hne
          have hIc_lt : (Finset.univ \ I).card < n :=
            hWcard ▸ (Finset.card_univ (α := W)) ▸ Finset.card_lt_card
              (Finset.sdiff_ssubset (Finset.subset_univ I) hIne)
          exact hnotcol ((colorable_succ_of_indep_compl hI
            (hcoe ▸ (hproper _ hIc_lt).mono (by omega : _ ≤ ω - 1))).mono (by omega))
        · rw [Finset.not_nonempty_iff_eq_empty.1 hIne, Finset.sdiff_empty]
          exact eUniv.cliqueNum_eq
      obtain ⟨A₀, hA₀⟩ := H.exists_isNIndepSet_indepNum
      let e₀ : Fin α ≃ {x // x ∈ A₀} :=
        (Fintype.equivFinOfCardEq ((Fintype.card_coe A₀).trans hA₀.card_eq)).symm
      let c_er (r : Fin α) := Classical.choice <|
        (hproper _ (by
          simpa only [Finset.card_univ, hWcard] using
            Finset.card_erase_lt_of_mem (Finset.mem_univ (e₀ r).val))).mono
          (H.cliqueNum_induce_le _)
      let c' (r : Fin α) (x : W) : Option (Fin ω) :=
        if hx : x ∈ Finset.univ.erase (e₀ r).val then some (c_er r ⟨x, hx⟩) else none
      let ι := Unit ⊕ (Fin α × Fin ω)
      let B (r : Fin α) (t : Fin ω) : Finset W := Finset.univ.filter (c' r · = some t)
      let A : ι → Finset W := Sum.elim (fun _ => A₀) fun p => B p.1 p.2
      have hA_ind : ∀ i : ι, H.IsIndepSet (A i : Set W) := by
        rintro (⟨⟩ | ⟨r, t⟩)
        · exact hA₀.isIndepSet
        · intro x hx y hy _ hadj
          have hcx := (Finset.mem_filter.1 hx).2
          have hcy := (Finset.mem_filter.1 hy).2
          dsimp only [c'] at hcx hcy
          split_ifs at hcx hcy with hx' hy'
          exact (c_er r).valid (v := ⟨x, hx'⟩) (w := ⟨y, hy'⟩) hadj
            ((Option.some.inj hcx).trans (Option.some.inj hcy).symm)
      have hcover (v : W) : (Finset.univ.filter (v ∈ A ·)).card = α := by
        have hinner (r : Fin α) :
            ∑ t : Fin ω, (if v ∈ B r t then 1 else 0) = if v = (e₀ r).val then 0 else 1 := by
          by_cases hve : v = (e₀ r).val
          · simp [B, c', hve]
          · simp [B, c', hve, eq_comm]
        rw [← Nat.cast_id (Finset.card _), ← Finset.sum_boole, Fintype.sum_sum_type,
          Fintype.sum_unique, Fintype.sum_prod_type]
        change (if v ∈ A₀ then 1 else 0) +
            ∑ r : Fin α, ∑ t : Fin ω, (if v ∈ B r t then 1 else 0) = α
        simp_rw [hinner]
        have hsum_add : ∑ r : Fin α, (if v = (e₀ r).val then 0 else 1) +
            ∑ r : Fin α, (if v = (e₀ r).val then 1 else 0) = α := by
          rw [← Finset.sum_add_distrib]
          simp [ite_add_ite]
        have hhit : ∑ r : Fin α, (if v = (e₀ r).val then 1 else 0) = if v ∈ A₀ then 1 else 0 := by
          by_cases hvA₀ : v ∈ A₀
          · have hcond (r : Fin α) : v = (e₀ r).val ↔ r = e₀.symm ⟨v, hvA₀⟩ :=
              ⟨fun h => (e₀.symm_apply_eq.2 (Subtype.ext h)).symm,
               fun h => h ▸ (congrArg Subtype.val (e₀.apply_symm_apply ⟨v, hvA₀⟩)).symm⟩
            simp [hvA₀, hcond]
          · have hne (r : Fin α) : v ≠ (e₀ r).val := fun h => hvA₀ (h ▸ (e₀ r).prop)
            simp [hvA₀, hne]
        omega
      have hexK : ∀ i : ι, ∃ K : Finset W,
          Disjoint K (A i) ∧ H.IsClique (K : Set W) ∧ K.card = ω := fun i => by
        obtain ⟨K', hK'⟩ := (H.induce (A i : Set W)ᶜ).exists_isNClique_cliqueNum
        have hKm := (SimpleGraph.isNClique_induce_iff _ K' _).1 hK'
        refine ⟨K'.map (.subtype _), Finset.disjoint_left.2 fun _ hv => ?_,
          hKm.isClique, hKm.card_eq.trans (hcrit (A i) (hA_ind i))⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hv
        exact a.prop
      choose K hK_disj hK_clq hK_card using hexK
      have hAK_diag (j : ι) : (A j ∩ K j).card = 0 :=
        Finset.card_eq_zero.2 (Finset.disjoint_iff_inter_eq_empty.1 (hK_disj j).symm)
      have hAK_le1 (i j : ι) : (A i ∩ K j).card ≤ 1 := Finset.inter_comm (A i) (K j) ▸
        SimpleGraph.card_inter_le_one_of_isClique_of_isIndepSet (hK_clq j) (hA_ind i)
      have hcard_ι : Fintype.card ι = α * ω + 1 := by
        simp only [ι, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
          Nat.add_comm]
      have hAK_off (i₀ j : ι) (hij : i₀ ≠ j) : (A i₀ ∩ K j).card = 1 := by
        have hsum_all : ∑ i : ι, (A i ∩ K j).card = ω * α := by
          calc ∑ i : ι, (A i ∩ K j).card
              = ∑ i : ι, ∑ v ∈ K j, (if v ∈ A i then 1 else 0) :=
                Finset.sum_congr rfl fun i _ => by
                  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_boole,
                    Nat.cast_id]
            _ = ∑ v ∈ K j, ∑ i : ι, (if v ∈ A i then 1 else 0) := Finset.sum_comm
            _ = ∑ _ ∈ K j, α := Finset.sum_congr rfl fun v _ => by
                  simpa only [Finset.sum_boole, Nat.cast_id] using hcover v
            _ = ω * α := by rw [Finset.sum_const, smul_eq_mul, hK_card j]
        have hsum_er := Finset.add_sum_erase Finset.univ (fun i => (A i ∩ K j).card)
          (Finset.mem_univ j)
        rw [hAK_diag j, zero_add, hsum_all] at hsum_er
        by_contra hne1
        have hlt := Finset.sum_lt_sum (fun i _ => hAK_le1 i j)
          ⟨i₀, Finset.mem_erase.2 ⟨hij, Finset.mem_univ i₀⟩, lt_of_le_of_ne (hAK_le1 i₀ j) hne1⟩
        rw [hsum_er, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, hcard_ι, smul_eq_mul, mul_one, Nat.mul_comm] at hlt
        omega
      let M : Matrix ι W ℚ := Matrix.of fun i v => if v ∈ A i then 1 else 0
      let N : Matrix ι W ℚ := Matrix.of fun j v => if v ∈ K j then 1 else 0
      let J : Matrix ι ι ℚ := Matrix.of fun _ _ => 1
      have hMN : M * N.transpose = J - 1 := by
        ext i j
        have hprod (v : W) : (if v ∈ A i then (1 : ℚ) else 0) * (if v ∈ K j then 1 else 0) =
            if v ∈ A i ∩ K j then 1 else 0 := by
          by_cases ha : v ∈ A i <;> by_cases hk : v ∈ K j <;> simp [ha, hk, Finset.mem_inter]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.sub_apply,
          Matrix.one_apply, M, N, J, hprod, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        by_cases hij : i = j
        · simp [hij, hAK_diag j]
        · simp [hij, hAK_off i j hij]
      let c : ℚ := ((α * ω : ℕ) : ℚ)
      have hc_ne : c ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos hα_pos hω_pos).ne'
      have hJJ : J * J = (c + 1) • J := by
        ext i j
        simp [Matrix.mul_apply, hcard_ι, J, c]
      let R : Matrix ι ι ℚ := c⁻¹ • J - 1
      have hRJ : R * (J - 1) = 1 := by
        simp only [R, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
          hJJ, add_smul, smul_add, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        abel
      have hdim := LinearMap.finrank_le_finrank_of_injective
        (f := Matrix.mulVecLin N.transpose) fun x y hxy => by
          simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hMN, hRJ,
            Matrix.one_mulVec] using congrArg (Matrix.mulVec (R * M)) hxy
      have hWbound := hHbound Finset.univ
      rw [Module.finrank_pi, Module.finrank_pi, hcard_ι] at hdim
      rw [Finset.card_univ, eUniv.cliqueNum_eq, eUniv.indepNum_eq, Nat.mul_comm] at hWbound
      dsimp only [α, ω] at hdim
      omega
  exact hmain S.card (S : Set V) (G.induce (S : Set V)) (Fintype.card_coe S) fun T => by
    obtain ⟨hω, hα⟩ := induce_induce_invariants G S T
    rw [hω, hα, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    exact hbound _

/-- **L. Lovász's (1972) Perfect Graph Theorem (`0 Real`).** A simple graph is perfect iff its
complement is perfect. -/
theorem lovasz_perfect_graph_theorem {V : Type u} (G : SimpleGraph V) :
    IsPerfect G ↔ IsPerfect Gᶜ := by
  rw [lovasz_isPerfect_iff_card_le G, lovasz_isPerfect_iff_card_le Gᶜ]
  refine forall_congr' fun S => ?_
  rw [induce_compl, SimpleGraph.cliqueNum_compl, SimpleGraph.indepNum_compl, Nat.mul_comm]

end Cslib.Combinatorics.ChordalAndPerfectGraphs
