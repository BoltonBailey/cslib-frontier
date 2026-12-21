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
  split_ifs at heq with hx hy hy
  · exact hI hx hy (G.ne_of_adj hadj) hadj
  · exact Fin.castSucc_ne_last _ heq.symm
  · exact Fin.castSucc_ne_last _ heq
  · exact c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hadj (Fin.castSucc_injective k heq)

private theorem card_le_induce_of_forall {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (h : ∀ T : Finset V,
      T.card ≤ (G.induce (T : Set V)).cliqueNum * (G.induce (T : Set V)).indepNum)
    (T : Finset (S : Set V)) :
    T.card ≤ ((G.induce (S : Set V)).induce (T : Set (S : Set V))).cliqueNum *
      ((G.induce (S : Set V)).induce (T : Set (S : Set V))).indepNum := by
  let e : (G.induce (S : Set V)).induce (T : Set (S : Set V)) ≃g
      G.induce ((T.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) :=
    ⟨Equiv.ofBijective (fun x => ⟨x.val.val, Finset.mem_map.2 ⟨x.val, x.prop, rfl⟩⟩)
      ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
       fun ⟨_, hy⟩ => (Finset.mem_map.1 hy).elim fun a ⟨ha, h⟩ => ⟨⟨a, ha⟩, Subtype.ext h⟩⟩,
     Iff.rfl⟩
  rw [e.cliqueNum_eq, e.indepNum_eq, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  exact h _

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
  suffices ∀ n (W : Type u) [Fintype W] (H : SimpleGraph W), Fintype.card W = n →
      (∀ T : Finset W,
        T.card ≤ (H.induce (T : Set W)).cliqueNum * (H.induce (T : Set W)).indepNum) →
      H.Colorable H.cliqueNum from
    this S.card (S : Set V) (G.induce (S : Set V)) (Fintype.card_coe S)
      (card_le_induce_of_forall hbound)
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro W _ H hWcard hHbound
  by_contra hnotcol
  let ω := H.cliqueNum
  let α := H.indepNum
  have : Nonempty W := not_isEmpty_iff.1 fun _ => hnotcol (SimpleGraph.Colorable.of_isEmpty _)
  have hproper {T : Finset W} (hTlt : T.card < n) :
      (H.induce (T : Set W)).Colorable (H.induce (T : Set W)).cliqueNum :=
    ih T.card hTlt (T : Set W) (H.induce (T : Set W)) (Fintype.card_coe T)
      (card_le_induce_of_forall hHbound)
  let eUniv : H.induce (Set.univ : Set W) ≃g H := ⟨Equiv.Set.univ W, Iff.rfl⟩
  have hcrit (I : Finset W) (hI : H.IsIndepSet (I : Set W)) :
      (H.induce (I : Set W)ᶜ).cliqueNum = ω :=
    I.eq_empty_or_nonempty.elim
      (fun h => h ▸ (Finset.coe_empty (α := W)).symm ▸
        (Set.compl_empty (α := W)).symm ▸ eUniv.cliqueNum_eq)
      fun hne => le_antisymm (H.cliqueNum_induce_le _) (by_contra fun hlt => hnotcol <|
        (colorable_succ_of_indep_compl hI ((Finset.coe_compl I ▸ hproper (hWcard ▸
          Finset.card_compl_add_card I ▸ Nat.lt_add_of_pos_right (Finset.card_pos.2 hne))).mono
            (by omega : _ ≤ ω - 1))).mono (by omega))
  obtain ⟨A₀, hA₀⟩ := H.exists_isNIndepSet_indepNum
  let c_er (r : ↥A₀) := Classical.choice <|
    (hproper (by simpa only [Finset.card_univ, hWcard] using
      Finset.card_erase_lt_of_mem (Finset.mem_univ r.val))).mono (H.cliqueNum_induce_le _)
  let ι := Unit ⊕ (↥A₀ × Fin ω)
  let A : ι → Finset W := Sum.elim (fun _ => A₀) fun ⟨r, t⟩ =>
    Finset.univ.filter fun x => ∃ hx : x ∈ Finset.univ.erase r.val, c_er r ⟨x, hx⟩ = t
  have hA_ind : ∀ i : ι, H.IsIndepSet (A i : Set W)
    | .inl () => hA₀.isIndepSet
    | .inr ⟨r, _⟩ => fun _ hx _ hy _ hadj =>
        (c_er r).valid (v := ⟨_, (Finset.mem_filter.1 hx).2.1⟩)
          (w := ⟨_, (Finset.mem_filter.1 hy).2.1⟩) hadj
          ((Finset.mem_filter.1 hx).2.2.trans (Finset.mem_filter.1 hy).2.2.symm)
  have hcover (v : W) : ∑ l : ι, (if v ∈ A l then 1 else 0) = α := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
      show (if v ∈ A (.inl default) then 1 else 0) = ∑ r : ↥A₀, if v = r.val then 1 else 0 by
        rw [Finset.sum_coe_sort A₀ (fun r => if v = r then 1 else 0), Finset.sum_ite_eq A₀ v]
        by_cases hv : v ∈ A₀ <;> simp [A, hv], ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun r _ => (?_ : _ = 1)).trans (by simp [hA₀.card_eq, α])
    exact if h : v = r.val then by simp [A, h] else by
      simpa [A, h, Finset.card_eq_one, Finset.ext_iff] using
        ⟨(c_er r) ⟨v, Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩⟩, fun _ => eq_comm⟩
  choose K hK_disj hK_clq hK_card using (show ∀ i : ι, ∃ K : Finset W,
      Disjoint K (A i) ∧ H.IsClique (K : Set W) ∧ K.card = ω from fun i =>
    let ⟨K', hK'⟩ := (H.induce (A i : Set W)ᶜ).exists_isNClique_cliqueNum
    let hKm := (SimpleGraph.isNClique_induce_iff _ K' _).1 hK'
    ⟨K'.map (.subtype _), Finset.disjoint_left.2 fun _ hv => (Finset.mem_map.1 hv).elim
      fun a ha => ha.2 ▸ a.prop, hKm.isClique, hKm.card_eq.trans (hcrit (A i) (hA_ind i))⟩)
  have hcard_ι : Fintype.card ι = α * ω + 1 := by simp [ι, hA₀.card_eq, α, Nat.add_comm]
  have hAK (i j : ι) : (A i ∩ K j).card = if i = j then 0 else 1 := by
    refine (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun l => (A l ∩ K j).card) (g := fun l => if l = j then 0 else 1) fun l _ => ?_).1
      ?_ i (Finset.mem_univ _)
    · split_ifs with hlj
      · exact hlj ▸
          (Finset.card_eq_zero.2 (Finset.disjoint_iff_inter_eq_empty.1 (hK_disj j).symm)).le
      · exact Finset.inter_comm (A l) (K j) ▸
          SimpleGraph.card_inter_le_one_of_isClique_of_isIndepSet (hK_clq j) (hA_ind l)
    · simp_rw [Finset.inter_comm (A _), ← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones,
        Finset.sum_filter]
      exact Finset.sum_comm.trans (by
        simp [hcover, hK_card j, Finset.sum_ite, Finset.filter_ne', hcard_ι, Nat.mul_comm])
  have hdim := LinearMap.finrank_le_finrank_of_injective <| (Fintype.linearIndependent_iff (R := ℚ)
    (v := fun (j : ι) (v : W) => if v ∈ K j then (1 : ℚ) else 0)).2 fun z hz0 => by
      have hz (i : ι) : z i = ∑ j : ι, z j := by
        have h0 : ∑ j : ι, (z j - if i = j then z j else 0) = 0 :=
          (Finset.sum_congr rfl (f := fun j => ∑ v ∈ A i, if v ∈ K j then z j else 0) fun j _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              Finset.filter_mem_eq_inter, hAK]
            split_ifs <;> simp).symm.trans <| Finset.sum_comm.trans <|
            Finset.sum_eq_zero fun v _ => by simpa [mul_ite] using congrFun hz0 v
        exact (sub_eq_zero.1 <| by simpa [Finset.sum_sub_distrib] using h0).symm
      have htot := (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hz i).symm
      simp only [Finset.sum_const, Finset.card_univ, hcard_ι, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, add_one_mul] at htot
      exact fun i => (hz i).trans <| (mul_eq_zero.1 (add_eq_right.1 htot)).resolve_left <|
        Nat.cast_ne_zero.2 <| Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.1 SimpleGraph.one_le_indepNum)
          H.cliqueNum_ne_zero_of_finite
  have hWbound := hHbound Finset.univ
  rw [Module.finrank_finsupp_self, Module.finrank_pi, hcard_ι] at hdim
  rw [Finset.card_univ, Finset.coe_univ, eUniv.cliqueNum_eq, eUniv.indepNum_eq,
    Nat.mul_comm] at hWbound
  dsimp only [α, ω] at hdim
  omega

/-- **L. Lovász's (1972) Replication Lemma.** Replicating any vertex of a perfect graph preserves
perfection (`Cslib.ForMathlib.SimpleGraph.IsPerfect`). -/
theorem lovasz_replication_isPerfect {V : Type u} {G : SimpleGraph V}
    (hG : IsPerfect G) (v₀ : V) : IsPerfect (replicateVertexGraph G v₀) := by
  classical
  have hbound := (lovasz_isPerfect_iff_card_le G).1 hG
  refine (lovasz_isPerfect_iff_card_le _).2 fun S => ?_
  let H' := (replicateVertexGraph G v₀).induce (S : Set (Option V))
  by_cases hboth : none ∈ S ∧ some v₀ ∈ S
  · obtain ⟨hnone, hv₀⟩ := hboth
    let S₀ : Finset V := S.preimage some (Option.some_injective V).injOn
    let H₀ := G.induce (S₀ : Set V)
    have hv₀S₀ : v₀ ∈ S₀ := Finset.mem_preimage.2 hv₀
    have : Nonempty (S₀ : Set V) := ⟨⟨v₀, hv₀S₀⟩⟩
    have hScard : S.card = S₀.card + 1 := by
      have hS : S = insert none (S₀.image some) := by
        ext (_ | a) <;> simp [S₀, hnone]
      rw [hS, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective V)]
    let incl : H₀ ↪g H' := ⟨⟨fun x => ⟨some x.val, Finset.mem_preimage.1 x.prop⟩,
      fun _ _ h => Subtype.ext (Option.some_injective V (congrArg Subtype.val h))⟩, Iff.rfl⟩
    by_cases hex : ∃ C : Finset (S₀ : Set V), H₀.IsClique (C : Set (S₀ : Set V)) ∧
        C.card = H₀.cliqueNum ∧ ⟨v₀, hv₀S₀⟩ ∈ C
    · obtain ⟨C, hC, hcard, hv₀C⟩ := hex
      have hC' : H'.IsClique
          ((insert ⟨none, hnone⟩ (C.map incl.toEmbedding) : Finset _) : Set _) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert, Finset.coe_map]
        exact ⟨fun _ ⟨a, ha, h1⟩ _ ⟨b, hb, h2⟩ hne => h1 ▸ h2 ▸ hC ha hb (by grind),
          fun _ ⟨b, hb, h2⟩ _ => h2 ▸ (eq_or_ne b.val v₀).imp id fun hbv => hC hv₀C hb (by grind)⟩
      have hnot : (⟨none, hnone⟩ : (S : Set _)) ∉ C.map incl.toEmbedding := by simp [incl]
      have hω : H₀.cliqueNum + 1 ≤ H'.cliqueNum := by
        simpa only [Finset.card_insert_of_notMem hnot, Finset.card_map, hcard] using
          hC'.card_le_cliqueNum
      have hS₀ := hbound S₀
      have hα1 : 1 ≤ H₀.indepNum := SimpleGraph.one_le_indepNum
      have hα := incl.indepNum_le
      nlinarith
    · obtain ⟨c₀⟩ := isPerfect_iff_forall_colorable.1 hG S₀
      let I : Finset (S₀ : Set V) := Finset.univ.filter (c₀ · = c₀ ⟨v₀, hv₀S₀⟩)
      let I₀ : Finset (S₀ : Set V) := I.erase ⟨v₀, hv₀S₀⟩
      have hIcard : I₀.card + 1 ≤ H₀.indepNum := by
        have hI : H₀.IsIndepSet (I : Set (S₀ : Set V)) := fun _ hx _ hy _ hadj =>
          c₀.valid hadj ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm)
        have hmem : (⟨v₀, hv₀S₀⟩ : (S₀ : Set V)) ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
        exact (Finset.card_erase_add_one hmem).symm ▸ hI.card_le_indepNum
      have hω_rem : (H₀.induce (I₀ᶜ : Finset (S₀ : Set V))).cliqueNum + 1 ≤ H₀.cliqueNum := by
        obtain ⟨C, hC⟩ := (H₀.induce (I₀ᶜ : Finset (S₀ : Set V))).exists_isNClique_cliqueNum
        have hC₀ := (SimpleGraph.isNClique_induce_iff _ C _).1 hC
        by_contra hgt
        have hCeq : (C.map (.subtype _)).card = H₀.cliqueNum :=
          hC₀.card_eq.trans (le_antisymm (H₀.cliqueNum_induce_le _) (by omega))
        obtain ⟨a, haC₀, hacol⟩ := c₀.surjOn_of_card_le_isClique hC₀.isClique
          (Fintype.card_fin _ ▸ hCeq.ge) (Set.mem_univ (c₀ ⟨v₀, hv₀S₀⟩))
        obtain ⟨a', _, rfl⟩ := Finset.mem_map.1 haC₀
        exact (Finset.mem_compl.1 a'.prop) (Finset.mem_erase.2
          ⟨fun h => hex ⟨_, hC₀.isClique, hCeq, h ▸ haC₀⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hacol⟩⟩)
      have hrem := card_le_induce_of_forall hbound I₀ᶜ
      have hsplit : I₀ᶜ.card + I₀.card = S₀.card := by simp [Finset.card_compl_add_card]
      have hα_rem : (H₀.induce (I₀ᶜ : Finset (S₀ : Set V))).indepNum ≤ H₀.indepNum :=
        (SimpleGraph.Embedding.induce _).indepNum_le
      have hω := incl.cliqueNum_le
      have hα := incl.indepNum_le
      nlinarith
  · let e : H' ≃g G.induce ((S.image (Option.elim · v₀ id) : Finset V) : Set V) :=
      ⟨Equiv.ofBijective (fun x => ⟨x.val.elim v₀ id, Finset.mem_image_of_mem _ x.prop⟩)
        ⟨by rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ h <;> grind,
         fun ⟨_, hy⟩ => (Finset.mem_image.1 hy).elim fun o ⟨ho, h⟩ => ⟨⟨o, ho⟩, Subtype.ext h⟩⟩,
       by rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩
          · exact iff_of_false (G.loopless.irrefl v₀) id
          · exact (or_iff_right fun h : b = v₀ => hboth ⟨ha, h ▸ hb⟩).symm
          · exact (or_iff_right fun h : a = v₀ => hboth ⟨hb, h ▸ ha⟩).symm
          · exact Iff.rfl⟩
    have hcard : S.card = (S.image (Option.elim · v₀ id)).card := by
      simpa only [Finset.coe_sort_coe, Fintype.card_coe] using Fintype.card_congr e.toEquiv
    rw [hcard, e.cliqueNum_eq, e.indepNum_eq]
    exact hbound _

/-- **L. Lovász's (1972) Perfect Graph Theorem (`0 Real`).** A simple graph is perfect iff its
complement is perfect. -/
theorem lovasz_perfect_graph_theorem {V : Type u} (G : SimpleGraph V) :
    IsPerfect G ↔ IsPerfect Gᶜ := by
  rw [lovasz_isPerfect_iff_card_le G, lovasz_isPerfect_iff_card_le Gᶜ]
  refine forall_congr' fun S => ?_
  rw [induce_compl, SimpleGraph.cliqueNum_compl, SimpleGraph.indepNum_compl, Nat.mul_comm]

end Cslib.Combinatorics.ChordalAndPerfectGraphs
