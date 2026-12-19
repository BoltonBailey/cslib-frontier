/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Connectivity
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Flows

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring.RingNF

/-!
# Internal Cut-Reduction Engine for Jaeger's Universal `8`-Flow Theorem

Implements the strong-induction reduction from an arbitrary bridgeless finite multigraph to the
`3`-edge-connected case over `Z2Cube = (ZMod 2)^3` via a unified edge-subset / vertex-map graph
surgery lemma (`mapEdgeSub`, `bridgeless_of_edgeSub_map`): self-loop removal, isolated-vertex
removal, `0`-cut splitting, empty-side `2`-cut vertex suppression, and two-sided `2`-cut
contraction-and-gluing via `GL(3, 2)` transitivity. Imported privately by the umbrella module and
never re-exported publicly.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors.Internal

open scoped BigOperators
open Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors

universe u

/-! ### 1. `(ZMod 2)^3` Kirchhoff terms, automorphisms, and edge-subset surgery -/

private theorem z2Cube_add_self : ∀ x : Z2Cube, x + x = 0 := by decide

private theorem z2Cube_neg_eq : ∀ x : Z2Cube, -x = x := by decide

private def z2EdgeTerm {n m : ℕ} (G : FinLoopMultigraph n m) (φ : Fin m → Z2Cube)
    (v : Fin n) (e : Fin m) : Z2Cube :=
  (if G.tail e = v then φ e else 0) + (if G.head e = v then φ e else 0)

private theorem isKirchhoffFlow_z2Cube_iff {n m : ℕ} (G : FinLoopMultigraph n m)
    (φ : Fin m → Z2Cube) :
    IsKirchhoffFlow G φ ↔ ∀ v : Fin n, (∑ e : Fin m, z2EdgeTerm G φ v e) = 0 := by
  rw [isKirchhoffFlow_iff_sum_sub_eq_zero]
  refine forall_congr' fun v => ?_
  have hcongr (e : Fin m) :
      ((if G.tail e = v then φ e else 0) - (if G.head e = v then φ e else 0)) =
        z2EdgeTerm G φ v e := by
    unfold z2EdgeTerm
    rw [sub_eq_add_neg, z2Cube_neg_eq]
  rw [Finset.sum_congr rfl fun e _ => hcongr e]

private theorem z2EdgeTerm_of_ne {n m : ℕ} {G : FinLoopMultigraph n m} {φ : Fin m → Z2Cube}
    {v : Fin n} {e : Fin m} (ht : G.tail e ≠ v) (hh : G.head e ≠ v) :
    z2EdgeTerm G φ v e = 0 := by
  simp only [z2EdgeTerm, ht, hh, ↓reduceIte, add_zero]

private theorem z2EdgeTerm_of_ends_ne {n m : ℕ} {G : FinLoopMultigraph n m} {φ : Fin m → Z2Cube}
    {v a b : Fin n} {e : Fin m}
    (hend : (G.tail e = a ∧ G.head e = b) ∨ (G.tail e = b ∧ G.head e = a)) (hnb : b ≠ v) :
    z2EdgeTerm G φ v e = if a = v then φ e else 0 := by
  unfold z2EdgeTerm
  rcases hend with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · rw [ht, hh]
    simp only [hnb, ↓reduceIte, add_zero]
  · rw [ht, hh]
    simp only [hnb, ↓reduceIte, zero_add]

private theorem z2EdgeTerm_map {n m : ℕ} {G : FinLoopMultigraph n m} (f : Z2Cube →+ Z2Cube)
    (φ : Fin m → Z2Cube) (v : Fin n) (e : Fin m) :
    z2EdgeTerm G (fun x => f (φ x)) v e = f (z2EdgeTerm G φ v e) := by
  unfold z2EdgeTerm
  rw [map_add]
  congr 1
  · by_cases h : G.tail e = v <;> simp only [h, ↓reduceIte, map_zero]
  · by_cases h : G.head e = v <;> simp only [h, ↓reduceIte, map_zero]

private theorem sum_z2EdgeTerm_subEdgeSet_eq_zero {n m : ℕ} (G : FinLoopMultigraph n m)
    (S : Finset (Fin n)) (φ : Fin m → Z2Cube) {v : Fin n} (hvS : v ∉ S) :
    ∑ e ∈ subEdgeSet G S, z2EdgeTerm G φ v e = 0 :=
  Finset.sum_eq_zero fun e he => by
    have hmem := mem_subEdgeSet.mp he
    exact z2EdgeTerm_of_ne (fun h => hvS (h ▸ hmem.left)) (fun h => hvS (h ▸ hmem.right))

private theorem sum_finset_equiv_fin {α β : Type u} [AddCommMonoid β]
    {E : Finset α} (eqE : {e : α // e ∈ E} ≃ Fin E.card) (f : α → β) (g : Fin E.card → β)
    (hfg : ∀ (e : α) (he : e ∈ E), f e = g (eqE ⟨e, he⟩)) :
    ∑ e ∈ E, f e = ∑ i : Fin E.card, g i :=
  Finset.sum_bij (fun e he => eqE ⟨e, he⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val (eqE.injective h))
    (fun i _ => ⟨(eqE.symm i).val, (eqE.symm i).property, eqE.apply_symm_apply i⟩) hfg

private def mapEdgeSub {n m : ℕ} (G : FinLoopMultigraph n m) {E : Finset (Fin m)}
    (eqE : {e : Fin m // e ∈ E} ≃ Fin E.card) (p : Fin n → Fin n) :
    FinLoopMultigraph n E.card where
  tail i := p (G.tail (eqE.symm i).val)
  head i := p (G.head (eqE.symm i).val)

private theorem bridgeless_of_edgeSub_map {n m : ℕ} {G : FinLoopMultigraph n m}
    (hbr : IsBridgelessMulti G) {E : Finset (Fin m)} (eqE : {e : Fin m // e ∈ E} ≃ Fin E.card)
    (p : Fin n → Fin n)
    (hcut : ∀ X : Finset (Fin n), ∃ B : Finset (Fin n),
      (∀ e ∈ E, (p (G.tail e) ∈ X ↔ G.tail e ∈ B) ∧ (p (G.head e) ∈ X ↔ G.head e ∈ B)) ∧
      cutMultiEdgeSet G B ⊆ E) :
    IsBridgelessMulti (mapEdgeSub G eqE p) :=
  (isBridgelessMulti_iff_cut_ne_one _).mpr fun X hX => by
    rcases hcut X with ⟨B, hiff, hsub⟩
    have hEq : cutMultiEdgeCount (mapEdgeSub G eqE p) X = cutMultiEdgeCount G B :=
      Finset.card_bij (fun i _ => (eqE.symm i).val)
        (fun i hi => by
          have hm := hiff _ (eqE.symm i).property
          have hci := mem_cutMultiEdgeSet.mp hi
          simp only [mapEdgeSub, hm.left, hm.right] at hci
          exact mem_cutMultiEdgeSet.mpr hci)
        (fun _ _ _ _ h => eqE.symm.injective (Subtype.ext h))
        (fun e he => by
          have heE := hsub he
          have hm := hiff e heE
          refine ⟨eqE ⟨e, heE⟩, mem_cutMultiEdgeSet.mpr ?_, by simp only [Equiv.symm_apply_apply]⟩
          simp only [mapEdgeSub, Equiv.symm_apply_apply, hm.left, hm.right]
          exact mem_cutMultiEdgeSet.mp he)
    exact (isBridgelessMulti_iff_cut_ne_one G).mp hbr B (hEq ▸ hX)

private theorem sum_z2EdgeTerm_mapEdgeSub {n m : ℕ} {G : FinLoopMultigraph n m}
    {E : Finset (Fin m)} (eqE : {e : Fin m // e ∈ E} ≃ Fin E.card) (p : Fin n → Fin n)
    {φ₁ : Fin E.card → Z2Cube} (hK₁ : IsKirchhoffFlow (mapEdgeSub G eqE p) φ₁)
    {φ : Fin m → Z2Cube} (hφ : ∀ (e : Fin m) (he : e ∈ E), φ e = φ₁ (eqE ⟨e, he⟩)) (v : Fin n) :
    ∑ e ∈ E, ((if p (G.tail e) = v then φ e else 0) + (if p (G.head e) = v then φ e else 0)) = 0 :=
  (sum_finset_equiv_fin eqE _ _ fun e he => by
    simp only [z2EdgeTerm, hφ e he, mapEdgeSub, Equiv.symm_apply_apply]).trans
    ((isKirchhoffFlow_z2Cube_iff (mapEdgeSub G eqE p) φ₁).mp hK₁ v)

private def mulBit (b : ZMod 2) (c : Z2Cube) : Z2Cube :=
  (b * c.fst, b * c.snd.fst, b * c.snd.snd)

private def z2CubeLin (c0 c1 c2 : Z2Cube) : Z2Cube →+ Z2Cube where
  toFun v := mulBit v.fst c0 + mulBit v.snd.fst c1 + mulBit v.snd.snd c2
  map_zero' := by
    simp only [Prod.fst_zero, Prod.snd_zero, mulBit, zero_mul]
    rfl
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.fst_add, Prod.snd_add, mulBit] <;> ring

private def z2CubeToStd : Z2Cube → (Z2Cube →+ Z2Cube)
  | (1, b, c) => z2CubeLin (1, b, c) (0, 1, 0) (0, 0, 1)
  | (0, 1, c) => z2CubeLin (0, 1, c) (1, 0, 0) (0, 0, 1)
  | (0, 0, 1) => z2CubeLin (0, 0, 1) (0, 1, 0) (1, 0, 0)
  | (0, 0, 0) => z2CubeLin (1, 0, 0) (0, 1, 0) (0, 0, 1)

private def z2CubeFromStd (x : Z2Cube) : Z2Cube →+ Z2Cube :=
  if x = (0, 1, 1) then z2CubeLin (0, 1, 0) (1, 0, 1) (0, 0, 1) else z2CubeToStd x

private theorem z2Cube_aut_trans (a b : Z2Cube) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ f : Z2Cube →+ Z2Cube, (∀ x : Z2Cube, x ≠ 0 → f x ≠ 0) ∧ f b = a := by
  have h1 : ∀ a' : Z2Cube, a' ≠ 0 →
      (∀ x : Z2Cube, x ≠ 0 → z2CubeToStd a' x ≠ 0) ∧ z2CubeToStd a' (1, 0, 0) = a' := by decide
  have h2 : ∀ b' : Z2Cube, b' ≠ 0 →
      (∀ x : Z2Cube, x ≠ 0 → z2CubeFromStd b' x ≠ 0) ∧ z2CubeFromStd b' b' = (1, 0, 0) := by decide
  refine ⟨(z2CubeToStd a).comp (z2CubeFromStd b),
    fun x hx => (h1 a ha).left _ ((h2 b hb).left x hx), ?_⟩
  simp only [AddMonoidHom.comp_apply, (h2 b hb).right, (h1 a ha).right]

/-! ### 2. `3`-edge-connected case (from `3` disjoint spanning trees of `2G`) -/

/-- Builds a nowhere-zero `(ZMod 2)^3` flow on `G` from `3` edge-disjoint spanning trees of
`doubleMulti G`. -/
theorem jaeger_eight_flow_of_double_trees {n m : ℕ} (G : FinLoopMultigraph n m)
    (htrees : HasDisjointSpanningTrees (doubleMulti G) 3) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  rcases htrees with ⟨T, hT, hdisj⟩
  let S : Fin 3 → Finset (Fin m) := fun i => (T i).image fun k => ⟨k.val / 2, by omega⟩
  have hS (i : Fin 3) : IsMultiSpanningTree G (S i) := isMultiSpanningTree_image_double G (hT i)
  rcases exists_cotree_zmod2_flow (hS 0) with ⟨φ₀, hK₀, hnz₀⟩
  rcases exists_cotree_zmod2_flow (hS 1) with ⟨φ₁, hK₁, hnz₁⟩
  rcases exists_cotree_zmod2_flow (hS 2) with ⟨φ₂, hK₂, hnz₂⟩
  refine ⟨fun e => (φ₀ e, φ₁ e, φ₂ e),
    isKirchhoffFlow_prod hK₀ (isKirchhoffFlow_prod hK₁ hK₂), fun e h0 => ?_⟩
  have hmem (i : Fin 3) (φ : Fin m → ZMod 2) (hnz : ∀ x, x ∉ S i → φ x = 1) (hφ0 : φ e = 0) :
      ∃ k ∈ T i, k.val / 2 = e.val := by
    have heS : e ∈ S i := by_contra fun h => absurd (hφ0.symm.trans (hnz e h)) (by decide)
    rcases Finset.mem_image.mp heS with ⟨k, hk, hpk⟩
    exact ⟨k, hk, congrArg Fin.val hpk⟩
  rcases hmem 0 φ₀ hnz₀ (congrArg Prod.fst h0) with ⟨k₀, hk₀, hv0⟩
  rcases hmem 1 φ₁ hnz₁ (congrArg (fun p => p.snd.fst) h0) with ⟨k₁, hk₁, hv1⟩
  rcases hmem 2 φ₂ hnz₂ (congrArg (fun p => p.snd.snd) h0) with ⟨k₂, hk₂, hv2⟩
  have hne01 : k₀.val ≠ k₁.val := Fin.val_ne_of_ne fun h =>
    Finset.disjoint_left.mp (hdisj 0 1 (by decide)) hk₀ (h ▸ hk₁)
  have hne02 : k₀.val ≠ k₂.val := Fin.val_ne_of_ne fun h =>
    Finset.disjoint_left.mp (hdisj 0 2 (by decide)) hk₀ (h ▸ hk₂)
  have hne12 : k₁.val ≠ k₂.val := Fin.val_ne_of_ne fun h =>
    Finset.disjoint_left.mp (hdisj 1 2 (by decide)) hk₁ (h ▸ hk₂)
  omega

/-! ### 3. Elementary reductions: self-loop, isolated vertex, and `0`-cut -/

private theorem cut_subset_pair_mem_other {n m : ℕ} {G : FinLoopMultigraph n m}
    (hbr : IsBridgelessMulti G) {S : Finset (Fin n)} {e₁ e₂ : Fin m}
    (hsub : cutMultiEdgeSet G S ⊆ {e₁, e₂}) (h1 : e₁ ∈ cutMultiEdgeSet G S) :
    e₂ ∈ cutMultiEdgeSet G S := by
  by_contra h2
  have hEq : cutMultiEdgeSet G S = {e₁} := by
    ext e
    have := @hsub e
    grind
  exact (isBridgelessMulti_iff_cut_ne_one G).mp hbr S (by
    unfold cutMultiEdgeCount
    rw [hEq, Finset.card_singleton])

private theorem mem_cut_singleton_of_loopless {n m : ℕ} {G : FinLoopMultigraph n m}
    (hloop : IsLooplessMulti G) (v : Fin n) (e : Fin m) :
    e ∈ cutMultiEdgeSet G {v} ↔ G.tail e = v ∨ G.head e = v := by
  have := hloop e
  grind

private theorem jaeger_step_loop {n m : ℕ} (G : FinLoopMultigraph n m)
    (hbr : IsBridgelessMulti G) (e₀ : Fin m) (he₀ : G.tail e₀ = G.head e₀)
    (ih : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
      IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  set E := (Finset.univ : Finset (Fin m)).erase e₀
  let eqE : {e : Fin m // e ∈ E} ≃ Fin E.card := Fintype.equivFinOfCardEq (Fintype.card_coe E)
  let G' := mapEdgeSub G eqE id
  have hbr' : IsBridgelessMulti G' := bridgeless_of_edgeSub_map hbr eqE id fun X =>
    ⟨X, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩,
      fun e he => Finset.mem_erase.mpr ⟨by grind, Finset.mem_univ _⟩⟩
  have hlt : E.card < m := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_erase_lt_of_mem (Finset.mem_univ e₀)
  rcases ih G' hlt hbr' with ⟨φ', hK', hnz'⟩
  let φ : Fin m → Z2Cube := fun e => if h : e ∈ E then φ' (eqE ⟨e, h⟩) else (1, 0, 0)
  refine ⟨φ, (isKirchhoffFlow_z2Cube_iff G φ).mpr fun v => ?_, fun e => ?_⟩
  · rw [← Finset.insert_erase (Finset.mem_univ e₀), Finset.sum_insert (Finset.notMem_erase e₀ _),
      show z2EdgeTerm G φ v e₀ = 0 from by
        unfold z2EdgeTerm
        rw [he₀]
        exact z2Cube_add_self _,
      zero_add]
    exact sum_z2EdgeTerm_mapEdgeSub eqE id hK' (fun e he => by simp only [φ, he, dite_true]) v
  · dsimp only [φ]
    split_ifs
    · exact hnz' _
    · decide

private theorem jaeger_step_isolated {n' m : ℕ} (G : FinLoopMultigraph (n' + 1) m)
    (hbr : IsBridgelessMulti G) (v₀ : Fin (n' + 1))
    (hv₀ : ∀ e : Fin m, G.tail e ≠ v₀ ∧ G.head e ≠ v₀)
    (ih : ∀ (G' : FinLoopMultigraph n' m), IsBridgelessMulti G' →
      HasNowhereZeroGroupFlow G' Z2Cube) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  let invV (v : {v : Fin (n' + 1) // v ≠ v₀}) : Fin n' :=
    (Fin.exists_succAbove_eq v.property).choose
  have hinvV (v : {v : Fin (n' + 1) // v ≠ v₀}) : v₀.succAbove (invV v) = v.val :=
    (Fin.exists_succAbove_eq v.property).choose_spec
  let G' : FinLoopMultigraph n' m :=
    ⟨fun e => invV ⟨G.tail e, (hv₀ e).left⟩, fun e => invV ⟨G.head e, (hv₀ e).right⟩⟩
  have hG'_tail (e : Fin m) : v₀.succAbove (G'.tail e) = G.tail e := hinvV ⟨G.tail e, (hv₀ e).left⟩
  have hG'_head (e : Fin m) : v₀.succAbove (G'.head e) = G.head e := hinvV ⟨G.head e, (hv₀ e).right⟩
  have hbr' : IsBridgelessMulti G' := (isBridgelessMulti_iff_cut_ne_one G').mpr fun S hcut => by
    let S' := S.image v₀.succAbove
    have hEq : cutMultiEdgeCount G' S = cutMultiEdgeCount G S' := by
      unfold cutMultiEdgeCount
      congr 1
      ext e
      simp only [mem_cutMultiEdgeSet, S', ← hG'_tail e, ← hG'_head e, Finset.mem_image,
        Fin.succAbove_right_injective.eq_iff, exists_eq_right]
    exact (isBridgelessMulti_iff_cut_ne_one G).mp hbr S' (hEq ▸ hcut)
  rcases ih G' hbr' with ⟨φ, hK', hnz⟩
  refine ⟨φ, (isKirchhoffFlow_z2Cube_iff G φ).mpr fun v => ?_, hnz⟩
  by_cases hv : v = v₀
  · exact Finset.sum_eq_zero fun e _ => hv ▸ z2EdgeTerm_of_ne (hv₀ e).left (hv₀ e).right
  · rcases Fin.exists_succAbove_eq hv with ⟨w, rfl⟩
    refine (Finset.sum_congr rfl fun e _ => ?_).trans ((isKirchhoffFlow_z2Cube_iff G' φ).mp hK' w)
    simp only [z2EdgeTerm, ← hG'_tail e, ← hG'_head e, Fin.succAbove_right_injective.eq_iff]

private theorem jaeger_zero_cut_side {n m : ℕ} (G : FinLoopMultigraph n m)
    (hbr : IsBridgelessMulti G) (S : Finset (Fin n)) (hcut0 : cutMultiEdgeSet G S = ∅)
    (hlt : (subEdgeSet G S).card < m)
    (ih : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
      IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube) :
    ∃ φ : Fin m → Z2Cube,
      (∀ e ∈ subEdgeSet G S, φ e ≠ 0) ∧
      (∀ v : Fin n, (∑ e ∈ subEdgeSet G S, z2EdgeTerm G φ v e) = 0) := by
  set ES := subEdgeSet G S
  let eq1 : {e : Fin m // e ∈ ES} ≃ Fin ES.card := Fintype.equivFinOfCardEq (Fintype.card_coe ES)
  let G₁ := mapEdgeSub G eq1 id
  have hbr1 : IsBridgelessMulti G₁ := bridgeless_of_edgeSub_map hbr eq1 id fun A =>
    ⟨A ∩ S, fun e he => by grind, fun e he => by
      have hsame := tail_mem_iff_head_mem_of_not_cut (hcut0 ▸ Finset.notMem_empty e)
      grind⟩
  rcases ih G₁ hlt hbr1 with ⟨φ₁, hK₁, hnz₁⟩
  let φ : Fin m → Z2Cube := fun e => if h : e ∈ ES then φ₁ (eq1 ⟨e, h⟩) else 0
  refine ⟨φ, fun e he => by
      simp only [φ, he, dite_true]
      exact hnz₁ _, fun v =>
    sum_z2EdgeTerm_mapEdgeSub eq1 id hK₁ (fun e he => by simp only [φ, he, dite_true]) v⟩

private theorem jaeger_step_zero_cut {n m : ℕ} (G : FinLoopMultigraph n m)
    (hbr : IsBridgelessMulti G) (hinc : ∀ v : Fin n, ∃ e : Fin m, G.tail e = v ∨ G.head e = v)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hScne : (Finset.univ \ S).Nonempty)
    (hcut0 : cutMultiEdgeSet G S = ∅)
    (ih : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
      IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  set Sc := Finset.univ \ S
  set ES := subEdgeSet G S
  set ESc := subEdgeSet G Sc
  have hcut_Sc : cutMultiEdgeSet G Sc = ∅ := (cutMultiEdgeSet_sdiff_univ G S).trans hcut0
  have hne_side (U : Finset (Fin n)) (hU : U.Nonempty) (hcu : cutMultiEdgeSet G U = ∅) :
      (subEdgeSet G U).Nonempty := by
    rcases hU with ⟨v, hv⟩
    rcases hinc v with ⟨e, hinc_e⟩
    have hsame := tail_mem_iff_head_mem_of_not_cut (hcu ▸ Finset.notMem_empty e)
    exact ⟨e, by grind⟩
  have hdisj : Disjoint ES ESc := by
    simpa only [hcut0, Finset.union_empty] using disjoint_union_cut_compl G S
  have hunion : ES ∪ ESc = Finset.univ := by
    simpa only [hcut0, Finset.union_empty] using union_cut_compl_eq_univ G S
  have hsum_m : ES.card + ESc.card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpos1 : 0 < ES.card := Finset.card_pos.mpr (hne_side S hSne hcut0)
  have hpos2 : 0 < ESc.card := Finset.card_pos.mpr (hne_side Sc hScne hcut_Sc)
  rcases jaeger_zero_cut_side G hbr S hcut0 (show ES.card < m by omega) ih with ⟨φ₁, hnz₁, hK₁⟩
  rcases jaeger_zero_cut_side G hbr Sc hcut_Sc (show ESc.card < m by omega) ih with ⟨φ₂, hnz₂, hK₂⟩
  let φ : Fin m → Z2Cube := fun e => if e ∈ ES then φ₁ e else φ₂ e
  refine ⟨φ, (isKirchhoffFlow_z2Cube_iff G φ).mpr fun v => ?_, fun e => ?_⟩
  · rw [← hunion, Finset.sum_union hdisj]
    have hs1 : ∑ e ∈ ES, z2EdgeTerm G φ v e = 0 :=
      (Finset.sum_congr rfl fun e he => by simp only [z2EdgeTerm, φ, he, ↓reduceIte]).trans (hK₁ v)
    have hs2 : ∑ e ∈ ESc, z2EdgeTerm G φ v e = 0 :=
      (Finset.sum_congr rfl fun e he => by
        simp only [z2EdgeTerm, φ, Finset.disjoint_right.mp hdisj he, ↓reduceIte]).trans (hK₂ v)
    rw [hs1, hs2, add_zero]
  · dsimp only [φ]
    split_ifs with he
    · exact hnz₁ e he
    · exact hnz₂ e ((Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ e)).resolve_left he)

/-! ### 4. Two-cut reductions: empty-side suppression and two-sided contraction-gluing -/

private theorem two_cut_empty_side_endpoints {n m : ℕ} {G : FinLoopMultigraph n m}
    (hbr : IsBridgelessMulti G) (hloop : IsLooplessMulti G)
    (A : Finset (Fin n)) {e₁ e₂ : Fin m}
    (hcutA : cutMultiEdgeSet G A = {e₁, e₂}) (hEA_emp : subEdgeSet G A = ∅) :
    ∃ v₀ u₁ u₂ : Fin n, v₀ ∈ A ∧ u₁ ∉ A ∧ u₂ ∉ A ∧
      ((G.tail e₁ = v₀ ∧ G.head e₁ = u₁) ∨ (G.tail e₁ = u₁ ∧ G.head e₁ = v₀)) ∧
      ((G.tail e₂ = v₀ ∧ G.head e₂ = u₂) ∨ (G.tail e₂ = u₂ ∧ G.head e₂ = v₀)) := by
  have he1A := mem_cutMultiEdgeSet.mp (hcutA ▸ Finset.mem_insert_self e₁ {e₂})
  have he2A := mem_cutMultiEdgeSet.mp
    (hcutA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))
  have ⟨v₀, u₁, hv₀A, hu₁Ac, he1_ends⟩ :
      ∃ v₀ u₁, v₀ ∈ A ∧ u₁ ∉ A ∧
        ((G.tail e₁ = v₀ ∧ G.head e₁ = u₁) ∨ (G.tail e₁ = u₁ ∧ G.head e₁ = v₀)) :=
    he1A.elim (fun ⟨ht, hh⟩ => ⟨G.tail e₁, G.head e₁, ht, hh, Or.inl ⟨rfl, rfl⟩⟩)
      (fun ⟨ht, hh⟩ => ⟨G.head e₁, G.tail e₁, hh, ht, Or.inr ⟨rfl, rfl⟩⟩)
  have hsub : cutMultiEdgeSet G {v₀} ⊆ {e₁, e₂} := fun e he => by
    rw [← hcutA]
    have hnot : e ∉ subEdgeSet G A := hEA_emp ▸ Finset.notMem_empty e
    have hinc := (mem_cut_singleton_of_loopless hloop v₀ e).mp he
    grind
  have he2_v₀ := cut_subset_pair_mem_other hbr hsub
    ((mem_cut_singleton_of_loopless hloop v₀ e₁).mpr (he1_ends.imp And.left And.right))
  have ⟨u₂, he2_ends⟩ :
      ∃ u₂, (G.tail e₂ = v₀ ∧ G.head e₂ = u₂) ∨ (G.tail e₂ = u₂ ∧ G.head e₂ = v₀) :=
    ((mem_cut_singleton_of_loopless hloop v₀ e₂).mp he2_v₀).elim
      (fun ht => ⟨G.head e₂, Or.inl ⟨ht, rfl⟩⟩) (fun hh => ⟨G.tail e₂, Or.inr ⟨rfl, hh⟩⟩)
  exact ⟨v₀, u₁, u₂, hv₀A, hu₁Ac, by grind, he1_ends, he2_ends⟩

private def suppressGraph {n m : ℕ} (G : FinLoopMultigraph n m) {EAc : Finset (Fin m)}
    (u₁ u₂ : Fin n) (eqAc : {e : Fin m // e ∈ EAc} ≃ Fin EAc.card) :
    FinLoopMultigraph n (EAc.card + 1) where
  tail i := if h : i.val < EAc.card then G.tail (eqAc.symm ⟨i.val, h⟩).val else u₁
  head i := if h : i.val < EAc.card then G.head (eqAc.symm ⟨i.val, h⟩).val else u₂

private theorem suppress_two_cut_bridgeless {n m : ℕ} {G : FinLoopMultigraph n m}
    (hbr : IsBridgelessMulti G) (A : Finset (Fin n)) {EAc : Finset (Fin m)}
    (hEAc : ∀ e ∈ EAc, G.tail e ∉ A ∧ G.head e ∉ A) {e₁ e₂ : Fin m} (he₁₂ : e₁ ≠ e₂)
    {v₀ u₁ u₂ : Fin n} (hv₀A : v₀ ∈ A) (hu₁Ac : u₁ ∉ A) (hu₂Ac : u₂ ∉ A)
    (he1_ends : (G.tail e₁ = v₀ ∧ G.head e₁ = u₁) ∨ (G.tail e₁ = u₁ ∧ G.head e₁ = v₀))
    (he2_ends : (G.tail e₂ = v₀ ∧ G.head e₂ = u₂) ∨ (G.tail e₂ = u₂ ∧ G.head e₂ = v₀))
    (hdisj_EAc : Disjoint EAc {e₁, e₂}) (hunion_Ac : EAc ∪ {e₁, e₂} = Finset.univ)
    (eqAc : {e : Fin m // e ∈ EAc} ≃ Fin EAc.card) :
    IsBridgelessMulti (suppressGraph G u₁ u₂ eqAc) := by
  rw [isBridgelessMulti_iff_cut_ne_one] at hbr ⊢
  intro X hcutX
  let B : Finset (Fin n) := if u₁ ∈ X ∧ u₂ ∈ X then insert v₀ (X \ A) else X \ A
  have hB_Ac (w : Fin n) (hwA : w ∉ A) : w ∈ B ↔ w ∈ X := by
    dsimp only [B]
    split_ifs <;> grind
  have hv₀_B : v₀ ∈ B ↔ (u₁ ∈ X ∧ u₂ ∈ X) := by
    dsimp only [B]
    split_ifs with h <;> grind
  have he1_B : e₁ ∈ cutMultiEdgeSet G B ↔ (u₁ ∈ X ∧ u₂ ∉ X) := by
    have := hB_Ac u₁ hu₁Ac
    grind
  have he2_B : e₂ ∈ cutMultiEdgeSet G B ↔ (u₁ ∉ X ∧ u₂ ∈ X) := by
    have := hB_Ac u₂ hu₂Ac
    grind
  have hcard_sum {n' m' : ℕ} (H : FinLoopMultigraph n' m') (S : Finset (Fin n')) :
      cutMultiEdgeCount H S = ∑ e : Fin m', if e ∈ cutMultiEdgeSet H S then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  have hEq : cutMultiEdgeCount (suppressGraph G u₁ u₂ eqAc) X = cutMultiEdgeCount G B := by
    rw [hcard_sum, hcard_sum, Fin.sum_univ_castSucc, ← hunion_Ac, Finset.sum_union hdisj_EAc,
      Finset.sum_pair he₁₂]
    congr 1
    · exact (sum_finset_equiv_fin eqAc _ _ fun e he => by
        have hm := hEAc e he
        have ht := hB_Ac _ hm.left
        have hh := hB_Ac _ hm.right
        have hiff : e ∈ cutMultiEdgeSet G B ↔
            (eqAc ⟨e, he⟩).castSucc ∈ cutMultiEdgeSet (suppressGraph G u₁ u₂ eqAc) X := by
          simp only [mem_cutMultiEdgeSet, suppressGraph, Fin.val_castSucc, Fin.is_lt, dite_true,
            Fin.eta, Equiv.symm_apply_apply, ht, hh]
        simp only [hiff]).symm
    · have hlast : Fin.last EAc.card ∈ cutMultiEdgeSet (suppressGraph G u₁ u₂ eqAc) X ↔
          (u₁ ∈ X ∧ u₂ ∉ X) ∨ (u₁ ∉ X ∧ u₂ ∈ X) := by
        simp only [mem_cutMultiEdgeSet, suppressGraph, Fin.val_last, lt_irrefl, dite_false]
      grind
  exact hbr B (hEq ▸ hcutX)

private theorem jaeger_step_suppress_two_cut {n m : ℕ} (G : FinLoopMultigraph n m)
    (hbr : IsBridgelessMulti G) (hloop : IsLooplessMulti G)
    (A : Finset (Fin n)) {e₁ e₂ : Fin m} (he₁₂ : e₁ ≠ e₂)
    (hcutA : cutMultiEdgeSet G A = {e₁, e₂}) (hEA_emp : subEdgeSet G A = ∅)
    (ih : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
      IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  set EAc := subEdgeSet G (Finset.univ \ A)
  rcases two_cut_empty_side_endpoints hbr hloop A hcutA hEA_emp with
    ⟨v₀, u₁, u₂, hv₀A, hu₁Ac, hu₂Ac, he1_ends, he2_ends⟩
  have hdisj_EAc : Disjoint EAc {e₁, e₂} := by
    simpa only [hEA_emp, Finset.empty_union, hcutA] using (disjoint_union_cut_compl G A).symm
  have hunion_Ac : EAc ∪ {e₁, e₂} = Finset.univ := by
    simpa only [hEA_emp, Finset.empty_union, hcutA, Finset.union_comm] using
      union_cut_compl_eq_univ G A
  have hcard_Ac : EAc.card + 2 = m := by
    have h := Finset.card_union_of_disjoint hdisj_EAc
    rw [hunion_Ac, Finset.card_univ, Fintype.card_fin, Finset.card_pair he₁₂] at h
    omega
  let eqAc : {e : Fin m // e ∈ EAc} ≃ Fin EAc.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe EAc)
  let G' := suppressGraph G u₁ u₂ eqAc
  have hbr' : IsBridgelessMulti G' :=
    suppress_two_cut_bridgeless hbr A (fun e he =>
      let hm := mem_subEdgeSet.mp he
      ⟨(Finset.mem_sdiff.mp hm.left).right, (Finset.mem_sdiff.mp hm.right).right⟩)
      he₁₂ hv₀A hu₁Ac hu₂Ac he1_ends he2_ends hdisj_EAc hunion_Ac eqAc
  rcases ih G' (by omega) hbr' with ⟨φ', hK', hnz'⟩
  let φ : Fin m → Z2Cube := fun e =>
    if h : e ∈ EAc then φ' ⟨(eqAc ⟨e, h⟩).val, by omega⟩
    else φ' ⟨EAc.card, Nat.lt_succ_self _⟩
  refine ⟨φ, (isKirchhoffFlow_z2Cube_iff G φ).mpr fun v => ?_, fun e => by
    dsimp only [φ]
    split_ifs <;> exact hnz' _⟩
  rw [← hunion_Ac, Finset.sum_union hdisj_EAc, Finset.sum_pair he₁₂]
  have hφ1 : φ e₁ = φ' ⟨EAc.card, Nat.lt_succ_self _⟩ := by
    simp only [φ, Finset.disjoint_right.mp hdisj_EAc (Finset.mem_insert_self e₁ {e₂}), dite_false]
  have hφ2 : φ e₂ = φ' ⟨EAc.card, Nat.lt_succ_self _⟩ := by
    simp only [φ,
      Finset.disjoint_right.mp hdisj_EAc (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)),
      dite_false]
  by_cases hvA : v ∈ A
  · rw [sum_z2EdgeTerm_subEdgeSet_eq_zero G _ φ (fun h => (Finset.mem_sdiff.mp h).right hvA),
      zero_add, z2EdgeTerm_of_ends_ne he1_ends (fun h => hu₁Ac (h ▸ hvA)),
      z2EdgeTerm_of_ends_ne he2_ends (fun h => hu₂Ac (h ▸ hvA)), hφ1, hφ2]
    exact z2Cube_add_self _
  · have hne_v0 : v₀ ≠ v := fun h => hvA (h ▸ hv₀A)
    rw [z2EdgeTerm_of_ends_ne he1_ends.symm hne_v0, z2EdgeTerm_of_ends_ne he2_ends.symm hne_v0,
      hφ1, hφ2]
    have hG'v := (isKirchhoffFlow_z2Cube_iff G' φ').mp hK' v
    rw [Fin.sum_univ_castSucc] at hG'v
    have hlast : z2EdgeTerm G' φ' v (Fin.last EAc.card) =
        (if u₁ = v then φ' ⟨EAc.card, Nat.lt_succ_self _⟩ else 0) +
          (if u₂ = v then φ' ⟨EAc.card, Nat.lt_succ_self _⟩ else 0) := by
      simp only [z2EdgeTerm, G', suppressGraph, lt_irrefl, dite_false, Fin.last]
    have hinit : ∑ e ∈ EAc, z2EdgeTerm G φ v e =
        ∑ i : Fin EAc.card, z2EdgeTerm G' φ' v i.castSucc :=
      sum_finset_equiv_fin eqAc _ _ fun e he => by
        simp only [z2EdgeTerm, φ, he, dite_true, G', suppressGraph, Fin.val_castSucc, Fin.is_lt,
          Fin.eta, Equiv.symm_apply_apply]
        rfl
    rw [hinit, ← hlast]
    exact hG'v

private theorem jaeger_contract_two_cut_side {n m : ℕ} (G : FinLoopMultigraph n m)
    (hbr : IsBridgelessMulti G) (A : Finset (Fin n)) (w : Fin n) (hwA : w ∉ A)
    {e₁ e₂ : Fin m} (he₁₂ : e₁ ≠ e₂) (hcutA : cutMultiEdgeSet G A = {e₁, e₂})
    (hEAc_ne : (subEdgeSet G (Finset.univ \ A)).Nonempty)
    (ih : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
      IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube) :
    ∃ φ : Fin m → Z2Cube,
      (∀ e ∈ subEdgeSet G A ∪ {e₁, e₂}, φ e ≠ 0) ∧
      (φ e₁ = φ e₂) ∧
      (∀ v ∈ A, (∑ e ∈ subEdgeSet G A ∪ {e₁, e₂}, z2EdgeTerm G φ v e) = 0) := by
  set EA := subEdgeSet G A
  set EAc := subEdgeSet G (Finset.univ \ A)
  set E1 := EA ∪ {e₁, e₂}
  have hdisj1 : Disjoint E1 EAc := by
    have h := disjoint_union_cut_compl G A
    rwa [hcutA] at h
  have hE1_lt : E1.card < m := by
    have hle : E1.card + EAc.card ≤ m := by
      rw [← Finset.card_union_of_disjoint hdisj1]
      simpa only [Fintype.card_fin] using Finset.card_le_univ (E1 ∪ EAc)
    have := Finset.card_pos.mpr hEAc_ne
    omega
  let proj : Fin n → Fin n := fun v => if v ∈ A then v else w
  let eq1 : {e : Fin m // e ∈ E1} ≃ Fin E1.card := Fintype.equivFinOfCardEq (Fintype.card_coe E1)
  let G₁ := mapEdgeSub G eq1 proj
  have hbr1 : IsBridgelessMulti G₁ := bridgeless_of_edgeSub_map hbr eq1 proj fun X => by
    let B : Finset (Fin n) := if w ∈ X then (X ∩ A) ∪ (Finset.univ \ A) else X ∩ A
    have hproj_B (v : Fin n) : proj v ∈ X ↔ v ∈ B := by
      dsimp only [proj, B]
      split_ifs <;> grind
    refine ⟨B, fun e _ => ⟨hproj_B _, hproj_B _⟩, fun e he => ?_⟩
    rcases edge_mem_partition_by_cut G A e with h | h | h
    · exact Finset.mem_union_left _ h
    · exfalso
      have := hproj_B (G.tail e)
      have := hproj_B (G.head e)
      dsimp only [proj] at *
      grind
    · exact Finset.mem_union_right _ (hcutA ▸ h)
  rcases ih G₁ hE1_lt hbr1 with ⟨φ₁, hK₁, hnz₁⟩
  let φ : Fin m → Z2Cube := fun e => if h : e ∈ E1 then φ₁ (eq1 ⟨e, h⟩) else 0
  have hφE1 (e : Fin m) (he : e ∈ E1) : φ e = φ₁ (eq1 ⟨e, he⟩) := by simp only [φ, he, dite_true]
  have hsum_w : φ e₁ + φ e₂ = 0 := by
    have hbij := sum_z2EdgeTerm_mapEdgeSub eq1 proj hK₁ hφE1 w
    rw [Finset.sum_union (hcutA ▸ disjoint_subEdgeSet_cut G A), Finset.sum_pair he₁₂] at hbij
    have hne_proj (u : Fin n) (hu : u ∈ A) : proj u ≠ w := by
      simp only [proj, hu, ↓reduceIte]
      exact fun h => hwA (h ▸ hu)
    have hEA0 : ∑ e ∈ EA, ((if proj (G.tail e) = w then φ e else 0) +
        (if proj (G.head e) = w then φ e else 0)) = 0 :=
      Finset.sum_eq_zero fun e he => by
        have hm := mem_subEdgeSet.mp he
        simp only [hne_proj _ hm.left, hne_proj _ hm.right, ↓reduceIte, add_zero]
    have hcut_term (e : Fin m) (he : e ∈ ({e₁, e₂} : Finset (Fin m))) :
        ((if proj (G.tail e) = w then φ e else 0) +
          (if proj (G.head e) = w then φ e else 0)) = φ e := by
      rcases mem_cutMultiEdgeSet.mp (hcutA.symm ▸ he) with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · simp only [hne_proj _ ht, proj, hh, ↓reduceIte, zero_add]
      · simp only [proj, ht, hne_proj _ hh, ↓reduceIte, add_zero]
    rw [hEA0, zero_add, hcut_term e₁ (Finset.mem_insert_self e₁ {e₂}),
      hcut_term e₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))] at hbij
    exact hbij
  refine ⟨φ, fun e he => by
      rw [hφE1 e he]
      exact hnz₁ _,
    eq_of_add_eq_zero_two_torsion z2Cube_add_self hsum_w, fun v hvA => ?_⟩
  have hproj_eq (u : Fin n) : proj u = v ↔ u = v := by
    dsimp only [proj]
    split_ifs <;> grind
  simpa only [z2EdgeTerm, hproj_eq] using sum_z2EdgeTerm_mapEdgeSub eq1 proj hK₁ hφE1 v

private theorem jaeger_step_glue_two_cut {n m : ℕ} (G : FinLoopMultigraph n m)
    (hbr : IsBridgelessMulti G) (S : Finset (Fin n)) (hSne : S.Nonempty)
    (hScne : (Finset.univ \ S).Nonempty) {e₁ e₂ : Fin m} (he₁₂ : e₁ ≠ e₂)
    (hcut_eq : cutMultiEdgeSet G S = {e₁, e₂})
    (hES_ne : (subEdgeSet G S).Nonempty) (hESc_ne : (subEdgeSet G (Finset.univ \ S)).Nonempty)
    (ih : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
      IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  set Sc := Finset.univ \ S
  set ES := subEdgeSet G S
  set ESc := subEdgeSet G Sc
  have hcut_Sc : cutMultiEdgeSet G Sc = {e₁, e₂} := (cutMultiEdgeSet_sdiff_univ G S).trans hcut_eq
  have hSc_compl : Finset.univ \ Sc = S := by
    ext v
    simp only [Sc, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  rcases hScne with ⟨w₁, hw₁Sc⟩
  rcases hSne with ⟨w₂, hw₂S⟩
  rcases jaeger_contract_two_cut_side G hbr S w₁ (Finset.mem_sdiff.mp hw₁Sc).right he₁₂ hcut_eq
      hESc_ne ih with ⟨φ₁, hnz₁, heq₁, hK₁⟩
  rcases jaeger_contract_two_cut_side G hbr Sc w₂ (fun h => (Finset.mem_sdiff.mp h).right hw₂S)
      he₁₂ hcut_Sc (hSc_compl.symm ▸ hES_ne) ih with ⟨φ₂, hnz₂, heq₂, hK₂⟩
  have ha_ne : φ₁ e₁ ≠ 0 := hnz₁ e₁ (Finset.mem_union_right _ (Finset.mem_insert_self e₁ {e₂}))
  have hb_ne : φ₂ e₁ ≠ 0 := hnz₂ e₁ (Finset.mem_union_right _ (Finset.mem_insert_self e₁ {e₂}))
  rcases z2Cube_aut_trans (φ₁ e₁) (φ₂ e₁) ha_ne hb_ne with ⟨aut, haut_nz, haut_eq⟩
  let φ : Fin m → Z2Cube := fun e => if e ∈ ES ∪ {e₁, e₂} then φ₁ e else aut (φ₂ e)
  have hdisj1 : Disjoint (ES ∪ {e₁, e₂}) ESc := by
    simpa only [hcut_eq] using disjoint_union_cut_compl G S
  have hunion1 : (ES ∪ {e₁, e₂}) ∪ ESc = Finset.univ := by
    simpa only [hcut_eq] using union_cut_compl_eq_univ G S
  have hdisj2 : Disjoint (ESc ∪ {e₁, e₂}) ES := by
    simpa only [hSc_compl, hcut_Sc] using disjoint_union_cut_compl G Sc
  have hunion2 : (ESc ∪ {e₁, e₂}) ∪ ES = Finset.univ := by
    simpa only [hSc_compl, hcut_Sc] using union_cut_compl_eq_univ G Sc
  refine ⟨φ, (isKirchhoffFlow_z2Cube_iff G φ).mpr fun v => ?_, fun e => ?_⟩
  · by_cases hvS : v ∈ S
    · rw [← hunion1, Finset.sum_union hdisj1,
        sum_z2EdgeTerm_subEdgeSet_eq_zero G Sc φ (fun h => (Finset.mem_sdiff.mp h).right hvS),
        add_zero]
      exact (Finset.sum_congr rfl fun e he => by
        simp only [z2EdgeTerm, φ, he, ↓reduceIte]).trans (hK₁ v hvS)
    · have hvSc : v ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩
      rw [← hunion2, Finset.sum_union hdisj2, sum_z2EdgeTerm_subEdgeSet_eq_zero G S φ hvS, add_zero]
      have hmatch (e : Fin m) (he : e ∈ ESc ∪ {e₁, e₂}) : φ e = aut (φ₂ e) := by
        rcases Finset.mem_union.mp he with hESc | h12
        · simp only [φ, Finset.disjoint_right.mp hdisj1 hESc, ↓reduceIte]
        · simp only [φ, Finset.mem_union_right _ h12, ↓reduceIte]
          rcases Finset.mem_insert.mp h12 with rfl | he2
          · exact haut_eq.symm
          · rcases Finset.mem_singleton.mp he2 with rfl
            rw [← heq₁, ← heq₂]
            exact haut_eq.symm
      have hcongr (e : Fin m) (he : e ∈ ESc ∪ {e₁, e₂}) :
          z2EdgeTerm G φ v e = aut (z2EdgeTerm G φ₂ v e) := by
        rw [← z2EdgeTerm_map aut φ₂ v e]
        simp only [z2EdgeTerm, hmatch e he]
      rw [Finset.sum_congr rfl hcongr, ← map_sum aut, hK₂ v hvSc, map_zero]
  · dsimp only [φ]
    split_ifs with he
    · exact hnz₁ e he
    · have he2 : e ∈ ESc ∪ {e₁, e₂} :=
        Finset.mem_union_left _
          ((Finset.mem_union.mp (hunion1.symm ▸ Finset.mem_univ e)).resolve_left he)
      exact haut_nz (φ₂ e) (hnz₂ e he2)

/-! ### 5. Strong-induction driver for Jaeger's `8`-flow theorem -/

private theorem hasFlow_of_m_eq_zero {n : ℕ} (G : FinLoopMultigraph n 0) :
    HasNowhereZeroGroupFlow G Z2Cube :=
  ⟨fun e => Fin.elim0 e, fun _ => by
    simp only [Finset.filter_eq_empty_iff.mpr (fun e _ => Fin.elim0 e), Finset.sum_empty],
    fun e => Fin.elim0 e⟩

/-- Strong-induction reduction of Jaeger's `8`-flow theorem for arbitrary bridgeless multigraphs
to the `3`-edge-connected base case `h3conn`. -/
theorem jaeger_eight_flow_strong_ind
    (h3conn : ∀ {n m : ℕ}, 1 ≤ n → ∀ (G : FinLoopMultigraph n m),
      IsMultiKEdgeConn G 3 → HasNowhereZeroGroupFlow G Z2Cube) :
    ∀ (N : ℕ) {n m : ℕ} (G : FinLoopMultigraph n m),
      n + m ≤ N → IsBridgelessMulti G → HasNowhereZeroGroupFlow G Z2Cube := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro n m G hnm hbr
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact hasFlow_of_m_eq_zero G
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun e => Fin.elim0 (G.tail e), fun v => Fin.elim0 v, fun e => Fin.elim0 (G.tail e)⟩
    have hih_m : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
        IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube :=
      fun G' hm' hbr' => ih (n + _) (by omega) G' le_rfl hbr'
    by_cases hloop : ∃ e₀ : Fin m, G.tail e₀ = G.head e₀
    · rcases hloop with ⟨e₀, he₀⟩
      exact jaeger_step_loop G hbr e₀ he₀ hih_m
    push Not at hloop
    by_cases hiso : ∃ v₀ : Fin n, ∀ e : Fin m, G.tail e ≠ v₀ ∧ G.head e ≠ v₀
    · rcases hiso with ⟨v₀, hv₀⟩
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn) with ⟨n', rfl⟩
      exact jaeger_step_isolated G hbr v₀ hv₀ fun G' hbr' => ih (n' + m) (by omega) G' le_rfl hbr'
    have hinc (v : Fin n) : ∃ e : Fin m, G.tail e = v ∨ G.head e = v := by
      by_contra hno
      push Not at hno
      exact hiso ⟨v, hno⟩
    by_cases h3 : IsMultiKEdgeConn G 3
    · exact h3conn hn G h3
    unfold IsMultiKEdgeConn at h3
    push Not at h3
    rcases h3 with ⟨S, hSne, hSuniv, hcut_lt⟩
    have hne1 : cutMultiEdgeCount G S ≠ 1 := (isBridgelessMulti_iff_cut_ne_one G).mp hbr S
    set Sc := Finset.univ \ S
    have hScne : Sc.Nonempty := Finset.sdiff_nonempty.mpr fun h =>
      hSuniv (Finset.eq_univ_iff_forall.mpr fun v => h (Finset.mem_univ v))
    by_cases hcut0 : cutMultiEdgeCount G S = 0
    · exact jaeger_step_zero_cut G hbr hinc S hSne hScne (Finset.card_eq_zero.mp hcut0) hih_m
    rcases Finset.card_eq_two.mp (by omega : cutMultiEdgeCount G S = 2) with
      ⟨e₁, e₂, he₁₂, hcut_eq⟩
    by_cases hES_emp : subEdgeSet G S = ∅
    · exact jaeger_step_suppress_two_cut G hbr hloop S he₁₂ hcut_eq hES_emp hih_m
    · by_cases hESc_emp : subEdgeSet G Sc = ∅
      · exact jaeger_step_suppress_two_cut G hbr hloop Sc he₁₂
          ((cutMultiEdgeSet_sdiff_univ G S).trans hcut_eq) hESc_emp hih_m
      · exact jaeger_step_glue_two_cut G hbr S hSne hScne he₁₂ hcut_eq
          (Finset.ne_empty_iff_nonempty.mp hES_emp)
          (Finset.ne_empty_iff_nonempty.mp hESc_emp) hih_m

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors.Internal
