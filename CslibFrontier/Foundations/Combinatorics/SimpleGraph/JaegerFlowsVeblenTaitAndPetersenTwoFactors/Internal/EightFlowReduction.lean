/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Connectivity
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Flows

/-!
# Internal Cut-Reduction Engine for Jaeger's Universal `8`-Flow Theorem

Implements the strong-induction reduction from an arbitrary bridgeless finite multigraph to the
`3`-edge-connected case over `Z2Cube = (ZMod 2)^3` via a unified edge-subset / vertex-map graph
surgery lemma (`mapEdgeSub`, `flow_of_edgeSub_map`): self-loop removal, isolated-vertex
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
  simp only [sub_eq_add_neg, z2Cube_neg_eq, z2EdgeTerm]

private theorem z2EdgeTerm_of_ne {n m : ℕ} {G : FinLoopMultigraph n m} {φ : Fin m → Z2Cube}
    {v : Fin n} {e : Fin m} (ht : G.tail e ≠ v) (hh : G.head e ≠ v) :
    z2EdgeTerm G φ v e = 0 := by
  simp only [z2EdgeTerm, ht, hh, ↓reduceIte, add_zero]

private theorem sum_z2EdgeTerm_subEdgeSet_eq_zero {n m : ℕ} (G : FinLoopMultigraph n m)
    (S : Finset (Fin n)) (φ : Fin m → Z2Cube) {v : Fin n} (hvS : v ∉ S) :
    ∑ e ∈ subEdgeSet G S, z2EdgeTerm G φ v e = 0 :=
  Finset.sum_eq_zero fun _ he =>
    z2EdgeTerm_of_ne (fun h => hvS (h ▸ (mem_subEdgeSet.mp he).left))
      (fun h => hvS (h ▸ (mem_subEdgeSet.mp he).right))

private def mapEdgeSub {n m : ℕ} (G : FinLoopMultigraph n m) {E : Finset (Fin m)}
    (eqE : {e : Fin m // e ∈ E} ≃ Fin E.card) (p : Fin n → Fin n) :
    FinLoopMultigraph n E.card where
  tail i := p (G.tail (eqE.symm i).val)
  head i := p (G.head (eqE.symm i).val)

private theorem flow_of_edgeSub_map {n m : ℕ} {G : FinLoopMultigraph n m}
    (hbr : IsBridgelessMulti G) {E : Finset (Fin m)} (hne : ∃ e₀, e₀ ∉ E) (p : Fin n → Fin n)
    (hcut : ∀ X : Finset (Fin n), ∃ B : Finset (Fin n),
      (∀ e ∈ E, (p (G.tail e) ∈ X ↔ G.tail e ∈ B) ∧ (p (G.head e) ∈ X ↔ G.head e ∈ B)) ∧
      cutMultiEdgeSet G B ⊆ E)
    (ih : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
      IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube) :
    ∃ φ : Fin m → Z2Cube, (∀ e ∈ E, φ e ≠ 0) ∧
      ∀ v : Fin n, ∑ e ∈ E, ((if p (G.tail e) = v then φ e else 0) +
        (if p (G.head e) = v then φ e else 0)) = 0 := by
  have hlt : E.card < m := hne.elim fun e he => by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card
      (Finset.ssubset_univ_iff.mpr fun h => he (Finset.eq_univ_iff_forall.mp h e))
  let eqE : {e : Fin m // e ∈ E} ≃ Fin E.card := Fintype.equivFinOfCardEq (Fintype.card_coe E)
  have hbr' : IsBridgelessMulti (mapEdgeSub G eqE p) :=
    (isBridgelessMulti_iff_cut_ne_one _).mpr fun X hX => by
      rcases hcut X with ⟨B, hiff, hsub⟩
      have hEq : cutMultiEdgeCount (mapEdgeSub G eqE p) X = cutMultiEdgeCount G B :=
        Finset.card_bij (fun i _ => (eqE.symm i).val)
          (fun i hi => by
            have hm := hiff _ (eqE.symm i).property
            simpa only [mem_cutMultiEdgeSet, mapEdgeSub, hm.left, hm.right] using hi)
          (fun _ _ _ _ h => eqE.symm.injective (Subtype.ext h))
          (fun e he => ⟨eqE ⟨e, hsub he⟩, by
            have hm := hiff e (hsub he)
            simpa only [mem_cutMultiEdgeSet, mapEdgeSub, Equiv.symm_apply_apply,
              hm.left, hm.right] using he, congrArg Subtype.val (eqE.symm_apply_apply _)⟩)
      exact (isBridgelessMulti_iff_cut_ne_one G).mp hbr B (hEq ▸ hX)
  rcases ih (mapEdgeSub G eqE p) hlt hbr' with ⟨φ₁, hK₁, hnz₁⟩
  refine ⟨fun e => if h : e ∈ E then φ₁ (eqE ⟨e, h⟩) else 0,
    fun e he => by simpa only [he, dite_true] using hnz₁ _, fun v =>
    (Finset.sum_bij (fun e he => eqE ⟨e, he⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => by grind [eqE.injective])
      (fun i _ => ⟨(eqE.symm i).val, (eqE.symm i).property, eqE.apply_symm_apply i⟩)
      fun e he => by simp [z2EdgeTerm, mapEdgeSub, he]).trans
      ((isKirchhoffFlow_z2Cube_iff (mapEdgeSub G eqE p) φ₁).mp hK₁ v)⟩

private def mulBit (b : ZMod 2) (c : Z2Cube) : Z2Cube :=
  (b * c.fst, b * c.snd.fst, b * c.snd.snd)

private def z2CubeLin (c0 c1 c2 : Z2Cube) : Z2Cube →+ Z2Cube where
  toFun v := mulBit v.fst c0 + mulBit v.snd.fst c1 + mulBit v.snd.snd c2
  map_zero' := by
    simp only [Prod.fst_zero, Prod.snd_zero, mulBit, zero_mul]
    rfl
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.fst_add, Prod.snd_add, mulBit, add_mul] <;>
      ac_rfl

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
  exact ⟨(z2CubeToStd a).comp (z2CubeFromStd b),
    fun x hx => (h1 a ha).left _ ((h2 b hb).left x hx),
    by simp only [AddMonoidHom.comp_apply, (h2 b hb).right, (h1 a ha).right]⟩

/-! ### 2. `3`-edge-connected case (from `3` disjoint spanning trees of `2G`) -/

/-- Builds a nowhere-zero `(ZMod 2)^3` flow on `G` from `3` edge-disjoint spanning trees of
`doubleMulti G`. -/
theorem jaeger_eight_flow_of_double_trees {n m : ℕ} (G : FinLoopMultigraph n m)
    (htrees : HasDisjointSpanningTrees (doubleMulti G) 3) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  rcases htrees with ⟨T, hT, hdisj⟩
  have hcot (i : Fin 3) := exists_cotree_zmod2_flow (isMultiSpanningTree_image_double G (hT i))
  rcases hcot 0 with ⟨φ₀, hK₀, hnz₀⟩
  rcases hcot 1 with ⟨φ₁, hK₁, hnz₁⟩
  rcases hcot 2 with ⟨φ₂, hK₂, hnz₂⟩
  refine ⟨fun e => (φ₀ e, φ₁ e, φ₂ e),
    isKirchhoffFlow_prod hK₀ (isKirchhoffFlow_prod hK₁ hK₂), fun e h0 => ?_⟩
  have hmem (i : Fin 3) {φ : Fin m → ZMod 2}
      (hnz : ∀ x, x ∉ (T i).image (fun k => (⟨k.val / 2, by omega⟩ : Fin m)) → φ x = 1)
      (hφ0 : φ e = 0) : ∃ k ∈ T i, k.val / 2 = e.val :=
    (Finset.mem_image.mp (by_contra fun h => absurd (hφ0.symm.trans (hnz e h)) (by decide))).imp
      fun _ ⟨hk, hpk⟩ => ⟨hk, congrArg Fin.val hpk⟩
  rcases hmem 0 hnz₀ (congrArg Prod.fst h0) with ⟨k₀, hk₀, hv0⟩
  rcases hmem 1 hnz₁ (congrArg (fun p => p.snd.fst) h0) with ⟨k₁, hk₁, hv1⟩
  rcases hmem 2 hnz₂ (congrArg (fun p => p.snd.snd) h0) with ⟨k₂, hk₂, hv2⟩
  have hne {i j : Fin 3} (hij : i ≠ j) {a b} (ha : a ∈ T i) (hb : b ∈ T j) : a.val ≠ b.val :=
    Fin.val_ne_of_ne fun h => Finset.disjoint_left.mp (hdisj i j hij) ha (h ▸ hb)
  grind [hne (by decide : (0 : Fin 3) ≠ 1) hk₀ hk₁, hne (by decide : (0 : Fin 3) ≠ 2) hk₀ hk₂,
    hne (by decide : (1 : Fin 3) ≠ 2) hk₁ hk₂]

/-! ### 3. Elementary reductions: self-loop, isolated vertex, and `0`-cut -/

private theorem jaeger_step_loop {n m : ℕ} (G : FinLoopMultigraph n m)
    (hbr : IsBridgelessMulti G) (e₀ : Fin m) (he₀ : G.tail e₀ = G.head e₀)
    (ih : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
      IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  rcases flow_of_edgeSub_map hbr (E := Finset.univ.erase e₀) ⟨e₀, Finset.notMem_erase _ _⟩
      (fun v => v) (fun X => ⟨X, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩,
        fun e he => Finset.mem_erase.mpr ⟨by grind, Finset.mem_univ _⟩⟩) ih with ⟨φ, hnz, hK⟩
  let ψ (e : Fin m) : Z2Cube := if e = e₀ then (1, 0, 0) else φ e
  refine ⟨ψ, (isKirchhoffFlow_z2Cube_iff G ψ).mpr fun v => ?_, fun e =>
    if h : e = e₀ then by simp [ψ, h]
    else by simpa only [ψ, h, ↓reduceIte] using hnz e (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)⟩
  rw [← Finset.insert_erase (Finset.mem_univ e₀), Finset.sum_insert (Finset.notMem_erase e₀ _),
    show z2EdgeTerm G ψ v e₀ = 0 by simp only [z2EdgeTerm, he₀, z2Cube_add_self], zero_add]
  exact (Finset.sum_congr rfl fun e he => by
    simp [z2EdgeTerm, ψ, (Finset.mem_erase.mp he).left]).trans (hK v)

private theorem jaeger_step_isolated {n' m : ℕ} (G : FinLoopMultigraph (n' + 1) m)
    (hbr : IsBridgelessMulti G) (v₀ : Fin (n' + 1))
    (hv₀ : ∀ e : Fin m, G.tail e ≠ v₀ ∧ G.head e ≠ v₀)
    (ih : ∀ (G' : FinLoopMultigraph n' m), IsBridgelessMulti G' →
      HasNowhereZeroGroupFlow G' Z2Cube) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  let G' : FinLoopMultigraph n' m := ⟨fun e => (Fin.exists_succAbove_eq (hv₀ e).left).choose,
    fun e => (Fin.exists_succAbove_eq (hv₀ e).right).choose⟩
  have hGt (e : Fin m) : v₀.succAbove (G'.tail e) = G.tail e :=
    (Fin.exists_succAbove_eq (hv₀ e).left).choose_spec
  have hGh (e : Fin m) : v₀.succAbove (G'.head e) = G.head e :=
    (Fin.exists_succAbove_eq (hv₀ e).right).choose_spec
  rcases ih G' ((isBridgelessMulti_iff_cut_ne_one G').mpr fun S hcut => by
      have hEq : cutMultiEdgeCount G' S = cutMultiEdgeCount G (S.image v₀.succAbove) :=
        congrArg Finset.card <| Finset.ext fun e => by
          simp only [mem_cutMultiEdgeSet, ← hGt e, ← hGh e, Finset.mem_image,
            Fin.succAbove_right_injective.eq_iff, exists_eq_right]
      exact (isBridgelessMulti_iff_cut_ne_one G).mp hbr _ (hEq ▸ hcut)) with ⟨φ, hK', hnz⟩
  refine ⟨φ, (isKirchhoffFlow_z2Cube_iff G φ).mpr fun v => ?_, hnz⟩
  by_cases hv : v = v₀
  · exact Finset.sum_eq_zero fun e _ => hv ▸ z2EdgeTerm_of_ne (hv₀ e).left (hv₀ e).right
  · rcases Fin.exists_succAbove_eq hv with ⟨w, rfl⟩
    exact (Finset.sum_congr rfl fun e _ => by
      simp only [z2EdgeTerm, ← hGt e, ← hGh e, Fin.succAbove_right_injective.eq_iff]).trans
      ((isKirchhoffFlow_z2Cube_iff G' φ).mp hK' w)

private theorem jaeger_step_zero_cut {n m : ℕ} (G : FinLoopMultigraph n m)
    (hbr : IsBridgelessMulti G) (hinc : ∀ v : Fin n, ∃ e : Fin m, G.tail e = v ∨ G.head e = v)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hScne : (Finset.univ \ S).Nonempty)
    (hcut0 : cutMultiEdgeSet G S = ∅)
    (ih : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
      IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  set Sc := Finset.univ \ S
  have hdisj : Disjoint (subEdgeSet G S) (subEdgeSet G Sc) := by
    simpa only [hcut0, Finset.union_empty] using disjoint_union_cut_compl G S
  have hunion : subEdgeSet G S ∪ subEdgeSet G Sc = Finset.univ := by
    simpa only [hcut0, Finset.union_empty] using union_cut_compl_eq_univ G S
  have hside (U : Finset (Fin n)) (hUc : (Finset.univ \ U).Nonempty)
      (hcu : cutMultiEdgeSet G U = ∅) :=
    flow_of_edgeSub_map hbr (E := subEdgeSet G U) (hUc.elim fun v hv => (hinc v).elim fun e he =>
      ⟨e, fun hm => (Finset.mem_sdiff.mp hv).right
        (he.elim (· ▸ (mem_subEdgeSet.mp hm).left) (· ▸ (mem_subEdgeSet.mp hm).right))⟩)
      (fun v => v) (fun A => ⟨A ∩ U, fun e he => by grind, fun e he => by
        grind [tail_mem_iff_head_mem_of_not_cut (hcu ▸ Finset.notMem_empty e)]⟩) ih
  rcases hside S hScne hcut0 with ⟨φ₁, hnz₁, hK₁⟩
  rcases hside Sc (by simpa [Sc] using hSne) ((cutMultiEdgeSet_sdiff_univ G S).trans hcut0) with
    ⟨φ₂, hnz₂, hK₂⟩
  let φ (e : Fin m) : Z2Cube := if e ∈ subEdgeSet G S then φ₁ e else φ₂ e
  refine ⟨φ, (isKirchhoffFlow_z2Cube_iff G φ).mpr fun v => ?_, fun e =>
    if he : e ∈ subEdgeSet G S then by simpa only [φ, he, ↓reduceIte] using hnz₁ e he
    else by
      simpa only [φ, he, ↓reduceIte] using
        hnz₂ e ((Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ e)).resolve_left he)⟩
  rw [← hunion, Finset.sum_union hdisj,
    (Finset.sum_congr rfl fun e he => by simp only [z2EdgeTerm, φ, he, ↓reduceIte]).trans (hK₁ v),
    (Finset.sum_congr rfl fun e he => by
      simp only [z2EdgeTerm, φ, Finset.disjoint_right.mp hdisj he, ↓reduceIte]).trans (hK₂ v),
    add_zero]

/-! ### 4. Two-cut reductions: empty-side suppression and two-sided contraction-gluing -/

private theorem jaeger_step_suppress_two_cut {n m : ℕ} (G : FinLoopMultigraph n m)
    (hbr : IsBridgelessMulti G) (hloop : IsLooplessMulti G)
    (A : Finset (Fin n)) {e₁ e₂ : Fin m} (he₁₂ : e₁ ≠ e₂)
    (hcutA : cutMultiEdgeSet G A = {e₁, e₂}) (hEA_emp : subEdgeSet G A = ∅)
    (ih : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
      IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  have hnotA (e : Fin m) : e ∉ subEdgeSet G A := hEA_emp ▸ Finset.notMem_empty e
  have hcut_mem (e : Fin m) : e ∈ cutMultiEdgeSet G A ↔ e = e₁ ∨ e = e₂ := by simp [hcutA]
  have ⟨v₀, u₁, hv₀A, hu₁A, hv1⟩ : ∃ v₀ u₁, v₀ ∈ A ∧ u₁ ∉ A ∧
      ((G.tail e₁ = v₀ ∧ G.head e₁ = u₁) ∨ (G.tail e₁ = u₁ ∧ G.head e₁ = v₀)) :=
    (mem_cutMultiEdgeSet.mp ((hcut_mem e₁).mpr (Or.inl rfl))).elim
      (fun ⟨h1, h2⟩ => ⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩)
      (fun ⟨h1, h2⟩ => ⟨_, _, h2, h1, Or.inr ⟨rfl, rfl⟩⟩)
  have he2_v₀ : G.tail e₂ = v₀ ∨ G.head e₂ = v₀ := by_contra fun h2 =>
    (isBridgelessMulti_iff_cut_ne_one G).mp hbr {v₀} <| Finset.card_eq_one.mpr ⟨e₁, Finset.ext
      fun e => by grind [hloop e, hnotA e, hcut_mem e]⟩
  have ⟨u₂, hu₂A, hv2⟩ : ∃ u₂, u₂ ∉ A ∧
      ((G.tail e₂ = v₀ ∧ G.head e₂ = u₂) ∨ (G.tail e₂ = u₂ ∧ G.head e₂ = v₀)) :=
    (mem_cutMultiEdgeSet.mp ((hcut_mem e₂).mpr (Or.inr rfl))).elim
      (fun ⟨h1, h2⟩ => ⟨_, h2, Or.inl ⟨by grind, rfl⟩⟩)
      (fun ⟨h1, h2⟩ => ⟨_, h1, Or.inr ⟨rfl, by grind⟩⟩)
  have hno_v₀ {e : Fin m} (h1 : e ≠ e₁) (h2 : e ≠ e₂) : G.tail e ≠ v₀ ∧ G.head e ≠ v₀ := by
    grind [hcut_mem e, hnotA e]
  let p (v : Fin n) : Fin n := if v = v₀ then u₂ else v
  rcases flow_of_edgeSub_map hbr (E := Finset.univ.erase e₂) ⟨e₂, Finset.notMem_erase _ _⟩ p
      (fun X => ⟨Finset.univ.filter (p · ∈ X), fun _ _ => by simp, fun e he =>
        Finset.mem_erase.mpr ⟨fun h => by
          have hm := mem_cutMultiEdgeSet.mp (h ▸ he)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rcases hv2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [p, h1, h2] at hm,
          Finset.mem_univ _⟩⟩) ih with ⟨φ, hnz, hK⟩
  let ψ (e : Fin m) : Z2Cube := if e = e₂ then φ e₁ else φ e
  refine ⟨ψ, (isKirchhoffFlow_z2Cube_iff G ψ).mpr fun v => ?_, fun e =>
    if h : e = e₂ then by
      simpa only [ψ, h, ↓reduceIte] using hnz e₁ (Finset.mem_erase.mpr ⟨he₁₂, Finset.mem_univ _⟩)
    else by
      simpa only [ψ, h, ↓reduceIte] using hnz e (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)⟩
  let g (e : Fin m) : Z2Cube := if e = e₂ then 0 else
    (if p (G.tail e) = v then φ e else 0) + (if p (G.head e) = v then φ e else 0)
  have hg : ∑ e : Fin m, g e = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₂), show g e₂ = 0 by simp [g], zero_add]
    exact (Finset.sum_congr rfl fun e he => by simp [g, (Finset.mem_erase.mp he).left]).trans (hK v)
  refine (eq_of_add_eq_zero_two_torsion z2Cube_add_self ?_).trans hg
  rw [← Finset.sum_add_distrib, ← Finset.sum_subset (Finset.subset_univ {e₁, e₂}) fun e _ he => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      simp [z2EdgeTerm, g, p, ψ, he.right, hno_v₀ he.left he.right, z2Cube_add_self],
    Finset.sum_pair he₁₂]
  rcases hv1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    simp only [z2EdgeTerm, g, p, ψ, he₁₂, h1, h2, h3, h4, show u₁ ≠ v₀ by grind,
      ↓reduceIte, add_zero] <;>
    by_cases hv0 : v₀ = v <;> by_cases hv1' : u₁ = v <;> by_cases hv2' : u₂ = v <;>
    simp [hv0, hv1', hv2', z2Cube_add_self]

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
  set E1 := subEdgeSet G A ∪ {e₁, e₂}
  let proj (v : Fin n) : Fin n := if v ∈ A then v else w
  rcases flow_of_edgeSub_map hbr (E := E1)
      (hEAc_ne.elim fun e he => ⟨e, Finset.disjoint_right.mp
        (by simpa only [hcutA] using disjoint_union_cut_compl G A) he⟩) proj
      (fun X => ⟨Finset.univ.filter (proj · ∈ X), fun _ _ => by simp, fun e he => by
        have hm := mem_cutMultiEdgeSet.mp he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj] at hm
        simp only [E1, Finset.mem_union, ← hcutA, mem_subEdgeSet, mem_cutMultiEdgeSet]
        by_cases ht : G.tail e ∈ A <;> by_cases hh : G.head e ∈ A <;>
          simp [ht, hh] at hm ⊢⟩) ih with ⟨φ, hnz, hK⟩
  have hsum_w : φ e₁ + φ e₂ = 0 := by
    have hw := hK w
    have hct (e : Fin m) (he : e ∈ ({e₁, e₂} : Finset (Fin m))) :
        ((if proj (G.tail e) = w then φ e else 0) +
          (if proj (G.head e) = w then φ e else 0)) = φ e := by
      have := mem_cutMultiEdgeSet.mp (hcutA.symm ▸ he)
      dsimp only [proj]
      split_ifs <;> grind
    rwa [Finset.sum_union (hcutA ▸ disjoint_subEdgeSet_cut G A), Finset.sum_pair he₁₂,
      Finset.sum_eq_zero fun e he => by
        have : proj (G.tail e) ≠ w ∧ proj (G.head e) ≠ w := by dsimp only [proj]; grind
        simp [this], zero_add, hct e₁ (Finset.mem_insert_self e₁ _),
      hct e₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))] at hw
  exact ⟨φ, hnz, eq_of_add_eq_zero_two_torsion z2Cube_add_self hsum_w, fun v hvA => by
    simpa only [z2EdgeTerm, show ∀ u, proj u = v ↔ u = v from fun u => by
      dsimp only [proj]
      split_ifs <;> grind] using hK v⟩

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
  have hSc_compl : Finset.univ \ Sc = S := Finset.ext fun v => by simp [Sc]
  rcases jaeger_contract_two_cut_side G hbr S hScne.choose
      (Finset.mem_sdiff.mp hScne.choose_spec).right he₁₂ hcut_eq hESc_ne ih with
    ⟨φ₁, hnz₁, heq₁, hK₁⟩
  rcases jaeger_contract_two_cut_side G hbr Sc hSne.choose
      (fun h => (Finset.mem_sdiff.mp h).right hSne.choose_spec) he₁₂ hcut_Sc
      (hSc_compl.symm ▸ hES_ne) ih with ⟨φ₂, hnz₂, heq₂, hK₂⟩
  rcases z2Cube_aut_trans (φ₁ e₁) (φ₂ e₁)
      (hnz₁ e₁ (Finset.mem_union_right _ (Finset.mem_insert_self e₁ _)))
      (hnz₂ e₁ (Finset.mem_union_right _ (Finset.mem_insert_self e₁ _))) with
    ⟨aut, haut_nz, haut_eq⟩
  let φ (e : Fin m) : Z2Cube := if e ∈ ES ∪ {e₁, e₂} then φ₁ e else aut (φ₂ e)
  have hdisj1 : Disjoint (ES ∪ {e₁, e₂}) ESc := by
    simpa only [hcut_eq] using disjoint_union_cut_compl G S
  have hunion1 : (ES ∪ {e₁, e₂}) ∪ ESc = Finset.univ := by
    simpa only [hcut_eq] using union_cut_compl_eq_univ G S
  refine ⟨φ, (isKirchhoffFlow_z2Cube_iff G φ).mpr fun v => ?_, fun e =>
    if he : e ∈ ES ∪ {e₁, e₂} then by simpa only [φ, he, ↓reduceIte] using hnz₁ e he
    else by simpa only [φ, he, ↓reduceIte] using haut_nz _ (hnz₂ e (Finset.mem_union_left _
      ((Finset.mem_union.mp (hunion1.symm ▸ Finset.mem_univ e)).resolve_left he)))⟩
  by_cases hvS : v ∈ S
  · rw [← hunion1, Finset.sum_union hdisj1,
      sum_z2EdgeTerm_subEdgeSet_eq_zero G Sc φ (fun h => (Finset.mem_sdiff.mp h).right hvS),
      add_zero]
    exact (Finset.sum_congr rfl fun e he => by
      simp only [z2EdgeTerm, φ, he, ↓reduceIte]).trans (hK₁ v hvS)
  · rw [← (by simpa only [hSc_compl, hcut_Sc] using union_cut_compl_eq_univ G Sc :
        (ESc ∪ {e₁, e₂}) ∪ ES = Finset.univ),
      Finset.sum_union (by simpa only [hSc_compl, hcut_Sc] using disjoint_union_cut_compl G Sc),
      sum_z2EdgeTerm_subEdgeSet_eq_zero G S φ hvS, add_zero]
    have hmatch (e : Fin m) (he : e ∈ ESc ∪ {e₁, e₂}) : φ e = aut (φ₂ e) := by
      rcases Finset.mem_union.mp he with he | he
      · simp only [φ, Finset.disjoint_right.mp hdisj1 he, ↓reduceIte]
      · rcases Finset.mem_insert.mp he with rfl | he
        · simp [φ, haut_eq]
        · simp [φ, Finset.mem_singleton.mp he, ← heq₁, ← heq₂, haut_eq]
    rw [Finset.sum_congr rfl fun e he => show z2EdgeTerm G φ v e = aut (z2EdgeTerm G φ₂ v e) by
        simp only [z2EdgeTerm, hmatch e he, map_add, apply_ite aut, map_zero],
      ← map_sum aut, hK₂ v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩), map_zero]

/-! ### 5. Strong-induction driver for Jaeger's `8`-flow theorem -/

/-- Strong-induction reduction of Jaeger's `8`-flow theorem for arbitrary bridgeless multigraphs
to the `3`-edge-connected base case `h3conn`. -/
theorem jaeger_eight_flow_strong_ind
    (h3conn : ∀ {n m : ℕ}, 1 ≤ n → ∀ (G : FinLoopMultigraph n m),
      IsMultiKEdgeConn G 3 → HasNowhereZeroGroupFlow G Z2Cube) :
    ∀ (N : ℕ) {n m : ℕ} (G : FinLoopMultigraph n m),
      n + m ≤ N → IsBridgelessMulti G → HasNowhereZeroGroupFlow G Z2Cube := fun N => by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro n m G hnm hbr
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨fun e => Fin.elim0 e, fun _ => by simp, fun e => Fin.elim0 e⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun e => Fin.elim0 (G.tail e), fun v => Fin.elim0 v, fun e => Fin.elim0 (G.tail e)⟩
    have hih_m : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
        IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube :=
      fun G' _ hbr' => ih (n + _) (by omega) G' le_rfl hbr'
    by_cases hloop : IsLooplessMulti G
    swap
    · rcases not_forall.mp hloop with ⟨e₀, he₀⟩
      exact jaeger_step_loop G hbr e₀ (not_ne_iff.mp he₀) hih_m
    rcases em (∃ v₀ : Fin n, ∀ e : Fin m, G.tail e ≠ v₀ ∧ G.head e ≠ v₀) with ⟨v₀, hv₀⟩ | hiso
    · rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn) with ⟨n', rfl⟩
      exact jaeger_step_isolated G hbr v₀ hv₀ fun G' hbr' => ih (n' + m) (by omega) G' le_rfl hbr'
    by_cases h3 : IsMultiKEdgeConn G 3
    · exact h3conn hn G h3
    have ⟨S, hSne, hSuniv, hcut_lt⟩ : ∃ S : Finset (Fin n),
        S.Nonempty ∧ S ≠ Finset.univ ∧ cutMultiEdgeCount G S < 3 := by
      simpa only [IsMultiKEdgeConn, not_forall, not_le, exists_prop] using h3
    have hScne : (Finset.univ \ S).Nonempty :=
      Finset.sdiff_nonempty.mpr fun h => hSuniv (Finset.univ_subset_iff.mp h)
    by_cases hcut0 : cutMultiEdgeCount G S = 0
    · exact jaeger_step_zero_cut G hbr
        (fun v => by_contra fun h => hiso ⟨v, fun e => not_or.mp (not_exists.mp h e)⟩)
        S hSne hScne (Finset.card_eq_zero.mp hcut0) hih_m
    have hne1 := (isBridgelessMulti_iff_cut_ne_one G).mp hbr S
    rcases Finset.card_eq_two.mp (by omega : cutMultiEdgeCount G S = 2) with ⟨e₁, e₂, he₁₂, hcut_eq⟩
    rcases Finset.eq_empty_or_nonempty (subEdgeSet G S) with hES | hES
    · exact jaeger_step_suppress_two_cut G hbr hloop S he₁₂ hcut_eq hES hih_m
    · rcases Finset.eq_empty_or_nonempty (subEdgeSet G (Finset.univ \ S)) with hESc | hESc
      · exact jaeger_step_suppress_two_cut G hbr hloop (Finset.univ \ S) he₁₂
          ((cutMultiEdgeSet_sdiff_univ G S).trans hcut_eq) hESc hih_m
      · exact jaeger_step_glue_two_cut G hbr S hSne hScne he₁₂ hcut_eq hES hESc hih_m

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors.Internal
