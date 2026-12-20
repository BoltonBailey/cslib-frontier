/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Data.Rat.Floor

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Quantitative Pure-`ℚ` Erdős–Stone and Erdős–Simonovits Theorems

Strictly zero-`Real`, zero-`Complex` formalization of P. Erdős and A. H. Stone's (1946)
fundamental theorem of extremal graph theory with an explicit computable vertex-count threshold
`erdosStoneThreshold r t ε` over `ℚ`, together with P. Erdős and M. Simonovits's (1966)
chromatic-number Turán density pincer against Mathlib's `SimpleGraph.turanGraph` and
`SimpleGraph.turanNumber`.

## Main definitions

* `erdosStoneMinDegThreshold`, `erdosStoneThreshold`: explicit computable recursive vertex-count
  thresholds for the quantitative Erdős–Stone theorem.

## Main results

* `one_le_erdosStoneThreshold`: positivity of `erdosStoneThreshold r t ε`.
* `erdos_stone_quantitative`: explicit pure-`ℚ` Erdős–Stone blowup theorem.
* `erdos_simonovits_chromatic_pincer`: Erdős–Simonovits chromatic Turán density upper and lower
  bounds.

## References

* P. Erdős and A. H. Stone, *On the structure of linear graphs*, Bull. Amer. Math. Soc. 52, 1946.
* P. Erdős and M. Simonovits, *A limit theorem in graph theory*, Studia Sci. Math. Hungar. 1, 1966.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.SimpleGraph.ErdosStoneMoonMoser

open scoped BigOperators _root_.SimpleGraph

universe u v

/-- Explicit computable recursive minimum-degree vertex threshold `M(p, T, c)` for the Erdős–Stone
induction, where `c = ⌈2 / γ⌉₊` bounds the inverse excess density. -/
@[expose] def erdosStoneMinDegThreshold : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | 1, T, c => T * c ^ T
  | p + 2, T, c =>
      max (erdosStoneMinDegThreshold (p + 1) (T * c) c)
        (c * ((p + 2) * (T * c) + T * ((T * c).choose T) ^ (p + 2)))

/-- Explicit computable vertex-count threshold `N₀(r, t, ε)` for the quantitative pure-`ℚ`
Erdős–Stone theorem: `c * erdosStoneMinDegThreshold r t c` with
`c = ⌈2 / min (ε / 2) ((4 * r)⁻¹)⌉₊`. -/
@[expose] def erdosStoneThreshold (r t : ℕ) (ε : ℚ) : ℕ :=
  let c : ℕ := Nat.ceil (2 / min (ε / 2) (((4 * r : ℕ) : ℚ)⁻¹))
  c * erdosStoneMinDegThreshold r t c

private theorem one_le_erdosStoneMinDegThreshold :
    ∀ (p T c : ℕ), 1 ≤ T → 1 ≤ c → 1 ≤ erdosStoneMinDegThreshold p T c
  | 0, _, _, _, _ => le_rfl
  | 1, T, _, hT, hc => Nat.mul_pos hT (pow_pos hc T)
  | p + 2, T, c, hT, hc =>
      (one_le_erdosStoneMinDegThreshold (p + 1) (T * c) c (Nat.mul_pos hT hc) hc).trans
        (le_max_left _ _)

private theorem ceil_two_div_bounds {p : ℕ} (hp : 1 ≤ p) {γ : ℚ} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ ((4 * p : ℕ) : ℚ)⁻¹) :
    (2 : ℚ) ≤ (Nat.ceil (2 / γ) : ℚ) * γ ∧ 8 ≤ Nat.ceil (2 / γ) := by
  have hcγ : (2 : ℚ) ≤ (Nat.ceil (2 / γ) : ℚ) * γ := (div_le_iff₀ hγ_pos).mp (Nat.le_ceil _)
  have h1 : ((4 * p : ℕ) : ℚ) * γ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hγ_le (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  exact ⟨hcγ, by
    exact_mod_cast (by cast_nlinarith only [hcγ, h1, hp, hγ_pos] : (8 : ℚ) ≤ Nat.ceil (2 / γ))⟩

/-- Positivity of the explicit Erdős–Stone threshold `erdosStoneThreshold r t ε` for `r ≥ 1`,
`t ≥ 1`, and `ε > 0`. -/
theorem one_le_erdosStoneThreshold {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) {ε : ℚ} (hε : 0 < ε) :
    1 ≤ erdosStoneThreshold r t ε := by
  unfold erdosStoneThreshold
  set γ : ℚ := min (ε / 2) (((4 * r : ℕ) : ℚ)⁻¹)
  have ⟨_, hc8⟩ := ceil_two_div_bounds hr (γ := γ) (lt_min (by linarith) (by positivity))
    (min_le_right _ _)
  exact Nat.mul_pos (by omega) (one_le_erdosStoneMinDegThreshold r t _ ht (by omega))

private theorem erdos_stone_min_degree_base {T : ℕ} (hT : 1 ≤ T) {γ : ℚ} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ ((4 * 1 : ℕ) : ℚ)⁻¹) {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hm : T * (Nat.ceil (2 / γ)) ^ T ≤ Fintype.card V)
    (hdeg : ∀ v : V, γ * (Fintype.card V : ℚ) ≤ (G.degree v : ℚ)) :
    SimpleGraph.completeEquipartiteGraph 2 T ⊑ G := by
  classical
  set c : ℕ := Nat.ceil (2 / γ)
  set m : ℕ := Fintype.card V
  obtain ⟨hc_mul, hc8⟩ := ceil_two_div_bounds (p := 1) le_rfl hγ_pos hγ_le
  have hmc : T * c ≤ m := (Nat.mul_le_mul_left T (Nat.le_self_pow (by omega) c)).trans hm
  have hchoose_ge (v : V) : m.choose T ≤ c ^ T * (G.degree v).choose T := by
    have h2m : 2 * m ≤ c * G.degree v := by
      exact_mod_cast (by cast_nlinarith only [hc_mul, hdeg v] : (2 * m : ℚ) ≤ c * G.degree v)
    have hdv : 2 * T ≤ G.degree v := by nlinarith only [h2m, hmc, hc8]
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos T)
    rw [← mul_assoc, mul_comm T.factorial (c ^ T), mul_assoc]
    simp_rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    rw [show c ^ T = ∏ _j ∈ Finset.range T, c by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun j hj => by
      have := Finset.mem_range.mp hj
      nlinarith only [h2m, Nat.sub_le m j, show G.degree v ≤ 2 * (G.degree v - j) by omega]
  have hsum_nat : T * m.choose T ≤ ∑ v : V, (G.degree v).choose T :=
    Nat.le_of_mul_le_mul_left (((by ring : c ^ T * (T * m.choose T) = T * c ^ T * m.choose T) ▸
      Nat.mul_le_mul_right _ hm).trans <| by
        rw [Finset.mul_sum]
        simpa only [Finset.card_univ, smul_eq_mul] using
          Finset.card_nsmul_le_sum (Finset.univ : Finset V) _ (m.choose T) fun v _ => hchoose_ge v)
      (pow_pos (by omega) T)
  obtain ⟨A, hA_mem, hB_ge⟩ := Finset.exists_le_of_sum_le
    (Finset.powersetCard_nonempty.mpr
      ((Finset.card_univ (α := V)).symm ▸ (by nlinarith only [hmc, hc8, hT] : T ≤ Fintype.card V)))
    (f := fun _ => T)
    (g := fun A => (Finset.univ.filter fun v : V => A ⊆ G.neighborFinset v).card) <| by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, mul_comm]
      refine hsum_nat.trans_eq ?_
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter, show ((Finset.univ : Finset V).powersetCard T).filter
          (fun A => A ⊆ G.neighborFinset v) = (G.neighborFinset v).powersetCard T from
          Finset.ext fun A => by simp [Finset.mem_powersetCard, and_comm],
        Finset.card_powersetCard, SimpleGraph.degree]
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hB_ge
  exact SimpleGraph.completeEquipartiteGraph_succ_isContained_iff.mpr
    ⟨⟨{A}, Or.inl (Finset.card_singleton A),
      fun hP => Finset.mem_singleton.mp hP ▸ (Finset.mem_powersetCard.mp hA_mem).2,
      fun _ hP _ hQ hne => (hne (by simp_all)).elim⟩,
    B, hB_card, fun _ hP a ha b hb =>
      ((G.mem_neighborFinset b a).mp ((Finset.mem_filter.mp (hB_sub hb)).2
        (Finset.mem_singleton.mp hP ▸ ha))).symm⟩

private theorem card_good_vertices_ge {p T : ℕ} (hp : 1 ≤ p) (hT : 1 ≤ T)
    {γ : ℚ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ ((4 * (p + 1) : ℕ) : ℚ)⁻¹)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : Nat.ceil (2 / γ) * ((p + 1) * (T * Nat.ceil (2 / γ)) +
      T * ((T * Nat.ceil (2 / γ)).choose T) ^ (p + 1)) ≤ Fintype.card V)
    (hdeg : ∀ v : V, (1 - ((p + 1 : ℕ) : ℚ)⁻¹ + γ) * (Fintype.card V : ℚ) ≤ (G.degree v : ℚ))
    (K : G.CompleteEquipartiteSubgraph (p + 1) (T * Nat.ceil (2 / γ))) :
    T * ((T * Nat.ceil (2 / γ)).choose T) ^ (p + 1) ≤
      ((Finset.univ \ K.verts).filter fun w =>
        ∀ U ∈ K.parts, T ≤ (G.neighborFinset w ∩ U).card).card := by
  obtain ⟨hc_mul, hc8⟩ := ceil_two_div_bounds (p := p + 1) (by omega) hγ_pos hγ_le
  let c : ℕ := Nat.ceil (2 / γ)
  let S : ℕ := T * c
  let m : ℕ := Fintype.card V
  let W : Finset V := Finset.univ \ K.verts
  let Wbad : Finset V := W.filter fun w => ∃ U ∈ K.parts, (G.neighborFinset w ∩ U).card < T
  have hdbl : Wbad.card * (S - T) ≤ ∑ u ∈ K.verts, (W.filter fun w => ¬ G.Adj u w).card := by
    rw [← smul_eq_mul, show ∑ u ∈ K.verts, (W.filter fun w => ¬ G.Adj u w).card =
        ∑ w ∈ W, (K.verts.filter fun u => ¬ G.Adj u w).card by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm]
    refine (Finset.card_nsmul_le_sum Wbad _ _ fun w hw => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ W))
    obtain ⟨U, hU, hi_lt⟩ := (Finset.mem_filter.mp hw).2
    have h1 := K.card_mem_parts hU ▸ Finset.inter_comm U (G.neighborFinset w) ▸
      Finset.card_sdiff_add_card_inter U (G.neighborFinset w)
    have h2 := Finset.card_le_card (s := U \ G.neighborFinset w)
      (t := K.verts.filter fun u => ¬ G.Adj u w) fun u hu =>
        Finset.mem_filter.mpr ⟨K.mem_verts.mpr ⟨U, hU, (Finset.mem_sdiff.mp hu).1⟩, fun hadj =>
          (Finset.mem_sdiff.mp hu).2 ((G.mem_neighborFinset w u).mpr hadj.symm)⟩
    dsimp only [S, c]
    omega
  have hN_ub : ((Wbad.card * (S - T) : ℕ) : ℚ) ≤ (1 - ((p + 1 : ℕ) : ℚ) * γ) * S * m := by
    refine (Nat.cast_le.mpr hdbl).trans <| (Nat.cast_sum (R := ℚ) _ _).symm ▸
      (Finset.sum_le_card_nsmul K.verts _ ((((p + 1 : ℕ) : ℚ)⁻¹ - γ) * m) fun u _ => ?_).trans_eq ?_
    · have hle : (W.filter fun w => ¬ G.Adj u w).card + G.degree u ≤ Fintype.card V :=
        (Nat.add_le_add_right (Finset.card_le_card (s := W.filter fun w => ¬ G.Adj u w)
          (t := (G.neighborFinset u)ᶜ) fun w hw => Finset.mem_compl.mpr fun h =>
            (Finset.mem_filter.mp hw).2 ((G.mem_neighborFinset u w).mp h)) _).trans_eq <|
          G.card_neighborFinset_eq_degree u ▸ Finset.card_compl_add_card _
      cast_linarith only [hle, hdeg u]
    · rw [nsmul_eq_mul, K.card_verts, Nat.cast_mul]
      dsimp only [S, c]
      field_simp [(by positivity : ((p + 1 : ℕ) : ℚ) ≠ 0)]
  have hWbad_ub : (Wbad.card : ℚ) ≤ (1 - γ / 2) * (m : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub (Nat.le_mul_of_pos_right T (by omega) : T ≤ S)] at hN_ub
    have h1 : (1 - ((p + 1 : ℕ) : ℚ) * γ) * (S : ℚ) ≤ (1 - γ / 2) * ((S : ℚ) - T) :=
      sub_nonneg.mp <| (show (1 - γ / 2) * ((S : ℚ) - T) - (1 - ((p + 1 : ℕ) : ℚ) * γ) * (S : ℚ) =
          (T : ℚ) * (((p : ℚ) + 1 / 2) * ((c : ℚ) * γ) - 1 + γ / 2) by
        push_cast [S]
        ring) ▸ mul_nonneg (by positivity) (by cast_nlinarith only [hp, hc_mul, hγ_pos])
    exact le_of_mul_le_mul_right (hN_ub.trans
        ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)))
      (sub_pos.mpr <| Nat.cast_lt.mpr <|
        lt_mul_of_one_lt_right (a := T) (b := c) (by omega) (by omega))
  have hgood_card : (W.filter fun w => ∀ U ∈ K.parts, T ≤ (G.neighborFinset w ∩ U).card).card +
      Wbad.card + (p + 1) * S = m := by
    rw [← K.card_verts]
    exact (congrArg (· + K.verts.card) (by
      simpa only [Wbad, not_forall, exists_prop, not_le] using
        Finset.card_filter_add_card_filter_not (s := W)
          (fun w => ∀ U ∈ K.parts, T ≤ (G.neighborFinset w ∩ U).card))).trans <|
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K.verts)).trans Finset.card_univ
  rw [← Nat.cast_le (α := ℚ)]
  have h0 : (0 : ℚ) ≤ ((p + 1) * S : ℚ) + (T * (S.choose T) ^ (p + 1) : ℚ) := by positivity
  dsimp only [S, c, m] at hWbad_ub hgood_card h0 ⊢
  cast_nlinarith only [hm, hc_mul, hγ_pos, hWbad_ub, hgood_card, h0]

private theorem erdos_stone_min_degree_step {p T : ℕ} (hp : 1 ≤ p) (hT : 1 ≤ T)
    {γ : ℚ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ ((4 * (p + 1) : ℕ) : ℚ)⁻¹)
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : Nat.ceil (2 / γ) * ((p + 1) * (T * Nat.ceil (2 / γ)) +
      T * ((T * Nat.ceil (2 / γ)).choose T) ^ (p + 1)) ≤ Fintype.card V)
    (hdeg : ∀ v : V, (1 - ((p + 1 : ℕ) : ℚ)⁻¹ + γ) * (Fintype.card V : ℚ) ≤ (G.degree v : ℚ))
    (K : G.CompleteEquipartiteSubgraph (p + 1) (T * Nat.ceil (2 / γ))) :
    SimpleGraph.completeEquipartiteGraph (p + 2) T ⊑ G := by
  classical
  set c : ℕ := Nat.ceil (2 / γ)
  set S : ℕ := T * c
  obtain ⟨_, hc8⟩ := ceil_two_div_bounds (p := p + 1) (by omega) hγ_pos hγ_le
  have hK_parts : K.parts.card = p + 1 :=
    K.card_parts.resolve_right (Nat.mul_ne_zero (by omega) (by omega))
  let Wgood : Finset V := (Finset.univ \ K.verts).filter fun w =>
    ∀ U ∈ K.parts, T ≤ (G.neighborFinset w ∩ U).card
  let P := Fintype.piFinset fun U : {U // U ∈ K.parts} => U.val.powersetCard T
  have hP_card : P.card = (S.choose T) ^ (p + 1) := by
    rw [Fintype.card_piFinset]
    simp_rw [Finset.card_powersetCard, fun U : {U // U ∈ K.parts} => K.card_mem_parts U.property,
      Finset.prod_const, Finset.card_univ, Fintype.card_coe, hK_parts]
  let ψ (w : V) (U : {U // U ∈ K.parts}) : Finset V :=
    if h : T ≤ (G.neighborFinset w ∩ U.val).card then (Finset.exists_subset_card_eq h).choose
    else ∅
  have hψ_spec {w : V} (hw : w ∈ Wgood) (U : {U // U ∈ K.parts}) :
      ψ w U ⊆ G.neighborFinset w ∩ U.val ∧ (ψ w U).card = T := by
    simpa only [ψ, (Finset.mem_filter.mp hw).2 U.val U.property, ↓reduceDIte] using
      (Finset.exists_subset_card_eq ((Finset.mem_filter.mp hw).2 U.val U.property)).choose_spec
  obtain ⟨A, hA_mem, hB_ge⟩ := Finset.exists_le_of_sum_le
    (Finset.card_pos.mp <| hP_card ▸
      pow_pos (Nat.choose_pos (Nat.le_mul_of_pos_right _ (by omega))) _)
    (f := fun _ => T) (g := fun A => (Wgood.filter fun w => ψ w = A).card) (by
      rw [Finset.sum_const, smul_eq_mul, hP_card, mul_comm, ← Finset.card_eq_sum_card_fiberwise
        fun w hw => Fintype.mem_piFinset.mpr fun U => Finset.mem_powersetCard.mpr
          ⟨(hψ_spec hw U).1.trans Finset.inter_subset_right, (hψ_spec hw U).2⟩]
      exact card_good_vertices_ge hp hT hγ_pos hγ_le G hm hdeg K)
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hB_ge
  have hA (U : {U // U ∈ K.parts}) := Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hA_mem U)
  refine SimpleGraph.completeEquipartiteGraph_succ_isContained_iff.mpr
    ⟨{ parts := Finset.univ.image A
       card_parts := Or.inl <| by
         rw [Finset.card_image_of_injective (s := Finset.univ) (f := A) fun U₁ U₂ heq =>
             by_contra fun hne =>
               let ⟨a, ha⟩ := Finset.card_pos.mp ((hA U₁).2 ▸ hT)
               Finset.disjoint_left.mp
                 (K.disjoint U₁.property U₂.property (Subtype.coe_ne_coe.mpr hne))
                 ((hA U₁).1 ha) ((hA U₂).1 (heq ▸ ha)),
           Finset.card_univ, Fintype.card_coe, hK_parts]
       card_mem_parts := fun hP => (Finset.mem_image.mp hP).elim fun U h => h.2 ▸ (hA U).2
       isCompleteBetween := fun _ hP₁ _ hP₂ hne _ ha₁ _ ha₂ =>
         (Finset.mem_image.mp hP₁).elim fun U₁ h₁ => (Finset.mem_image.mp hP₂).elim fun U₂ h₂ =>
           K.isCompleteBetween U₁.property U₂.property
             (fun h => hne (h₁.2 ▸ h₂.2 ▸ congrArg A (Subtype.ext h)))
             ((hA U₁).1 (h₁.2 ▸ ha₁)) ((hA U₂).1 (h₂.2 ▸ ha₂)) },
      B, hB_card, fun _ hP a ha b hb => (Finset.mem_image.mp hP).elim fun U hU =>
        ((G.mem_neighborFinset b a).mp (Finset.mem_inter.mp ((hψ_spec (Finset.mem_filter.mp
          (hB_sub hb)).1 U).1 ((Finset.mem_filter.mp (hB_sub hb)).2.symm ▸ hU.2 ▸ ha))).1).symm⟩

private theorem erdos_stone_min_degree : ∀ (p : ℕ), 1 ≤ p →
    ∀ (T : ℕ), 1 ≤ T → ∀ (γ : ℚ), 0 < γ → γ ≤ ((4 * p : ℕ) : ℚ)⁻¹ →
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      erdosStoneMinDegThreshold p T (Nat.ceil (2 / γ)) ≤ Fintype.card V →
      (∀ v : V, (1 - (p : ℚ)⁻¹ + γ) * (Fintype.card V : ℚ) ≤ (G.degree v : ℚ)) →
      SimpleGraph.completeEquipartiteGraph (p + 1) T ⊑ G
  | 0, hp => by omega
  | 1, _ => fun T hT γ hγ_pos hγ_le _ _ G _ hm hdeg =>
    erdos_stone_min_degree_base hT hγ_pos hγ_le G hm fun v => by
      simpa only [Nat.cast_one, inv_one, sub_self, zero_add] using hdeg v
  | p + 2, _ => fun T hT γ hγ_pos hγ_le {V} _ G _ hm hdeg => by
    dsimp only [erdosStoneMinDegThreshold] at hm
    have ⟨_, hc8⟩ := ceil_two_div_bounds (p := p + 2) (by omega) hγ_pos hγ_le
    obtain ⟨K⟩ := SimpleGraph.completeEquipartiteGraph_isContained_iff.mp <|
      erdos_stone_min_degree (p + 1) (by omega) (T * Nat.ceil (2 / γ))
        (Nat.mul_pos (by omega) (by omega)) γ hγ_pos
        (hγ_le.trans <| (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (by exact_mod_cast (by omega : 4 * (p + 1) ≤ 4 * (p + 2)))) G
        (le_trans (le_max_left _ _) hm) fun v =>
          (mul_le_mul_of_nonneg_right (by
            linarith only [(inv_le_inv₀ (by positivity) (by positivity)).mpr
              (by exact_mod_cast (by omega : p + 1 ≤ p + 2) : ((p + 1 : ℕ) : ℚ) ≤ (p + 2 : ℕ))])
            (by positivity)).trans (hdeg v)
    exact erdos_stone_min_degree_step (by omega) hT hγ_pos hγ_le G
      (le_trans (le_max_right _ _) hm) hdeg K

private theorem erdos_stone_peeling {r t : ℕ} (hr : 1 ≤ r) {γ : ℚ} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ ((4 * r : ℕ) : ℚ)⁻¹) {M : ℕ} (hM_pos : 1 ≤ M)
    (hM : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      M ≤ Fintype.card V →
      (∀ v : V, (1 - (r : ℚ)⁻¹ + γ) * (Fintype.card V : ℚ) ≤ (G.degree v : ℚ)) →
      SimpleGraph.completeEquipartiteGraph (r + 1) t ⊑ G)
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn_ge : Nat.ceil (2 / γ) * M ≤ Fintype.card V) :
    ∀ (k : ℕ) (S : Finset V), S.card = k → M ≤ k →
      γ * ((Fintype.card V : ℚ) ^ 2) + (1 - (r : ℚ)⁻¹ + γ) * ((k : ℚ) ^ 2) -
        ((Fintype.card V - k : ℕ) : ℚ) ≤ 2 * ((G.induce (S : Set V)).edgeFinset.card : ℚ) →
      SimpleGraph.completeEquipartiteGraph (r + 1) t ⊑ G := by
  classical
  exact fun k => Nat.strongRecOn k fun k ih S hScard hMk hinv => by
    set n : ℕ := Fintype.card V
    set c : ℕ := Nat.ceil (2 / γ)
    set α : ℚ := 1 - (r : ℚ)⁻¹ + γ
    have hα_lt : α < 1 := by
      linarith only [hγ_le, (inv_lt_inv₀ (by positivity) (by positivity)).mpr
        (by exact_mod_cast (by omega : r < 4 * r) : (r : ℚ) < (4 * r : ℕ))]
    have hS_fcard : Fintype.card (S : Set V) = k := (Fintype.card_coe S).trans hScard
    by_cases hmindeg : ∀ v : {x : V // x ∈ (S : Set V)},
        α * (Fintype.card (S : Set V) : ℚ) ≤ ((G.induce (S : Set V)).degree v : ℚ)
    · exact (hM (G.induce (S : Set V)) (hS_fcard ▸ hMk) hmindeg).trans
        ⟨SimpleGraph.Copy.induce G (S : Set V)⟩
    · obtain ⟨v, hv_lt⟩ := not_forall.mp hmindeg
      rw [not_le, hS_fcard] at hv_lt
      have hk_gt_M : M < k := by_contra fun hle => by
        obtain rfl : M = k := by omega
        obtain ⟨hcγ, hc8⟩ := ceil_two_div_bounds hr hγ_pos hγ_le
        have hγn : 2 * (M : ℚ) ≤ γ * n := by cast_nlinarith only [hn_ge, hcγ, hγ_pos]
        have h2 : (M : ℚ) * (8 * M) ≤ (γ * n - 1) * n :=
          mul_le_mul (by cast_linarith only [hγn, hM_pos]) (by cast_nlinarith only [hn_ge, hc8])
            (by positivity) (by cast_linarith only [hγn, hM_pos])
        have hub : 2 * (G.induce (S : Set V)).edgeFinset.card ≤ M ^ 2 := by
          have h1 := Nat.choose_two_right (n := M) ▸ hS_fcard ▸
            (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
          nlinarith only [h1, Nat.mul_div_le (M * (M - 1)) 2, Nat.sub_le M 1]
        cast_nlinarith only [h2, hM_pos, hinv, hub, Nat.sub_le n M,
          show (0 : ℚ) ≤ α by
            linarith only [hγ_pos, inv_le_one_of_one_le₀ (by exact_mod_cast hr : (1 : ℚ) ≤ r)]]
      let S' : Finset V := S.erase v.val
      have hk_le_n : k ≤ n := hScard ▸ Finset.card_le_univ S
      have hedge : (G.induce (S' : Set V)).edgeFinset.card + (G.induce (S : Set V)).degree v =
          (G.induce (S : Set V)).edgeFinset.card := by
        have h1 := SimpleGraph.Iso.card_edgeFinset_eq (⟨⟨fun x =>
              ⟨⟨x.val, Finset.mem_of_mem_erase x.property⟩,
                fun h => (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val h)⟩,
            fun y => ⟨y.val.val,
              Finset.mem_erase.mpr ⟨fun h => y.property (Subtype.ext h), y.val.property⟩⟩,
            fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩ :
          G.induce (S' : Set V) ≃g
            (G.induce (S : Set V)).induce ({v}ᶜ : Set {x : V // x ∈ (S : Set V)}))
        rw [SimpleGraph.card_edgeFinset_induce_compl_singleton,
          SimpleGraph.card_edgeFinset_deleteIncidenceSet] at h1
        have := (G.induce (S : Set V)).degree_le_card_edgeFinset v
        omega
      exact ih (k - 1) (by omega) S' (by rw [Finset.card_erase_of_mem v.property, hScard])
        (by omega) (by
          rw [show n - (k - 1) = n - k + 1 by omega, Nat.cast_add, Nat.cast_one,
            Nat.cast_sub (by omega : 1 ≤ k)]
          cast_nlinarith only [hedge, hv_lt, hinv, hα_lt])

/-- P. Erdős and A. H. Stone's (1946) fundamental theorem of extremal graph theory (quantitative,
pure `ℚ`, zero `Real`): for every `r ≥ 1`, `t ≥ 1`, and rational `ε > 0`, every graph `G` on at
least `erdosStoneThreshold r t ε` vertices with `2 * |E(G)| ≥ (1 - 1 / r + ε) * |V(G)| ^ 2`
contains a copy of `SimpleGraph.completeEquipartiteGraph (r + 1) t`. -/
theorem erdos_stone_quantitative {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) {ε : ℚ} (hε : 0 < ε)
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : erdosStoneThreshold r t ε ≤ Fintype.card V)
    (hedge : (1 - (r : ℚ)⁻¹ + ε) * ((Fintype.card V : ℚ) ^ 2) ≤ 2 * (G.edgeFinset.card : ℚ)) :
    SimpleGraph.completeEquipartiteGraph (r + 1) t ⊑ G := by
  unfold erdosStoneThreshold at hn
  set γ : ℚ := min (ε / 2) (((4 * r : ℕ) : ℚ)⁻¹)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by positivity)
  obtain ⟨_, hc8⟩ := ceil_two_div_bounds hr hγ_pos (min_le_right _ _)
  exact erdos_stone_peeling hr hγ_pos (min_le_right _ _)
    (one_le_erdosStoneMinDegThreshold r t (Nat.ceil (2 / γ)) ht (by omega))
    (erdos_stone_min_degree r hr t ht γ hγ_pos (min_le_right _ _)) G hn (Fintype.card V)
    Finset.univ Finset.card_univ (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hn) (by
      have hedge_univ : (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card =
          G.edgeFinset.card := by
        classical
        convert G.card_edgeFinset_induce_of_support_subset
          (s := ((Finset.univ : Finset V) : Set V)) (by simp)
      rw [Nat.sub_self, Nat.cast_zero, sub_zero, hedge_univ]
      nlinarith only [hedge, min_le_left (ε / 2) (((4 * r : ℕ) : ℚ)⁻¹),
        sq_nonneg (Fintype.card V : ℚ)])

/-- P. Erdős and M. Simonovits's (1966) chromatic-number Turán density pincer (pure `ℚ`): for any
finite graph `H` of exact chromatic number `r + 1` (`1 ≤ r`), (a) for every `ε > 0`, all
sufficiently large `H`-free graphs satisfy `2 * |E(G)| < (1 - 1 / r + ε) * |V(G)| ^ 2`, and
(b) for every `n : ℕ`, `SimpleGraph.turanGraph n r` is `H`-free with
`2 * SimpleGraph.turanNumber n r ≥ (1 - 1 / r) * n ^ 2 - r`. -/
theorem erdos_simonovits_chromatic_pincer {W : Type v} [Finite W] (H : SimpleGraph W)
    {r : ℕ} (hr : 1 ≤ r) (hcol : H.Colorable (r + 1)) (hnocol : ¬ H.Colorable r) :
    (∀ ε : ℚ, 0 < ε → ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → H.Free G →
        2 * (G.edgeFinset.card : ℚ) < (1 - (r : ℚ)⁻¹ + ε) * ((Fintype.card V : ℚ) ^ 2)) ∧
    (∀ n : ℕ, H.Free (SimpleGraph.turanGraph n r) ∧
      (1 - (r : ℚ)⁻¹) * ((n : ℚ) ^ 2) - (r : ℚ) ≤
        2 * (SimpleGraph.turanNumber n r : ℚ)) := by
  let _ : Fintype W := Fintype.ofFinite W
  refine ⟨fun ε hε => ?_, fun n => ?_⟩
  · have ht : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr <|
      not_isEmpty_iff.mp fun _ => hnocol (SimpleGraph.Colorable.of_isEmpty r)
    refine ⟨erdosStoneThreshold r (Fintype.card W) ε, one_le_erdosStoneThreshold hr ht hε,
      fun G _ hN₀ hfree => lt_of_not_ge fun hge => ?_⟩
    obtain ⟨col⟩ := hcol
    exact hfree ((SimpleGraph.isContained_completeEquipartiteGraph_of_colorable col (Fintype.card W)
      (fun _ => Fintype.card_subtype_le _)).trans (erdos_stone_quantitative.{u} hr ht hε G hN₀ hge))
  · refine ⟨fun ⟨f⟩ => hnocol ⟨SimpleGraph.Coloring.mk
      (fun w => ⟨(f w).val % r, Nat.mod_lt (f w).val (by omega)⟩)
      (fun hadj heq => f.toHom.map_adj hadj (congrArg Fin.val heq))⟩, ?_⟩
    set m : ℕ := n % r
    have hsub : n ^ 2 - m ^ 2 = r * ((n / r) * (r * (n / r) + 2 * m)) :=
      Nat.sub_eq_of_eq_add <| by
        have : n = r * (n / r) + m := (Nat.div_add_mod n r).symm
        nlinarith only [this]
    have ⟨c, hc⟩ : 2 ∣ (n / r) * (r * (n / r) + 2 * m) * (r - 1) := by
      rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(n / (k + k)) * (k * (n / (k + k)) + m) * (k + k - 1), by ring⟩
      · refine ⟨(n / (2 * k + 1)) * ((2 * k + 1) * (n / (2 * k + 1)) + 2 * m) * k, ?_⟩
        rw [Nat.add_sub_cancel]
        ring
    have h2r : 2 * r * SimpleGraph.turanNumber n r =
        (n ^ 2 - m ^ 2) * (r - 1) + r * (m * (m - 1)) := by
      rw [SimpleGraph.turanNumber_eq, mul_add, hsub, mul_assoc r _ (r - 1), hc, ← mul_assoc r 2 c,
        mul_comm r 2, Nat.mul_div_cancel_left c (by omega), Nat.choose_two_right,
        show 2 * r * (m * (m - 1) / 2) = r * (m * (m - 1) / 2 * 2) by ring,
        Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self m)]
    have hq : 2 * (r : ℚ) * (SimpleGraph.turanNumber n r : ℚ) =
        ((n : ℚ) ^ 2 - m ^ 2) * (r - 1) + r * (m * (m - 1)) := by
      have hm2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.mod_le n r) 2
      have := congrArg (Nat.cast (R := ℚ)) h2r
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        Nat.cast_sub hm2, Nat.cast_sub hr] at this
      simpa only [show (m : ℚ) * ((m - 1 : ℕ) : ℚ) = m * (m - 1) by cases m <;> simp] using this
    rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℚ) < r)]
    field_simp [(by positivity : (r : ℚ) ≠ 0)]
    nlinarith only [hq, sq_nonneg (2 * (m : ℚ) - r), sq_nonneg (r : ℚ)]

end Cslib.SimpleGraph.ErdosStoneMoonMoser
