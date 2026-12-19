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

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Finset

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
  | 1, T, c, hT, hc => by
    simp only [erdosStoneMinDegThreshold]
    have : 1 ≤ c ^ T := Nat.one_le_pow _ _ (by omega)
    nlinarith
  | p + 2, T, c, hT, hc => by
    simp only [erdosStoneMinDegThreshold]
    exact le_trans (one_le_erdosStoneMinDegThreshold (p + 1) (T * c) c
      (Nat.mul_pos (by omega) (by omega)) hc) (le_max_left _ _)

private theorem ceil_two_div_bounds {p : ℕ} (hp : 1 ≤ p) {γ : ℚ} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ ((4 * p : ℕ) : ℚ)⁻¹) :
    (2 : ℚ) ≤ (Nat.ceil (2 / γ) : ℚ) * γ ∧ 8 ≤ Nat.ceil (2 / γ) := by
  have hce : (2 : ℚ) / γ ≤ (Nat.ceil (2 / γ) : ℚ) := Nat.le_ceil _
  have hcγ : (2 : ℚ) ≤ (Nat.ceil (2 / γ) : ℚ) * γ := by
    have := (div_le_iff₀ hγ_pos).mp hce
    linarith
  have hγ4 : γ ≤ (4 : ℚ)⁻¹ := le_trans hγ_le <| (inv_le_inv₀ (by positivity) (by positivity)).mpr <|
    by exact_mod_cast (by omega : 4 ≤ 4 * p)
  exact ⟨hcγ, by exact_mod_cast (by nlinarith : (8 : ℚ) ≤ (Nat.ceil (2 / γ) : ℚ))⟩

/-- Positivity of the explicit Erdős–Stone threshold `erdosStoneThreshold r t ε` for `r ≥ 1`,
`t ≥ 1`, and `ε > 0`. -/
theorem one_le_erdosStoneThreshold {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) {ε : ℚ} (hε : 0 < ε) :
    1 ≤ erdosStoneThreshold r t ε := by
  unfold erdosStoneThreshold
  set γ : ℚ := min (ε / 2) (((4 * r : ℕ) : ℚ)⁻¹)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by positivity)
  have ⟨_, hc8⟩ := ceil_two_div_bounds hr hγ_pos (min_le_right _ _)
  have hM_pos := one_le_erdosStoneMinDegThreshold r t (Nat.ceil (2 / γ)) ht (by omega)
  nlinarith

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
  have hmc : T * c ≤ m := by
    have : c ≤ c ^ T := (pow_one c).symm.trans_le (Nat.pow_le_pow_right (by omega) hT)
    nlinarith
  have hchoose_ge : ∀ v : V, (m.choose T : ℚ) ≤ (c : ℚ) ^ T * ((G.degree v).choose T : ℚ) := by
    intro v
    have hdv_q : γ * (m : ℚ) ≤ (G.degree v : ℚ) := hdeg v
    have hdv_2T : 2 * T ≤ G.degree v := by
      have : (2 * T : ℚ) ≤ (G.degree v : ℚ) := by cast_nlinarith [hmc, hc_mul, hdv_q]
      exact_mod_cast this
    have hprod_lb : ((m : ℚ) / (c : ℚ)) ^ T ≤
        (T.factorial : ℚ) * ((G.degree v).choose T : ℚ) := by
      have hdesc : (T.factorial : ℚ) * ((G.degree v).choose T : ℚ) =
          ∏ j ∈ Finset.range T, ((G.degree v - j : ℕ) : ℚ) := by
        norm_cast
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      rw [hdesc]
      calc
        ((m : ℚ) / (c : ℚ)) ^ T = ∏ _j ∈ Finset.range T, ((m : ℚ) / (c : ℚ)) := by
          rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ j ∈ Finset.range T, ((G.degree v - j : ℕ) : ℚ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
          have hjT : j < T := Finset.mem_range.mp hj
          rw [Nat.cast_sub (by omega : j ≤ G.degree v)]
          have hmc_div : (m : ℚ) / (c : ℚ) ≤ (G.degree v : ℚ) / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity : (0 : ℚ) < 2)]
            nlinarith
          cast_linarith [hjT, hdv_2T, hmc_div]
    have hprod_ub : (T.factorial : ℚ) * (m.choose T : ℚ) ≤ (m : ℚ) ^ T := by
      norm_cast
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      simpa only [Finset.card_range] using
        Finset.prod_le_pow_card (Finset.range T) (fun j => m - j) m (fun j _ => Nat.sub_le m j)
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℚ) < (c : ℚ) ^ T)] at hprod_lb
    exact le_of_mul_le_mul_left (by nlinarith)
      (by exact_mod_cast Nat.factorial_pos T : (0 : ℚ) < T.factorial)
  have hsum_nat : T * m.choose T ≤ ∑ v : V, (G.degree v).choose T := by
    have hsum_q : (m : ℚ) * (m.choose T : ℚ) ≤
        (c : ℚ) ^ T * ∑ v : V, ((G.degree v).choose T : ℚ) := by
      rw [Finset.mul_sum]
      calc
        (m : ℚ) * (m.choose T : ℚ) = ∑ _v : V, (m.choose T : ℚ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ v : V, (c : ℚ) ^ T * ((G.degree v).choose T : ℚ) :=
          Finset.sum_le_sum fun v _ => hchoose_ge v
    have hmul_le : (c : ℚ) ^ T * ((T : ℚ) * (m.choose T : ℚ)) ≤
        (c : ℚ) ^ T * ∑ v : V, ((G.degree v).choose T : ℚ) := by
      have : (0 : ℚ) ≤ (m.choose T : ℚ) := by positivity
      cast_nlinarith [hm, hsum_q]
    exact_mod_cast le_of_mul_le_mul_left hmul_le (by positivity : (0 : ℚ) < (c : ℚ) ^ T)
  have hdouble : ∑ A ∈ (Finset.univ : Finset V).powersetCard T,
      (Finset.univ.filter fun v : V => A ⊆ G.neighborFinset v).card =
        ∑ v : V, (G.degree v).choose T := by
    have hrhs (v : V) : (G.degree v).choose T =
        ∑ A ∈ (Finset.univ : Finset V).powersetCard T,
          if A ⊆ G.neighborFinset v then 1 else 0 := by
      rw [← Finset.card_filter, show ((Finset.univ : Finset V).powersetCard T).filter
          (fun A => A ⊆ G.neighborFinset v) = (G.neighborFinset v).powersetCard T by
          ext A; simp [Finset.mem_powersetCard, and_comm],
        Finset.card_powersetCard, SimpleGraph.degree]
    sum_ring [Finset.card_filter, hrhs]
  have hpow_ne : ((Finset.univ : Finset V).powersetCard T).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos (by nlinarith)
  obtain ⟨A, hA_mem, hB_ge⟩ := Finset.exists_le_of_sum_le hpow_ne (f := fun _ => T)
    (g := fun A => (Finset.univ.filter fun v : V => A ⊆ G.neighborFinset v).card) (by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, mul_comm,
        hdouble]
      exact hsum_nat)
  have hA_card : A.card = T := (Finset.mem_powersetCard.mp hA_mem).2
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hB_ge
  have hAB : G.IsCompleteBetween (A : Set V) (B : Set V) := fun a ha b hb =>
    ((G.mem_neighborFinset b a).mp ((Finset.mem_filter.mp (hB_sub hb)).2 ha)).symm
  have hAB_ne : A ≠ B := fun heq => by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact G.loopless.irrefl a (hAB ha (heq ▸ ha))
  refine SimpleGraph.completeEquipartiteGraph_isContained_iff.mpr
    ⟨⟨{A, B}, Or.inl (Finset.card_pair hAB_ne), ?_, ?_⟩⟩
  · intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> assumption
  · intro P hP Q hQ hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hP hQ
    rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl
    · exact (hne rfl).elim
    · exact hAB
    · exact hAB.symm
    · exact (hne rfl).elim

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
  let c : ℕ := Nat.ceil (2 / γ)
  let S : ℕ := T * c
  let m : ℕ := Fintype.card V
  obtain ⟨hc_mul, hc8⟩ := ceil_two_div_bounds (p := p + 1) (by omega) hγ_pos hγ_le
  have hS_pos : 0 < S := Nat.mul_pos (by omega) (by omega)
  have hTS : T ≤ S := Nat.le_mul_of_pos_right T (by omega)
  let W : Finset V := Finset.univ \ K.verts
  let Wbad : Finset V := W.filter fun w => ∃ U ∈ K.parts, (G.neighborFinset w ∩ U).card < T
  let N : Finset (V × V) := (K.verts ×ˢ W).filter fun uw => ¬ G.Adj uw.1 uw.2
  have hN_ub : (N.card : ℚ) ≤ (1 - ((p + 1 : ℕ) : ℚ) * γ) * (S : ℚ) * (m : ℚ) := by
    have hN_sum : N.card = ∑ u ∈ K.verts, (W.filter fun w => ¬ G.Adj u w).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
    have hterm : ∀ u ∈ K.verts,
        ((W.filter fun w => ¬ G.Adj u w).card : ℚ) ≤ (((p + 1 : ℕ) : ℚ)⁻¹ - γ) * (m : ℚ) := by
      intro u _
      have hsub : W.filter (fun w => ¬ G.Adj u w) ⊆ Finset.univ \ G.neighborFinset u := fun w hw =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
          fun hnb => (Finset.mem_filter.mp hw).2 ((G.mem_neighborFinset u w).mp hnb)⟩
      have hcard_le : (W.filter fun w => ¬ G.Adj u w).card + G.degree u ≤ m := by
        have hdeg_eq : (G.neighborFinset u).card = G.degree u := G.card_neighborFinset_eq_degree u
        have huniv : (Finset.univ : Finset V).card = m := Finset.card_univ
        finset_card [hsub, hdeg_eq, huniv]
      dsimp only [m] at hcard_le ⊢
      cast_linarith [hcard_le, hdeg u]
    rw [hN_sum, Nat.cast_sum]
    calc
      ∑ u ∈ K.verts, ((W.filter fun w => ¬ G.Adj u w).card : ℚ)
          ≤ ∑ _u ∈ K.verts, ((((p + 1 : ℕ) : ℚ)⁻¹ - γ) * (m : ℚ)) := Finset.sum_le_sum hterm
      _ = (K.verts.card : ℚ) * ((((p + 1 : ℕ) : ℚ)⁻¹ - γ) * (m : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (1 - ((p + 1 : ℕ) : ℚ) * γ) * (S : ℚ) * (m : ℚ) := by
            rw [K.card_verts, Nat.cast_mul]
            dsimp only [S, c]
            field_simp [(by positivity : ((p + 1 : ℕ) : ℚ) ≠ 0)]
  have hN_lb : (Wbad.card : ℚ) * ((S : ℚ) - (T : ℚ)) ≤ (N.card : ℚ) := by
    have hN_sum : N.card = ∑ w ∈ W, (K.verts.filter fun u => ¬ G.Adj u w).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      exact Finset.sum_congr rfl fun w _ => (Finset.card_filter _ _).symm
    have hterm : ∀ w ∈ Wbad, S - T ≤ (K.verts.filter fun u => ¬ G.Adj u w).card := by
      intro w hw
      obtain ⟨U, hU, hi_lt⟩ := (Finset.mem_filter.mp hw).2
      have hsub : U \ (G.neighborFinset w ∩ U) ⊆ K.verts.filter fun u => ¬ G.Adj u w := fun u hu =>
        Finset.mem_filter.mpr ⟨K.mem_verts.mpr ⟨U, hU, (Finset.mem_sdiff.mp hu).1⟩, fun hadj =>
          (Finset.mem_sdiff.mp hu).2
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr hadj.symm,
              (Finset.mem_sdiff.mp hu).1⟩)⟩
      have hU_card : U.card = S := K.card_mem_parts hU
      finset_card [hsub, hU_card, hi_lt]
    have hnat : Wbad.card * (S - T) ≤ N.card := by
      rw [hN_sum, ← smul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ W))
    have hq := Nat.cast_le (α := ℚ).mpr hnat
    rwa [Nat.cast_mul, Nat.cast_sub hTS] at hq
  set x : ℚ := ((p + 1 : ℕ) : ℚ) * γ
  have hx_le : x ≤ (4 : ℚ)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hγ_le
      (by positivity : (0 : ℚ) ≤ ((4 * (p + 1) : ℕ) : ℚ))
    rw [mul_inv_cancel₀ (by positivity)] at h1
    dsimp only [x]
    cast_linarith [h1]
  have hγx : γ ≤ x := by
    dsimp only [x]
    cast_nlinarith [show 1 ≤ p + 1 by omega, hγ_pos]
  have hST_lb : (1 - x / 2) * (S : ℚ) ≤ (S : ℚ) - (T : ℚ) := by
    have hT_le : (T : ℚ) ≤ (γ / 2) * (S : ℚ) := by
      dsimp only [S, c]
      cast_nlinarith [hc_mul, show (0 : ℚ) ≤ T by positivity]
    nlinarith [show (0 : ℚ) ≤ S by positivity]
  have hWbad_ub : (Wbad.card : ℚ) ≤ (1 - γ / 2) * (m : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_left hST_lb (by positivity : (0 : ℚ) ≤ Wbad.card)
    have h2 : (1 - x) * (S : ℚ) * (m : ℚ) ≤
        ((1 - x / 2) * (m : ℚ)) * ((1 - x / 2) * (S : ℚ)) := by
      nlinarith [sq_nonneg (x / 2), show (0 : ℚ) ≤ (S : ℚ) * (m : ℚ) by positivity]
    have hWbad_x : (Wbad.card : ℚ) ≤ (1 - x / 2) * (m : ℚ) :=
      le_of_mul_le_mul_right ((h1.trans hN_lb).trans (hN_ub.trans h2))
        (mul_pos (by linarith) (by exact_mod_cast hS_pos))
    nlinarith [show (0 : ℚ) ≤ m by positivity]
  have hgood_eq :
      (W.filter fun w => ∀ U ∈ K.parts, T ≤ (G.neighborFinset w ∩ U).card) = W \ Wbad := by
    ext w
    simp only [Wbad, Finset.mem_filter, Finset.mem_sdiff, not_and, not_exists, not_lt]
    exact ⟨fun ⟨hw, hall⟩ => ⟨hw, fun _ U hU => hall U hU⟩, fun ⟨hw, hall⟩ => ⟨hw, hall hw⟩⟩
  have hgood_card : (W \ Wbad).card + Wbad.card + (p + 1) * S = m := by
    have hKv : K.verts.card = (p + 1) * S := K.card_verts
    have huniv : (Finset.univ : Finset V).card = m := Finset.card_univ
    have hsub : Wbad ⊆ Finset.univ \ K.verts := Finset.filter_subset _ _
    dsimp only [W]
    finset_card [hKv, huniv, hsub]
  have hgood_q : (T * (S.choose T) ^ (p + 1) : ℚ) ≤ ((W \ Wbad).card : ℚ) := by
    have h0 : (0 : ℚ) ≤ ((p + 1) * S : ℚ) + (T * (S.choose T) ^ (p + 1) : ℚ) := by positivity
    dsimp only [S, c, m] at hWbad_ub hgood_card h0 ⊢
    cast_nlinarith [hm, hc_mul, hWbad_ub, hgood_card, h0]
  change T * (S.choose T) ^ (p + 1) ≤
    (W.filter fun w => ∀ U ∈ K.parts, T ≤ (G.neighborFinset w ∩ U).card).card
  rw [hgood_eq]
  exact_mod_cast hgood_q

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
  have hS_ne : S ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hTS : T ≤ S := Nat.le_mul_of_pos_right T (by omega)
  have hK_parts : K.parts.card = p + 1 := K.card_parts.resolve_right hS_ne
  let Wgood : Finset V := (Finset.univ \ K.verts).filter fun w =>
    ∀ U ∈ K.parts, T ≤ (G.neighborFinset w ∩ U).card
  have hWgood_ge : T * (S.choose T) ^ (p + 1) ≤ Wgood.card :=
    card_good_vertices_ge hp hT hγ_pos hγ_le G hm hdeg K
  let P : Finset (∀ U : {U // U ∈ K.parts}, Finset V) :=
    Fintype.piFinset fun U => U.val.powersetCard T
  have hP_card : P.card = (S.choose T) ^ (p + 1) := by
    rw [Fintype.card_piFinset]
    simp_rw [Finset.card_powersetCard, fun U : {U // U ∈ K.parts} => K.card_mem_parts U.property,
      Finset.prod_const, Finset.card_univ, Fintype.card_coe, hK_parts]
  have hP_ne : P.Nonempty := by
    rw [← Finset.card_pos, hP_card]
    exact pow_pos (Nat.choose_pos hTS) _
  let ψ : V → (∀ U : {U // U ∈ K.parts}, Finset V) := fun w U =>
    if h : T ≤ (G.neighborFinset w ∩ U.val).card then
      Classical.choose (Finset.exists_subset_card_eq h)
    else ∅
  have hψ_spec : ∀ w ∈ Wgood, ∀ U : {U // U ∈ K.parts},
      ψ w U ⊆ G.neighborFinset w ∩ U.val ∧ (ψ w U).card = T := fun w hw U => by
    have hge : T ≤ (G.neighborFinset w ∩ U.val).card := (Finset.mem_filter.mp hw).2 U.val U.property
    simpa only [ψ, hge, ↓reduceDIte] using Classical.choose_spec (Finset.exists_subset_card_eq hge)
  have hψ_mem : ∀ w ∈ Wgood, ψ w ∈ P := fun w hw => Fintype.mem_piFinset.mpr fun U =>
    Finset.mem_powersetCard.mpr ⟨(hψ_spec w hw U).1.trans Finset.inter_subset_right,
      (hψ_spec w hw U).2⟩
  obtain ⟨A, hA_mem, hB_ge⟩ := Finset.exists_le_of_sum_le hP_ne (f := fun _ => T)
    (g := fun A => (Wgood.filter fun w => ψ w = A).card) (by
      rw [Finset.sum_const, smul_eq_mul, hP_card, mul_comm,
        ← Finset.card_eq_sum_card_fiberwise hψ_mem]
      exact hWgood_ge)
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hB_ge
  have hA_sub : ∀ U : {U // U ∈ K.parts}, A U ⊆ U.val := fun U =>
    (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hA_mem U)).1
  have hA_card : ∀ U : {U // U ∈ K.parts}, (A U).card = T := fun U =>
    (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hA_mem U)).2
  have hA_inj : Function.Injective A := fun U₁ U₂ heq => by_contra fun hne => by
    have hpos : 0 < (A U₁).card := by rw [hA_card U₁]; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    exact Finset.disjoint_left.mp (K.disjoint U₁.property U₂.property (Subtype.coe_ne_coe.mpr hne))
      (hA_sub U₁ ha) (hA_sub U₂ (heq ▸ ha))
  let K' : G.CompleteEquipartiteSubgraph (p + 1) T :=
    { parts := Finset.univ.image A
      card_parts := Or.inl <| by
        rw [Finset.card_image_of_injective _ hA_inj, Finset.card_univ, Fintype.card_coe, hK_parts]
      card_mem_parts := fun hP => by
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hP
        exact hA_card U
      isCompleteBetween := fun P₁ hP₁ P₂ hP₂ hne a₁ ha₁ a₂ ha₂ => by
        obtain ⟨U₁, _, rfl⟩ := Finset.mem_image.mp hP₁
        obtain ⟨U₂, _, rfl⟩ := Finset.mem_image.mp hP₂
        have hUne : U₁.val ≠ U₂.val := fun h => hne (congrArg A (Subtype.ext h))
        exact K.isCompleteBetween U₁.property U₂.property hUne (hA_sub U₁ ha₁) (hA_sub U₂ ha₂) }
  refine SimpleGraph.completeEquipartiteGraph_succ_isContained_iff.mpr ⟨K', B, hB_card, ?_⟩
  intro P hP a ha b hb
  obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨hbW, hψb⟩ := Finset.mem_filter.mp (hB_sub hb)
  have ha' := (hψ_spec b hbW U).1 (hψb.symm ▸ ha)
  exact ((G.mem_neighborFinset b a).mp (Finset.mem_inter.mp ha').1).symm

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
    have hγ_prev : γ ≤ ((4 * (p + 1) : ℕ) : ℚ)⁻¹ := le_trans hγ_le <|
      (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (by exact_mod_cast (by omega : 4 * (p + 1) ≤ 4 * (p + 2)))
    have ⟨_, hc8⟩ := ceil_two_div_bounds (p := p + 2) (by omega) hγ_pos hγ_le
    have hdeg_prev : ∀ v : V,
        (1 - ((p + 1 : ℕ) : ℚ)⁻¹ + γ) * (Fintype.card V : ℚ) ≤ (G.degree v : ℚ) := fun v => by
      have hinv : (((p + 2 : ℕ) : ℚ))⁻¹ ≤ (((p + 1 : ℕ) : ℚ))⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (by exact_mod_cast (by omega : p + 1 ≤ p + 2))
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (hdeg v)
    obtain ⟨K⟩ := SimpleGraph.completeEquipartiteGraph_isContained_iff.mp <|
      erdos_stone_min_degree (p + 1) (by omega) (T * Nat.ceil (2 / γ))
        (Nat.mul_pos (by omega) (by omega)) γ hγ_pos hγ_prev G
        (le_trans (le_max_left _ _) hm) hdeg_prev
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
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hScard hMk hinv
    set n : ℕ := Fintype.card V
    set c : ℕ := Nat.ceil (2 / γ)
    set α : ℚ := 1 - (r : ℚ)⁻¹ + γ
    have hα_lt : α < 1 := by
      have : ((4 * r : ℕ) : ℚ)⁻¹ < (r : ℚ)⁻¹ :=
        (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast (by omega : r < 4 * r))
      linarith
    have hS_fcard : Fintype.card (S : Set V) = k := by
      change Fintype.card {x : V // x ∈ S} = k
      rw [Fintype.card_coe, hScard]
    by_cases hmindeg : ∀ v : {x : V // x ∈ (S : Set V)},
        α * (Fintype.card (S : Set V) : ℚ) ≤ ((G.induce (S : Set V)).degree v : ℚ)
    · exact (hM (G.induce (S : Set V)) (hS_fcard ▸ hMk) hmindeg).trans
        ⟨SimpleGraph.Copy.induce G (S : Set V)⟩
    · push Not at hmindeg
      obtain ⟨v, hv_lt⟩ := hmindeg
      rw [hS_fcard] at hv_lt
      have hk_gt_M : M < k := by_contra fun hle => by
        have hkM : k = M := by omega
        obtain ⟨hcγ, hc8⟩ := ceil_two_div_bounds hr hγ_pos hγ_le
        have hα_nn : (0 : ℚ) ≤ α := by
          have : (r : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hr)
          linarith
        have hsub_le : ((n - M : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.sub_le n M
        have hbig : (M : ℚ) ^ 2 < γ * (n : ℚ) ^ 2 + α * (M : ℚ) ^ 2 - ((n - M : ℕ) : ℚ) := by
          have hγn : 2 * (M : ℚ) ≤ γ * (n : ℚ) := by cast_nlinarith [hn_ge, hcγ]
          have h2 : (M : ℚ) * ((c : ℚ) * (M : ℚ)) ≤ (γ * (n : ℚ) - 1) * (n : ℚ) :=
            mul_le_mul (by cast_linarith [hγn, hM_pos]) (by exact_mod_cast hn_ge)
              (by positivity) (by cast_linarith [hγn, hM_pos])
          cast_nlinarith [h2, hc8, hM_pos, hsub_le, hα_nn]
        have hub : 2 * ((G.induce (S : Set V)).edgeFinset.card : ℚ) ≤ (M : ℚ) ^ 2 := by
          have h1 := (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
          rw [hS_fcard, hkM, Nat.choose_two_right] at h1
          have h2 : 2 * (G.induce (S : Set V)).edgeFinset.card ≤ M * (M - 1) :=
            (Nat.mul_le_mul_left 2 h1).trans (Nat.mul_div_le (M * (M - 1)) 2)
          exact_mod_cast h2.trans ((Nat.mul_le_mul_left M (Nat.sub_le M 1)).trans_eq (sq M).symm)
        rw [hkM] at hinv
        linarith
      let S' : Finset V := S.erase v.val
      have hk_le_n : k ≤ n := hScard ▸ Finset.card_le_univ S
      let eErase : G.induce (S' : Set V) ≃g
          (G.induce (S : Set V)).induce ({v}ᶜ : Set {x : V // x ∈ (S : Set V)}) :=
        { toFun := fun x => ⟨⟨x.val, Finset.mem_of_mem_erase x.property⟩,
            fun h => (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val h)⟩
          invFun := fun y =>
            ⟨y.val.val, Finset.mem_erase.mpr ⟨fun h => y.property (Subtype.ext h), y.val.property⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      have hedge : (G.induce (S' : Set V)).edgeFinset.card + (G.induce (S : Set V)).degree v =
          (G.induce (S : Set V)).edgeFinset.card := by
        have h1 := eErase.card_edgeFinset_eq
        rw [SimpleGraph.card_edgeFinset_induce_compl_singleton,
          SimpleGraph.card_edgeFinset_deleteIncidenceSet] at h1
        have h2 := (G.induce (S : Set V)).degree_le_card_edgeFinset v
        omega
      have hsub_step : ((n - (k - 1) : ℕ) : ℚ) = ((n - k : ℕ) : ℚ) + 1 := by
        exact_mod_cast (by omega : n - (k - 1) = n - k + 1)
      have hk1_q : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
      have hinv' : γ * ((n : ℚ) ^ 2) + α * (((k - 1 : ℕ) : ℚ) ^ 2) -
          ((n - (k - 1) : ℕ) : ℚ) ≤ 2 * ((G.induce (S' : Set V)).edgeFinset.card : ℚ) := by
        rw [hsub_step, hk1_q]
        cast_nlinarith [hedge, hv_lt, hinv, hα_lt]
      exact ih (k - 1) (by omega) S' (by rw [Finset.card_erase_of_mem v.property, hScard])
        (by omega) hinv'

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
  have hγ_le : γ ≤ ((4 * r : ℕ) : ℚ)⁻¹ := min_le_right _ _
  have h2γ_le : 2 * γ ≤ ε := by have := min_le_left (ε / 2) (((4 * r : ℕ) : ℚ)⁻¹); linarith
  obtain ⟨_, hc8⟩ := ceil_two_div_bounds hr hγ_pos hγ_le
  set M : ℕ := erdosStoneMinDegThreshold r t (Nat.ceil (2 / γ))
  have hM_pos : 1 ≤ M := one_le_erdosStoneMinDegThreshold r t (Nat.ceil (2 / γ)) ht (by omega)
  have hM_le : M ≤ Fintype.card V := le_trans (Nat.le_mul_of_pos_left M (by omega)) hn
  have hedge_univ : (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card =
      G.edgeFinset.card := by
    classical
    convert G.card_edgeFinset_induce_of_support_subset
      (s := ((Finset.univ : Finset V) : Set V)) (by simp only [Finset.coe_univ, Set.subset_univ])
  have hinv : γ * ((Fintype.card V : ℚ) ^ 2) +
      (1 - (r : ℚ)⁻¹ + γ) * ((Fintype.card V : ℚ) ^ 2) -
        ((Fintype.card V - Fintype.card V : ℕ) : ℚ) ≤
      2 * ((G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card : ℚ) := by
    rw [Nat.sub_self, Nat.cast_zero, sub_zero, hedge_univ]
    have : (0 : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 := by positivity
    nlinarith
  exact erdos_stone_peeling hr hγ_pos hγ_le hM_pos
    (erdos_stone_min_degree r hr t ht γ hγ_pos hγ_le) G hn (Fintype.card V)
    Finset.univ Finset.card_univ hM_le hinv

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
  constructor
  · intro ε hε
    have ht : 1 ≤ Fintype.card W := by_contra fun h0 =>
      hnocol (have : IsEmpty W := Fintype.card_eq_zero_iff.mp (by omega)
        SimpleGraph.Colorable.of_isEmpty r)
    refine ⟨erdosStoneThreshold r (Fintype.card W) ε, one_le_erdosStoneThreshold hr ht hε, ?_⟩
    intro V _ G _ hN₀ hfree
    by_contra hge
    push Not at hge
    obtain ⟨col⟩ := hcol
    exact hfree ((SimpleGraph.isContained_completeEquipartiteGraph_of_colorable col (Fintype.card W)
      (fun _ => Fintype.card_subtype_le _)).trans (erdos_stone_quantitative.{u} hr ht hε G hN₀ hge))
  · intro n
    refine ⟨fun ⟨f⟩ => hnocol ⟨SimpleGraph.Coloring.mk
      (fun w => ⟨(f w).val % r, Nat.mod_lt (f w).val (by omega)⟩)
      (fun hadj heq => f.toHom.map_adj hadj (congrArg Fin.val heq))⟩, ?_⟩
    set m : ℕ := n % r
    set q : ℕ := n / r
    have hdiv : r * q + m = n := Nat.div_add_mod n r
    have hm_le_r : m ≤ r := le_of_lt (Nat.mod_lt n (by omega))
    have hm_le_n : m ≤ n := Nat.mod_le n r
    have hdvd2r : 2 * r ∣ (n ^ 2 - m ^ 2) * (r - 1) := by
      have hsq_sub : n ^ 2 - m ^ 2 = r * (q * (r * q + 2 * m)) := by
        have : n ^ 2 = r * (q * (r * q + 2 * m)) + m ^ 2 := by rw [← hdiv]; ring
        omega
      rw [hsq_sub]
      obtain ⟨k, hk⟩ : 2 ∣ q * (r * q + 2 * m) * (r - 1) := by
        rcases Nat.even_or_odd q with ⟨k, hq⟩ | ⟨k, hq⟩
        · exact ⟨k * (r * (k + k) + 2 * m) * (r - 1), by rw [hq]; ring⟩
        · rcases Nat.even_or_odd r with ⟨j, hrj⟩ | ⟨j, hrj⟩
          · exact ⟨(2 * k + 1) * (j * (2 * k + 1) + m) * (j + j - 1), by rw [hq, hrj]; ring⟩
          · exact ⟨(2 * k + 1) * (r * (2 * k + 1) + 2 * m) * j, by
              rw [hq, show r - 1 = 2 * j by omega]; ring⟩
      exact ⟨k, by rw [mul_assoc r, hk]; ring⟩
    have h2r_tn : 2 * r * SimpleGraph.turanNumber n r =
        (n ^ 2 - m ^ 2) * (r - 1) + r * (m * (m - 1)) := by
      rw [SimpleGraph.turanNumber_eq, mul_add, Nat.mul_div_cancel' hdvd2r]
      have hch : 2 * m.choose 2 = m * (m - 1) := by
        rw [Nat.choose_two_right, mul_comm 2,
          Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self m)]
      change (n ^ 2 - m ^ 2) * (r - 1) + 2 * r * m.choose 2 = _
      rw [show 2 * r * m.choose 2 = r * (2 * m.choose 2) by ring, hch]
    have h2r_q : 2 * (r : ℚ) * (SimpleGraph.turanNumber n r : ℚ) =
        ((n : ℚ) ^ 2 - (m : ℚ) ^ 2) * ((r : ℚ) - 1) + (r : ℚ) * ((m : ℚ) * ((m : ℚ) - 1)) := by
      have hmm_q : ((m * (m - 1) : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) := by
        cases m with
        | zero => norm_num
        | succ m' => rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m' + 1), Nat.cast_one]
      have hcast := congrArg (fun k : ℕ => (k : ℚ)) h2r_tn
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
        Nat.cast_sub (Nat.pow_le_pow_left hm_le_n 2), Nat.cast_sub hr, Nat.cast_pow,
        Nat.cast_one] at hcast
      rw [hcast, ← hmm_q, Nat.cast_mul]
    rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℚ) < r)]
    have hLHS : (r : ℚ) * ((1 - (r : ℚ)⁻¹) * ((n : ℚ) ^ 2) - (r : ℚ)) =
        ((r : ℚ) - 1) * ((n : ℚ) ^ 2) - (r : ℚ) ^ 2 := by
      field_simp [(by positivity : (r : ℚ) ≠ 0)]
    cast_nlinarith [hLHS, h2r_q, hm_le_r]

end Cslib.SimpleGraph.ErdosStoneMoonMoser
