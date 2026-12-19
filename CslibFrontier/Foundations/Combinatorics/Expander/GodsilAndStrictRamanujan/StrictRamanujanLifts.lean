/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.InterlacingFamilies
public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava
public import CslibFrontier.Init

import CslibFrontier.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan.ForestMatchingPoly
import CslibFrontier.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan.HeilmannLieb
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity-Free Edge-Signing Interlacing Families and Strict Bipartite Ramanujan `2`-Lifts

Proves without regularity that uniform edge signings form an interlacing family
(`signedAdj_charpoly_isInterlacingFamily`), extracts a signing with all eigenvalues strictly below
`2 √(d - 1)` (and `|r| < 2 √(d - 1)` when bipartite, `exists_signing_charpoly_roots_lt`), defines
`IsStrictRamanujanBipartite`, and constructs infinite connected `d`-regular strictly Ramanujan
bipartite families (`exists_strict_bipartite_ramanujan_family`, `3 ≤ d`).

## References

* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite Ramanujan
  Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/

public section

namespace Cslib.InterlacingFamilies

open Finset Matrix Polynomial
open scoped BigOperators

section RegularityFreeEdgeSigning

/-- Product-weighted expectation polynomial over `Fin m → Bool` with Bernoulli parameters `t`. -/
private noncomputable def boolWeightedPoly {m : ℕ}
    (f : (Fin m → Bool) → Polynomial ℝ) (t : Fin m → ℝ) : Polynomial ℝ :=
  ∑ σ : Fin m → Bool, Polynomial.C (∏ j : Fin m, if σ j then t j else 1 - t j) * f σ

/-- Deterministic parameter vector `t j = if σ j then 1 else 0` recovers `f σ`. -/
private theorem boolWeightedPoly_indicator {m : ℕ}
    (f : (Fin m → Bool) → Polynomial ℝ) (σ : Fin m → Bool) :
    boolWeightedPoly f (fun j => if σ j then 1 else 0) = f σ := by
  dsimp only [boolWeightedPoly]
  rw [Finset.sum_eq_single σ]
  · have hp1 : (∏ j : Fin m, if σ j then (if σ j then (1 : ℝ) else 0)
        else 1 - if σ j then 1 else 0) = 1 :=
      Finset.prod_eq_one fun j _ => by cases σ j <;> norm_num
    rw [hp1, map_one, one_mul]
  · intro σ' _ hne
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
    have hp0 : (∏ j : Fin m, if σ' j then (if σ j then (1 : ℝ) else 0)
        else 1 - if σ j then 1 else 0) = 0 :=
      Finset.prod_eq_zero (mem_univ j₀) (by cases h1 : σ' j₀ <;> cases h2 : σ j₀ <;> simp_all)
    rw [hp0, map_zero, zero_mul]
  · intro hnot
    exact absurd (mem_univ σ) hnot

/-- `boolWeightedPoly f` is affine in each coordinate `t j₀`. -/
private theorem boolWeightedPoly_update_affine {m : ℕ}
    (f : (Fin m → Bool) → Polynomial ℝ) (t : Fin m → ℝ) (j₀ : Fin m) (s : ℝ) :
    Polynomial.C (1 - s) * boolWeightedPoly f (Function.update t j₀ 0) +
        Polynomial.C s * boolWeightedPoly f (Function.update t j₀ 1) =
      boolWeightedPoly f (Function.update t j₀ s) := by
  dsimp only [boolWeightedPoly]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add]
  congr 2
  rw [← Finset.mul_prod_erase univ _ (mem_univ j₀),
    ← Finset.mul_prod_erase univ _ (mem_univ j₀),
    ← Finset.mul_prod_erase univ _ (mem_univ j₀)]
  have hrest : ∀ (v : ℝ) (j : Fin m), j ∈ (univ : Finset (Fin m)).erase j₀ →
      (if σ j then Function.update t j₀ v j else 1 - Function.update t j₀ v j) =
        (if σ j then Function.update t j₀ s j else 1 - Function.update t j₀ s j) := fun v j hj => by
    have hne := Finset.ne_of_mem_erase hj
    update_simp
  rw [Finset.prod_congr rfl (hrest 0), Finset.prod_congr rfl (hrest 1)]
  update_simp
  cases σ j₀ <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> ring

/-- Uniform `prefixAvgPoly` on `Fin m → Bool` equals `boolWeightedPoly` with deterministic prefix
`τ` and `1 / 2` on the suffix. -/
private theorem prefixAvgPoly_uniform_bool_eq {m r : ℕ} (hr : r ≤ m)
    (f : (Fin m → Bool) → Polynomial ℝ) (τ : (j : Fin r) → Bool) :
    prefixAvgPoly (fun _ : Fin m => Bool) (fun _ _ => (1 / 2 : ℝ)) f hr τ =
      boolWeightedPoly f
        (fun j => if h : j.val < r then (if τ ⟨j.val, h⟩ then 1 else 0) else 1 / 2) := by
  let t : Fin m → ℝ := fun j => if h : j.val < r then (if τ ⟨j.val, h⟩ then 1 else 0) else 1 / 2
  let embedRest (rest : {j : Fin m // r ≤ j.val} → Bool) : Fin m → Bool :=
    fun j => if h : j.val < r then τ ⟨j.val, h⟩ else rest ⟨j, Nat.le_of_not_lt h⟩
  have hemb_inj : Function.Injective embedRest := fun r₁ r₂ heq => funext fun j => by
    have hj := congrFun heq j.val
    simp only [embedRest, dite_eq_right (Nat.not_lt.mpr j.property)] at hj
    exact hj
  dsimp only [prefixAvgPoly, boolWeightedPoly]
  rw [← Finset.sum_subset (s₁ := univ.image embedRest) (subset_univ _) ?_,
    Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
  · refine Finset.sum_congr rfl fun rest _ => ?_
    congr 2
    conv_rhs =>
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j : Fin m => j.val < r)]
    have hlow1 : (∏ j ∈ univ.filter (fun j : Fin m => j.val < r),
        if embedRest rest j then t j else 1 - t j) = 1 :=
      Finset.prod_eq_one fun j hj => by
        have hlt : j.val < r := (mem_filter.mp hj).2
        simp only [embedRest, t, dite_eq_left hlt]
        cases τ ⟨j.val, hlt⟩ <;> norm_num
    rw [hlow1, one_mul]
    refine Finset.prod_bij (fun j _ => j.val)
      (fun j _ => mem_filter.mpr ⟨mem_univ _, Nat.not_lt.mpr j.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, Nat.le_of_not_lt (mem_filter.mp hj).2⟩, mem_univ _, rfl⟩)
      fun j _ => by
        have hnot : ¬ j.val.val < r := Nat.not_lt.mpr j.property
        simp only [embedRest, dite_eq_right hnot]
        cases rest j <;> norm_num
  · intro σ _ hnot_img
    have hex_bad : ∃ j : Fin m, ∃ hj : j.val < r, σ j ≠ τ ⟨j.val, hj⟩ := by
      by_contra hall_ok
      push Not at hall_ok
      apply hnot_img
      refine mem_image.mpr ⟨fun j => σ j.val, mem_univ _, funext fun j => ?_⟩
      by_cases hj : j.val < r
      · simp [embedRest, dite_eq_left hj, hall_ok j hj]
      · simp [embedRest, dite_eq_right hj]
    obtain ⟨j₀, hj₀, hne₀⟩ := hex_bad
    have hp0 : (∏ j : Fin m, if σ j then t j else 1 - t j) = 0 :=
      Finset.prod_eq_zero (mem_univ j₀) (by
        simp only [t, dite_eq_left hj₀]
        cases h1 : σ j₀ <;> cases h2 : τ ⟨j₀.val, hj₀⟩ <;> simp_all)
    rw [hp0, map_zero, zero_mul]

/-- Extending a prefix `τ` by `a : Bool` updates coordinate `⟨r, hr⟩` of the Bernoulli vector. -/
private theorem prefixAvgPoly_extendPrefix_bool_eq {m r : ℕ} (hr : r < m)
    (f : (Fin m → Bool) → Polynomial ℝ) (τ : (j : Fin r) → Bool) (a : Bool) :
    prefixAvgPoly (fun _ : Fin m => Bool) (fun _ _ => (1 / 2 : ℝ)) f
        (Nat.succ_le_of_lt hr) (extendPrefix (S := fun _ : Fin m => Bool) hr τ a) =
      boolWeightedPoly f (Function.update
        (fun j : Fin m => if h : j.val < r then (if τ ⟨j.val, h⟩ then 1 else 0) else 1 / 2)
        ⟨r, hr⟩ (if a then 1 else 0)) := by
  rw [prefixAvgPoly_uniform_bool_eq]
  congr 1
  funext j
  by_cases hlt : j.val < r
  · have hlt1 : j.val < r + 1 := by omega
    have hne : j ≠ ⟨r, hr⟩ := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
    update_simp
    simp only [dite_eq_left hlt, dite_eq_left hlt1, extendPrefix]
  · by_cases heq : j.val = r
    · have hj : j = ⟨r, hr⟩ := Fin.ext heq
      subst hj
      update_simp
      simp [extendPrefix]
    · have hnot1 : ¬ j.val < r + 1 := by omega
      have hne : j ≠ ⟨r, hr⟩ := Fin.ne_of_val_ne heq
      update_simp
      simp only [dite_eq_right hlt, dite_eq_right hnot1]

/-- Updating a prefix Bernoulli vector by `s ∈ [0, 1]` stays in `[0, 1]` coordinatewise. -/
private theorem boolPrefixParam_update_bounds {m r : ℕ} (hr : r < m)
    (τ : (j : Fin r) → Bool) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let t : Fin m → ℝ := Function.update
      (fun j : Fin m => if h : j.val < r then (if τ ⟨j.val, h⟩ then (1 : ℝ) else 0) else 1 / 2)
      ⟨r, hr⟩ s
    (∀ j, 0 ≤ t j) ∧ (∀ j, t j ≤ 1) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · by_cases hj : j = ⟨r, hr⟩
    · subst hj
      update_simp
      exact hs0
    · update_simp
      split_ifs <;> norm_num
  · by_cases hj : j = ⟨r, hr⟩
    · subst hj
      update_simp
      exact hs1
    · update_simp
      split_ifs <;> norm_num

/-- Extend a bitvector on `Fin m` via `eEquiv` to a total edge signing on `Sym2 V`. -/
private def edgeSignOf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (eEquiv : Fin m ≃ {e : Sym2 V // e ∈ G.edgeFinset})
    (σ : Fin m → Bool) (e : Sym2 V) : Bool :=
  if h : e ∈ G.edgeFinset then σ (eEquiv.symm ⟨e, h⟩) else false

/-- Regularity-free real-rootedness of product-weighted signed adjacency characteristic
polynomials. -/
private theorem weighted_signedAdj_isRealRooted {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (eEquiv : Fin m ≃ {e : Sym2 V // e ∈ G.edgeFinset})
    (t : Fin m → ℝ) (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∀ j, t j ≤ 1) :
    let W_poly : Polynomial ℝ :=
      boolWeightedPoly
        (fun σ => (Cslib.Ramanujan.signedAdjMatrix G (edgeSignOf G eEquiv σ)).charpoly) t
    IsRealRooted W_poly ∧ W_poly.natDegree = Fintype.card V := by
  intro W_poly
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  let tE : E → ℝ := fun e => t (eEquiv.symm e)
  obtain ⟨hmon, hdeg, hroots⟩ := Cslib.Ramanujan.weighted_signedAdj_charpoly_roots_card G tE
    (fun e => ht0 (eEquiv.symm e)) (fun e => ht1 (eEquiv.symm e))
  have hW_eq : W_poly = ∑ s : E → Bool,
      Polynomial.C (∏ e : E, if s e then tE e else 1 - tE e) *
        (Cslib.Ramanujan.signedAdjMatrix G
          (fun e => if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false)).charpoly := by
    dsimp only [W_poly, boolWeightedPoly, edgeSignOf]
    refine Fintype.sum_equiv (Equiv.arrowCongr eEquiv (Equiv.refl Bool)) _ _ fun σ => ?_
    congr 2
    exact Fintype.prod_equiv eEquiv _ _ fun j => by simp [tE]
  rw [hW_eq]
  exact ⟨⟨hmon, hroots.trans hdeg.symm⟩, hdeg⟩

end RegularityFreeEdgeSigning

/-- Regularity-free uniform edge-signing interlacing family
[Marcus, Spielman, and Srivastava, Section 5][MarcusSpielmanSrivastava2015]. -/
theorem signedAdj_charpoly_isInterlacingFamily {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (eEquiv : Fin m ≃ {e : Sym2 V // e ∈ G.edgeFinset}) :
    IsInterlacingFamily (fun _ : Fin m => Bool) (fun _ _ => (1 / 2 : ℝ))
      (fun σ => (Cslib.Ramanujan.signedAdjMatrix G
        (fun e => if h : e ∈ G.edgeFinset then σ (eEquiv.symm ⟨e, h⟩) else false)).charpoly)
      (Fintype.card V) := by
  let f (σ : Fin m → Bool) : Polynomial ℝ :=
    (Cslib.Ramanujan.signedAdjMatrix G (edgeSignOf G eEquiv σ)).charpoly
  refine ⟨fun _ _ => by norm_num, fun _ => by norm_num, fun σ => ?_, fun r hr τ => ?_⟩
  · change IsRealRooted (f σ) ∧ (f σ).natDegree = Fintype.card V
    rw [← boolWeightedPoly_indicator f σ]
    exact weighted_signedAdj_isRealRooted G eEquiv _
      (fun j => by cases σ j <;> norm_num) (fun j => by cases σ j <;> norm_num)
  · let t₀ : Fin m → ℝ :=
      fun j => if h : j.val < r then (if τ ⟨j.val, h⟩ then 1 else 0) else 1 / 2
    let ps (a : Bool) :=
      prefixAvgPoly (fun _ : Fin m => Bool) (fun _ _ => (1 / 2 : ℝ)) f
        (Nat.succ_le_of_lt hr) (extendPrefix (S := fun _ : Fin m => Bool) hr τ a)
    change HasCommonInterlacer ps
    rw [hasCommonInterlacer_iff_convex_isRealRooted ps fun a => by
      dsimp only [ps]
      rw [prefixAvgPoly_extendPrefix_bool_eq hr f τ a]
      have hb := boolPrefixParam_update_bounds hr τ (s := if a then 1 else 0)
        (by cases a <;> norm_num) (by cases a <;> norm_num)
      exact (weighted_signedAdj_isRealRooted G eEquiv _ hb.1 hb.2).2]
    intro α hα_nn hα_pos
    rw [Fintype.sum_bool] at hα_pos ⊢
    set S_α := α true + α false
    let s_r := α true / S_α
    have hsr0 : 0 ≤ s_r := div_nonneg (hα_nn true) hα_pos.le
    have hsr1 : s_r ≤ 1 := (div_le_one hα_pos).mpr (by linarith [hα_nn false])
    have h1_sr : 1 - s_r = α false / S_α := by
      dsimp only [s_r]
      rw [sub_eq_iff_eq_add, ← add_div, add_comm, div_self hα_pos.ne']
    have hcomb_eq : Polynomial.C S_α⁻¹ * ∑ i : Bool, Polynomial.C (α i) * ps i =
        boolWeightedPoly f (Function.update t₀ ⟨r, hr⟩ s_r) := by
      rw [Fintype.sum_bool]
      dsimp only [ps]
      rw [prefixAvgPoly_extendPrefix_bool_eq hr f τ true,
        prefixAvgPoly_extendPrefix_bool_eq hr f τ false]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [← boolWeightedPoly_update_affine f t₀ ⟨r, hr⟩ s_r, h1_sr, mul_add, ← mul_assoc,
        ← mul_assoc, ← map_mul, ← map_mul, inv_mul_eq_div, inv_mul_eq_div]
      ring
    rw [hcomb_eq]
    have hb := boolPrefixParam_update_bounds hr τ hsr0 hsr1
    exact (weighted_signedAdj_isRealRooted G eEquiv _ hb.1 hb.2).1

/-- Regularity-free strict `< 2 √(d - 1)` signing theorem
[Marcus, Spielman, and Srivastava, Section 5][MarcusSpielmanSrivastava2015]. -/
theorem exists_signing_charpoly_roots_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) :
    ∃ s : Sym2 V → Bool,
      (∀ r ∈ (Cslib.Ramanujan.signedAdjMatrix G s).charpoly.roots,
        r < 2 * Real.sqrt ((d : ℝ) - 1)) ∧
      (Nonempty (G.Coloring Bool) →
        ∀ r ∈ (Cslib.Ramanujan.signedAdjMatrix G s).charpoly.roots,
          |r| < 2 * Real.sqrt ((d : ℝ) - 1)) := by
  by_cases hV0 : Fintype.card V = 0
  · have h1 : (Cslib.Ramanujan.signedAdjMatrix G (fun _ => false)).charpoly = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero
        (Cslib.Ramanujan.signedAdjMatrix G (fun _ => false)).charpoly_monic
        ((Cslib.Ramanujan.signedAdjMatrix G (fun _ => false)).charpoly_natDegree_eq_dim.trans hV0)
    exact ⟨fun _ => false,
      fun r hr => absurd (h1 ▸ hr) (by simp),
      fun _ r hr => absurd (h1 ▸ hr) (by simp)⟩
  · classical
    let E := {e : Sym2 V // e ∈ G.edgeFinset}
    let m := Fintype.card E
    let eEquiv : Fin m ≃ E := (Fintype.equivFin E).symm
    have hn1 : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hV0
    obtain ⟨⟨σ, hσ_max⟩, _⟩ :=
      (signedAdj_charpoly_isInterlacingFamily G eEquiv).exists_leaf_maxRoot_le_and_minRoot_ge hn1
    have hexp_eq : expectedPoly (fun _ : Fin m => Bool) (fun _ _ => (1 / 2 : ℝ))
          (fun σ => (Cslib.Ramanujan.signedAdjMatrix G (edgeSignOf G eEquiv σ)).charpoly) =
        Cslib.Ramanujan.matchingPoly G := by
      dsimp only [expectedPoly, edgeSignOf]
      have hprod_c : (∏ _j : Fin m, (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ G.edgeFinset.card := by
        rw [Finset.prod_const, card_fin, show m = G.edgeFinset.card by simp [m, E]]
      simp only [hprod_c]
      rw [← Finset.mul_sum, ← Cslib.Ramanujan.expected_charpoly_signedAdj_eq_matchingPoly G]
      congr 1
      refine Fintype.sum_equiv (Equiv.arrowCongr eEquiv (Equiv.refl Bool)) _ _ fun _ => rfl
    rw [show expectedPoly (fun _ : Fin m => Bool) (fun _ _ => (1 / 2 : ℝ))
          (fun σ => (Cslib.Ramanujan.signedAdjMatrix G
            (fun e => if h : e ∈ G.edgeFinset then σ (eEquiv.symm ⟨e, h⟩) else false)).charpoly) =
          Cslib.Ramanujan.matchingPoly G from hexp_eq] at hσ_max
    obtain ⟨hmp_rr, hmp_deg, _⟩ := matchingPoly_isRealRooted_and_interlaces G
    have hmax_lt : maxRoot (Cslib.Ramanujan.matchingPoly G) < 2 * Real.sqrt ((d : ℝ) - 1) :=
      (abs_lt.mp (abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly G hd hdeg
        (mem_roots_minRoot_and_maxRoot hmp_rr (hmp_deg ▸ hn1)).2.1)).2
    have hupper : ∀ r ∈ (Cslib.Ramanujan.signedAdjMatrix G (edgeSignOf G eEquiv σ)).charpoly.roots,
        r < 2 * Real.sqrt ((d : ℝ) - 1) := fun r hr =>
      lt_of_le_of_lt ((minRoot_le_and_le_maxRoot hr).2.trans hσ_max) hmax_lt
    refine ⟨edgeSignOf G eEquiv σ, hupper, fun ⟨c⟩ r hr => abs_lt.mpr ⟨?_, hupper r hr⟩⟩
    have hneg := hupper (-r)
      (Cslib.Ramanujan.neg_mem_roots_signedAdj_of_coloring G (edgeSignOf G eEquiv σ) c hr)
    linarith

/-- Strict bipartite Ramanujan predicate (`γ < 2 √(d - 1)` on all nontrivial modes). -/
@[expose] def IsStrictRamanujanBipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  G.IsRegularOfDegree d ∧
  ∃ (c : G.Coloring Bool) (γ : ℝ),
    0 ≤ γ ∧ γ < 2 * Real.sqrt ((d : ℝ) - 1) ∧
    ∀ f : V → ℝ,
      (∑ v : V, f v = 0) →
      (∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) →
      |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ γ * (f ⬝ᵥ f)

section StrictRamanujanLifts

private theorem exists_strict_quad_bound_of_charpoly_roots_lt {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) {B : ℝ} (hB : 0 < B)
    (hroots : ∀ r ∈ A.charpoly.roots, |r| < B) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < B ∧ ∀ f : V → ℝ, |f ⬝ᵥ (A *ᵥ f)| ≤ γ * (f ⬝ᵥ f) := by
  classical
  let S := A.charpoly.roots.toFinset
  by_cases hS : S.Nonempty
  · have ⟨r₀, hr₀⟩ := hS
    refine ⟨S.sup' hS (fun r => |r|),
      (abs_nonneg r₀).trans (Finset.le_sup' (fun r => |r|) hr₀),
      (Finset.sup'_lt_iff hS).mpr fun r hr => hroots r (Multiset.mem_toFinset.mp hr),
      Cslib.Ramanujan.abs_dotProduct_mulVec_le_of_charpoly_roots hA fun r hr =>
        Finset.le_sup' (fun r => |r|) (Multiset.mem_toFinset.mpr hr)⟩
  · exact ⟨0, le_rfl, hB,
      Cslib.Ramanujan.abs_dotProduct_mulVec_le_of_charpoly_roots hA fun r hr =>
        absurd ⟨r, Multiset.mem_toFinset.mpr hr⟩ hS⟩

private theorem isRamanujanBipartite_of_strict {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h : IsStrictRamanujanBipartite G d) :
    Cslib.Ramanujan.IsRamanujanBipartite G d := by
  obtain ⟨hreg, c, γ, _, hγ_lt, hquad⟩ := h
  exact ⟨hreg, c, fun f hf1 hf2 => (hquad f hf1 hf2).trans
    (mul_le_mul_of_nonneg_right hγ_lt.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))⟩

/-- `twoLift` preserves `IsStrictRamanujanBipartite` (`2 ≤ d`). -/
private theorem isStrictRamanujanBipartite_twoLift {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hR : IsStrictRamanujanBipartite G d) :
    ∃ s : Sym2 V → Bool, ∀ [DecidableRel (Cslib.Ramanujan.twoLift G s).Adj],
      IsStrictRamanujanBipartite (Cslib.Ramanujan.twoLift G s) d := by
  classical
  obtain ⟨hreg, c, γ_G, hγG_nn, hγG_lt, hquad⟩ := hR
  obtain ⟨s, _, hs_bip⟩ := exists_signing_charpoly_roots_lt G hd2 (fun v => (hreg v).le)
  have hBpos : (0 : ℝ) < 2 * Real.sqrt ((d : ℝ) - 1) := by
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))
    positivity
  obtain ⟨γ_s, _, hγs_lt, hAs_bound⟩ := exists_strict_quad_bound_of_charpoly_roots_lt
    (Cslib.Ramanujan.signedAdjMatrix_isSymm G s) hBpos (hs_bip ⟨c⟩)
  refine ⟨s, fun {_} => ?_⟩
  let γ' : ℝ := max γ_G γ_s
  obtain ⟨hreg_lift, c_lift, hquad_lift⟩ :=
    Cslib.Ramanujan.twoLift_bipartite_rayleigh_bound G hreg c
      (fun f hf1 hf2 => (hquad f hf1 hf2).trans
        (mul_le_mul_of_nonneg_right (le_max_left γ_G γ_s)
          (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)))
      s (fun g => (hAs_bound g).trans
        (mul_le_mul_of_nonneg_right (le_max_right γ_G γ_s)
          (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)))
  exact ⟨hreg_lift, c_lift, γ', le_trans hγG_nn (le_max_left _ _), max_lt hγG_lt hγs_lt, hquad_lift⟩

private theorem isStrictRamanujanBipartite_completeBipartite {d : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin d) (Fin d)).Adj] (hd3 : 3 ≤ d) :
    IsStrictRamanujanBipartite (completeBipartiteGraph (Fin d) (Fin d)) d := by
  have hreg : (completeBipartiteGraph (Fin d) (Fin d)).IsRegularOfDegree d := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases u with
    | inl i =>
      rw [show (completeBipartiteGraph (Fin d) (Fin d)).neighborFinset (Sum.inl i) =
            univ.image Sum.inr by
          ext v
          rw [SimpleGraph.mem_neighborFinset]
          cases v <;> simp [completeBipartiteGraph],
        Finset.card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
    | inr i =>
      rw [show (completeBipartiteGraph (Fin d) (Fin d)).neighborFinset (Sum.inr i) =
            univ.image Sum.inl by
          ext v
          rw [SimpleGraph.mem_neighborFinset]
          cases v <;> simp [completeBipartiteGraph],
        Finset.card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  let c : (completeBipartiteGraph (Fin d) (Fin d)).Coloring Bool :=
    SimpleGraph.Coloring.mk Sum.isLeft fun {u v} h => by
      cases u <;> cases v <;> simp [completeBipartiteGraph] at h ⊢
  have hB_pos : 0 < 2 * Real.sqrt ((d : ℝ) - 1) := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  refine ⟨hreg, c, 0, le_rfl, hB_pos, fun f hf1 hf2 => ?_⟩
  have hsum_add : (∑ i : Fin d, f (Sum.inl i)) + (∑ i : Fin d, f (Sum.inr i)) = 0 := by
    simpa [Fintype.sum_sum_type] using hf1
  have hc : ∀ u, c u = u.isLeft := fun _ => rfl
  have hsum_sub : (∑ i : Fin d, f (Sum.inl i)) - (∑ i : Fin d, f (Sum.inr i)) = 0 := by
    simpa [hc, Fintype.sum_sum_type, sub_eq_add_neg] using hf2
  have hL : ∑ i : Fin d, f (Sum.inl i) = 0 := by linarith
  have hqf : f ⬝ᵥ ((completeBipartiteGraph (Fin d) (Fin d)).adjMatrix ℝ *ᵥ f) =
      2 * (∑ i : Fin d, f (Sum.inl i)) * (∑ j : Fin d, f (Sum.inr j)) := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, Fintype.sum_sum_type]
    simp only [completeBipartiteGraph, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl,
      Sum.isRight_inr, Bool.false_eq_true, true_and, false_and, or_false, false_or, ite_true,
      ite_false, zero_mul, one_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [hqf, hL, mul_zero, zero_mul, abs_zero, zero_mul]

private theorem isStrictRamanujanBipartite_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (iso : G ≃g H) {d : ℕ} (hR : IsStrictRamanujanBipartite G d) :
    IsStrictRamanujanBipartite H d := by
  classical
  obtain ⟨hreg, c, γ, hγ0, hγ_lt, hquad⟩ := hR
  have hregH : H.IsRegularOfDegree d := fun w => by
    rw [← hreg (iso.symm w), ← iso.degree_eq (iso.symm w), iso.apply_symm_apply]
  let cH : H.Coloring Bool :=
    SimpleGraph.Coloring.mk (fun w => c (iso.symm w)) fun h =>
      c.valid (iso.symm.map_rel_iff.mpr h)
  refine ⟨hregH, cH, γ, hγ0, hγ_lt, fun f hf1 hf2 => ?_⟩
  let g : V → ℝ := fun v => f (iso v)
  have hg1 : ∑ v : V, g v = 0 := (Fintype.sum_equiv iso.toEquiv g f fun _ => rfl).trans hf1
  have hcH : ∀ w, cH w = c (iso.symm w) := fun _ => rfl
  have hg2 : ∑ v : V, (if c v then (1 : ℝ) else -1) * g v = 0 :=
    (Fintype.sum_equiv iso.toEquiv _ _ fun v => by simp [hcH, g]).trans hf2
  have hnorm : f ⬝ᵥ f = g ⬝ᵥ g :=
    (Fintype.sum_equiv iso.toEquiv (fun v => g v * g v) (fun w => f w * f w) fun _ => rfl).symm
  have hqf : f ⬝ᵥ (H.adjMatrix ℝ *ᵥ f) = g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) :=
    (Fintype.sum_equiv iso.toEquiv _ _ fun v => by
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, g]
      congr 1
      exact Fintype.sum_equiv iso.toEquiv _ _ fun _ => by simp [iso.map_rel_iff]).symm
  rw [hqf, hnorm]
  exact hquad g hg1 hg2

private theorem exists_strict_ramanujan_reindexed {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n d : ℕ} (hcard : Fintype.card V = n)
    (hR : IsStrictRamanujanBipartite G d) :
    ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj), IsStrictRamanujanBipartite G' d := by
  classical
  let e : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr hcard)
  exact ⟨G.map e.toEmbedding, inferInstance,
    isStrictRamanujanBipartite_congr (SimpleGraph.Iso.map e G) hR⟩

private theorem exists_strict_ramanujan_iter {d : ℕ} (hd3 : 3 ≤ d) :
    ∀ j : ℕ, ∃ (G : SimpleGraph (Fin (2 ^ (j + 1) * d))) (_ : DecidableRel G.Adj),
      IsStrictRamanujanBipartite G d
  | 0 => by
    classical
    exact exists_strict_ramanujan_reindexed (completeBipartiteGraph (Fin d) (Fin d))
      (by simp [Fintype.card_sum, two_mul]) (isStrictRamanujanBipartite_completeBipartite hd3)
  | j + 1 => by
    classical
    obtain ⟨G, _, hR⟩ := exists_strict_ramanujan_iter hd3 j
    obtain ⟨s, hs⟩ := isStrictRamanujanBipartite_twoLift G (by omega) hR
    exact exists_strict_ramanujan_reindexed (Cslib.Ramanujan.twoLift G s)
      (by
        simp only [Fintype.card_prod, Fintype.card_fin, pow_succ]
        ring) hs

end StrictRamanujanLifts

/-- Infinite connected strictly Ramanujan (`< 2 √(d - 1)`) bipartite family (`3 ≤ d`). -/
theorem exists_strict_bipartite_ramanujan_family {d : ℕ} (hd3 : 3 ≤ d) (k : ℕ) :
    ∃ (G : SimpleGraph (Fin (2 ^ (k + 1) * d))) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsStrictRamanujanBipartite G d ∧ Cslib.Ramanujan.IsRamanujanBipartite G d := by
  obtain ⟨G, hdec, hstrict⟩ := exists_strict_ramanujan_iter hd3 k
  have hram : Cslib.Ramanujan.IsRamanujanBipartite G d := isRamanujanBipartite_of_strict hstrict
  have : Nonempty (Fin (2 ^ (k + 1) * d)) :=
    Fin.pos_iff_nonempty.mp (mul_pos (pow_pos (by norm_num) _) (by omega))
  exact ⟨G, hdec, Cslib.Ramanujan.connected_of_isRamanujanBipartite G hd3 hram, hstrict, hram⟩

end Cslib.InterlacingFamilies
