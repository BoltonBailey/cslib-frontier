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
  rw [boolWeightedPoly, Finset.sum_eq_single_of_mem σ (mem_univ _)]
  · rw [Finset.prod_eq_one fun j _ => by cases σ j <;> norm_num, map_one, one_mul]
  · intro σ' _ hne
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
    rw [Finset.prod_eq_zero (mem_univ j₀) (by cases h1 : σ' j₀ <;> cases h2 : σ j₀ <;> simp_all),
      map_zero, zero_mul]

/-- `boolWeightedPoly f` is affine in each coordinate `t j₀`. -/
private theorem boolWeightedPoly_update_affine {m : ℕ}
    (f : (Fin m → Bool) → Polynomial ℝ) (t : Fin m → ℝ) (j₀ : Fin m) (s : ℝ) :
    Polynomial.C (1 - s) * boolWeightedPoly f (Function.update t j₀ 0) +
        Polynomial.C s * boolWeightedPoly f (Function.update t j₀ 1) =
      boolWeightedPoly f (Function.update t j₀ s) := by
  simp only [boolWeightedPoly, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod (v : ℝ) : (∏ j : Fin m, if σ j then Function.update t j₀ v j
        else 1 - Function.update t j₀ v j) =
      (if σ j₀ then v else 1 - v) * ∏ j ∈ univ.erase j₀, if σ j then t j else 1 - t j := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ j₀), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add, hprod, hprod, hprod]
  cases σ j₀ <;> simp

/-- Uniform `prefixAvgPoly` on `Fin m → Bool` equals `boolWeightedPoly` with deterministic prefix
`τ` and `1 / 2` on the suffix. -/
private theorem prefixAvgPoly_uniform_bool_eq {m r : ℕ} (hr : r ≤ m)
    (f : (Fin m → Bool) → Polynomial ℝ) (τ : (j : Fin r) → Bool) :
    prefixAvgPoly (fun _ : Fin m => Bool) (fun _ _ => (1 / 2 : ℝ)) f hr τ =
      boolWeightedPoly f
        (fun j => if h : j.val < r then (if τ ⟨j.val, h⟩ then 1 else 0) else 1 / 2) := by
  dsimp only [prefixAvgPoly, boolWeightedPoly]
  rw [← Finset.sum_subset (filter_subset (fun σ : Fin m → Bool =>
      ∀ j : Fin m, (h : j.val < r) → σ j = τ ⟨j.val, h⟩) univ) fun σ _ hσ => by
    obtain ⟨j₀, hj₀, hne⟩ : ∃ j : Fin m, ∃ h : j.val < r, σ j ≠ τ ⟨j.val, h⟩ := by
      simpa [not_forall] using hσ
    rw [Finset.prod_eq_zero (mem_univ j₀) (by
      cases h1 : σ j₀ <;> cases h2 : τ ⟨j₀.val, hj₀⟩ <;> simp_all), map_zero, zero_mul]]
  refine Finset.sum_bij
    (fun rest _ j => if h : j.val < r then τ ⟨j.val, h⟩ else rest ⟨j, Nat.le_of_not_lt h⟩)
    (fun _ _ => mem_filter.mpr ⟨mem_univ _, fun _ hj => by simp [hj]⟩)
    (fun _ _ _ _ h => _root_.funext fun j => by
      simpa [Nat.not_lt.mpr j.property] using congrFun h j.val)
    (fun σ hσ => ⟨fun j => σ j.val, mem_univ _, _root_.funext fun j => by
      split_ifs with hj
      · exact ((mem_filter.mp hσ).right j hj).symm
      · rfl⟩)
    fun rest _ => congrArg (Polynomial.C · * _) <| Eq.symm <| by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : Fin m => r ≤ j.val), mul_comm,
        Finset.prod_eq_one fun j _ => by
          have hlt : j.val.val < r := Nat.lt_of_not_ge j.property
          cases h : τ ⟨j.val.val, hlt⟩ <;> simp [hlt, h], one_mul]
      exact Finset.prod_congr rfl fun j _ => by
        simp only [dite_eq_right (Nat.not_lt.mpr j.property)]
        cases rest j <;> norm_num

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
  rcases lt_trichotomy j.val r with hlt | heq | hgt
  · rw [Function.update_of_ne (Fin.ne_of_val_ne hlt.ne), dite_eq_left (Nat.lt_succ_of_lt hlt),
      dite_eq_left hlt, extendPrefix, dite_eq_left hlt]
  · obtain rfl : j = ⟨r, hr⟩ := Fin.ext heq
    simp [extendPrefix]
  · rw [Function.update_of_ne (Fin.ne_of_val_ne hgt.ne'), dite_eq_right (by omega),
      dite_eq_right (Nat.not_lt.mpr hgt.le)]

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
  obtain ⟨hmon, hdeg, hroots⟩ := Cslib.Ramanujan.weighted_signedAdj_charpoly_roots_card G
    (t ∘ eEquiv.symm) (fun e => ht0 _) (fun e => ht1 _)
  rw [show W_poly = ∑ s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool,
      Polynomial.C (∏ e, if s e then (t ∘ eEquiv.symm) e else 1 - (t ∘ eEquiv.symm) e) *
        (Cslib.Ramanujan.signedAdjMatrix G
          (fun e => if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false)).charpoly from
    Fintype.sum_equiv (Equiv.arrowCongr eEquiv (Equiv.refl Bool)) _ _ fun σ =>
      congrArg (Polynomial.C · * _) (Fintype.prod_equiv eEquiv _ _ fun j => by simp)]
  exact ⟨⟨hmon, hroots.trans hdeg.symm⟩, hdeg⟩

/-- Real-rootedness and degree when updating a prefix Bernoulli vector at `⟨r, hr⟩` by
`s ∈ [0, 1]`. -/
private theorem weighted_signedAdj_prefixUpdate_isRealRooted {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m r : ℕ}
    (eEquiv : Fin m ≃ {e : Sym2 V // e ∈ G.edgeFinset}) (hr : r < m)
    (τ : (j : Fin r) → Bool) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let t : Fin m → ℝ := Function.update
      (fun j : Fin m => if h : j.val < r then (if τ ⟨j.val, h⟩ then (1 : ℝ) else 0) else 1 / 2)
      ⟨r, hr⟩ s
    let W_poly := boolWeightedPoly
      (fun σ => (Cslib.Ramanujan.signedAdjMatrix G (edgeSignOf G eEquiv σ)).charpoly) t
    IsRealRooted W_poly ∧ W_poly.natDegree = Fintype.card V := by
  intro t
  have hb : ∀ j, 0 ≤ t j ∧ t j ≤ 1 := fun j => by
    by_cases hj : j = ⟨r, hr⟩
    · simpa [t, hj] using ⟨hs0, hs1⟩
    · simp only [t, Function.update_of_ne hj]
      split_ifs <;> norm_num
  exact weighted_signedAdj_isRealRooted G eEquiv t (fun j => (hb j).left) (fun j => (hb j).right)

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
    change HasCommonInterlacer fun a : Bool =>
      prefixAvgPoly (fun _ : Fin m => Bool) (fun _ _ => (1 / 2 : ℝ)) f
        (Nat.succ_le_of_lt hr) (extendPrefix (S := fun _ : Fin m => Bool) hr τ a)
    rw [hasCommonInterlacer_iff_convex_isRealRooted (n := Fintype.card V) _ fun a => by
      rw [prefixAvgPoly_extendPrefix_bool_eq hr f τ a]
      exact (weighted_signedAdj_prefixUpdate_isRealRooted G eEquiv hr τ
        (by cases a <;> norm_num) (by cases a <;> norm_num)).right]
    intro α hα_nn hα_pos
    rw [Fintype.sum_bool] at hα_pos ⊢
    rw [show Polynomial.C (α true + α false)⁻¹ * _ =
        boolWeightedPoly f (Function.update t₀ ⟨r, hr⟩ (α true / (α true + α false))) by
      rw [Fintype.sum_bool, prefixAvgPoly_extendPrefix_bool_eq hr f τ true,
        prefixAvgPoly_extendPrefix_bool_eq hr f τ false]
      conv_rhs => rw [← boolWeightedPoly_update_affine f t₀ ⟨r, hr⟩ _]
      rw [show 1 - α true / (α true + α false) = α false / (α true + α false) by
        rw [sub_eq_iff_eq_add, ← add_div, add_comm, div_self hα_pos.ne']]
      simp only [ite_true, Bool.false_eq_true, ite_false, mul_add, ← mul_assoc, ← map_mul,
        inv_mul_eq_div]
      exact add_comm _ _]
    exact (weighted_signedAdj_prefixUpdate_isRealRooted G eEquiv hr τ
      (div_nonneg (hα_nn true) hα_pos.le)
      ((div_le_one hα_pos).mpr (le_add_of_nonneg_right (hα_nn false)))).left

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
  rcases isEmpty_or_nonempty V with hE | hne
  · exact ⟨fun _ => false, fun _ hr => by simp at hr, fun _ _ hr => by simp at hr⟩
  · classical
    let eEquiv := (Fintype.equivFin {e : Sym2 V // e ∈ G.edgeFinset}).symm
    obtain ⟨⟨σ, hσ_max⟩, _⟩ := (signedAdj_charpoly_isInterlacingFamily G
      eEquiv).exists_leaf_maxRoot_le_and_minRoot_ge Fintype.card_pos
    rw [show expectedPoly (fun _ => Bool) (fun _ _ => (1 / 2 : ℝ))
          (fun σ => (Cslib.Ramanujan.signedAdjMatrix G
            (fun e => if h : e ∈ G.edgeFinset then σ (eEquiv.symm ⟨e, h⟩) else false)).charpoly) =
        Cslib.Ramanujan.matchingPoly G by
      simp only [expectedPoly, Finset.prod_const, card_fin, Fintype.card_coe, ← Finset.mul_sum,
        ← Cslib.Ramanujan.expected_charpoly_signedAdj_eq_matchingPoly G]
      exact congrArg _
        (Fintype.sum_equiv (Equiv.arrowCongr eEquiv (Equiv.refl Bool)) _ _ fun _ => rfl)] at hσ_max
    obtain ⟨hmp_rr, hmp_deg, _⟩ := matchingPoly_isRealRooted_and_interlaces G
    have hupper : ∀ r ∈ (Cslib.Ramanujan.signedAdjMatrix G (edgeSignOf G eEquiv σ)).charpoly.roots,
        r < 2 * Real.sqrt ((d : ℝ) - 1) := fun r hr =>
      lt_of_le_of_lt ((minRoot_le_and_le_maxRoot hr).right.trans hσ_max)
        (abs_lt.mp (abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly G hd hdeg
          (mem_roots_minRoot_and_maxRoot hmp_rr (hmp_deg ▸ Fintype.card_pos)).right.left)).right
    exact ⟨edgeSignOf G eEquiv σ, hupper, fun ⟨c⟩ r hr => abs_lt.mpr
      ⟨neg_lt.mp (hupper (-r) (Cslib.Ramanujan.neg_mem_roots_signedAdj_of_coloring G _ c hr)),
        hupper r hr⟩⟩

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
  rcases A.charpoly.roots.toFinset.eq_empty_or_nonempty with hS | hS
  · exact ⟨0, le_rfl, hB, Cslib.Ramanujan.abs_dotProduct_mulVec_le_of_charpoly_roots hA fun r hr =>
      absurd (Multiset.mem_toFinset.mpr hr) (hS ▸ notMem_empty r)⟩
  · exact ⟨A.charpoly.roots.toFinset.sup' hS (fun r => |r|),
      (abs_nonneg hS.choose).trans (Finset.le_sup' (fun r => |r|) hS.choose_spec),
      (Finset.sup'_lt_iff hS).mpr fun r hr => hroots r (Multiset.mem_toFinset.mp hr),
      Cslib.Ramanujan.abs_dotProduct_mulVec_le_of_charpoly_roots hA fun r hr =>
        Finset.le_sup' (fun r => |r|) (Multiset.mem_toFinset.mpr hr)⟩

private theorem isRamanujanBipartite_of_strict {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} :
    IsStrictRamanujanBipartite G d → Cslib.Ramanujan.IsRamanujanBipartite G d
  | ⟨hreg, c, _, _, hγ_lt, hquad⟩ => ⟨hreg, c, fun f hf1 hf2 => (hquad f hf1 hf2).trans
      (mul_le_mul_of_nonneg_right hγ_lt.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))⟩

/-- `twoLift` preserves `IsStrictRamanujanBipartite` (`2 ≤ d`). -/
private theorem isStrictRamanujanBipartite_twoLift {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hR : IsStrictRamanujanBipartite G d) :
    ∃ s : Sym2 V → Bool, ∀ [DecidableRel (Cslib.Ramanujan.twoLift G s).Adj],
      IsStrictRamanujanBipartite (Cslib.Ramanujan.twoLift G s) d := by
  classical
  obtain ⟨hreg, c, γ_G, hγG_nn, hγG_lt, hquad⟩ := hR
  obtain ⟨s, _, hs_bip⟩ := exists_signing_charpoly_roots_lt G hd2 fun v => (hreg v).le
  obtain ⟨γ_s, _, hγs_lt, hAs_bound⟩ := exists_strict_quad_bound_of_charpoly_roots_lt
    (Cslib.Ramanujan.signedAdjMatrix_isSymm G s)
    (mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr (by exact_mod_cast (show 1 < d by omega)))))
    (hs_bip ⟨c⟩)
  have hff (f : V → ℝ) : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine ⟨s, fun {_} => ?_⟩
  obtain ⟨hreg_lift, c_lift, hquad_lift⟩ :=
    Cslib.Ramanujan.twoLift_bipartite_rayleigh_bound G hreg c
    (fun f h1 h2 => (hquad f h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left γ_G γ_s) (hff f)))
    s fun g => (hAs_bound g).trans (mul_le_mul_of_nonneg_right (le_max_right γ_G γ_s) (hff g))
  exact ⟨hreg_lift, c_lift, max γ_G γ_s, hγG_nn.trans (le_max_left _ _), max_lt hγG_lt hγs_lt,
    hquad_lift⟩

private theorem isStrictRamanujanBipartite_completeBipartite {d : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin d) (Fin d)).Adj] (hd3 : 3 ≤ d) :
    IsStrictRamanujanBipartite (completeBipartiteGraph (Fin d) (Fin d)) d := by
  have hreg : (completeBipartiteGraph (Fin d) (Fin d)).IsRegularOfDegree d := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases u
    · exact (congrArg card (Finset.ext fun v => by cases v <;> simp)).trans
        ((Finset.card_image_of_injective univ Sum.inr_injective).trans (by simp))
    · exact (congrArg card (Finset.ext fun v => by cases v <;> simp)).trans
        ((Finset.card_image_of_injective univ Sum.inl_injective).trans (by simp))
  refine ⟨hreg, SimpleGraph.CompleteBipartiteGraph.bicoloring (Fin d) (Fin d), 0, le_rfl,
    mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr (by exact_mod_cast (show 1 < d by omega)))),
    fun f hf1 hf2 => ?_⟩
  have h1 : (∑ i : Fin d, f (Sum.inl i)) + (∑ i : Fin d, f (Sum.inr i)) = 0 := by
    simpa [Fintype.sum_sum_type] using hf1
  have h2 : -(∑ i : Fin d, f (Sum.inl i)) + (∑ i : Fin d, f (Sum.inr i)) = 0 := by
    have h : ∑ u : Fin d ⊕ Fin d, (if u.isRight then (1 : ℝ) else -1) * f u = 0 := hf2
    simpa [Fintype.sum_sum_type, Finset.sum_neg_distrib] using h
  rw [show (completeBipartiteGraph (Fin d) (Fin d)).adjMatrix ℝ *ᵥ f = 0 by
      ext u
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.zero_apply,
        Fintype.sum_sum_type]
      cases u <;> simp <;> linarith,
    dotProduct_zero, abs_zero, zero_mul]

private theorem isStrictRamanujanBipartite_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (iso : G ≃g H) {d : ℕ} (hR : IsStrictRamanujanBipartite G d) :
    IsStrictRamanujanBipartite H d := by
  obtain ⟨hreg, c, γ, hγ0, hγ_lt, hquad⟩ := hR
  refine ⟨fun w => by rw [← hreg (iso.symm w), ← iso.degree_eq (iso.symm w), iso.apply_symm_apply],
    c.comp iso.symm.toHom, γ, hγ0, hγ_lt, fun f hf1 hf2 => ?_⟩
  let g : V → ℝ := f ∘ iso
  rw [show f ⬝ᵥ (H.adjMatrix ℝ *ᵥ f) = g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) from
      (Fintype.sum_equiv iso.toEquiv _ _ fun v => by
        simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, g, Function.comp_apply]
        exact congrArg _
          (Fintype.sum_equiv iso.toEquiv _ _ fun _ => by simp [iso.map_rel_iff])).symm,
    show f ⬝ᵥ f = g ⬝ᵥ g from
      (Fintype.sum_equiv iso.toEquiv (fun v => g v * g v) (fun w => f w * f w) fun _ => rfl).symm]
  exact hquad g ((Fintype.sum_equiv iso.toEquiv g f fun _ => rfl).trans hf1)
    ((Fintype.sum_equiv iso.toEquiv _ _ fun v => by simp [g]).trans hf2)

private theorem exists_strict_ramanujan_reindexed {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n d : ℕ} (hcard : Fintype.card V = n)
    (hR : IsStrictRamanujanBipartite G d) :
    ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj), IsStrictRamanujanBipartite G' d := by
  classical
  exact ⟨G.map ((Fintype.equivFin V).trans (finCongr hcard)).toEmbedding, inferInstance,
    isStrictRamanujanBipartite_congr (SimpleGraph.Iso.map _ G) hR⟩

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
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_right_comm, ← pow_succ]) hs

end StrictRamanujanLifts

/-- Infinite connected strictly Ramanujan (`< 2 √(d - 1)`) bipartite family (`3 ≤ d`). -/
theorem exists_strict_bipartite_ramanujan_family {d : ℕ} (hd3 : 3 ≤ d) (k : ℕ) :
    ∃ (G : SimpleGraph (Fin (2 ^ (k + 1) * d))) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsStrictRamanujanBipartite G d ∧ Cslib.Ramanujan.IsRamanujanBipartite G d := by
  obtain ⟨G, hdec, hstrict⟩ := exists_strict_ramanujan_iter hd3 k
  have : Nonempty (Fin (2 ^ (k + 1) * d)) :=
    Fin.pos_iff_nonempty.mp (mul_pos (pow_pos two_pos _) (by omega))
  exact ⟨G, hdec, Cslib.Ramanujan.connected_of_isRamanujanBipartite G hd3
    (isRamanujanBipartite_of_strict hstrict), hstrict, isRamanujanBipartite_of_strict hstrict⟩

end Cslib.InterlacingFamilies
