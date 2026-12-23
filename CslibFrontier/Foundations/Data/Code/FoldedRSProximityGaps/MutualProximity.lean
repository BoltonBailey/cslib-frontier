/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.CorrelatedAgreement
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GridInjection
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.SymbolicGW

/-!
# Mutual List-Stability Bijection, Adaptive Zero-Loss Weighted MCA, and IOPP/OOD Corollaries

Exact mutual list-stability bijection preserving exact agreement sets outside an explicit
bad-parameter set `B ⊆ Fintype.piFinset A`, universal adaptive zero-loss weighted mutual
correlated agreement (MCA), one-round capacity-regime IOPP batching soundness, and out-of-domain
unique list-collapse collision bounds for multiplicative Folded Reed–Solomon (FRS) codes.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.frs_mutual_list_bijection`: outside a bad set `B` of bounded
  density, specialization `g ↦ evalPolyTuple Φ g z` is a bijection from `Lfin` onto
  `frsList P (evalWordFamily P Φ u z) t` preserving exact agreement sets.
* `Cslib.Code.FoldedRSProximityGaps.frs_adaptive_zero_loss_weighted_mca`: universal adaptive
  zero-loss weighted mutual correlated agreement for any `[0, 1]`-bounded weight vector `μ`.
* `Cslib.Code.FoldedRSProximityGaps.frs_iopp_batch_soundness`: one-round capacity-regime IOPP
  batching soundness over `qqry` queries when `canonicalList P u t = ∅`.
* `Cslib.Code.FoldedRSProximityGaps.frs_ood_unique_collapse`: out-of-domain unique list-collapse
  collision bound for any finite set of degree-`< k` polynomials.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial MvPolynomial Finset

/-! ### Factored Collision and Correlated-Agreement Helpers -/

/-- Union bound over `L.powersetCard 2` for pairwise collisions on a finite set `U`. -/
private theorem card_pair_collision_le {α β γ : Type*} [DecidableEq α] [DecidableEq γ]
    (U : Finset β) (L : Finset α) (ev : α → β → γ) (w B : ℕ)
    (hpair : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → w * (U.filter fun z => ev x z = ev y z).card ≤ B) :
    w * (U.filter fun z => ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ ev x z = ev y z).card ≤
      L.card.choose 2 * B := by
  classical
  refine (Nat.mul_le_mul_left w <| (card_le_card (t := (L.powersetCard 2).biUnion fun s =>
      U.filter fun z => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ev x z = ev y z) fun z hz => by
      obtain ⟨hzU, x, hx, y, hy, hne, hev⟩ := mem_filter.1 hz
      exact mem_biUnion.2 ⟨{x, y}, mem_powersetCard.2
        ⟨insert_subset hx (singleton_subset_iff.2 hy), card_pair hne⟩,
        mem_filter.2 ⟨hzU, x, mem_insert_self _ _, y, mem_insert_of_mem (mem_singleton_self _),
          hne, hev⟩⟩).trans card_biUnion_le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ => B) fun s hs => ?_).trans_eq (by simp [card_powersetCard])
  obtain ⟨hsL, x, y, hne, rfl⟩ := And.imp id card_eq_two.1 (mem_powersetCard.1 hs)
  refine (Nat.mul_le_mul_left w <| card_le_card fun z hz => by
      obtain ⟨hzU, _, ha, _, hb, hab, hev⟩ := mem_filter.1 hz
      simp only [mem_insert, mem_singleton] at ha hb
      exact mem_filter.2 ⟨hzU, by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hab | exact hev | exact hev.symm⟩).trans
    (hpair x (hsL (mem_insert_self _ _)) y (hsL (mem_insert_of_mem (mem_singleton_self _))) hne)

/-- Schwartz–Zippel collision bound for two distinct scalar combinations of a `PolyFamily`. -/
private theorem card_filter_polyFamily_comb_eq_le {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ qA : ℕ} (Φ : PolyFamily F ℓ p Δ) (A : Fin ℓ → Finset F)
    (hq : ∀ i, qA ≤ (A i).card) (c₁ c₂ : Fin (p + 1) → F) (hne : ∃ b, c₁ b ≠ c₂ b) :
    qA * ((Fintype.piFinset A).filter fun z =>
      ∑ b : Fin (p + 1), MvPolynomial.eval z (Φ.φ b) * c₁ b =
      ∑ b : Fin (p + 1), MvPolynomial.eval z (Φ.φ b) * c₂ b).card ≤
      Δ * (Fintype.piFinset A).card := by
  obtain ⟨b0, hb0⟩ := hne
  refine (Nat.mul_le_mul_left qA <| card_le_card fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, by
      simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, sub_mul,
        sum_sub_distrib]
      exact sub_eq_zero.2 (by simpa only [mul_comm] using (mem_filter.1 hz).2)⟩).trans
    (mvPolynomial_schwartz_zippel (∑ b : Fin (p + 1), (c₁ b - c₂ b) • Φ.φ b)
      (fun h0 => hb0 <| sub_eq_zero.1 <| Fintype.linearIndependent_iff.1 Φ.lindep _ h0 b0)
      (mvPoly_totalDegree_sum_le _ _ _ fun b _ => by
        rw [MvPolynomial.smul_eq_C_mul]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (by simpa only [MvPolynomial.totalDegree_C, zero_add] using Φ.deg_le b)) A hq)

/-- If a subset `H ⊆ Fintype.piFinset A` carries list elements not explained by
`canonicalList P u t`, its weighted size is bounded by `min (errIKS ...) (errPts ...)`. -/
private theorem card_unexplained_le_min_err {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ r t m qA : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (hm : (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m < (t : ℝ) ^ m)
    (A : Fin ℓ → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A)
    (f : (Fin ℓ → F) → F[X]) (hf : ∀ z ∈ H, f z ∈ frsList P (evalWordFamily P Φ u z) t)
    (hunexp : ∀ g ∈ canonicalList P u t, ∀ z ∈ H, evalPolyTuple Φ g z ≠ f z) :
    (qA * H.card : ℝ) ≤
      min (errIKS P.D.card P.k P.s r t Δ m) (errPts P.D.card P.k P.s r t Δ) *
        (Fintype.piFinset A).card := by
  rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact le_min
    (le_of_not_gt fun hgt => let ⟨g, hgL, z, hzH, heq⟩ :=
      frs_correlated_agreement_iks P Φ hr1 hrs hkn htlo hthi hm A hq1 hq u H hH f hf hgt
      hunexp g hgL z hzH heq)
    (le_of_not_gt fun hgt => let ⟨g, hgL, z, hzH, heq⟩ :=
      frs_correlated_agreement_pts P Φ hr1 hrs hkn htlo hthi A hq1 hq u H hH f hf hgt
      hunexp g hgL z hzH heq)

/-! ### Main Theorems -/

/-- Exact mutual list-stability bijection preserving exact agreement sets. -/
theorem frs_mutual_list_bijection {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ r t m qA : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (hm : (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m < (t : ℝ) ^ m)
    (A : Fin ℓ → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (Lfin : Finset (Fin (p + 1) → F[X])) (hLfin : (Lfin : Set _) = canonicalList P u t) :
    ∃ B : Finset (Fin ℓ → F), B ⊆ Fintype.piFinset A ∧
      (qA * B.card : ℝ) ≤
        (min (errIKS P.D.card P.k P.s r t Δ m) (errPts P.D.card P.k P.s r t Δ) +
          (Δ * (Lfin.card.choose 2 + Lfin.card * (P.D.card - t)) : ℝ)) *
          (Fintype.piFinset A).card ∧
      ∀ z ∈ Fintype.piFinset A \ B,
        Set.BijOn (fun g => evalPolyTuple Φ g z) (Lfin : Set _)
          (frsList P (evalWordFamily P Φ u z) t) ∧
        ∀ g ∈ Lfin,
          frsAgreeSet P (evalWordFamily P Φ u z) (evalPolyTuple Φ g z) = corrAgreeSet P u g := by
  classical
  let Bextra := (Fintype.piFinset A).filter fun z =>
    ∃ f ∈ frsList P (evalWordFamily P Φ u z) t, ∀ g ∈ Lfin, evalPolyTuple Φ g z ≠ f
  let Bcoll := (Fintype.piFinset A).filter fun z =>
    ∃ g1 ∈ Lfin, ∃ g2 ∈ Lfin, g1 ≠ g2 ∧ evalPolyTuple Φ g1 z = evalPolyTuple Φ g2 z
  let Bagr := (Fintype.piFinset A).filter fun z =>
    ∃ g ∈ Lfin, ∃ α : P.D, α ∉ corrAgreeSet P u g ∧
      frsEval P.s P.γ (α : F) (evalPolyTuple Φ g z) = evalWordFamily P Φ u z α
  have hBextra_le : (qA * Bextra.card : ℝ) ≤
      min (errIKS P.D.card P.k P.s r t Δ m) (errPts P.D.card P.k P.s r t Δ) *
        (Fintype.piFinset A).card :=
    let fw (z : Fin ℓ → F) : F[X] :=
      if h : ∃ f ∈ frsList P (evalWordFamily P Φ u z) t, ∀ g ∈ Lfin, evalPolyTuple Φ g z ≠ f
      then h.choose else 0
    card_unexplained_le_min_err P Φ hr1 hrs hkn htlo hthi hm A hq1 hq u Bextra (filter_subset _ _)
      fw (fun _ hz => by simpa only [fw, (mem_filter.1 hz).2, ↓reduceDIte] using
        (mem_filter.1 hz).2.choose_spec.1)
      fun g hgL _ hz => by simpa only [fw, (mem_filter.1 hz).2, ↓reduceDIte] using
        (mem_filter.1 hz).2.choose_spec.2 g (by rwa [← mem_coe, hLfin])
  have hBcoll_le : qA * Bcoll.card ≤ Δ * Lfin.card.choose 2 * (Fintype.piFinset A).card :=
    (card_pair_collision_le (Fintype.piFinset A) Lfin (evalPolyTuple Φ) qA
      (Δ * (Fintype.piFinset A).card) fun g1 _ g2 _ hne => by
        obtain ⟨n0, b0, hbn0⟩ : ∃ n b, (g1 b).coeff n ≠ (g2 b).coeff n := by_contra fun h =>
          hne <| funext fun b => by
            ext n
            exact by_contra fun hn => h ⟨n, b, hn⟩
        exact (Nat.mul_le_mul_left qA <| card_le_card fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1,
          by simpa only [evalPolyTuple, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] using
            congrArg (·.coeff n0) (mem_filter.1 hz).2⟩).trans
          (card_filter_polyFamily_comb_eq_le Φ A hq (fun b => (g1 b).coeff n0)
            (fun b => (g2 b).coeff n0) ⟨b0, hbn0⟩)).trans_eq (by ring)
  have hBagr_le :
      qA * Bagr.card ≤ Δ * (Lfin.card * (P.D.card - t)) * (Fintype.piFinset A).card := by
    have hsub : Bagr.card ≤ ∑ g ∈ Lfin, ∑ α ∈ univ \ corrAgreeSet P u g,
        ((Fintype.piFinset A).filter fun z =>
          frsEval P.s P.γ (α : F) (evalPolyTuple Φ g z) = evalWordFamily P Φ u z α).card :=
      (card_le_card (t := Lfin.biUnion fun g => (univ \ corrAgreeSet P u g).biUnion fun α =>
        (Fintype.piFinset A).filter fun z =>
          frsEval P.s P.γ (α : F) (evalPolyTuple Φ g z) = evalWordFamily P Φ u z α) fun z hz => by
        obtain ⟨hzA, g, hg, α, hα, heq⟩ := mem_filter.1 hz
        exact mem_biUnion.2 ⟨g, hg, mem_biUnion.2 ⟨α, mem_sdiff.2 ⟨mem_univ α, hα⟩,
          mem_filter.2 ⟨hzA, heq⟩⟩⟩).trans
        (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
    refine (Nat.mul_le_mul_left qA hsub).trans ?_
    simp_rw [mul_sum]
    refine (sum_le_sum (g := fun _ => (P.D.card - t) * (Δ * (Fintype.piFinset A).card)) fun g hg =>
      (sum_le_sum (g := fun _ => Δ * (Fintype.piFinset A).card) fun α hα => by
        obtain ⟨j0, b0, hbj0⟩ :
            ∃ (j : Fin P.s) (b : Fin (p + 1)), (g b).eval (P.γ ^ (j : ℕ) * (α : F)) ≠ u b α j :=
          by_contra fun h => (mem_sdiff.1 hα).2 <| mem_filter.2
            ⟨mem_univ α, fun b => funext fun j => by_contra fun hn => h ⟨j, b, hn⟩⟩
        exact (Nat.mul_le_mul_left qA <| card_le_card fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1,
          by simpa only [frsEval, evalPolyTuple, evalWordFamily, Polynomial.eval_finsetSum,
            Polynomial.eval_mul, Polynomial.eval_C] using congrFun (mem_filter.1 hz).2 j0⟩).trans
          (card_filter_polyFamily_comb_eq_le Φ A hq
            (fun b => (g b).eval (P.γ ^ (j0 : ℕ) * (α : F))) (fun b => u b α j0) ⟨b0, hbj0⟩)).trans
        (by
          simpa only [sum_const, smul_eq_mul, card_sdiff, inter_univ, card_univ,
            Fintype.card_coe] using Nat.mul_le_mul_right (Δ * (Fintype.piFinset A).card)
            (Nat.sub_le_sub_left (hLfin ▸ mem_coe.2 hg).2 P.D.card))).trans_eq <| by
      simp only [sum_const, smul_eq_mul]
      ring
  refine ⟨Bextra ∪ Bcoll ∪ Bagr,
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _),
    by
      have hB : (qA * (Bextra ∪ Bcoll ∪ Bagr).card : ℝ) ≤
          (qA * Bextra.card : ℝ) + qA * Bcoll.card + qA * Bagr.card := by
        exact_mod_cast (Nat.mul_le_mul_left qA <| (card_union_le (Bextra ∪ Bcoll) Bagr).trans
          (Nat.add_le_add_right (card_union_le Bextra Bcoll) Bagr.card)).trans_eq (by ring)
      linarith [show (qA * Bcoll.card : ℝ) ≤
          (Δ * Lfin.card.choose 2 : ℝ) * (Fintype.piFinset A).card by exact_mod_cast hBcoll_le,
        show (qA * Bagr.card : ℝ) ≤
          (Δ * (Lfin.card * (P.D.card - t)) : ℝ) * (Fintype.piFinset A).card by
          exact_mod_cast hBagr_le],
    fun z hz => ?_⟩
  obtain ⟨hzA, hznotB⟩ := mem_sdiff.1 hz
  have hagr_eq (g : Fin (p + 1) → F[X]) (hg : g ∈ Lfin) :
      frsAgreeSet P (evalWordFamily P Φ u z) (evalPolyTuple Φ g z) = corrAgreeSet P u g :=
    ext fun α => by
      simp only [frsAgreeSet, mem_filter, mem_univ, true_and]
      refine ⟨fun hα => by_contra fun hnot => hznotB (mem_union_right _ <|
        mem_filter.2 ⟨hzA, g, hg, α, hnot, hα⟩), fun hα => funext fun j => by
        simp only [frsEval, evalPolyTuple, evalWordFamily, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_C]
        exact sum_congr rfl fun b _ => congrArg _ (congrFun ((mem_filter.1 hα).2 b) j)⟩
  exact ⟨⟨fun g hg => ⟨Submodule.sum_mem _ fun b _ =>
        (Polynomial.smul_eq_C_mul (p := g b) (MvPolynomial.eval z (Φ.φ b))).symm ▸
          Submodule.smul_mem _ _ ((hLfin ▸ hg).1 b), hagr_eq g (mem_coe.1 hg) ▸ (hLfin ▸ hg).2⟩,
      fun g1 hg1 g2 hg2 heq => by_contra fun hne => hznotB (mem_union_left _ (mem_union_right _ <|
        mem_filter.2 ⟨hzA, g1, mem_coe.1 hg1, g2, mem_coe.1 hg2, hne, heq⟩)),
      fun f hf => by_contra fun hnot => by
        simp only [Set.mem_image, mem_coe, not_exists, not_and] at hnot
        exact hznotB (mem_union_left _ (mem_union_left _ <| mem_filter.2 ⟨hzA, f, hf, hnot⟩))⟩,
    hagr_eq⟩

/-- Universal adaptive zero-loss weighted mutual correlated agreement. -/
theorem frs_adaptive_zero_loss_weighted_mca {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ t : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (u : Fin (p + 1) → P.D → Fin P.s → F) (z : Fin ℓ → F)
    (Lfin : Finset (Fin (p + 1) → F[X]))
    (hbij : Set.BijOn (fun g => evalPolyTuple Φ g z) (Lfin : Set _)
      (frsList P (evalWordFamily P Φ u z) t))
    (hagr : ∀ g ∈ Lfin,
      frsAgreeSet P (evalWordFamily P Φ u z) (evalPolyTuple Φ g z) = corrAgreeSet P u g)
    (μ : P.D → ℝ) (hμ : ∀ α, μ α ≤ 1) {τ : ℝ} (hτ : Nat.ceil τ = t)
    (f : F[X]) (hf : f ∈ Polynomial.degreeLT F P.k)
    (hfagr : τ ≤ frsWeightedAgr P μ (evalWordFamily P Φ u z) f) :
    ∃! g ∈ Lfin, evalPolyTuple Φ g z = f ∧
      ∑ α ∈ corrAgreeSet P u g, μ α = frsWeightedAgr P μ (evalWordFamily P Φ u z) f := by
  have hcard_ge : t ≤ (frsAgreeSet P (evalWordFamily P Φ u z) f).card := hτ ▸ Nat.ceil_le.2 <|
    hfagr.trans <| (sum_le_sum fun α _ => hμ α).trans_eq (by simp)
  obtain ⟨g, hgL, hgf⟩ := hbij.surjOn ⟨hf, hcard_ge⟩
  refine ⟨g, ⟨mem_coe.1 hgL, hgf, by rw [frsWeightedAgr, ← hgf, hagr g (mem_coe.1 hgL)]⟩,
    fun g' ⟨hg'fin, hg'f, _⟩ => hbij.injOn (mem_coe.2 hg'fin) hgL (hg'f.trans hgf.symm)⟩

/-- One-round capacity-regime IOPP batching soundness. -/
theorem frs_iopp_batch_soundness {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ r t m qA qqry : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (hm : (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m < (t : ℝ) ^ m)
    (A : Fin ℓ → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F) (hempty : canonicalList P u t = ∅)
    (f : (Fin ℓ → F) → F[X]) (hf : ∀ z ∈ Fintype.piFinset A, f z ∈ Polynomial.degreeLT F P.k) :
    (∑ z ∈ Fintype.piFinset A,
        ((frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card : ℝ) ^ qqry) /
      ((Fintype.piFinset A).card * (P.D.card : ℝ) ^ qqry) ≤
      min (errIKS P.D.card P.k P.s r t Δ m) (errPts P.D.card P.k P.s r t Δ) / (qA : ℝ) +
        (((t - 1 : ℕ) : ℝ) / (P.D.card : ℝ)) ^ qqry := by
  let agr (z : Fin ℓ → F) := (frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card
  let H := (Fintype.piFinset A).filter (t ≤ agr ·)
  have hH_le : (qA * H.card : ℝ) ≤
      min (errIKS P.D.card P.k P.s r t Δ m) (errPts P.D.card P.k P.s r t Δ) *
        (Fintype.piFinset A).card :=
    card_unexplained_le_min_err P Φ hr1 hrs hkn htlo hthi hm A hq1 hq u H (filter_subset _ _) f
      (fun z hz => ⟨hf z (mem_filter.1 hz).1, (mem_filter.1 hz).2⟩)
      fun _ hg => by simp [hempty] at hg
  have hA_pos : (0 : ℝ) < (Fintype.piFinset A).card := by
    rw [Fintype.card_piFinset]
    exact_mod_cast prod_pos fun i _ => lt_of_lt_of_le (by omega) (hq i)
  have hsum_split :
      ∑ z ∈ Fintype.piFinset A, (agr z : ℝ) ^ qqry ≤
        (H.card : ℝ) * (P.D.card : ℝ) ^ qqry +
          (Fintype.piFinset A).card * ((t - 1 : ℕ) : ℝ) ^ qqry :=
    (sum_filter_add_sum_filter_not (Fintype.piFinset A) (t ≤ agr ·) _).symm.trans_le <| add_le_add
      ((sum_le_sum (g := fun _ => (P.D.card : ℝ) ^ qqry) fun z _ => pow_le_pow_left₀
          (Nat.cast_nonneg _) (Nat.cast_le.2 (by
            simpa [agr] using card_le_univ (frsAgreeSet P (evalWordFamily P Φ u z) (f z))))
          _).trans_eq (by simp only [H, sum_const, nsmul_eq_mul]))
      (((sum_le_sum (g := fun _ => ((t - 1 : ℕ) : ℝ) ^ qqry) fun z hz => pow_le_pow_left₀
          (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.le_sub_one_of_lt
            (Nat.lt_of_not_ge (mem_filter.1 hz).2))) _).trans_eq
          (by simp only [sum_const, nsmul_eq_mul])).trans <| mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 (card_le_card (filter_subset (fun z => ¬ t ≤ agr z) _))) (by positivity))
  exact (div_le_div_of_nonneg_right hsum_split (by positivity)).trans <|
    (show ((H.card : ℝ) * (P.D.card : ℝ) ^ qqry +
          (Fintype.piFinset A).card * ((t - 1 : ℕ) : ℝ) ^ qqry) /
        ((Fintype.piFinset A).card * (P.D.card : ℝ) ^ qqry) =
        (H.card : ℝ) / (Fintype.piFinset A).card + (((t - 1 : ℕ) : ℝ) / P.D.card) ^ qqry by
      rw [add_div, div_pow, mul_div_mul_right _ _
          (pow_pos (Nat.cast_pos.2 P.hD.card_pos) qqry).ne',
        mul_div_mul_left _ _ hA_pos.ne']) ▸
    add_le_add ((div_le_div_iff₀ hA_pos (Nat.cast_pos.2 (by omega : 0 < qA))).2
      (by linarith)) le_rfl

/-- Out-of-domain unique list-collapse collision bound. -/
theorem frs_ood_unique_collapse {F : Type*} [Field F] [DecidableEq F]
    {k : ℕ} (Lcw : Finset F[X]) (hdeg : ∀ f ∈ Lcw, f ∈ Polynomial.degreeLT F k)
    (U : Finset F) :
    (U.filter (fun ζ => ∃ f ∈ Lcw, ∃ g ∈ Lcw, f ≠ g ∧ f.eval ζ = g.eval ζ)).card ≤
      Lcw.card.choose 2 * (k - 1) := by
  simpa only [one_mul] using card_pair_collision_le U Lcw (fun f ζ => f.eval ζ) 1 (k - 1)
    fun f hf g hg hne => by
      rw [one_mul]
      exact (Polynomial.card_le_natDegree_of_forall_eval_eq_zero (sub_ne_zero.2 hne) fun ζ hζ => by
        rw [Polynomial.eval_sub, sub_eq_zero]
        exact (mem_filter.1 hζ).2).trans
        (Polynomial.natDegree_le_pred_of_degree_lt <|
          Polynomial.mem_degreeLT.1 ((Polynomial.degreeLT F k).sub_mem (hdeg f hf) (hdeg g hg)))

end Cslib.Code.FoldedRSProximityGaps
