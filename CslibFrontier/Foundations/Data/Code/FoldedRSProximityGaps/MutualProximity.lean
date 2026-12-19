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

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.CorrelatedAgreement
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GridInjection
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.SymbolicGW
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
  have hsub : U.filter (fun z => ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ ev x z = ev y z) ⊆
      (L.powersetCard 2).biUnion fun s =>
        U.filter fun z => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ev x z = ev y z := by
    intro z hz
    obtain ⟨hzU, x, hx, y, hy, hne, hev⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_biUnion.mpr ⟨{x, y},
      Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy),
        Finset.card_pair hne⟩,
      Finset.mem_filter.mpr ⟨hzU, x, Finset.mem_insert_self _ _, y,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, hev⟩⟩
  calc w * (U.filter fun z => ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ ev x z = ev y z).card
      ≤ w * ∑ s ∈ L.powersetCard 2,
          (U.filter fun z => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ev x z = ev y z).card :=
        Nat.mul_le_mul_left w ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ s ∈ L.powersetCard 2,
          w * (U.filter fun z => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ev x z = ev y z).card :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _s ∈ L.powersetCard 2, B := Finset.sum_le_sum fun s hs => by
        obtain ⟨hsL, hcard2⟩ := Finset.mem_powersetCard.mp hs
        obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp hcard2
        have hsub2 : U.filter (fun z => ∃ a ∈ ({x, y} : Finset α), ∃ b ∈ ({x, y} : Finset α),
            a ≠ b ∧ ev a z = ev b z) ⊆ U.filter fun z => ev x z = ev y z := by
          intro z hz
          obtain ⟨hzU, a, ha, b, hb, hab, hev⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_filter.mpr ⟨hzU, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hev
          · exact hev.symm
          · exact absurd rfl hab
        exact (Nat.mul_le_mul_left w (Finset.card_le_card hsub2)).trans
          (hpair x (hsL (Finset.mem_insert_self _ _)) y
            (hsL (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hne)
    _ = L.card.choose 2 * B := by simp [Finset.card_powersetCard]

/-- Schwartz–Zippel collision bound for two distinct scalar combinations of a `PolyFamily`. -/
private theorem card_filter_polyFamily_comb_eq_le {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ qA : ℕ} (Φ : PolyFamily F ℓ p Δ) (A : Fin ℓ → Finset F)
    (hq : ∀ i, qA ≤ (A i).card) (c₁ c₂ : Fin (p + 1) → F) (hne : ∃ b, c₁ b ≠ c₂ b) :
    qA * ((Fintype.piFinset A).filter fun z =>
      ∑ b : Fin (p + 1), MvPolynomial.eval z (Φ.φ b) * c₁ b =
      ∑ b : Fin (p + 1), MvPolynomial.eval z (Φ.φ b) * c₂ b).card ≤
      Δ * (Fintype.piFinset A).card := by
  obtain ⟨b0, hb0⟩ := hne
  let Q : MvPolynomial (Fin ℓ) F := ∑ b : Fin (p + 1), (c₁ b - c₂ b) • Φ.φ b
  have hQ_ne : Q ≠ 0 := fun h0 =>
    hb0 (sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp Φ.lindep) _ h0 b0))
  have hQ_deg : Q.totalDegree ≤ Δ := by
    refine mvPoly_totalDegree_sum_le _ _ _ fun b _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact Φ.deg_le b)
  have hsub : (Fintype.piFinset A).filter (fun z =>
        ∑ b : Fin (p + 1), MvPolynomial.eval z (Φ.φ b) * c₁ b =
        ∑ b : Fin (p + 1), MvPolynomial.eval z (Φ.φ b) * c₂ b) ⊆
      (Fintype.piFinset A).filter fun z => MvPolynomial.eval z Q = 0 := by
    intro z hz
    obtain ⟨hzA, heq⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hzA, ?_⟩
    simp only [Q, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (by simpa only [mul_comm] using heq)
  exact (Nat.mul_le_mul_left qA (Finset.card_le_card hsub)).trans
    (mvPolynomial_schwartz_zippel Q hQ_ne hQ_deg A hq)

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
  refine le_min ?_ ?_
  · by_contra hgt
    push Not at hgt
    obtain ⟨g, hgL, z, hzH, heq⟩ :=
      frs_correlated_agreement_iks P Φ hr1 hrs hkn htlo hthi hm A hq1 hq u H hH f hf hgt
    exact hunexp g hgL z hzH heq
  · by_contra hgt
    push Not at hgt
    obtain ⟨g, hgL, z, hzH, heq⟩ :=
      frs_correlated_agreement_pts P Φ hr1 hrs hkn htlo hthi A hq1 hq u H hH f hf hgt
    exact hunexp g hgL z hzH heq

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
  let B := Bextra ∪ Bcoll ∪ Bagr
  have hB_sub : B ⊆ Fintype.piFinset A :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hBextra_le : (qA * Bextra.card : ℝ) ≤
      min (errIKS P.D.card P.k P.s r t Δ m) (errPts P.D.card P.k P.s r t Δ) *
        (Fintype.piFinset A).card := by
    let fw : (Fin ℓ → F) → F[X] := fun z =>
      if h : ∃ f ∈ frsList P (evalWordFamily P Φ u z) t, ∀ g ∈ Lfin, evalPolyTuple Φ g z ≠ f
      then Classical.choose h else 0
    have hfw : ∀ z ∈ Bextra, fw z ∈ frsList P (evalWordFamily P Φ u z) t ∧
        ∀ g ∈ Lfin, evalPolyTuple Φ g z ≠ fw z := fun z hz => by
      have hex := (Finset.mem_filter.mp hz).right
      simp only [fw, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    exact card_unexplained_le_min_err P Φ hr1 hrs hkn htlo hthi hm A hq1 hq u Bextra
      (Finset.filter_subset _ _) fw (fun z hz => (hfw z hz).left) fun g hgL z hz =>
        (hfw z hz).right g (by rw [← Finset.mem_coe, hLfin]; exact hgL)
  have hBcoll_le : qA * Bcoll.card ≤ Δ * Lfin.card.choose 2 * (Fintype.piFinset A).card := by
    have hcoll := card_pair_collision_le (Fintype.piFinset A) Lfin (evalPolyTuple Φ) qA
      (Δ * (Fintype.piFinset A).card) fun g1 _ g2 _ hne => by
      have hex_bn : ∃ n : ℕ, ∃ b : Fin (p + 1), (g1 b).coeff n ≠ (g2 b).coeff n := by
        by_contra hall
        push Not at hall
        exact hne (funext fun b => by ext n; exact hall n b)
      obtain ⟨n0, b0, hbn0⟩ := hex_bn
      have hsub : (Fintype.piFinset A).filter (fun z =>
            evalPolyTuple Φ g1 z = evalPolyTuple Φ g2 z) ⊆
          (Fintype.piFinset A).filter fun z =>
            ∑ b : Fin (p + 1), MvPolynomial.eval z (Φ.φ b) * (g1 b).coeff n0 =
            ∑ b : Fin (p + 1), MvPolynomial.eval z (Φ.φ b) * (g2 b).coeff n0 := by
        intro z hz
        obtain ⟨hzA, heq⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨hzA, ?_⟩
        have hcn := congrArg (fun q : F[X] => q.coeff n0) heq
        simpa only [evalPolyTuple, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] using hcn
      exact (Nat.mul_le_mul_left qA (Finset.card_le_card hsub)).trans
        (card_filter_polyFamily_comb_eq_le Φ A hq _ _ ⟨b0, hbn0⟩)
    linarith
  have hBagr_le :
      qA * Bagr.card ≤ Δ * (Lfin.card * (P.D.card - t)) * (Fintype.piFinset A).card := by
    have hga_bnd : ∀ g ∈ Lfin, ∀ α ∈ (Finset.univ \ corrAgreeSet P u g),
        qA * ((Fintype.piFinset A).filter fun z =>
          frsEval P.s P.γ (α : F) (evalPolyTuple Φ g z) = evalWordFamily P Φ u z α).card ≤
          Δ * (Fintype.piFinset A).card := by
      intro g _ α hα
      have hnot : α ∉ corrAgreeSet P u g := (Finset.mem_sdiff.mp hα).right
      have hex_bj : ∃ j : Fin P.s, ∃ b : Fin (p + 1),
          (g b).eval (P.γ ^ (j : ℕ) * (α : F)) ≠ u b α j := by
        by_contra hall
        push Not at hall
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ α, fun b => funext fun j => hall j b⟩)
      obtain ⟨j0, b0, hbj0⟩ := hex_bj
      have hsub : (Fintype.piFinset A).filter (fun z =>
            frsEval P.s P.γ (α : F) (evalPolyTuple Φ g z) = evalWordFamily P Φ u z α) ⊆
          (Fintype.piFinset A).filter fun z =>
            ∑ b : Fin (p + 1), MvPolynomial.eval z (Φ.φ b) * (g b).eval (P.γ ^ (j0 : ℕ) * (α : F)) =
            ∑ b : Fin (p + 1), MvPolynomial.eval z (Φ.φ b) * u b α j0 := by
        intro z hz
        obtain ⟨hzA, heq⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨hzA, ?_⟩
        have hj := congrFun heq j0
        simpa only [frsEval, evalPolyTuple, evalWordFamily, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_C] using hj
      exact (Nat.mul_le_mul_left qA (Finset.card_le_card hsub)).trans
        (card_filter_polyFamily_comb_eq_le Φ A hq _ _ ⟨b0, hbj0⟩)
    have hBagr_sub : Bagr ⊆ Lfin.biUnion fun g =>
        (Finset.univ \ corrAgreeSet P u g).biUnion fun α =>
          (Fintype.piFinset A).filter fun z =>
            frsEval P.s P.γ (α : F) (evalPolyTuple Φ g z) = evalWordFamily P Φ u z α := by
      intro z hz
      obtain ⟨hzA, g, hg, α, hαnot, heq⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_biUnion.mpr ⟨α,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ α, hαnot⟩, Finset.mem_filter.mpr ⟨hzA, heq⟩⟩⟩
    calc qA * Bagr.card
        ≤ qA * ∑ g ∈ Lfin, ∑ α ∈ (Finset.univ \ corrAgreeSet P u g),
            ((Fintype.piFinset A).filter fun z =>
              frsEval P.s P.γ (α : F) (evalPolyTuple Φ g z) = evalWordFamily P Φ u z α).card :=
          Nat.mul_le_mul_left qA <| (Finset.card_le_card hBagr_sub).trans
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
      _ = ∑ g ∈ Lfin, ∑ α ∈ (Finset.univ \ corrAgreeSet P u g),
            qA * ((Fintype.piFinset A).filter fun z =>
              frsEval P.s P.γ (α : F) (evalPolyTuple Φ g z) = evalWordFamily P Φ u z α).card := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ g ∈ Lfin, ∑ _α ∈ (Finset.univ \ corrAgreeSet P u g), (Δ * (Fintype.piFinset A).card) :=
          Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun α hα => hga_bnd g hg α hα
      _ ≤ ∑ _g ∈ Lfin, ((P.D.card - t) * (Δ * (Fintype.piFinset A).card)) := by
          refine Finset.sum_le_sum fun g hg => ?_
          simp only [Finset.sum_const, smul_eq_mul]
          apply Nat.mul_le_mul_right
          have hgt : t ≤ (corrAgreeSet P u g).card :=
            (show g ∈ canonicalList P u t by rw [← hLfin]; exact hg).right
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe]
          omega
      _ = Δ * (Lfin.card * (P.D.card - t)) * (Fintype.piFinset A).card := by simp; ring
  refine ⟨B, hB_sub, ?_, ?_⟩
  · have hB_card : B.card ≤ Bextra.card + Bcoll.card + Bagr.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hB_cardR : (qA * B.card : ℝ) ≤
        (qA * Bextra.card : ℝ) + (qA * Bcoll.card : ℝ) + (qA * Bagr.card : ℝ) := by
      have h1 : qA * B.card ≤ qA * Bextra.card + qA * Bcoll.card + qA * Bagr.card := by
        have := Nat.mul_le_mul_left qA hB_card; linarith
      exact_mod_cast h1
    have hBcollR : (qA * Bcoll.card : ℝ) ≤
        (Δ * Lfin.card.choose 2 : ℝ) * (Fintype.piFinset A).card := by exact_mod_cast hBcoll_le
    have hBagrR : (qA * Bagr.card : ℝ) ≤
        (Δ * (Lfin.card * (P.D.card - t)) : ℝ) * (Fintype.piFinset A).card := by
      exact_mod_cast hBagr_le
    linarith
  · intro z hz
    obtain ⟨hzA, hznotB⟩ := Finset.mem_sdiff.mp hz
    have hz_not_extra : z ∉ Bextra := fun h =>
      hznotB (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hz_not_coll : z ∉ Bcoll := fun h =>
      hznotB (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hz_not_agr : z ∉ Bagr := fun h => hznotB (Finset.mem_union_right _ h)
    have hagr_eq : ∀ g ∈ Lfin,
        frsAgreeSet P (evalWordFamily P Φ u z) (evalPolyTuple Φ g z) = corrAgreeSet P u g := by
      intro g hg
      ext α
      simp only [frsAgreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hα
        by_contra hnot
        exact hz_not_agr (Finset.mem_filter.mpr ⟨hzA, g, hg, α, hnot, hα⟩)
      · intro hα
        funext j
        simp only [frsEval, evalPolyTuple, evalWordFamily, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_C]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hb := congrFun ((Finset.mem_filter.mp hα).right b) j
        simp only [frsEval] at hb
        rw [hb]
    refine ⟨⟨?_, ?_, ?_⟩, hagr_eq⟩
    · intro g hg
      have hgfin : g ∈ Lfin := Finset.mem_coe.mp hg
      have hgL : g ∈ canonicalList P u t := by rw [← hLfin]; exact hg
      refine ⟨Submodule.sum_mem _ fun b _ => ?_, hagr_eq g hgfin ▸ hgL.right⟩
      rw [← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (hgL.left b)
    · intro g1 hg1 g2 hg2 heq
      by_contra hne
      exact hz_not_coll (Finset.mem_filter.mpr
        ⟨hzA, g1, Finset.mem_coe.mp hg1, g2, Finset.mem_coe.mp hg2, hne, heq⟩)
    · intro f hf
      by_contra hnot
      simp only [Set.mem_image, Finset.mem_coe, not_exists, not_and] at hnot
      exact hz_not_extra (Finset.mem_filter.mpr ⟨hzA, f, hf, hnot⟩)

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
  have hcard_ge : t ≤ (frsAgreeSet P (evalWordFamily P Φ u z) f).card := by
    have hτ_le : τ ≤ ((frsAgreeSet P (evalWordFamily P Φ u z) f).card : ℝ) := by
      calc τ ≤ ∑ α ∈ frsAgreeSet P (evalWordFamily P Φ u z) f, μ α := hfagr
        _ ≤ ∑ _α ∈ frsAgreeSet P (evalWordFamily P Φ u z) f, (1 : ℝ) :=
            Finset.sum_le_sum fun α _ => hμ α
        _ = ((frsAgreeSet P (evalWordFamily P Φ u z) f).card : ℝ) := by simp
    rw [← hτ]
    exact Nat.ceil_le.mpr hτ_le
  obtain ⟨g, hgL, hgf⟩ := hbij.surjOn ⟨hf, hcard_ge⟩
  have hgfin : g ∈ Lfin := Finset.mem_coe.mp hgL
  refine ⟨g, ⟨hgfin, hgf, ?_⟩, ?_⟩
  · unfold frsWeightedAgr
    rw [← hgf, hagr g hgfin]
  · rintro g' ⟨hg'fin, hg'f, _⟩
    exact hbij.injOn (Finset.mem_coe.mpr hg'fin) hgL (hg'f.trans hgf.symm)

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
  let H := (Fintype.piFinset A).filter fun z =>
    t ≤ (frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card
  have hH_le : (qA * H.card : ℝ) ≤
      min (errIKS P.D.card P.k P.s r t Δ m) (errPts P.D.card P.k P.s r t Δ) *
        (Fintype.piFinset A).card :=
    card_unexplained_le_min_err P Φ hr1 hrs hkn htlo hthi hm A hq1 hq u H
      (Finset.filter_subset _ _) f
      (fun z hz => ⟨hf z (Finset.mem_filter.mp hz).left, (Finset.mem_filter.mp hz).right⟩)
      (fun _ hg => by rw [hempty] at hg; exact False.elim hg)
  have hA_pos : (0 : ℝ) < ((Fintype.piFinset A).card : ℝ) := by
    rw [Fintype.card_piFinset]
    exact_mod_cast Finset.prod_pos fun i _ => lt_of_lt_of_le (by omega) (hq i)
  have hn_pos : (0 : ℝ) < (P.D.card : ℝ) := Nat.cast_pos.mpr P.hD.card_pos
  have hqA_pos : (0 : ℝ) < (qA : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_split :
      ∑ z ∈ Fintype.piFinset A,
          ((frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card : ℝ) ^ qqry ≤
        (H.card : ℝ) * (P.D.card : ℝ) ^ qqry +
          ((Fintype.piFinset A).card : ℝ) * (((t - 1 : ℕ) : ℝ) ^ qqry) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Fintype.piFinset A)
      (fun z => t ≤ (frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card)]
    refine add_le_add ?_ ?_
    · calc ∑ z ∈ H, ((frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card : ℝ) ^ qqry
          ≤ ∑ _z ∈ H, (P.D.card : ℝ) ^ qqry :=
            Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)) _
        _ = (H.card : ℝ) * (P.D.card : ℝ) ^ qqry := by simp
    · let Hc := (Fintype.piFinset A).filter fun z =>
        ¬ t ≤ (frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card
      calc ∑ z ∈ Hc, ((frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card : ℝ) ^ qqry
          ≤ ∑ _z ∈ Hc, (((t - 1 : ℕ) : ℝ) ^ qqry) :=
            Finset.sum_le_sum fun z hz => by
              have hlt : (frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card < t :=
                Nat.lt_of_not_ge (Finset.mem_filter.mp hz).right
              exact pow_le_pow_left₀ (Nat.cast_nonneg _)
                (by exact_mod_cast show
                  (frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card ≤ t - 1 by omega) _
        _ = (Hc.card : ℝ) * (((t - 1 : ℕ) : ℝ) ^ qqry) := by simp
        _ ≤ ((Fintype.piFinset A).card : ℝ) * (((t - 1 : ℕ) : ℝ) ^ qqry) :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (by positivity)
  have hden_pos : (0 : ℝ) < ((Fintype.piFinset A).card : ℝ) * (P.D.card : ℝ) ^ qqry := by
    positivity
  have hH_div : (H.card : ℝ) / ((Fintype.piFinset A).card : ℝ) ≤
      min (errIKS P.D.card P.k P.s r t Δ m) (errPts P.D.card P.k P.s r t Δ) / (qA : ℝ) := by
    rw [div_le_div_iff₀ hA_pos hqA_pos]
    linarith
  calc (∑ z ∈ Fintype.piFinset A,
          ((frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card : ℝ) ^ qqry) /
        ((Fintype.piFinset A).card * (P.D.card : ℝ) ^ qqry)
      ≤ ((H.card : ℝ) * (P.D.card : ℝ) ^ qqry +
          ((Fintype.piFinset A).card : ℝ) * (((t - 1 : ℕ) : ℝ) ^ qqry)) /
        ((Fintype.piFinset A).card * (P.D.card : ℝ) ^ qqry) :=
        div_le_div_of_nonneg_right hsum_split (le_of_lt hden_pos)
    _ = (H.card : ℝ) / ((Fintype.piFinset A).card : ℝ) +
          (((t - 1 : ℕ) : ℝ) / (P.D.card : ℝ)) ^ qqry := by
        rw [add_div, div_pow,
          mul_div_mul_right _ _ (ne_of_gt (pow_pos hn_pos qqry)),
          mul_div_mul_left _ _ (ne_of_gt hA_pos)]
    _ ≤ min (errIKS P.D.card P.k P.s r t Δ m) (errPts P.D.card P.k P.s r t Δ) / (qA : ℝ) +
          (((t - 1 : ℕ) : ℝ) / (P.D.card : ℝ)) ^ qqry := by linarith

/-- Out-of-domain unique list-collapse collision bound. -/
theorem frs_ood_unique_collapse {F : Type*} [Field F] [DecidableEq F]
    {k : ℕ} (Lcw : Finset F[X]) (hdeg : ∀ f ∈ Lcw, f ∈ Polynomial.degreeLT F k)
    (U : Finset F) :
    (U.filter (fun ζ => ∃ f ∈ Lcw, ∃ g ∈ Lcw, f ≠ g ∧ f.eval ζ = g.eval ζ)).card ≤
      Lcw.card.choose 2 * (k - 1) := by
  simpa only [one_mul] using card_pair_collision_le U Lcw (fun f ζ => f.eval ζ) 1 (k - 1)
    fun f hf g hg hne => by
      have hfg_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
      have hfg_deg : (f - g).natDegree ≤ k - 1 := by
        have hm := (Polynomial.degreeLT F k).sub_mem (hdeg f hf) (hdeg g hg)
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hfg_ne] at hm
        have hlt : (f - g).natDegree < k := by exact_mod_cast hm
        omega
      rw [one_mul]
      exact (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hfg_ne fun ζ hζ => by
        rw [Polynomial.eval_sub, sub_eq_zero]
        exact (Finset.mem_filter.mp hζ).2).trans hfg_deg

end Cslib.Code.FoldedRSProximityGaps
