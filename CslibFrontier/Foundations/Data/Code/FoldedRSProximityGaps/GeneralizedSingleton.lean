/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import Mathlib.Algebra.CharP.Defs
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.FoldedWronskian
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GWLinearSystem
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.HasseWronskian
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.CorrelatedAgreement
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Polymatroid

/-!
# Weighted Generalized Singleton Bounds for FRS and Multiplicity Codes

Weighted average-radius generalized Singleton bounds for multiplicative Folded Reed–Solomon (FRS)
codes and univariate multiplicity codes (`Cslib.Code.hasseJet`), deduced via a single factored
polymatroid-plus-nullity helper, together with an exact integer tightness construction for FRS
codes at `k = s + 1`.

Finiteness and sharp generalized-Singleton cardinality bound for the canonical correlated-agreement
list `canonicalList P u t` of multiplicative Folded Reed–Solomon (FRS) codes, obtained by lifting
the symbolic Guruswami–Wang lower-triangular linear system to
`FractionRing (MvPolynomial (Fin ℓ) F)` and applying `frs_weighted_generalized_singleton`.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.frs_weighted_generalized_singleton`: sharpened weighted
  average-radius generalized Singleton bound for multiplicative FRS codes.
* `Cslib.Code.FoldedRSProximityGaps.frs_generalized_singleton_tight`: exact integer tightness of
  the FRS generalized Singleton bound at `P.k = P.s + 1` for all `1 ≤ d ≤ min P.s P.D.card`.
* `Cslib.Code.FoldedRSProximityGaps.multiplicity_weighted_generalized_singleton`: sharpened
  weighted average-radius generalized Singleton bound for univariate multiplicity codes when
  `ringChar F = 0` or `k ≤ ringChar F`.
* `Cslib.Code.FoldedRSProximityGaps.MStar_gwDMax_lt_t`: under the Guruswami–Wang threshold
  condition `gwD0 n k s r ≤ (s - r + 1) * t`, the sharp constant `MStar k s (gwDMax k r)` is
  strictly below `t`.
* `Cslib.Code.FoldedRSProximityGaps.frs_canonical_list_card_bound`: `canonicalList P u t` is
  finite with cardinality at most `(P.D.card - MStar P.k P.s (gwDMax P.k r)) / (t - MStar ...)`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial Finset Cslib.Code

/-! ### Factored Weighted Generalized Singleton Helper -/

/-- Generic weighted average-radius generalized Singleton bound for any additive block evaluation
family satisfying a Wronskian-type local-kernel nullity bound. -/
private theorem weighted_generalized_singleton_of_nullity_bound {F ι : Type*} [Field F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι]
    {s k : ℕ} (hs : 1 ≤ s)
    (ev : ι → F[X] → Fin s → F)
    (hev_sub : ∀ α f g, ev α (f - g) = ev α f - ev α g)
    (localKer : ι → (W : Submodule F F[X]) → Submodule F W)
    (hmem : ∀ (α : ι) (W : Submodule F F[X]) (w : W), w ∈ localKer α W ↔ ev α w.val = 0)
    (hnull : ∀ (U' : Submodule F F[X]), U' ≤ Polynomial.degreeLT F k →
      ∀ {u : ℕ}, Module.finrank F U' = u → 1 ≤ u → u ≤ k → u ≤ s →
        (s - u + 1) * ∑ α : ι, Module.finrank F (localKer α U') ≤ u * (k - u))
    (Lset : Finset F[X]) (hL : Lset.Nonempty)
    (hdeg : ∀ f ∈ Lset, f ∈ Polynomial.degreeLT F k) (hds : affDim F Lset ≤ s)
    (μ : ι → ℝ) (hμ : ∀ α, 0 ≤ μ α ∧ μ α ≤ 1) (w : ι → Fin s → F) :
    let agree : F[X] → Finset ι := fun f => Finset.univ.filter fun α => ev α f = w α
    ∑ f ∈ Lset, (∑ α ∈ agree f, μ α) ≤
      (∑ α ∈ Lset.biUnion agree, μ α) + ((Lset.card : ℝ) - 1) * MStar k s (affDim F Lset) := by
  classical
  intro agree
  obtain ⟨f0, hf0⟩ := hL
  let V : Submodule F F[X] := vectorSpan F (Lset : Set F[X])
  have hV_le : V ≤ Polynomial.degreeLT F k := vectorSpan_le_degreeLT Lset hdeg
  have hdegLT := degreeLT_finiteDimensional F k
  have : FiniteDimensional F (Polynomial.degreeLT F k) := hdegLT.1
  have : FiniteDimensional F V :=
    FiniteDimensional.of_injective (Submodule.inclusion hV_le) (Submodule.inclusion_injective hV_le)
  let d := affDim F Lset
  have hdk : d ≤ k := (Submodule.finrank_mono hV_le).trans_eq hdegLT.2
  let shift : F[X] → V := fun f => if h : f - f0 ∈ V then ⟨f - f0, h⟩ else 0
  have hmem_shift : ∀ f ∈ Lset, f - f0 ∈ V := fun f hf => vsub_mem_vectorSpan F hf hf0
  have hshift_inj : Set.InjOn shift Lset := fun f1 hf1 f2 hf2 heq => by
    simp only [shift, hmem_shift f1 hf1, hmem_shift f2 hf2, ↓reduceDIte, Subtype.mk.injEq] at heq
    exact sub_left_inj.1 heq
  let C : ι → Finset V := fun α => (Lset.filter fun f => α ∈ agree f).image shift
  have hC_card : ∀ α : ι, (C α).card = (Lset.filter fun f => α ∈ agree f).card := fun α =>
    Finset.card_image_of_injOn (hshift_inj.mono (Finset.filter_subset _ _))
  have hpoly := polymatroid_subspace_agreement Finset.univ (fun α => localKer α V) μ (MStar k s d)
    (isHereditarilyBounded_of_nullity_bound hs hdk hds V hV_le rfl localKer
      (fun α f => ev α f = 0) hmem hnull μ hμ)
    (Lset.image shift) ⟨shift f0, Finset.mem_image_of_mem shift hf0⟩ C
    (fun α _ => Finset.image_subset_image (Finset.filter_subset _ _))
    (fun α _ => by
      by_cases hne : (Lset.filter fun f => α ∈ agree f).Nonempty
      · obtain ⟨f1, hf1⟩ := hne
        obtain ⟨hf1L, hf1A⟩ := Finset.mem_filter.1 hf1
        refine ⟨shift f1, fun y hy => ?_⟩
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨hfL, hfA⟩ := Finset.mem_filter.1 hf
        rw [hmem α V, show (shift f - shift f1 : V).val = f - f1 by
            simp only [shift, hmem_shift f hfL, hmem_shift f1 hf1L, ↓reduceDIte,
              AddSubgroupClass.coe_sub]
            abel,
          hev_sub, (Finset.mem_filter.1 hfA).2, (Finset.mem_filter.1 hf1A).2, sub_self]
      · exact ⟨0, fun _ hy => let ⟨f, hf, _⟩ := Finset.mem_image.1 hy; absurd ⟨f, hf⟩ hne⟩)
  rw [Finset.card_image_of_injOn hshift_inj] at hpoly
  have hswap : ∑ f ∈ Lset, ∑ α ∈ agree f, μ α = ∑ α : ι, μ α * ((C α).card : ℝ) := by
    rw [Finset.sum_congr rfl fun f _ => by rw [← Finset.univ_inter (agree f), ← Finset.sum_ite_mem],
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hC_card α, mul_comm]
  have hbiU : ∑ α ∈ Lset.biUnion agree, μ α = ∑ α : ι, if (C α).Nonempty then μ α else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (Finset.ext fun α => by
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, C,
        Finset.image_nonempty, Finset.filter_nonempty_iff]) fun _ _ => rfl
  have hsplit : ∑ α : ι, μ α * ((C α).card : ℝ) =
      (∑ α ∈ Lset.biUnion agree, μ α) + ∑ α : ι, μ α * posSub (C α).card 1 := by
    rw [hbiU, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hne : (C α).Nonempty
    · rw [ite_eq_left hne, show posSub (C α).card 1 = ((C α).card : ℝ) - 1 by
        simpa only [Nat.cast_one] using posSub_eq_sub_of_ge hne.card_pos]
      ring
    · simp [Finset.not_nonempty_iff_eq_empty.1 hne, posSub]
  linarith

/-! ### Main Theorems -/

/-- Sharpened weighted average-radius generalized Singleton bound for FRS codes. -/
theorem frs_weighted_generalized_singleton {F : Type*} [Field F] [DecidableEq F]
    (P : FRSParams F) (Lset : Finset F[X]) (hL : Lset.Nonempty)
    (hdeg : ∀ f ∈ Lset, f ∈ Polynomial.degreeLT F P.k) (hds : affDim F Lset ≤ P.s)
    (μ : P.D → ℝ) (hμ : ∀ α, 0 ≤ μ α ∧ μ α ≤ 1) (w : P.D → Fin P.s → F) :
    ∑ f ∈ Lset, frsWeightedAgr P μ w f ≤
      (∑ α ∈ Lset.biUnion (fun f => frsAgreeSet P w f), μ α) +
        ((Lset.card : ℝ) - 1) * MStar P.k P.s (affDim F Lset) :=
  weighted_generalized_singleton_of_nullity_bound P.hs
    (fun (α : P.D) f => frsEval P.s P.γ (α : F) f)
    (fun _ _ _ => by ext j; simp [frsEval])
    (fun (α : P.D) W => frsLocalKer P.s P.γ (α : F) W)
    (fun _ _ _ => Iff.rfl)
    (fun U' hU' _ hdim hu1 huk hus => folded_wronskian_nullity_bound P U' hU' hdim hu1 huk hus)
    Lset hL hdeg hds μ hμ w

/-- Exact integer tightness of `frs_weighted_generalized_singleton` at `k = s + 1` for all
`1 ≤ d ≤ min s |D|`. -/
theorem frs_generalized_singleton_tight {F : Type*} [Field F] [DecidableEq F]
    (P : FRSParams F) (hk : P.k = P.s + 1) {d : ℕ}
    (hd1 : 1 ≤ d) (hds : d ≤ P.s) (hdn : d ≤ P.D.card) :
    ∃ (w : P.D → Fin P.s → F) (Lset : Finset F[X]),
      Lset.card = d + 1 ∧ (∀ f ∈ Lset, f ∈ Polynomial.degreeLT F P.k) ∧
      affDim F Lset = d ∧
      ∑ f ∈ Lset, (frsAgreeSet P w f).card = P.D.card + d := by
  obtain ⟨α, v, -, hv_def, hv_lt, hv_monic, hv_deg, hv_li⟩ :=
    exists_tight_frs_polys P hk hd1 hds hdn
  let w : P.D → Fin P.s → F := fun _ _ => 0
  let Lset : Finset F[X] := insert 0 (Finset.univ.image v)
  have hv_inj : Function.Injective v := hv_li.injective
  have h0_not_mem : (0 : F[X]) ∉ Finset.univ.image v := fun h =>
    let ⟨i, _, hi⟩ := Finset.mem_image.1 h
    (hv_monic i).ne_zero hi
  have hspan_eq : vectorSpan F (Lset : Set F[X]) = Submodule.span F (Set.range v) :=
    le_antisymm (Submodule.span_le.2 fun _ ⟨f, hf, g, hg, h⟩ => h ▸ Submodule.sub_mem _
      ((Finset.mem_insert.1 hf).elim (fun h0 => h0 ▸ Submodule.zero_mem _)
        fun h1 => let ⟨i, _, hi⟩ := Finset.mem_image.1 h1; hi ▸ Submodule.subset_span ⟨i, rfl⟩)
      ((Finset.mem_insert.1 hg).elim (fun h0 => h0 ▸ Submodule.zero_mem _)
        fun h1 => let ⟨i, _, hi⟩ := Finset.mem_image.1 h1; hi ▸ Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.span_le.2 fun _ ⟨i, hi⟩ => by
        simpa only [← hi, vsub_eq_sub, sub_zero, SetLike.mem_coe] using
          vsub_mem_vectorSpan F (s := (Lset : Set F[X]))
            (Finset.mem_coe.2 <| Finset.mem_insert_of_mem <|
              Finset.mem_image_of_mem v (Finset.mem_univ i))
            (Finset.mem_coe.2 <| Finset.mem_insert_self 0 _))
  have hagr_v : ∀ i : Fin d, frsAgreeSet P w (v i) = {α i} := fun i => Finset.ext fun β => by
    simp only [frsAgreeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hβ => by_contra fun hne => ?_, fun h => by
      subst h
      ext j
      simp only [frsEval, w, hv_def i, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.2 j.isLt) (by simp)⟩
    have hle : ({α i, β} ×ˢ (Finset.univ : Finset (Fin P.s))).card ≤ (v i).natDegree :=
      Polynomial.card_le_natDegree_of_injOn_eval_eq_zero (hv_monic i).ne_zero
        (Set.injOn_of_injective P.horb) fun p hp => by
          rcases Finset.mem_insert.1 (Finset.mem_product.1 hp).1 with h1 | h2
          · rw [h1, hv_def i, Polynomial.eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_range.2 p.2.isLt) (by simp)
          · rw [Finset.mem_singleton.1 h2]
            exact congrFun hβ p.2
    rw [Finset.card_product, Finset.card_pair (Ne.symm hne), Finset.card_univ, Fintype.card_fin,
      hv_deg i] at hle
    have := P.hs
    omega
  refine ⟨w, Lset, by rw [Finset.card_insert_of_notMem h0_not_mem,
      Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin],
    fun f hf => by
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact Submodule.zero_mem _
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hf
        exact hv_lt i,
    by rw [affDim, hspan_eq, finrank_span_eq_card hv_li, Fintype.card_fin], ?_⟩
  rw [Finset.sum_insert h0_not_mem,
    show frsAgreeSet P w 0 = Finset.univ from
      Finset.filter_true_of_mem fun _ _ => funext fun _ => by simp [frsEval, w],
    Finset.card_univ, Fintype.card_coe, Finset.sum_image fun _ _ _ _ h => hv_inj h]
  simp [hagr_v]

/-- Sharpened weighted average-radius generalized Singleton bound for univariate multiplicity
codes. -/
theorem multiplicity_weighted_generalized_singleton {F : Type*} [Field F] [DecidableEq F]
    {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (D : Finset F) (Lset : Finset F[X]) (hL : Lset.Nonempty)
    (hdeg : ∀ f ∈ Lset, f ∈ Polynomial.degreeLT F k) (hds : affDim F Lset ≤ s)
    (μ : D → ℝ) (hμ : ∀ α, 0 ≤ μ α ∧ μ α ≤ 1) (w : D → Fin s → F) :
    ∑ f ∈ Lset, (∑ α ∈ multAgreeSet s D w f, μ α) ≤
      (∑ α ∈ Lset.biUnion (fun f => multAgreeSet s D w f), μ α) +
        ((Lset.card : ℝ) - 1) * MStar k s (affDim F Lset) := by
  have _ := hk
  exact weighted_generalized_singleton_of_nullity_bound hs
    (fun (α : D) f => hasseJet s (α : F) f)
    (fun _ _ _ => by ext j; simp [hasseJet, map_sub])
    (fun (α : D) W => multLocalKer s (α : F) W)
    (fun _ _ _ => Iff.rfl)
    (fun U' hU' _ hdim hu1 huk hus =>
      hasse_wronskian_nullity_bound hchar D U' hU' hdim hu1 huk hus)
    Lset hL hdeg hds μ hμ w

end Cslib.Code.FoldedRSProximityGaps

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial MvPolynomial Finset Matrix

/-- Under the Guruswami–Wang threshold condition `gwD0 n k s r ≤ (s - r + 1) * t`,
`MStar k s (gwDMax k r) < t`. -/
theorem MStar_gwDMax_lt_t {n k s r t : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hrs : r ≤ s)
    (hkn : k - 1 ≤ n * (s - r + 1)) (htlo : gwD0 n k s r ≤ (s - r + 1) * t) :
    MStar k s (gwDMax k r) < (t : ℝ) := by
  obtain ⟨_, hD0_ge_k, _, _⟩ := gw_params_arith hk hr1 hrs hkn
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at htlo; omega
  unfold MStar
  split_ifs with h0
  · exact_mod_cast ht1
  · have hds : gwDMax k r ≤ s := (Nat.min_le_left _ _).trans (by omega)
    have hden_pos : (0 : ℝ) < (s : ℝ) - (gwDMax k r : ℝ) + 1 := by
      have : (gwDMax k r : ℝ) ≤ (s : ℝ) := Nat.cast_le.2 hds
      linarith
    refine max_lt ((div_lt_iff₀ (Nat.cast_pos.2 hs)).2 ?_) ((div_lt_iff₀ hden_pos).2 ?_)
    · have : k ≤ s * t := (hD0_ge_k.trans htlo).trans (Nat.mul_le_mul_right t (by omega))
      have : (k : ℝ) ≤ (s : ℝ) * (t : ℝ) := by exact_mod_cast this
      linarith
    · have hdmax_r : gwDMax k r ≤ r - 1 := Nat.min_le_left _ _
      have hdmax_k : gwDMax k r ≤ k := Nat.min_le_right _ _
      have hmul_le : (s - r + 1) * t ≤ (s - gwDMax k r + 1) * t :=
        Nat.mul_le_mul_right t (by omega)
      have h1R : ((k - gwDMax k r : ℕ) : ℝ) < (((s - gwDMax k r + 1) * t : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k - gwDMax k r < (s - gwDMax k r + 1) * t)
      rw [Nat.cast_sub hdmax_k, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hds, Nat.cast_one,
        mul_comm] at h1R
      exact h1R

/-- Pushforward of `FRSParams` along an injective field homomorphism. -/
private noncomputable def mapFRSParams {F K : Type*} [Field F] [Field K] [DecidableEq K]
    (P : FRSParams F) (ιF : F →+* K) (hιF : Function.Injective ιF) : FRSParams K where
  s := P.s
  k := P.k
  γ := ιF P.γ
  D := P.D.image ιF
  hs := P.hs
  hk := P.hk
  hγ h0 := P.hγ (hιF (h0.trans (map_zero ιF).symm))
  hD := P.hD.image ιF
  hpow _ _ h := P.hpow (hιF (by simpa only [map_pow] using h))
  horb p1 p2 h := by
    obtain ⟨α1, hα1, heq1⟩ := Finset.mem_image.1 p1.1.property
    obtain ⟨α2, hα2, heq2⟩ := Finset.mem_image.1 p2.1.property
    have hinj := P.horb (a₁ := (⟨α1, hα1⟩, p1.2)) (a₂ := (⟨α2, hα2⟩, p2.2))
      (hιF (by simpa only [map_mul, map_pow, heq1, heq2] using h))
    exact Prod.ext (Subtype.ext <| heq1.symm.trans <|
      (congrArg (fun x : P.D × Fin P.s => ιF x.1.val) hinj).trans heq2)
      (congrArg (fun x : P.D × Fin P.s => x.2) hinj)
  hzero h0 := by
    obtain ⟨α, hα, heq⟩ := Finset.mem_image.1 h0
    exact P.hzero ((hιF (heq.trans (map_zero ιF).symm)) ▸ hα)

/-- Abstract-field helper for `frs_canonical_list_card_bound` (avoids unfolding `FractionRing`). -/
private theorem frs_canonical_list_card_bound_over_field
    {F K : Type*} [Field F] [DecidableEq F] [Field K]
    {ℓ p Δ r t : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (ιR : MvPolynomial (Fin ℓ) F →+* K) (hιR_inj : Function.Injective ιR) :
    ∃ Lfin : Finset (Fin (p + 1) → F[X]), (Lfin : Set _) = canonicalList P u t ∧
      (Lfin.card : ℝ) ≤
        ((P.D.card : ℝ) - MStar P.k P.s (gwDMax P.k r)) /
          ((t : ℝ) - MStar P.k P.s (gwDMax P.k r)) := by
  classical
  let ιF : F →+* K := ιR.comp MvPolynomial.C
  have hιF_inj : Function.Injective ιF := hιR_inj.comp (C_injective (Fin ℓ) F)
  set B : ℝ := ((P.D.card : ℝ) - MStar P.k P.s (gwDMax P.k r)) /
    ((t : ℝ) - MStar P.k P.s (gwDMax P.k r))
  have hden_pos := sub_pos.2 (MStar_gwDMax_lt_t P.hs P.hk hr1 hrs hkn htlo)
  have hbound_nn : 0 ≤ B := div_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 hthi]) hden_pos.le
  obtain ⟨a, e, he, _, ha0, ha1, _, hnz, hid⟩ := symbolic_gw_interpolation P Φ hr1 hrs hkn u
  let Ghat (g : Fin (p + 1) → F[X]) : K[X] := ∑ b, Polynomial.C (ιR (Φ.φ b)) * (g b).map ιF
  have hGhat_inj : Function.Injective Ghat := fun g1 g2 heq => funext fun b => by
    ext n
    refine sub_eq_zero.1 <| Fintype.linearIndependent_iff.1 Φ.lindep
      (fun b' => (g1 b').coeff n - (g2 b').coeff n) (hιR_inj ?_) b
    have hc g : (Ghat g).coeff n = ιR (∑ b', (g b').coeff n • Φ.φ b') := by
      simp only [Ghat, finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map, map_sum,
        MvPolynomial.smul_eq_C_mul, map_mul]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    simp only [sub_smul, sum_sub_distrib, map_sub, ← hc, heq, sub_self, map_zero]
  have hGhat_deg {g} (hg : g ∈ canonicalList P u t) : Ghat g ∈ degreeLT K P.k :=
    Submodule.sum_mem _ fun b _ => mem_degreeLT.2 <| (degree_mul_le _ _).trans_lt <|
      (add_le_add degree_C_le degree_map_le).trans_lt <| by
        simpa only [zero_add] using mem_degreeLT.1 (hg.1 b)
  have hGhat_agr g (α) (hα : α ∈ corrAgreeSet P u g) (j : Fin P.s) :
      (Ghat g).eval (ιF (P.γ ^ (j : ℕ) * (α : F))) = ιR (symWord P Φ u α j) := by
    simp only [Ghat, eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, symWord, map_sum,
      map_mul]
    exact sum_congr rfl fun b _ => congrArg _ <| by
      rw [← map_mul ιF, eval_map_apply]
      exact congrArg ιF (congrFun ((mem_filter.1 hα).2 b) j)
  let LK : Matrix (Fin P.k) (Fin P.k) K := (gwSymbolicMatrix P a e).map ιR
  have hlin_K {g} (hg : g ∈ canonicalList P u t) :=
    gw_linear_system_of_agree P Φ hr1 hrs hkn htlo u a e he ha0 ha1 hid
      ιR hιF_inj (Ghat g) (hGhat_deg hg) (corrAgreeSet P u g) hg.2 (hGhat_agr g)
  by_cases hsubA : ∀ j : Fin r, a j.succ e = 0
  · obtain ⟨j, hj⟩ := hnz
    exact ⟨∅, Finset.coe_empty.trans <| (Set.eq_empty_of_forall_notMem fun g hg =>
      Fin.cases (motive := fun j => a j e ≠ 0 → False) (fun h0 => h0 <|
        hιR_inj ((hlin_K hg).2 hsubA |>.trans (map_zero ιR).symm))
        (fun j' h => h (hsubA j')) j hj).symm,
      by simpa only [card_empty, Nat.cast_zero] using hbound_nn⟩
  · push Not at hsubA
    obtain ⟨Igood, d, hIc, hdd, hId⟩ := gw_symbolic_good_indices P a e hsubA
    have hVker_dim := (gw_good_lower_tri_kernel_finrank LK Igood hIc
      (fun i j hij => by simp [LK, gwSymbolicMatrix_isLowerTriangular P a e hij])
      (fun i hi h0 => hId i hi (hιR_inj (h0.trans (map_zero ιR).symm)))).2
    let PK := mapFRSParams P ιF hιF_inj
    let preD (β : PK.D) : P.D :=
      ⟨(mem_image.1 β.property).choose, (mem_image.1 β.property).choose_spec.1⟩
    let liftD (α : P.D) : PK.D := ⟨ιF α.val, mem_image_of_mem ιF α.property⟩
    let wK (β : PK.D) (j : Fin PK.s) : K := ιR (symWord P Φ u (preD β) j)
    have := (degreeLT_finiteDimensional K P.k).1
    have : FiniteDimensional K (gwRowKer LK Igood) := FiniteDimensional.of_injective
      (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective _)
    have hfin_bound (F0 : Finset (Fin (p + 1) → F[X])) (hF0 : ↑F0 ⊆ canonicalList P u t) :
        (F0.card : ℝ) ≤ B := by
      rcases F0.eq_empty_or_nonempty with rfl | hne
      · simpa only [card_empty, Nat.cast_zero] using hbound_nn
      let LsetK := F0.image Ghat
      have hvspan_le : vectorSpan K (LsetK : Set K[X]) ≤ gwRowKer LK Igood :=
        Submodule.span_le.2 fun _ ⟨_, hq1, _, hq2, hsub⟩ => by
          obtain ⟨g1, hg1, rfl⟩ := mem_image.1 (mem_coe.1 hq1)
          obtain ⟨g2, hg2, rfl⟩ := mem_image.1 (mem_coe.1 hq2)
          refine hsub ▸ ⟨(map_sub _ _ _).trans <| sub_eq_zero.2 <| funext fun i => ?_,
            (degreeLT K P.k).sub_mem (hGhat_deg (hF0 hg1)) (hGhat_deg (hF0 hg2))⟩
          simp only [gwRowLinearMap, LinearMap.coe_mk, AddHom.coe_mk, LK, map_apply,
            gwSymbolicMatrix, apply_ite ιR, map_sum, map_mul, map_zero,
            (hlin_K (hF0 hg1)).1 i, (hlin_K (hF0 hg2)).1 i]
      have haff : affDim K LsetK ≤ gwDMax P.k r :=
        (hVker_dim ▸ Submodule.finrank_mono hvspan_le).trans hdd
      have hds : gwDMax P.k r ≤ P.s := (Nat.min_le_left _ _).trans (by omega)
      have hsing := frs_weighted_generalized_singleton PK LsetK (hne.image Ghat)
        (fun _ hq => (mem_image.1 hq).elim fun _ ⟨hg, h⟩ => h ▸ hGhat_deg (hF0 hg))
        (haff.trans hds) (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) wK
      have hsum_agr_ge : (F0.card : ℝ) * t ≤ ∑ q ∈ LsetK, frsWeightedAgr PK (fun _ => 1) wK q := by
        rw [sum_image hGhat_inj.injOn, ← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun g hg => ?_
        rw [frsWeightedAgr, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
        exact (hF0 hg).2.trans <| card_le_card_of_injOn liftD
          (fun α hα => mem_filter.2 ⟨mem_univ _, funext fun j => by
            change (Ghat g).eval ((ιF P.γ) ^ (j : ℕ) * ιF α.val) =
              ιR (symWord P Φ u (preD (liftD α)) j)
            rw [← map_pow ιF, ← map_mul ιF,
              show preD (liftD α) = α from
                Subtype.ext <| hιF_inj (mem_image.1 (liftD α).property).choose_spec.2]
            exact hGhat_agr g α (mem_coe.1 hα) j⟩)
          (fun _ _ _ _ h => Subtype.ext (hιF_inj (congrArg Subtype.val h)))
      rw [sum_const, nsmul_eq_mul, mul_one,
        show LsetK.card = F0.card from card_image_of_injective _ hGhat_inj,
        show MStar PK.k PK.s (affDim K LsetK) = MStar P.k P.s (affDim K LsetK) from rfl] at hsing
      rw [le_div_iff₀ hden_pos]
      linarith only [hsing, hsum_agr_ge, (Nat.cast_le.2 <| (card_le_univ _).trans_eq <|
          (Fintype.card_coe _).trans (card_image_of_injective _ hιF_inj) :
          ((LsetK.biUnion (fun f => frsAgreeSet PK wK f)).card : ℝ) ≤ P.D.card),
        mul_le_mul_of_nonneg_left (MStar_mono P.hs haff (Nat.min_le_right _ _) hds)
          (sub_nonneg.2 (Nat.one_le_cast.2 hne.card_pos))]
    have hfin : (canonicalList P u t).Finite := by_contra fun hinf =>
      let ⟨F0, hsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Nat.floor B + 1)
      (Nat.lt_floor_add_one B).not_ge <| by
        simpa only [hcard, Nat.cast_add, Nat.cast_one] using hfin_bound F0 hsub
    exact ⟨hfin.toFinset, hfin.coe_toFinset, hfin_bound _ hfin.coe_toFinset.le⟩

/-- Finiteness and generalized-Singleton size bound on the canonical correlated-agreement list
`canonicalList P u t`. -/
theorem frs_canonical_list_card_bound {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ r t : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (u : Fin (p + 1) → P.D → Fin P.s → F) :
    ∃ Lfin : Finset (Fin (p + 1) → F[X]), (Lfin : Set _) = canonicalList P u t ∧
      (Lfin.card : ℝ) ≤
        ((P.D.card : ℝ) - MStar P.k P.s (gwDMax P.k r)) /
          ((t : ℝ) - MStar P.k P.s (gwDMax P.k r)) :=
  frs_canonical_list_card_bound_over_field (K := FractionRing (MvPolynomial (Fin ℓ) F))
    P Φ hr1 hrs hkn htlo hthi u (algebraMap _ _) (IsFractionRing.injective _ _)

end Cslib.Code.FoldedRSProximityGaps
