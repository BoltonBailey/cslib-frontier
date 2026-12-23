/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs

import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Echelon
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.FoldedWronskian
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GWCramerExtract
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GridInjection
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Unified Capacity-Achieving Correlated Agreement for Folded Reed–Solomon Codes

This module combines the symbolic Guruswami–Wang linear system (`gw_setup_subcase_B`),
single-system Cramer extraction (`gw_extend_eval_rows_and_extract`), iterated kernel shrinkage
(`iterated_kernel_shrinkage`), and sub-coordinate point sampling (`point_sampling_injection_count`)
to prove unified zero-loss correlated agreement over arbitrary linearly independent polynomial
families, along with its corollaries for affine subspaces, low-degree parameterized curves, and
multilinear hypercube folding.

This module lifts Wronskian-type local-kernel nullity bounds on subspaces `V ≤ degreeLT F k` to the
weighted polymatroid hereditary bound `IsHereditarilyBounded` with constant `MStar k s d`, and
applies it with `folded_wronskian_nullity_bound` to establish iterated kernel shrinkage over
`m`-tuples of folded Reed–Solomon evaluation blocks.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.frs_correlated_agreement_iks`: unified capacity-achieving
  correlated agreement via Iterated Kernel Shrinkage.
* `Cslib.Code.FoldedRSProximityGaps.frs_correlated_agreement_pts`: companion correlated agreement
  via sub-coordinate point sampling.
* `Cslib.Code.FoldedRSProximityGaps.frs_ca_affine_subspace`: affine subspaces achieve soundness
  error completely independent of subspace dimension `p`.
* `Cslib.Code.FoldedRSProximityGaps.frs_ca_low_degree_curve`: degree-`p` parameterized curves
  (`Δ = p`).
* `Cslib.Code.FoldedRSProximityGaps.frs_ca_multilinear_folding`: multilinear hypercube folding
  (`2^ℓ` words with `Δ = ℓ`).
* `Cslib.Code.FoldedRSProximityGaps.isHereditarilyBounded_of_nullity_bound`: lifts any
  Wronskian-type local-kernel nullity bound for a predicate-defined local kernel family to
  `IsHereditarilyBounded Finset.univ (fun α => localKer α V) μ (MStar k s d)`.
* `Cslib.Code.FoldedRSProximityGaps.iterated_kernel_shrinkage`: lower bound on the number of
  `m`-tuples in `S` on which folded block evaluation is injective on `V`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial MvPolynomial Finset

/-- Lift a Wronskian-type local-kernel nullity bound on subspaces of `degreeLT F k` to the weighted
polymatroid hereditary condition `IsHereditarilyBounded` with constant `MStar k s d`. -/
theorem isHereditarilyBounded_of_nullity_bound {F ι : Type*} [Field F] [Fintype ι]
    {s k d : ℕ} (hs : 1 ≤ s) (hdk : d ≤ k) (hds : d ≤ s)
    (V : Submodule F F[X]) (hV : V ≤ Polynomial.degreeLT F k) (hd : Module.finrank F V = d)
    (localKer : ι → (W : Submodule F F[X]) → Submodule F W)
    (Pker : ι → F[X] → Prop)
    (hmem : ∀ (α : ι) (W : Submodule F F[X]) (w : W), w ∈ localKer α W ↔ Pker α w.val)
    (hnull : ∀ (U' : Submodule F F[X]), U' ≤ Polynomial.degreeLT F k →
      ∀ {u : ℕ}, Module.finrank F U' = u → 1 ≤ u → u ≤ k → u ≤ s →
        (s - u + 1) * ∑ α : ι, Module.finrank F (localKer α U') ≤ u * (k - u))
    (μ : ι → ℝ) (hμ : ∀ α, 0 ≤ μ α ∧ μ α ≤ 1) :
    IsHereditarilyBounded (Finset.univ : Finset ι) (fun α => localKer α V) μ (MStar k s d) := by
  have := (degreeLT_finiteDimensional F k).1
  have : FiniteDimensional F V :=
    FiniteDimensional.of_injective _ (Submodule.inclusion_injective hV)
  refine ⟨fun α _ => (hμ α).1, MStar_nonneg hs, fun U => ?_⟩
  let u := Module.finrank F U
  by_cases hu0 : u = 0
  · rw [Submodule.finrank_eq_zero.1 hu0]
    simp only [finrank_bot, Nat.cast_zero, mul_zero]
    exact (sum_eq_zero fun _ _ => by rw [inf_bot_eq, finrank_bot, Nat.cast_zero, mul_zero]).le
  · have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu0
    have hud : u ≤ d := by simpa only [u, hd] using Submodule.finrank_le U
    let U' : Submodule F F[X] := U.map V.subtype
    have hker_eq α :
        Module.finrank F (localKer α V ⊓ U : Submodule F V) = Module.finrank F (localKer α U') := by
      rw [← Submodule.finrank_map_subtype_eq V, ← Submodule.finrank_map_subtype_eq U',
        show (localKer α V ⊓ U).map V.subtype = (localKer α U').map U'.subtype from
          Submodule.ext fun _ => by
            simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.coe_subtype, hmem, U']
            exact ⟨fun ⟨v, ⟨hvP, hvU⟩, hvx⟩ => hvx ▸ ⟨⟨v, v, hvU, rfl⟩, hvP, rfl⟩,
              fun ⟨⟨_, v, hvU, hvw⟩, hvP, hwx⟩ =>
                ⟨v, ⟨by simpa only [Submodule.coe_subtype, ← hvw] using hvP, hvU⟩, hvw.trans hwx⟩⟩]
    have hwrR : ((s : ℝ) - u + 1) * ∑ α : ι, (Module.finrank F (localKer α U') : ℝ) ≤
        (u : ℝ) * ((k : ℝ) - u) := by
      simpa only [u, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (hud.trans hds),
        Nat.cast_sub (hud.trans hdk), Nat.cast_one, Nat.cast_sum] using
        (Nat.cast_le (α := ℝ)).2 (hnull U' (fun _ ⟨v, _, hv⟩ => hv ▸ hV v.property)
          (Submodule.finrank_map_subtype_eq V U) hu1 (hud.trans hdk) (hud.trans hds))
    exact (sum_le_sum fun α _ => by
        simpa [hker_eq α] using mul_le_mul_of_nonneg_right (hμ α).2 (Nat.cast_nonneg _)).trans <|
      (((le_div_iff₀ (show (0 : ℝ) < (s : ℝ) - u + 1 by
          linarith [(Nat.cast_le (α := ℝ)).2 (hud.trans hds)])).2
        (mul_comm ((s : ℝ) - u + 1) _ ▸ hwrR)).trans_eq
        (mul_div_assoc' (u : ℝ) ((k : ℝ) - u) ((s : ℝ) - u + 1)).symm).trans <|
        mul_comm (u : ℝ) (MStar k s d) ▸
          mul_le_mul_of_nonneg_left (psi_le_MStar hs hu1 hud hdk hds) (Nat.cast_nonneg _)

/-- Local-kernel dimension shrinkage sum over `m`-tuples of blocks (core of Lemma 14). -/
private lemma sum_finrank_iterated_ker_le {F : Type*} [Field F]
    (P : FRSParams F) (V : Submodule F F[X]) (hV : V ≤ Polynomial.degreeLT F P.k)
    {d : ℕ} (hd : Module.finrank F V = d) (hdk : d ≤ P.k) (hds : d ≤ P.s)
    (S : Finset P.D) :
    ∀ m : ℕ,
      (∑ T : Fin m → S,
        (Module.finrank F
          (⨅ a : Fin m, frsLocalKer P.s P.γ ((T a).val : F) V : Submodule F V) : ℝ)) ≤
        (d : ℝ) * (MStar P.k P.s d) ^ m := by
  classical
  have := (degreeLT_finiteDimensional F P.k).1
  have : FiniteDimensional F V :=
    FiniteDimensional.of_injective _ (Submodule.inclusion_injective hV)
  let K (α : P.D) : Submodule F V := frsLocalKer P.s P.γ (α : F) V
  let μ : P.D → ℝ := fun α => if α ∈ S then 1 else 0
  have hhb : IsHereditarilyBounded (univ : Finset P.D) K μ (MStar P.k P.s d) :=
    isHereditarilyBounded_of_nullity_bound P.hs hdk hds V hV hd
      (fun (α : P.D) W => frsLocalKer P.s P.γ (α : F) W)
      (fun (α : P.D) f => frsEval P.s P.γ (α : F) f = 0) (fun _ _ _ => Iff.rfl)
      (fun U' hU' _ hU'dim hu1 huk hus =>
        folded_wronskian_nullity_bound P U' hU' hU'dim hu1 huk hus)
      μ fun α => by
        dsimp only [μ]
        split_ifs <;> norm_num
  intro m
  induction m with
  | zero =>
    rw [Fintype.sum_unique, pow_zero, mul_one]
    exact_mod_cast (Submodule.finrank_le _).trans_eq hd
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) => S), Fintype.sum_prod_type_right]
    refine ((sum_le_sum fun T' _ => ?_).trans_eq (sum_mul ..).symm).trans <|
      (mul_le_mul_of_nonneg_right ih (MStar_nonneg P.hs)).trans_eq (by rw [pow_succ, ← mul_assoc])
    let U : Submodule F V := ⨅ a : Fin m, K (T' a).val
    have hinf (α : S) :
        (⨅ a : Fin (m + 1), K (Fin.consEquiv (fun _ : Fin (m + 1) => S) (α, T') a).val) =
        K α.val ⊓ U := le_antisymm
      (le_inf (iInf_le _ 0) (le_iInf fun a => iInf_le _ a.succ))
      (le_iInf fun a => a.cases inf_le_left fun a' => inf_le_right.trans (iInf_le _ a'))
    exact (((sum_congr rfl fun α _ => by rw [hinf α]).trans <|
      (sum_attach S fun α => (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ)).trans
        (by simp only [μ, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter])).trans_le <|
      mul_comm (MStar P.k P.s d) _ ▸ hhb.2.2 U)

open scoped Classical in
/-- Lemma 14: Iterated folded-Wronskian kernel shrinkage over `m`-tuples of blocks. -/
theorem iterated_kernel_shrinkage {F : Type*} [Field F] (P : FRSParams F)
    (V : Submodule F F[X]) (hV : V ≤ Polynomial.degreeLT F P.k)
    {d : ℕ} (hd : Module.finrank F V = d) (hdk : d ≤ P.k) (hds : d ≤ P.s)
    (S : Finset P.D) (m : ℕ) :
    ((S.card : ℝ) ^ m - (d : ℝ) * (MStar P.k P.s d) ^ m) ≤
      ((Finset.univ.filter (fun T : Fin m → S =>
        ∀ v ∈ V, (∀ a, frsEval P.s P.γ ((T a).val : F) v = 0) → v = 0)).card : ℝ) := by
  have := (degreeLT_finiteDimensional F P.k).1
  have : FiniteDimensional F V :=
    FiniteDimensional.of_injective (Submodule.inclusion hV) (Submodule.inclusion_injective hV)
  let p (T : Fin m → S) : Prop := ∀ v ∈ V, (∀ a, frsEval P.s P.γ ((T a).val : F) v = 0) → v = 0
  have hpart : ((univ.filter p).card : ℝ) + ((univ.filter (¬p ·)).card : ℝ) = (S.card : ℝ) ^ m := by
    exact_mod_cast (card_filter_add_card_filter_not (s := (univ : Finset (Fin m → S))) p).trans
      (by simp)
  have hBad_le : ((univ.filter (¬p ·)).card : ℝ) ≤ (d : ℝ) * (MStar P.k P.s d) ^ m :=
    ((show ((univ.filter (¬p ·)).card : ℝ) = ∑ _ ∈ univ.filter (¬p ·), (1 : ℝ) by simp).trans_le <|
      (sum_le_sum fun T hT => by
        obtain ⟨v, hvV, hv0, hvne⟩ := by simpa only [p, not_forall] using (mem_filter.1 hT).2
        exact_mod_cast one_le_finrank_of_exists_ne_zero (x := (⟨v, hvV⟩ : V))
          ((Submodule.mem_iInf _).2 hv0) fun h0 => hvne (congrArg Subtype.val h0)).trans
        (sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _)).trans
      (sum_finrank_iterated_ker_le P V hV hd hdk hds S m)
  linarith

/-- Shared density-to-correlated-agreement driver combining `gw_setup_subcase_B`, double-counting
pigeonhole over a witness space `Ω`, and `gw_extend_eval_rows_and_extract`. -/
private theorem frs_correlated_agreement_of_density.{u} {F : Type u} [Field F] [DecidableEq F]
    {ℓ p Δ r t qA : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (A : Fin ℓ → Finset F) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A)
    (f : (Fin ℓ → F) → F[X]) (hf : ∀ z ∈ H, f z ∈ frsList P (evalWordFamily P Φ u z) t)
    {σ : ℝ} (hσ_pos : 0 < σ)
    (hsize : ((P.k * gwDZ P.D.card P.k P.s r Δ : ℝ) +
      ((P.k * gwDZ P.D.card P.k P.s r Δ +
        (P.D.card - t + 1) * gwBZ P.D.card P.k P.s r Δ : ℝ)) / σ) *
        (Fintype.piFinset A).card < (qA * H.card : ℝ))
    (hdensity : ∀ (Igood : Finset (Fin P.k)) (d : ℕ)
      (Lmat : Matrix (Fin P.k) (Fin P.k) (MvPolynomial (Fin ℓ) F))
      (H1 : Finset (Fin ℓ → F)),
      d ≤ gwDMax P.k r → H1 ⊆ H →
      (∀ z ∈ H1, Module.finrank F (gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood) = d) →
      ∃ (Ω : Type u) (_ : Fintype Ω) (_ : Nonempty Ω) (ι : Type) (_ : Finite ι)
        (evalPts : Ω → ι → P.D × Fin P.s),
        ∀ z ∈ H1, σ * (Fintype.card Ω : ℝ) ≤
          open scoped Classical in
          ((Finset.univ.filter (fun ω : Ω =>
            (∀ i : ι, (evalPts ω i).fst ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z)) ∧
            (∀ v ∈ gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood,
              (∀ i : ι, v.eval (P.γ ^ ((evalPts ω i).snd : ℕ) * ((evalPts ω i).fst : F)) = 0) →
                v = 0))).card : ℝ)) :
    ∃ g ∈ canonicalList P u t, ∃ z ∈ H, evalPolyTuple Φ g z = f z := by
  classical
  let dZ := gwDZ P.D.card P.k P.s r Δ
  let BZ := gwBZ P.D.card P.k P.s r Δ
  obtain ⟨Igood, d, Lmat, rhs, H1, hIgood_card, hd_le_dmax, hH1_sub, hLdeg, hrhs_deg,
    hH1_size, hsys1, hli_dim1⟩ :=
    gw_setup_subcase_B P Φ hr1 hrs hkn htlo A hq u H hH f hf (by
      have hnn : (0 : ℝ) ≤ ((P.k * dZ + (P.D.card - t + 1) * BZ : ℕ) : ℝ) / σ :=
        div_nonneg (Nat.cast_nonneg _) hσ_pos.le
      push_cast [Nat.cast_sub hthi] at hnn ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.piFinset A).card])
  obtain ⟨Ω, _, _, ι, _, evalPts, hcount_z⟩ :=
    hdensity Igood d Lmat H1 hd_le_dmax hH1_sub fun z hz => (hli_dim1 z hz).2
  let goodPair (z : Fin ℓ → F) (ω : Ω) : Prop :=
    (∀ i : ι, (evalPts ω i).fst ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z)) ∧
    (∀ v ∈ gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood,
      (∀ i : ι, v.eval (P.γ ^ ((evalPts ω i).snd : ℕ) * ((evalPts ω i).fst : F)) = 0) → v = 0)
  obtain ⟨ω, hω⟩ : ∃ ω : Ω, σ * (H1.card : ℝ) ≤ ((H1.filter (goodPair · ω)).card : ℝ) :=
    by_contra fun hall => by
      push Not at hall
      have hswap : ∑ ω : Ω, ((H1.filter (goodPair · ω)).card : ℝ) =
          ∑ z ∈ H1, ((univ.filter (goodPair z)).card : ℝ) := by
        exact_mod_cast (by
          simp_rw [card_filter]
          exact sum_comm :
            ∑ ω : Ω, (H1.filter (goodPair · ω)).card = ∑ z ∈ H1, (univ.filter (goodPair z)).card)
      have hlt := sum_lt_sum_of_nonempty univ_nonempty fun ω _ => hall ω
      have hge := sum_le_sum hcount_z
      simp only [sum_const, card_univ, nsmul_eq_mul] at hlt hge
      linarith
  exact gw_extend_eval_rows_and_extract P Φ hr1 hrs hkn htlo hthi A hq u H H1
    (H1.filter (goodPair · ω)) hH hH1_sub (filter_subset _ _) f hf Igood hIgood_card Lmat rhs
    hLdeg hrhs_deg hsys1 (fun z hz => (hli_dim1 z hz).1) (evalPts ω)
    (fun _ hz => (mem_filter.1 hz).2.1) (fun _ hz => (mem_filter.1 hz).2.2) (by
      have hH1_gt : ((P.k * dZ + (P.D.card - t + 1) * BZ : ℕ) : ℝ) / σ *
          (Fintype.piFinset A).card < (qA * H1.card : ℝ) := by
        push_cast [Nat.cast_sub hthi] at hH1_size ⊢
        linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ hσ_pos] at hH1_gt
      nlinarith [Nat.cast_nonneg (α := ℝ) qA])

/-- Theorem 16: Unified capacity-achieving correlated agreement via Iterated Kernel Shrinkage. -/
theorem frs_correlated_agreement_iks {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ r t m qA : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (hm : (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m < (t : ℝ) ^ m)
    (A : Fin ℓ → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A)
    (f : (Fin ℓ → F) → F[X]) (hf : ∀ z ∈ H, f z ∈ frsList P (evalWordFamily P Φ u z) t)
    (hsize : errIKS P.D.card P.k P.s r t Δ m * (Fintype.piFinset A).card < (qA * H.card : ℝ)) :
    ∃ g ∈ canonicalList P u t, ∃ z ∈ H, evalPolyTuple Φ g z = f z := by
  classical
  have _ := hq1
  have hn_pos : (0 : ℝ) < P.D.card := Nat.cast_pos.2 P.hD.card_pos
  refine frs_correlated_agreement_of_density P Φ hr1 hrs hkn htlo hthi A hq u H hH f hf
    (div_pos (sub_pos.2 hm) (pow_pos hn_pos m)) hsize
    fun Igood d Lmat H1 hd_le_dmax hH1_sub hdim1 =>
    ⟨Fin m → P.D, inferInstance, ⟨fun _ => ⟨P.hD.choose, P.hD.choose_spec⟩⟩,
      Fin m × Fin P.s, inferInstance, fun T aj => (T aj.1, aj.2), fun z hz => ?_⟩
  dsimp only
  let Sz := frsAgreeSet P (evalWordFamily P Φ u z) (f z)
  have hiks := iterated_kernel_shrinkage P (gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood)
    inf_le_right (hdim1 z hz) (by grind) (by grind) Sz m
  have hpow_le : (d : ℝ) * (MStar P.k P.s d) ^ m ≤
      (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m :=
    mul_le_mul (Nat.cast_le.2 hd_le_dmax)
      (pow_le_pow_left₀ (MStar_nonneg P.hs) (MStar_mono P.hs hd_le_dmax (by grind) (by grind)) m)
      (pow_nonneg (MStar_nonneg P.hs) m) (Nat.cast_nonneg _)
  have ht_le_S : (t : ℝ) ^ m ≤ (Sz.card : ℝ) ^ m :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (hf z (hH1_sub hz)).2) m
  have hσ_mul : sigmaIKS P.D.card P.k P.s r t m * (Fintype.card (Fin m → P.D) : ℝ) =
      (t : ℝ) ^ m - (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m := by
    simp only [sigmaIKS, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
    exact div_mul_cancel₀ _ (pow_pos hn_pos m).ne'
  let goodSz := univ.filter fun T : Fin m → Sz =>
    ∀ v ∈ gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood,
      (∀ a, frsEval P.s P.γ ((T a).val : F) v = 0) → v = 0
  refine (show sigmaIKS P.D.card P.k P.s r t m * (Fintype.card (Fin m → P.D) : ℝ) ≤
      (goodSz.card : ℝ) by linarith).trans ?_
  convert Nat.cast_le (α := ℝ).2 (card_le_card_of_injOn (s := goodSz)
    (fun (T : Fin m → Sz) a => (T a).val)
    (t := univ.filter fun T : Fin m → P.D => (∀ aj : Fin m × Fin P.s, T aj.1 ∈ Sz) ∧
      ∀ v ∈ gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood,
        (∀ aj : Fin m × Fin P.s, v.eval (P.γ ^ (aj.2 : ℕ) * (T aj.1 : F)) = 0) → v = 0)
    (fun T hT => mem_filter.2 ⟨mem_univ _, fun aj => (T aj.1).property,
      fun v hv hv_ev => (mem_filter.1 hT).2 v hv fun a => funext fun j => hv_ev (a, j)⟩)
    fun _ _ _ _ h => funext fun a => Subtype.ext (congrFun h a))

/-- Theorem 17: Companion correlated agreement via sub-coordinate point sampling. -/
theorem frs_correlated_agreement_pts {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ r t qA : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (A : Fin ℓ → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A)
    (f : (Fin ℓ → F) → F[X]) (hf : ∀ z ∈ H, f z ∈ frsList P (evalWordFamily P Φ u z) t)
    (hsize : errPts P.D.card P.k P.s r t Δ * (Fintype.piFinset A).card < (qA * H.card : ℝ)) :
    ∃ g ∈ canonicalList P u t, ∃ z ∈ H, evalPolyTuple Φ g z = f z := by
  classical
  have _ := hq1
  have hst_ge_k : P.k ≤ P.s * t :=
    ((gw_params_arith P.hk hr1 hrs hkn).2.1.trans htlo).trans (Nat.mul_le_mul_right t (by omega))
  have hnum_pos : (0 : ℝ) < (P.s * t : ℝ) - P.k + 1 := by
    linarith [show (P.k : ℝ) ≤ (P.s : ℝ) * t by exact_mod_cast hst_ge_k]
  have hden_pos : (0 : ℝ) < (P.s * P.D.card : ℝ) := by exact_mod_cast Nat.mul_pos P.hs P.hD.card_pos
  refine frs_correlated_agreement_of_density P Φ hr1 hrs hkn htlo hthi A hq u H hH f hf
    (pow_pos (div_pos hnum_pos hden_pos) _) hsize fun Igood d Lmat H1 hd_le_dmax hH1_sub hdim1 =>
    ⟨Fin d → P.D × Fin P.s, inferInstance,
      ⟨fun _ => (⟨P.hD.choose, P.hD.choose_spec⟩, ⟨0, P.hs⟩)⟩, Fin d, inferInstance, fun ω b => ω b,
      fun z hz => ?_⟩
  dsimp only
  let Sz := frsAgreeSet P (evalWordFamily P Φ u z) (f z)
  have hSz_t : t ≤ Sz.card := (hf z (hH1_sub hz)).2
  have hpts := point_sampling_injection_count P (gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood)
    inf_le_right (hdim1 z hz) (by grind) Sz (by have := Nat.mul_le_mul_left P.s hSz_t; omega)
  have hratio_le1 : ((P.s * t : ℝ) - P.k + 1) / (P.s * P.D.card : ℝ) ≤ 1 :=
    (div_le_one hden_pos).2 <| by
      linarith [show (P.s : ℝ) * t ≤ P.s * P.D.card by exact_mod_cast Nat.mul_le_mul_left P.s hthi,
        Nat.one_le_cast (α := ℝ).2 P.hk]
  have hbase_le : (P.s * t : ℝ) - P.k + 1 ≤ ((P.s * Sz.card - (P.k - 1) : ℕ) : ℝ) := by
    have h1R := (Nat.cast_le (α := ℝ)).2
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left P.s hSz_t) (P.k - 1))
    rw [Nat.cast_sub (by omega : P.k - 1 ≤ P.s * t), Nat.cast_sub P.hk] at h1R
    push_cast at h1R
    linarith
  rw [show (Fintype.card (Fin d → P.D × Fin P.s) : ℝ) = (P.s * P.D.card : ℝ) ^ d by
    simp [Fintype.card_prod, mul_comm]]
  refine ((mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (div_pos hnum_pos hden_pos).le hratio_le1 hd_le_dmax)
    (pow_nonneg hden_pos.le d)).trans_eq
    (by rw [div_pow, div_mul_cancel₀ _ (pow_pos hden_pos d).ne'])).trans <|
    ((pow_le_pow_left₀ hnum_pos.le hbase_le d).trans_eq (Nat.cast_pow _ d).symm).trans ?_
  convert Nat.cast_le (α := ℝ).2 (hpts.trans <| card_le_card_of_injOn
    (fun (J : Fin d → Sz × Fin P.s) b => ((J b).1.val, (J b).2))
    (t := univ.filter fun ω : Fin d → P.D × Fin P.s => (∀ b : Fin d, (ω b).1 ∈ Sz) ∧
      ∀ v ∈ gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood,
        (∀ b : Fin d, v.eval (P.γ ^ ((ω b).2 : ℕ) * ((ω b).1 : F)) = 0) → v = 0)
    (fun J hJ => mem_filter.2 ⟨mem_univ _, fun b => (J b).1.property, (mem_filter.1 hJ).2⟩)
    fun _ _ _ _ h => funext fun b => Prod.ext
      (Subtype.ext (congrArg (fun x : P.D × Fin P.s => x.1) (congrFun h b)))
      (congrArg (fun x : P.D × Fin P.s => x.2) (congrFun h b)))

/-- Nonempty-list wrapper for `frs_correlated_agreement_iks` shared by the family corollaries. -/
private theorem frs_ca_iks_of_nonempty {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ r t m qA : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (hm : (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m < (t : ℝ) ^ m)
    (A : Fin ℓ → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A)
    (hf : ∀ z ∈ H, (frsList P (evalWordFamily P Φ u z) t).Nonempty)
    (hsize : errIKS P.D.card P.k P.s r t Δ m * (Fintype.piFinset A).card < (qA * H.card : ℝ)) :
    (canonicalList P u t).Nonempty :=
  let ⟨g, hg, _⟩ := frs_correlated_agreement_iks P Φ hr1 hrs hkn htlo hthi hm A hq1 hq u H hH
    (fun z => if h : z ∈ H then Classical.choose (hf z h) else 0)
    (fun z hz => by simpa only [hz, ↓reduceDIte] using Classical.choose_spec (hf z hz)) hsize
  ⟨g, hg⟩

/-- Corollary 18a: Affine subspaces achieve soundness error completely independent of dimension
`p`. -/
theorem frs_ca_affine_subspace {F : Type*} [Field F] [DecidableEq F]
    {p r t m qA : ℕ} (P : FRSParams F)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (hm : (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m < (t : ℝ) ^ m)
    (A : Fin p → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H : Finset (Fin p → F)) (hH : H ⊆ Fintype.piFinset A)
    (hf : ∀ z ∈ H,
      (frsList P (fun α j => u 0 α j + ∑ i : Fin p, z i * u i.succ α j) t).Nonempty)
    (hsize : errIKS P.D.card P.k P.s r t 1 m * (Fintype.piFinset A).card < (qA * H.card : ℝ)) :
    (canonicalList P u t).Nonempty := by
  let Φ : PolyFamily F p p 1 :=
    { φ := Fin.cases 1 (fun i : Fin p => MvPolynomial.X i)
      lindep := Fintype.linearIndependent_iff.2 fun c hc b => by
        have h0 : c 0 = 0 := by
          simpa [Fin.sum_univ_succ, MvPolynomial.smul_eq_C_mul] using
            congrArg (MvPolynomial.eval (0 : Fin p → F)) hc
        cases b using Fin.cases with
        | zero => exact h0
        | succ i => simpa [Fin.sum_univ_succ, MvPolynomial.smul_eq_C_mul, h0, Pi.single_apply] using
            congrArg (MvPolynomial.eval (Pi.single i (1 : F))) hc
      deg_le := fun b => by cases b using Fin.cases <;> simp [MvPolynomial.totalDegree_X] }
  exact frs_ca_iks_of_nonempty P Φ hr1 hrs hkn htlo hthi hm A hq1 hq u H hH (fun z hz => by
    convert hf z hz using 2
    ext α j
    simp [evalWordFamily, Φ, Fin.sum_univ_succ]) hsize

/-- Corollary 18b: Degree-`p` parameterized curves (`Δ = p`). -/
theorem frs_ca_low_degree_curve {F : Type*} [Field F] [DecidableEq F]
    {p r t m : ℕ} (P : FRSParams F)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (hm : (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m < (t : ℝ) ^ m)
    (A : Finset F) (hA : A.Nonempty) (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H : Finset F) (hH : H ⊆ A)
    (hf : ∀ z ∈ H,
      (frsList P (fun α j => ∑ b : Fin (p + 1), z ^ (b : ℕ) * u b α j) t).Nonempty)
    (hsize : errIKS P.D.card P.k P.s r t p m < (H.card : ℝ)) :
    (canonicalList P u t).Nonempty := by
  let Φ : PolyFamily F 1 p p :=
    { φ := fun b => (MvPolynomial.X (0 : Fin 1)) ^ (b : ℕ)
      lindep := Fintype.linearIndependent_iff.2 fun c hc b => by
        simpa [MvPolynomial.lcoeff_apply, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial, Finsupp.single_eq_single_iff, ← Fin.ext_iff] using
          congrArg (MvPolynomial.lcoeff F (Finsupp.single (0 : Fin 1) (b : ℕ))) hc
      deg_le := fun b => by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero,
          Finsupp.sum_single_index rfl]
        omega }
  exact frs_ca_iks_of_nonempty P Φ hr1 hrs hkn htlo hthi hm (fun _ => A) hA.card_pos
    (fun _ => le_rfl) u (H.image fun z _ => z)
    (fun _ hv => let ⟨_, hz, hzv⟩ := mem_image.1 hv; hzv ▸ Fintype.mem_piFinset.2 fun _ => hH hz)
    (fun _ hv => let ⟨z, hz, hzv⟩ := mem_image.1 hv; hzv ▸ by
      convert hf z hz using 2
      ext α j
      simp [evalWordFamily, Φ])
    (by
      rw [show (Fintype.piFinset fun _ : Fin 1 => A).card = A.card by simp,
        card_image_of_injective _ fun _ _ h => congrFun h 0]
      nlinarith [Nat.cast_pos (α := ℝ).2 hA.card_pos])

/-- Corollary 18c: Multilinear hypercube folding (`2^ℓ` words with `Δ = ℓ`). -/
theorem frs_ca_multilinear_folding {F : Type*} [Field F] [DecidableEq F]
    {ℓ r t m qA : ℕ} (P : FRSParams F)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (hm : (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m < (t : ℝ) ^ m)
    (A : Fin ℓ → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card)
    (u : (Fin ℓ → Bool) → P.D → Fin P.s → F)
    (H : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A)
    (hf : ∀ z ∈ H, (frsList P (fun α j =>
      ∑ b : Fin ℓ → Bool, (∏ i, MvPolynomial.eval z (mlFactor i (b i))) * u b α j) t).Nonempty)
    (hsize : errIKS P.D.card P.k P.s r t ℓ m * (Fintype.piFinset A).card < (qA * H.card : ℝ)) :
    ∃ g : (Fin ℓ → Bool) → F[X], (∀ b, g b ∈ Polynomial.degreeLT F P.k) ∧
      t ≤ (Finset.univ.filter
        (fun α : P.D => ∀ b, frsEval P.s P.γ (α : F) (g b) = u b α)).card := by
  let p := 2 ^ ℓ - 1
  let eB : Fin (p + 1) ≃ (Fin ℓ → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [p, Nat.sub_add_cancel Nat.one_le_two_pow])).symm
  let Φ : PolyFamily F ℓ p ℓ :=
    { φ := fun idx => ∏ i : Fin ℓ, mlFactor i (eB idx i)
      lindep := Fintype.linearIndependent_iff.2 fun c hc idx0 => by
        let z0 : Fin ℓ → F := fun i => if eB idx0 i then 1 else 0
        have heval_ind (idx : Fin (p + 1)) :
            MvPolynomial.eval z0 (∏ i : Fin ℓ, mlFactor i (eB idx i)) =
              if idx = idx0 then 1 else 0 := by
          rw [map_prod]
          split_ifs with h
          · subst h
            exact prod_eq_one fun i _ => by cases hb : eB idx i <;> simp [mlFactor, z0, hb]
          · obtain ⟨i0, hi0⟩ := Function.ne_iff.1 fun heq => h (eB.injective heq)
            exact prod_eq_zero (mem_univ i0) (by
              cases h1 : eB idx i0 <;> cases h2 : eB idx0 i0 <;> simp_all [mlFactor, z0])
        simpa [MvPolynomial.smul_eq_C_mul, heval_ind] using congrArg (MvPolynomial.eval z0) hc
      deg_le := fun idx => (mvPoly_totalDegree_prod_le _ _ (fun _ => 1) fun i _ => by
        cases eB idx i
        · exact (MvPolynomial.totalDegree_sub _ _).trans (by simp [MvPolynomial.totalDegree_X])
        · simp [mlFactor, MvPolynomial.totalDegree_X]).trans (by simp) }
  let u' : Fin (p + 1) → P.D → Fin P.s → F := fun idx => u (eB idx)
  obtain ⟨g', hg'⟩ := frs_ca_iks_of_nonempty P Φ hr1 hrs hkn htlo hthi hm A hq1 hq u' H hH
    (fun z hz => by
      convert hf z hz using 2
      ext α j
      simpa only [evalWordFamily, Φ, u', map_prod] using Equiv.sum_comp eB fun b =>
        (∏ i, MvPolynomial.eval z (mlFactor i (b i))) * u b α j) hsize
  refine ⟨fun b => g' (eB.symm b), fun b => hg'.1 (eB.symm b), ?_⟩
  simpa only [show univ.filter (fun α : P.D =>
        ∀ b, frsEval P.s P.γ (α : F) (g' (eB.symm b)) = u b α) = corrAgreeSet P u' g' from
      ext fun _ => by
        simp only [corrAgreeSet, mem_filter, mem_univ, true_and, u']
        exact ⟨fun h idx => by simpa using h (eB idx), fun h b => by simpa using h (eB.symm b)⟩]
    using hg'.2

end Cslib.Code.FoldedRSProximityGaps
