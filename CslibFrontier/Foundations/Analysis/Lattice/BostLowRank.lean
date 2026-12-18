/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.TensorProduct

import CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet
import CslibFrontier.Foundations.Analysis.Lattice.TensorProductRankTwo
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Attainment of `minNormalizedDet` and Bost's low-rank tensor semistability

This module builds on `CslibFrontier.Foundations.Analysis.Lattice.TensorProduct` to establish
attainment of `minNormalizedDet` by a nonzero saturated sublattice, right-factor saturation
transfer, binary cubic matrix-pencil discriminant bounds, and Bost's `(2, 2)` tensor-product
semistability theorem (continuing with `(2, 3)` in
`CslibFrontier.Foundations.Analysis.Lattice.BostTwoThree`):

* **Scaling and saturation transfer:** scaling behavior of `tensorLattice`, together with
  right-factor saturation and quotient identifications for arbitrary-rank full-rank discrete left
  factors.
* **Attainment of `minNormalizedDet`:** finiteness of sublattice determinants below any cutoff and
  existence of a nonzero saturated sublattice attaining `minNormalizedDet L`.
* **Rank-`(2, 2)` tensor-product semistability (`Cslib.ForMathlib.ZLattice.bost_tensor_two_two`):**
  for arbitrary discrete rank-2 lattices `L₁, L₂`, `nd_min(L₁ ⊗ L₂) = nd_min(L₁) · nd_min(L₂)`,
  with equality `nd_min(L₁ ⊗ L₂) = nd(L₁ ⊗ L₂)` when both `L₁` and `L₂` are semistable.

In the slope conventions `μ(L) = -log (nd L)` and `μ_max(L) = -log (nd_min L)`,
`bost_tensor_two_two_of_semistable` matches the rank-`(2, 2)` case of [deShalitParzanchevski2012]
Corollary 1.4 (`arXiv:1211.3454v1`, p. 7), and `bost_tensor_two_two` extends it to arbitrary
discrete rank-2 lattices via saturated-factor descent (the `(2, 2)` case of Bost's conjecture in
[Andre2011] Conjecture 0.1, eq. (2), p. 631). The binary-cubic matrix-pencil
discriminant bound `abs_discCubic_pencil_le_half` (`|disc| ≤ 1 / 2`) is proved directly here as an
explicit low-rank instance of Bost's `SL(N)_ℤ`-invariant-polynomial method ([Bost1994]); the
constant `1 / 2` itself is not stated in [Bost1994].

## References

* E. de Shalit and O. Parzanchevski, *On tensor products of semistable lattices*
  [deShalitParzanchevski2012], author preprint `arXiv:1211.3454v1`: §0 eqs. (0.1)–(0.2) (p. 1,
  degree, slope, semistability), §1.2 eq. (1.7) (p. 3, attainment of `μ_max`), §1.3 (pp. 3–4,
  rank-2 sublattice step), §1.5 eqs. (1.30)–(1.32) (pp. 6–7, duality), and Corollary 1.4 (p. 7,
  `(2, 2)` and `(2, 3)` semistable tensor products).
* Y. André, *On nef and semistable hermitian lattices, and their behaviour under tensor product*
  [Andre2011], *Tohoku Math. J.* (2) 63(4): §0.2–0.3 (pp. 630–631, Conjecture 0.1 eq. (2), Bost's
  conjecture `μ_max(Ē₁ ⊗ Ē₂) = μ_max(Ē₁) + μ_max(Ē₂)` and its equivalence with semistability
  preservation; Proposition 0.2 eq. (3), upper bound with `(1 / 2) log rk` loss).
* J.-B. Bost, *Semi-stability and heights of cycles* [Bost1994], published *Invent. Math.* 118(2)
  GDZ scan: §2.1 Proposition 2.2 (p. 237, eq. (2.3)) and §4.1 Proposition 4.1 / eq. (4.2)
  (pp. 244–245, `SL(N)_ℤ`-invariant polynomials and hypersurface discriminants as background; does
  not state or prove the `(2, 2)` tensor-product theorem or the `1 / 2` pencil constant).
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields* [Bost2001], published
  *Publ. Math. IHÉS* 93 (Numdam PDF): §4.1.1 eq. (4.2) and Lemma 4.2(i)–(ii) eqs. (4.4)–(4.5)
  (pp. 195–196, slope duality, degree additivity on saturated filtrations, rank-1 twists) and
  §4.1.4 Propositions 4.5–4.6 eqs. (4.11), (4.14) (pp. 199–201, filtered slope inequality).
* É. Gaudron and G. Rémond, *Minima, pentes et algèbre tensorielle* [GaudronRemond2013],
  *Israel J. Math.* 195: §1 Corollaire 1.4(2) (p. 567, logarithmic-loss tensor bound; Bost's
  conjecture p. 568) and §2.3 / §5.1 (pp. 570, 580, maximal-slope destabilizing subspace).
-/

public section

open Module InnerProductSpace TensorProduct
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

open ZLattice

namespace Cslib.ForMathlib.ZLattice

section Scaling

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

omit [FiniteDimensional ℝ E] in
/-- Left scalar multiplication commutes with `tensorLattice`. -/
theorem tensorLattice_smul_left (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) (c : ℝ) :
    tensorLattice (c • L₁) L₂ = c • tensorLattice L₁ L₂ := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun _ h => ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
    change (c • x) ⊗ₜ[ℝ] y ∈ (c • tensorLattice L₁ L₂ : Submodule ℤ (E₁ ⊗[ℝ] E₂))
    rw [← TensorProduct.smul_tmul']
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨x ⊗ₜ[ℝ] y, tmul_mem_tensorLattice hx hy, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
    refine Submodule.span_induction (p := fun w _ => c • w ∈ tensorLattice (c • L₁) L₂)
      (fun _ hxy => by
        obtain ⟨x, hx, y, hy, rfl⟩ := hxy
        rw [TensorProduct.smul_tmul']
        exact tmul_mem_tensorLattice ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
          ⟨x, hx, rfl⟩) hy)
      (by rw [smul_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => by rw [smul_add]; exact Submodule.add_mem _ ha hb)
      (fun (k : ℤ) _ _ ha => by rw [smul_comm]; exact Submodule.smul_mem _ k ha) hu

omit [FiniteDimensional ℝ E] in
/-- Right scalar multiplication commutes with `tensorLattice`. -/
theorem tensorLattice_smul_right (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) (c : ℝ) :
    tensorLattice L₁ (c • L₂) = c • tensorLattice L₁ L₂ := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun _ h => ?_
  · rintro _ ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    change x ⊗ₜ[ℝ] (c • y) ∈ (c • tensorLattice L₁ L₂ : Submodule ℤ (E₁ ⊗[ℝ] E₂))
    rw [TensorProduct.tmul_smul]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨x ⊗ₜ[ℝ] y, tmul_mem_tensorLattice hx hy, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
    refine Submodule.span_induction (p := fun w _ => c • w ∈ tensorLattice L₁ (c • L₂))
      (fun _ hxy => by
        obtain ⟨x, hx, y, hy, rfl⟩ := hxy
        rw [← TensorProduct.tmul_smul]
        exact tmul_mem_tensorLattice hx
          ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, hy, rfl⟩))
      (by rw [smul_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => by rw [smul_add]; exact Submodule.add_mem _ ha hb)
      (fun (k : ℤ) _ _ ha => by rw [smul_comm]; exact Submodule.smul_mem _ k ha) hu

end Scaling

section HNAttainment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Determinant of a rank-1 discrete submodule equals the norm of its generator. -/
private theorem latticeDet_finrank_eq_one_generator {M : Submodule ℤ E} [DiscreteTopology M]
    (hM : finrank ℤ M = 1) :
    latticeDet M = ‖((Module.finBasis ℤ M).reindex (finCongr hM) 0 : E)‖ := by
  let bM := (Module.finBasis ℤ M).reindex (finCongr hM)
  have hMeq : M = Submodule.span ℤ {(bM 0 : E)} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (bM 0).property))
    intro x hx
    have hs := congrArg (fun z : M => (z : E)) (bM.sum_repr ⟨x, hx⟩).symm
    simp only [Fin.sum_univ_one, Submodule.coe_smul] at hs
    exact Submodule.mem_span_singleton.mpr ⟨bM.repr ⟨x, hx⟩ 0, hs.symm⟩
  have hb0 : (bM 0 : E) ≠ 0 := fun h => bM.ne_zero 0 (Subtype.ext h)
  have hnd : normalizedDet M = ‖(bM 0 : E)‖ := by
    conv_lhs => rw [hMeq]
    exact normalizedDet_span_singleton hb0
  rwa [normalizedDet_eq_of_finrank_eq_one hM] at hnd

/-- In a rank-1 discrete submodule `K_L`, every rank-1 sublattice `K_U ≤ K_L` has determinant
equal to `n * latticeDet K_L` for some positive natural `n`. -/
private theorem latticeDet_eq_nat_mul_of_finrank_eq_one {K_U K_L : Submodule ℤ E}
    [DiscreteTopology K_L]
    (hKL : K_U ≤ K_L) (hU : finrank ℤ K_U = 1) (hL : finrank ℤ K_L = 1) :
    ∃ n : ℕ, 0 < n ∧ latticeDet K_U = (n : ℝ) * latticeDet K_L := by
  have : DiscreteTopology K_U := DiscreteTopology.of_subset inferInstance hKL
  let bU := (Module.finBasis ℤ K_U).reindex (finCongr hU)
  let bL := (Module.finBasis ℤ K_L).reindex (finCongr hL)
  let c : ℤ := bL.repr ⟨(bU 0 : E), hKL (bU 0).property⟩ 0
  have hsum : (bU 0 : E) = c • (bL 0 : E) := by
    have hs := congrArg (fun z : K_L => (z : E))
      (bL.sum_repr ⟨(bU 0 : E), hKL (bU 0).property⟩).symm
    simpa only [Fin.sum_univ_one, Submodule.coe_smul] using hs
  have hc0 : c ≠ 0 := fun hc => bU.ne_zero 0 (Subtype.ext (by simpa [hc] using hsum))
  refine ⟨c.natAbs, Int.natAbs_pos.mpr hc0, ?_⟩
  rw [latticeDet_finrank_eq_one_generator hU, latticeDet_finrank_eq_one_generator hL,
    hsum, ← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast]

/-- Quotient monotonicity along a shared rank-1 line `(ℝ ∙ v₀)`. -/
private theorem quotientLattice_inf_singleton_le {U L : Submodule ℤ E}
    (hUL : U ≤ L) {v₀ : E} (hv₀U : v₀ ∈ U) :
    quotientLattice (U ⊓ (ℝ ∙ v₀).restrictScalars ℤ) U ≤
      quotientLattice (L ⊓ (ℝ ∙ v₀).restrictScalars ℤ) L := by
  have h1 : Submodule.span ℝ ((U ⊓ (ℝ ∙ v₀).restrictScalars ℤ : Submodule ℤ E) : Set E) =
      ℝ ∙ v₀ := le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span (SetLike.mem_coe.mpr
        (Submodule.mem_inf.mpr ⟨hv₀U, Submodule.mem_span_singleton_self v₀⟩)))))
  have h2 : Submodule.span ℝ ((L ⊓ (ℝ ∙ v₀).restrictScalars ℤ : Submodule ℤ E) : Set E) =
      ℝ ∙ v₀ := le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span (SetLike.mem_coe.mpr
        (Submodule.mem_inf.mpr ⟨hUL hv₀U, Submodule.mem_span_singleton_self v₀⟩)))))
  change U.map (((Submodule.span ℝ ((U ⊓ (ℝ ∙ v₀).restrictScalars ℤ : Submodule ℤ E) :
    Set E))ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) ≤
      L.map (((Submodule.span ℝ ((L ⊓ (ℝ ∙ v₀).restrictScalars ℤ : Submodule ℤ E) :
        Set E))ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)
  rw [h1, h2]
  exact Submodule.map_mono hUL

private theorem finite_mem_closedBall_ne_zero (L : Submodule ℤ E) [DiscreteTopology L] (r : ℝ) :
    {v : E | v ∈ L ∧ v ≠ 0 ∧ ‖v‖ ≤ r}.Finite :=
  ((Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    (Metric.isBounded_closedBall (x := (0 : E)) (r := r))
    L.toAddSubgroup.isClosed_of_discreteTopology).subset fun _ hv =>
    ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hv.2.2, hv.1⟩)

private theorem latticeDet_bot_eq_one_gen (L : Submodule ℤ E) [DiscreteTopology L]
    (hL : finrank ℤ L = 0) : latticeDet L = 1 := by
  have hbot : L = ⊥ := by_contra fun h => (finrank_pos_of_ne_bot h).ne' hL
  rw [hbot, latticeDet_bot]

/-- Inductive factorization of `latticeDet U` for a rank-`(k + 1)` sublattice `U ≤ L` with
`latticeDet U ≤ B`, relative to a minimal nonzero vector `v₀ ∈ U`. -/
private theorem latticeDet_mem_step_factor {k : ℕ} (L : Submodule ℤ E) [DiscreteTopology L] {B : ℝ}
    {U : Submodule ℤ E} (hUL : U ≤ L) (hUrk : finrank ℤ U = k + 1) (hdB : latticeDet U ≤ B)
    {v₀ : E} (hv₀U : v₀ ∈ U) (hv₀0 : v₀ ≠ 0) :
    let K_L := L ⊓ (ℝ ∙ v₀).restrictScalars ℤ
    let Q_L := quotientLattice K_L L
    haveI : DiscreteTopology K_L := DiscreteTopology.of_subset inferInstance inf_le_left
    haveI : DiscreteTopology Q_L := discreteTopology_quotientLattice (inf_le_left : K_L ≤ L)
    if k = 0 then
      ∃ n ∈ Finset.Icc 1 (Nat.floor (B / latticeDet K_L)), latticeDet U = (n : ℝ) * latticeDet K_L
    else Q_L ≠ ⊥ ∧ ∃ n ∈ Finset.Icc 1
        (Nat.floor (B / (latticeDet K_L * minNormalizedDet Q_L ^ k))),
      ∃ V ≤ Q_L, finrank ℤ V = k ∧ latticeDet V ≤ B / latticeDet K_L ∧
        latticeDet U = (n : ℝ) * latticeDet K_L * latticeDet V := by
  intro K_L Q_L
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hUL
  have : DiscreteTopology K_L := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology Q_L := discreteTopology_quotientLattice (inf_le_left : K_L ≤ L)
  let K_U := U ⊓ (ℝ ∙ v₀).restrictScalars ℤ
  let Q_U := quotientLattice K_U U
  have : DiscreteTopology K_U := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology Q_U := discreteTopology_quotientLattice (inf_le_left : K_U ≤ U)
  have hKU_sat : IsSaturated K_U U := isSaturated_inf U (ℝ ∙ v₀)
  have hrkQU : finrank ℤ Q_U = k := by
    have hadd := finrank_add_quotientLattice hKU_sat.1
    change finrank ℤ K_U + finrank ℤ Q_U = finrank ℤ U at hadd
    rw [finrank_inf_singleton_eq_one U hv₀U hv₀0] at hadd
    omega
  have hdetU : latticeDet U = latticeDet K_U * latticeDet Q_U :=
    latticeDet_eq_mul_of_isSaturated hKU_sat
  obtain ⟨n, hn_pos, hn_eq⟩ := latticeDet_eq_nat_mul_of_finrank_eq_one (inf_le_inf_right _ hUL)
    (finrank_inf_singleton_eq_one U hv₀U hv₀0) (finrank_inf_singleton_eq_one L (hUL hv₀U) hv₀0)
  have hK_pos : 0 < latticeDet K_L := latticeDet_pos K_L
  by_cases hk : k = 0
  · subst hk
    have hdetQU : latticeDet Q_U = 1 := latticeDet_bot_eq_one_gen Q_U hrkQU
    simp only [↓reduceIte]
    refine ⟨n, Finset.mem_Icc.mpr ⟨hn_pos, Nat.le_floor ((le_div_iff₀ hK_pos).mpr ?_)⟩,
      by rw [hdetU, hn_eq, hdetQU, mul_one]⟩
    rw [← hn_eq]; simpa [hdetU, hdetQU] using hdB
  · have hQU_le : Q_U ≤ Q_L := quotientLattice_inf_singleton_le hUL hv₀U
    have hQU0 : Q_U ≠ ⊥ := fun h => hk (by rw [h, finrank_bot] at hrkQU; exact hrkQU.symm)
    have hQL0 : Q_L ≠ ⊥ := fun h => hQU0 (le_bot_iff.mp (h ▸ hQU_le))
    simp only [hk, ↓reduceIte]
    have hQ_pos : 0 < minNormalizedDet Q_L := minNormalizedDet_pos hQL0
    have hQU_low : minNormalizedDet Q_L ^ k ≤ latticeDet Q_U := by
      calc minNormalizedDet Q_L ^ k ≤ normalizedDet Q_U ^ finrank ℤ Q_U := by
            rw [hrkQU]
            exact pow_le_pow_left₀ hQ_pos.le (minNormalizedDet_le_normalizedDet hQU_le hQU0) _
        _ = latticeDet Q_U := normalizedDet_pow_finrank (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hQU_high : latticeDet Q_U ≤ B / latticeDet K_L := (le_div_iff₀ hK_pos).mpr <| by
      calc latticeDet Q_U * latticeDet K_L = latticeDet K_L * latticeDet Q_U := mul_comm _ _
        _ ≤ (n : ℝ) * latticeDet K_L * latticeDet Q_U :=
              mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK_pos.le hn1) (latticeDet_nonneg _)
        _ = latticeDet U := by rw [hdetU, hn_eq]
        _ ≤ B := hdB
    have hn_high : n ≤ Nat.floor (B / (latticeDet K_L * minNormalizedDet Q_L ^ k)) :=
      Nat.le_floor <| (le_div_iff₀ (mul_pos hK_pos (pow_pos hQ_pos k))).mpr <| by
        have hmul := mul_le_mul_of_nonneg hQU_low (le_of_eq hn_eq.symm)
          (pow_nonneg hQ_pos.le _) (latticeDet_nonneg _)
        nlinarith [hdB]
    exact ⟨hQL0, n, Finset.mem_Icc.mpr ⟨hn_pos, hn_high⟩, Q_U, hQU_le, hrkQU, hQU_high,
      by rw [hdetU, hn_eq]⟩

/-- For fixed rank `k` and upper bound `B`, only finitely many determinants `latticeDet U ≤ B`
occur among rank-`k` sublattices `U ≤ L` of a discrete lattice `L`. -/
theorem finite_latticeDet_le_of_finrank :
    ∀ (k : ℕ) {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
      [FiniteDimensional ℝ E'] (L : Submodule ℤ E') [DiscreteTopology L] (B : ℝ),
      {d : ℝ | ∃ U ≤ L, finrank ℤ U = k ∧ latticeDet U = d ∧ d ≤ B}.Finite
  | 0, E', _, _, _, L, _, _ =>
    (Set.finite_singleton (1 : ℝ)).subset <| by
      rintro d ⟨U, hU, hrk, rfl, -⟩
      have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU
      exact latticeDet_bot_eq_one_gen U hrk
  | k + 1, E', _, _, _, L, _, B => by
    let R : ℝ := √(k + 1 : ℝ) * (max B 1) ^ ((k + 1 : ℝ)⁻¹)
    let T : E' → Set ℝ := fun v₀ =>
      if k = 0 then
        (fun n : ℕ => (n : ℝ) * latticeDet (L ⊓ (ℝ ∙ v₀).restrictScalars ℤ)) ''
          Finset.Icc 1 (Nat.floor (B / latticeDet (L ⊓ (ℝ ∙ v₀).restrictScalars ℤ)))
      else
        if quotientLattice (L ⊓ (ℝ ∙ v₀).restrictScalars ℤ) L = ⊥ then ∅
        else (fun p : ℕ × ℝ =>
            (p.1 : ℝ) * latticeDet (L ⊓ (ℝ ∙ v₀).restrictScalars ℤ) * p.2) ''
          ((Finset.Icc 1 (Nat.floor (B / (latticeDet (L ⊓ (ℝ ∙ v₀).restrictScalars ℤ) *
            minNormalizedDet (quotientLattice (L ⊓ (ℝ ∙ v₀).restrictScalars ℤ) L) ^ k))) :
              Set ℕ) ×ˢ
            {d : ℝ | ∃ V ≤ quotientLattice (L ⊓ (ℝ ∙ v₀).restrictScalars ℤ) L,
              finrank ℤ V = k ∧ latticeDet V = d ∧
              d ≤ B / latticeDet (L ⊓ (ℝ ∙ v₀).restrictScalars ℤ)})
    refine ((finite_mem_closedBall_ne_zero L R).biUnion (t := T) fun v₀ _ => ?_).subset ?_
    · dsimp only [T]
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact (Finset.finite_toSet _).image _
      · simp only [hk, ↓reduceIte]
        let K_L := L ⊓ (ℝ ∙ v₀).restrictScalars ℤ
        let Q_L := quotientLattice K_L L
        have : DiscreteTopology K_L := DiscreteTopology.of_subset inferInstance inf_le_left
        have : DiscreteTopology Q_L := discreteTopology_quotientLattice (inf_le_left : K_L ≤ L)
        by_cases hQL0 : quotientLattice (L ⊓ (ℝ ∙ v₀).restrictScalars ℤ) L = ⊥
        · simp only [hQL0, ↓reduceIte]; exact Set.finite_empty
        · simp only [hQL0, ↓reduceIte]
          exact ((Finset.finite_toSet _).prod
            (finite_latticeDet_le_of_finrank k Q_L (B / latticeDet K_L))).image _
    · rintro d ⟨U, hUL, hUrk, rfl, hdB⟩
      have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hUL
      have hU0 : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hUrk; omega
      have hmin_le : minimum U ≤ R :=
        (minimum_le_sqrt_mul_normalizedDet hU0).trans <| by
          rw [hUrk, normalizedDet_eq, hUrk]; push_cast
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (latticeDet_nonneg U)
            (hdB.trans (le_max_left _ _)) (by positivity)) (Real.sqrt_nonneg _)
      obtain ⟨v₀, hv₀U, hv₀0, hv₀R⟩ := (minimum_le_iff hU0).mp hmin_le
      refine Set.mem_iUnion₂.mpr ⟨v₀, ⟨hUL hv₀U, hv₀0, hv₀R⟩, ?_⟩
      have hstep := latticeDet_mem_step_factor L hUL hUrk hdB hv₀U hv₀0
      dsimp only [T]
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte] at hstep ⊢
        obtain ⟨n, hn, hdet⟩ := hstep
        exact ⟨n, hn, hdet.symm⟩
      · simp only [hk, ↓reduceIte] at hstep ⊢
        obtain ⟨hQL0, n, hn, V, hV, hVrk, hVB, hdet⟩ := hstep
        simp only [hQL0, ↓reduceIte]
        exact ⟨(n, latticeDet V), ⟨hn, V, hV, hVrk, rfl, hVB⟩, hdet.symm⟩

/-- Attainment of `minNormalizedDet L`: every nonzero discrete lattice `L` admits a nonzero
saturated sublattice `K ≤ L` with `normalizedDet K = minNormalizedDet L` (cf.
[deShalitParzanchevski2012] §1.2, eq. (1.7), `arXiv:1211.3454v1`, p. 3; [GaudronRemond2013] §2.3,
p. 570). -/
theorem exists_isSaturated_normalizedDet_eq_minNormalizedDet (L : Submodule ℤ E)
    [DiscreteTopology L] (hL : L ≠ ⊥) :
    ∃ K ≤ L, K ≠ ⊥ ∧ IsSaturated K L ∧ normalizedDet K = minNormalizedDet L := by
  let S : Set ℝ := {x : ℝ | ∃ U ≤ L, U ≠ ⊥ ∧ normalizedDet U = x ∧ x ≤ normalizedDet L}
  have hS_ne : S.Nonempty := ⟨normalizedDet L, L, le_rfl, hL, rfl, le_rfl⟩
  let B : ℝ := max (normalizedDet L) 1 ^ finrank ℤ L
  have hS_sub : S ⊆ ⋃ k ∈ Finset.Icc 1 (finrank ℤ L),
      (fun d : ℝ => d ^ (1 / (k : ℝ))) ''
        {d : ℝ | ∃ U ≤ L, finrank ℤ U = k ∧ latticeDet U = d ∧ d ≤ B} := by
    rintro x ⟨U, hUL, hU0, rfl, hxL⟩
    have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hUL
    have hU_pos : 0 < finrank ℤ U := finrank_pos_of_ne_bot hU0
    have hU_le : finrank ℤ U ≤ finrank ℤ L := by
      rw [finrank_eq_finrank_span U, finrank_eq_finrank_span L]
      exact Submodule.finrank_mono (Submodule.span_mono hUL)
    refine Set.mem_iUnion₂.mpr ⟨finrank ℤ U, Finset.mem_Icc.mpr ⟨hU_pos, hU_le⟩,
      latticeDet U, ⟨U, hUL, rfl, rfl, ?_⟩, by simpa [one_div] using (normalizedDet_eq U).symm⟩
    rw [← normalizedDet_pow_finrank hU_pos]
    exact (pow_le_pow_left₀ (normalizedDet_nonneg U) (hxL.trans (le_max_left _ _)) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) hU_le)
  have hS_fin : S.Finite := ((Finset.finite_toSet _).biUnion fun k _ =>
    (finite_latticeDet_le_of_finrank k L B).image _).subset hS_sub
  obtain ⟨x, ⟨U, hUL, hU0, rfl, hxL⟩, hx_min⟩ := Set.exists_min_image S id hS_fin hS_ne
  have hU_eq_min : normalizedDet U = minNormalizedDet L := le_antisymm
    ((le_minNormalizedDet_iff hL).mpr fun V hV hV0 => if hVL : normalizedDet V ≤ normalizedDet L
      then hx_min _ ⟨V, hV, hV0, rfl, hVL⟩ else hxL.trans (le_of_not_ge hVL))
    (minNormalizedDet_le_normalizedDet hUL hU0)
  let K := L ⊓ (Submodule.span ℝ (U : Set E)).restrictScalars ℤ
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hUL
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have hUK : U ≤ K := le_inf hUL (fun _ hx => Submodule.subset_span hx)
  have hK0 : K ≠ ⊥ := fun h => hU0 (le_bot_iff.mp (h ▸ hUK))
  have hrk_eq : finrank ℤ U = finrank ℤ K := by
    rw [finrank_eq_finrank_span U, finrank_eq_finrank_span K]
    exact le_antisymm (Submodule.finrank_mono (Submodule.span_mono hUK))
      (Submodule.finrank_mono (Submodule.span_le.mpr fun _ hx => hx.2))
  have hndK : normalizedDet K ≤ normalizedDet U := by
    rw [normalizedDet_eq, normalizedDet_eq, hrk_eq]
    exact Real.rpow_le_rpow (latticeDet_nonneg K)
      (latticeDet_le_of_le_of_finrank_eq hUK hrk_eq) (by positivity)
  exact ⟨K, inf_le_left, hK0, isSaturated_inf L _,
    le_antisymm (hndK.trans_eq hU_eq_min) (minNormalizedDet_le_normalizedDet inf_le_left hK0)⟩

end HNAttainment

section SaturationAndTwoTwo

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem mem_span_tensorLattice_of_mem_span {L₁ : Submodule ℤ E₁} {K₂ : Submodule ℤ E₂}
    {x : E₁} (hx : x ∈ Submodule.span ℝ (L₁ : Set E₁))
    {y : E₂} (hy : y ∈ Submodule.span ℝ (K₂ : Set E₂)) :
    x ⊗ₜ[ℝ] y ∈ Submodule.span ℝ (tensorLattice L₁ K₂ : Set (E₁ ⊗[ℝ] E₂)) := by
  let W := Submodule.span ℝ (tensorLattice L₁ K₂ : Set (E₁ ⊗[ℝ] E₂))
  refine Submodule.span_induction (p := fun a _ => a ⊗ₜ[ℝ] y ∈ W)
    (fun a ha => Submodule.span_induction (p := fun b _ => a ⊗ₜ[ℝ] b ∈ W)
      (fun b hb => Submodule.subset_span (tmul_mem_tensorLattice ha hb))
      (by rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem W)
      (fun _ _ _ _ hp hq => by rw [TensorProduct.tmul_add]; exact Submodule.add_mem W hp hq)
      (fun r _ _ hp => by rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem W r hp) hy)
    (by rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem W)
    (fun _ _ _ _ hp hq => by rw [TensorProduct.add_tmul]; exact Submodule.add_mem W hp hq)
    (fun r _ _ hp => by rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem W r hp) hx

/-- Orthogonal projection along `span ℝ (tensorLattice L₁ K₂)` equals `id ⊗ P_{K₂ᗮ}` whenever `L₁`
spans `E₁`. -/
theorem tensorLattice_lTensor_proj_eq (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (K₂ : Submodule ℤ E₂) :
    let W := Submodule.span ℝ (tensorLattice L₁ K₂ : Set (E₁ ⊗[ℝ] E₂))
    let P₂perp : E₂ →ₗ[ℝ] E₂ := (Submodule.span ℝ (K₂ : Set E₂))ᗮ.starProjection
    ∀ w : E₁ ⊗[ℝ] E₂, Wᗮ.starProjection w = LinearMap.lTensor E₁ P₂perp w := by
  intro W P₂perp w
  let S₂ := Submodule.span ℝ (K₂ : Set E₂)
  let P₂ : E₂ →ₗ[ℝ] E₂ := S₂.starProjection
  let π := LinearMap.lTensor E₁ P₂
  let πperp := LinearMap.lTensor E₁ P₂perp
  have hπ_mem : π w ∈ W := by
    refine TensorProduct.inductionOn w (fun x y => ?_)
      (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem W ha hb)
    exact mem_span_tensorLattice_of_mem_span
      (IsZLattice.span_top (K := ℝ) (L := L₁) ▸ Submodule.mem_top)
      (Submodule.starProjection_apply_mem S₂ y)
  have hπ_orth_lat : ∀ u ∈ tensorLattice L₁ K₂, ⟪u, πperp w⟫_ℝ = 0 := fun u hu => by
    refine Submodule.span_induction (p := fun u _ => ⟪u, πperp w⟫_ℝ = 0)
      (fun _ hxy => by
        obtain ⟨a, _, b, hb, rfl⟩ := hxy
        refine TensorProduct.inductionOn w (fun x y => ?_)
          (fun p q hp hq => by rw [map_add, inner_add_right, hp, hq, add_zero])
        rw [LinearMap.lTensor_tmul, TensorProduct.inner_tmul]
        have h0 : ⟪b, P₂perp y⟫_ℝ = 0 :=
          (Submodule.starProjection_apply_mem S₂ᗮ y) b (Submodule.subset_span hb)
        rw [h0, mul_zero])
      (inner_zero_left _)
      (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun (c : ℤ) _ _ ha => by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, ha, mul_zero])
      hu
  have hπ_orth : ∀ u ∈ W, ⟪u, πperp w⟫_ℝ = 0 := fun u hu =>
    Submodule.span_induction (p := fun u _ => ⟪u, πperp w⟫_ℝ = 0)
      (fun x hx => hπ_orth_lat x hx) (inner_zero_left _)
      (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun c _ _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hu
  have hsplit : π w + πperp w = w := by
    refine TensorProduct.inductionOn w (fun x y => ?_)
      (fun a b ha hb => by rw [map_add, map_add, add_add_add_comm, ha, hb])
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, ← TensorProduct.tmul_add]
    change x ⊗ₜ[ℝ] (S₂.starProjection y + S₂ᗮ.starProjection y) = x ⊗ₜ[ℝ] y
    rw [Submodule.starProjection_add_starProjection_orthogonal (K := S₂) y]
  have hkill : Wᗮ.starProjection (π w) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff Wᗮ).mpr
      ((Submodule.orthogonal_orthogonal W).symm ▸ hπ_mem)
  have hkeep : Wᗮ.starProjection (πperp w) = πperp w :=
    Submodule.starProjection_eq_self_iff.mpr ((Submodule.mem_orthogonal W _).mpr hπ_orth)
  conv_lhs => rw [← hsplit, map_add, hkill, zero_add, hkeep]

/-- Real vector-space basis of `E` lifted from `Module.finBasis ℤ L` for a full-rank discrete
lattice `L`. -/
private noncomputable def basisOfZLattice {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] : Basis (Fin (finrank ℤ L)) ℝ E :=
  let b := Module.finBasis ℤ L
  Basis.mk (v := fun i => (b i : E)) (linearIndependent_coe_of_discrete b) (by
    have hsp : Submodule.span ℝ (Set.range fun i => (b i : E)) =
        Submodule.span ℝ (L : Set E) := by
      refine le_antisymm (Submodule.span_mono (Set.range_subset_iff.mpr fun i => (b i).property))
        (Submodule.span_le.mpr fun x hx => ?_)
      have hsum : x = ∑ i, (b.repr ⟨x, hx⟩ i : ℝ) • (b i : E) := by
        have hc := congrArg (fun z : L => (z : E)) (b.sum_repr ⟨x, hx⟩).symm
        simpa only [Submodule.coe_sum, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ] using hc
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hsp, IsZLattice.span_top])

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem basisOfZLattice_apply {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] (i : Fin (finrank ℤ L)) :
    basisOfZLattice (L := L) i = (Module.finBasis ℤ L i : E) := by
  simp [basisOfZLattice]

omit [FiniteDimensional ℝ E₂] in
/-- Canonical coordinate map along `basisOfZLattice (L := L₁)` on `E₁ ⊗[ℝ] E₂`. -/
private noncomputable def lTensorCoord {L₁ : Submodule ℤ E₁} [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (i : Fin (finrank ℤ L₁)) : (E₁ ⊗[ℝ] E₂) →ₗ[ℝ] E₂ :=
  (TensorProduct.lid ℝ E₂).toLinearMap.comp
    (LinearMap.rTensor E₂ ((basisOfZLattice (L := L₁)).coord i))

omit [FiniteDimensional ℝ E₂] in
private theorem lTensorCoord_tmul {L₁ : Submodule ℤ E₁} [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (i : Fin (finrank ℤ L₁)) (x : E₁) (y : E₂) :
    lTensorCoord (L₁ := L₁) i (x ⊗ₜ[ℝ] y) = (basisOfZLattice (L := L₁)).coord i x • y := by
  simp [lTensorCoord, LinearMap.rTensor_tmul]

omit [FiniteDimensional ℝ E₂] in
/-- Expansion of any tensor along `Module.finBasis ℤ L₁` via `lTensorCoord`. -/
private theorem tensorLattice_lTensor_decomp (L₁ : Submodule ℤ E₁)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] (w : E₁ ⊗[ℝ] E₂) :
    w = ∑ i, (Module.finBasis ℤ L₁ i : E₁) ⊗ₜ[ℝ] lTensorCoord (L₁ := L₁) i w := by
  let B₁ := basisOfZLattice (L := L₁)
  refine TensorProduct.inductionOn w (fun x y => ?_) (fun a b ha hb => by
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ← ha, ← hb])
  conv_lhs => rw [← B₁.sum_repr x]
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.smul_tmul, basisOfZLattice_apply, lTensorCoord_tmul, ← B₁.coord_apply]

omit [FiniteDimensional ℝ E₂] in
private theorem lTensorCoord_mem_tensorLattice (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] {L₂ : Submodule ℤ E₂} {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂)
    (i : Fin (finrank ℤ L₁)) : lTensorCoord (L₁ := L₁) i w ∈ L₂ := by
  let b₁ := Module.finBasis ℤ L₁
  let B₁ := basisOfZLattice (L := L₁)
  refine Submodule.span_induction (p := fun u _ => lTensorCoord (L₁ := L₁) i u ∈ L₂)
    (fun _ hxy => by
      obtain ⟨x, hx, y, hy, rfl⟩ := hxy
      have hsum : x = ∑ j, (b₁.repr ⟨x, hx⟩ j : ℝ) • (b₁ j : E₁) := by
        have hc := congrArg (fun z : L₁ => (z : E₁)) (b₁.sum_repr ⟨x, hx⟩).symm
        simpa only [Submodule.coe_sum, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ] using hc
      have hxi : B₁.coord i x = (b₁.repr ⟨x, hx⟩ i : ℝ) := by
        conv_lhs => rw [hsum]
        simp only [map_sum, map_smul, B₁.coord_apply]
        have heq : ∀ j, B₁.repr (b₁ j : E₁) i = if j = i then 1 else 0 := fun j => by
          rw [← basisOfZLattice_apply j, B₁.repr_self, Finsupp.single_apply]
          by_cases h : i = j <;> simp [h, Ne.symm]
        simp [heq]
      rw [lTensorCoord_tmul, hxi, Int.cast_smul_eq_zsmul]; exact L₂.smul_mem _ hy)
    (by rw [map_zero]; exact L₂.zero_mem)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact L₂.add_mem ha hb)
    (fun (k : ℤ) _ _ ha => by rw [map_zsmul]; exact L₂.smul_mem k ha) hw

omit [FiniteDimensional ℝ E₂] in
private theorem lTensorCoord_mem_span (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] (K₂ : Submodule ℤ E₂) {w : E₁ ⊗[ℝ] E₂}
    (hw : w ∈ Submodule.span ℝ (tensorLattice L₁ K₂ : Set (E₁ ⊗[ℝ] E₂)))
    (i : Fin (finrank ℤ L₁)) :
    lTensorCoord (L₁ := L₁) i w ∈ Submodule.span ℝ (K₂ : Set E₂) := by
  refine Submodule.span_induction
    (p := fun u _ => lTensorCoord (L₁ := L₁) i u ∈ Submodule.span ℝ (K₂ : Set E₂))
    (fun _ hu => Submodule.span_induction
      (p := fun v _ => lTensorCoord (L₁ := L₁) i v ∈ Submodule.span ℝ (K₂ : Set E₂))
      (fun _ hxy => by
        obtain ⟨_, _, y, hy, rfl⟩ := hxy
        rw [lTensorCoord_tmul]
        exact Submodule.smul_mem (Submodule.span ℝ (K₂ : Set E₂)) _ (Submodule.subset_span hy))
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun (k : ℤ) _ _ ha => by
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem (Submodule.span ℝ (K₂ : Set E₂)) (k : ℝ) ha) hu)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) hw

/-- Saturation and quotient identification for a saturated right factor `K₂ ≤ L₂` with any
full-rank discrete left factor `L₁`. -/
theorem tensorLattice_lTensor_isSaturated (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] {K₂ L₂ : Submodule ℤ E₂} (hK₂ : IsSaturated K₂ L₂) :
    IsSaturated (tensorLattice L₁ K₂) (tensorLattice L₁ L₂) ∧
      quotientLattice (tensorLattice L₁ K₂) (tensorLattice L₁ L₂) =
        tensorLattice L₁ (quotientLattice K₂ L₂) := by
  let b₁ := Module.finBasis ℤ L₁
  refine ⟨⟨Submodule.span_le.mpr (by
      rintro _ ⟨x, hx, y, hy, rfl⟩; exact tmul_mem_tensorLattice hx (hK₂.1 hy)),
    fun w hw hwW => ?_⟩, ?_⟩
  · rw [tensorLattice_lTensor_decomp L₁ w]
    exact Submodule.sum_mem _ fun i _ => tmul_mem_tensorLattice (b₁ i).property
      (hK₂.2 _ (lTensorCoord_mem_tensorLattice L₁ hw i) (lTensorCoord_mem_span L₁ K₂ hwW i))
  · let P₂perp : E₂ →ₗ[ℝ] E₂ := (Submodule.span ℝ (K₂ : Set E₂))ᗮ.starProjection
    have hmap :
        quotientLattice (tensorLattice L₁ K₂) (tensorLattice L₁ L₂) =
          (tensorLattice L₁ L₂).map ((LinearMap.lTensor E₁ P₂perp).restrictScalars ℤ) := by
      ext z
      simp only [quotientLattice, Submodule.mem_map, LinearMap.coe_restrictScalars,
        ContinuousLinearMap.coe_coe, tensorLattice_lTensor_proj_eq L₁ K₂, P₂perp]
    rw [hmap]
    change (tensorLattice L₁ L₂).map ((TensorProduct.map LinearMap.id P₂perp).restrictScalars ℤ) =
      tensorLattice L₁ (quotientLattice K₂ L₂)
    rw [map_tensorLattice_eq, show L₁.map ((LinearMap.id : E₁ →ₗ[ℝ] E₁).restrictScalars ℤ) = L₁ from
      L₁.map_id]
    rfl

/-- Bost filtration step on the right factor (cf. [Bost2001] §4.1.1 Lemma 4.2(i), p. 196, and
§4.1.4 Proposition 4.6, pp. 200–201): if `K₂ ≤ L₂` is saturated and every nonzero sublattice of
`L₁ ⊗ K₂` and `L₁ ⊗ (L₂ / K₂)` satisfies the slope bound for `(L₁, L₂)`, then so does `L₁ ⊗ L₂`. -/
theorem bost_tensor_of_destabilizing_right (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    {K₂ L₂ : Submodule ℤ E₂} [DiscreteTopology L₂]
    (hK₂ : IsSaturated K₂ L₂)
    (hK₂_nd : K₂ ≠ ⊥ → minNormalizedDet L₁ * minNormalizedDet L₂ ≤
      minNormalizedDet (tensorLattice L₁ K₂))
    (hQ₂_nd : quotientLattice K₂ L₂ ≠ ⊥ → minNormalizedDet L₁ * minNormalizedDet L₂ ≤
      minNormalizedDet (tensorLattice L₁ (quotientLattice K₂ L₂))) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ minNormalizedDet (tensorLattice L₁ L₂) := by
  by_cases hL₁0 : L₁ = ⊥
  · rw [hL₁0, tensorLattice_bot_left]
    simp only [minNormalizedDet_bot, zero_mul, le_refl]
  by_cases hL₂0 : L₂ = ⊥
  · rw [hL₂0, tensorLattice_bot_right]
    simp only [minNormalizedDet_bot, mul_zero, le_refl]
  let R₁ := restrictToSpan L₁
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : IsZLattice ℝ R₁ := isZLattice_restrictToSpan L₁
  have hres (M : Submodule ℤ E₂) [DiscreteTopology M] :
      minNormalizedDet (tensorLattice R₁ M) = minNormalizedDet (tensorLattice L₁ M) := by
    have : DiscreteTopology (tensorLattice R₁ M) := discreteTopology_tensorLattice R₁ M
    let ι := (Submodule.span ℝ (L₁ : Set E₁)).subtypeₗᵢ.rTensor E₂
    have hmap : (tensorLattice R₁ M).map (ι.toLinearMap.restrictScalars ℤ) =
        tensorLattice L₁ M := by
      change (tensorLattice R₁ M).map
        ((TensorProduct.map (Submodule.span ℝ (L₁ : Set E₁)).subtype
          LinearMap.id).restrictScalars ℤ) = _
      rw [map_tensorLattice_eq, restrictToSpan_map,
        show M.map ((LinearMap.id : E₂ →ₗ[ℝ] E₂).restrictScalars ℤ) = M from M.map_id]
    rw [← minNormalizedDet_map_isometry ι (tensorLattice R₁ M), hmap]
  have : DiscreteTopology K₂ := DiscreteTopology.of_subset inferInstance hK₂.1
  have : DiscreteTopology (quotientLattice K₂ L₂) := discreteTopology_quotientLattice hK₂.1
  have : DiscreteTopology (tensorLattice R₁ L₂) := discreteTopology_tensorLattice R₁ L₂
  have : DiscreteTopology (tensorLattice R₁ K₂) := discreteTopology_tensorLattice R₁ K₂
  have : DiscreteTopology (tensorLattice R₁ (quotientLattice K₂ L₂)) :=
    discreteTopology_tensorLattice R₁ _
  have hR₁0 : R₁ ≠ ⊥ := fun h => hL₁0
    (by rw [← restrictToSpan_map L₁, show restrictToSpan L₁ = ⊥ from h, Submodule.map_bot])
  have hTL := tensorLattice_ne_bot hR₁0 hL₂0
  obtain ⟨hsat, hquot⟩ := tensorLattice_lTensor_isSaturated R₁ hK₂
  rw [← hres L₂, ← minNormalizedDet_restrictToSpan L₁]
  refine le_minNormalizedDet_of_isSaturated_quotient hTL hsat (fun h1 => ?_) (fun hQ => ?_)
  · have hK₂0 : K₂ ≠ ⊥ := fun h => h1 (by rw [h, tensorLattice_bot_right])
    rw [hres K₂, minNormalizedDet_restrictToSpan L₁]
    exact hK₂_nd hK₂0
  · have hQ₂0 : quotientLattice K₂ L₂ ≠ ⊥ := fun h =>
      hQ (by rw [hquot, h, tensorLattice_bot_right])
    rw [hquot, hres (quotientLattice K₂ L₂), minNormalizedDet_restrictToSpan L₁]
    exact hQ₂_nd hQ₂0

/-- For a rank-1 discrete lattice `U`, `normalizedDet U = minimum U` and
`minNormalizedDet U = normalizedDet U`. -/
theorem normalizedDet_eq_minimum_of_finrank_eq_one {U : Submodule ℤ E}
    [DiscreteTopology U] (hU : finrank ℤ U = 1) :
    normalizedDet U = minimum U ∧ minNormalizedDet U = normalizedDet U := by
  have hU0 : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU; omega
  have hmin_eq : minNormalizedDet U = normalizedDet U := by
    rw [minNormalizedDet_eq_latticeDet_of_finrank_eq_one hU, normalizedDet_eq_of_finrank_eq_one hU]
  refine ⟨le_antisymm ?_ ?_, hmin_eq⟩
  · exact hmin_eq ▸ minNormalizedDet_le_minimum hU0
  · simpa [hU] using minimum_le_sqrt_mul_normalizedDet hU0

private theorem bost_tensor_two_two_semistable
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : finrank ℤ L₂ = 2)
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ minNormalizedDet (tensorLattice L₁ L₂) := by
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : IsZLattice ℝ (tensorLattice L₁ L₂) := isZLattice_tensorLattice L₁ L₂
  have hrkT : finrank ℤ (tensorLattice L₁ L₂) = 4 := by rw [finrank_tensorLattice, hL₁, hL₂]
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have hL₂0 : L₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₂; omega
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := tensorLattice_ne_bot hL₁0 hL₂0
  rw [le_minNormalizedDet_iff hT0]
  intro U hU hU0
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU
  have hUrk_pos : 0 < finrank ℤ U := finrank_pos_of_ne_bot hU0
  have hUrk_le : finrank ℤ U ≤ 4 := by
    rw [← hrkT, finrank_eq_finrank_span U, finrank_eq_finrank_span (tensorLattice L₁ L₂)]
    exact Submodule.finrank_mono (Submodule.span_mono hU)
  have hndT : normalizedDet (tensorLattice L₁ L₂) = normalizedDet L₁ * normalizedDet L₂ :=
    normalizedDet_tensorLattice hL₁0 hL₂0
  rcases (by omega : finrank ℤ U = 1 ∨ finrank ℤ U = 2 ∨ finrank ℤ U = 3 ∨ finrank ℤ U = 4) with
    h1 | h2 | h3 | h4
  · obtain ⟨v, hv, hv0, hmv⟩ := exists_norm_eq_minimum hU0
    exact (minNormalizedDet_mul_le_minimum_tensorLattice L₁ L₂ hL₁0 hL₂0).trans
      ((hmv ▸ minimum_le_norm (hU hv) hv0).trans_eq
        (normalizedDet_eq_minimum_of_finrank_eq_one h1).1.symm)
  · exact normalizedDet_ge_of_finrank_eq_two L₁ L₂ hU h2
  · rw [hss₁, hss₂, ← hndT]
    refine le_normalizedDet_of_corank (tensorLattice L₁ L₂) hU hU0 (by omega) fun W hW hWrk => ?_
    rw [dualSubmodule_tensorLattice L₁ L₂] at hW
    have hD₁_pos : 0 < finrank ℝ E₁ := by rw [← ZLattice.rank ℝ L₁, hL₁]; omega
    have hD₂_pos : 0 < finrank ℝ E₂ := by rw [← ZLattice.rank ℝ L₂, hL₂]; omega
    have : Nontrivial E₁ := Module.nontrivial_of_finrank_pos hD₁_pos
    have : Nontrivial E₂ := Module.nontrivial_of_finrank_pos hD₂_pos
    let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
    let D₂ := LinearMap.BilinForm.dualSubmodule (innerₗ E₂) L₂
    have : DiscreteTopology D₁ := discreteTopology_dualSubmodule L₁
    have : DiscreteTopology D₂ := discreteTopology_dualSubmodule L₂
    have : IsZLattice ℝ D₁ := isZLattice_dualSubmodule L₁
    have : IsZLattice ℝ D₂ := isZLattice_dualSubmodule L₂
    have : DiscreteTopology (tensorLattice D₁ D₂) := discreteTopology_tensorLattice D₁ D₂
    have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hW
    have hW0 : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hWrk; omega
    obtain ⟨v, hv, hv0, hmv⟩ := exists_norm_eq_minimum hW0
    have hlow := (minNormalizedDet_mul_le_minimum_tensorLattice D₁ D₂
      (ZLattice.ne_bot D₁) (ZLattice.ne_bot D₂)).trans
      ((hmv ▸ minimum_le_norm (hW hv) hv0).trans_eq
        (normalizedDet_eq_minimum_of_finrank_eq_one (by omega)).1.symm)
    rwa [minNormalizedDet_dualSubmodule_eq_inv L₁ hss₁,
      minNormalizedDet_dualSubmodule_eq_inv L₂ hss₂, ← mul_inv, ← hndT] at hlow
  · rw [hss₁, hss₂, ← hndT, normalizedDet_eq, normalizedDet_eq, h4, hrkT]
    exact Real.rpow_le_rpow (latticeDet_nonneg _)
      (latticeDet_le_of_le_of_finrank_eq hU (h4.trans hrkT.symm)) (by norm_num)

/-- `minNormalizedDet` of `L₁ ⊗ L₂` equals `minNormalizedDet` of
`(restrictToSpan L₁) ⊗ (restrictToSpan L₂)`. -/
theorem minNormalizedDet_tensorLattice_restrictToSpan
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂] :
    minNormalizedDet (tensorLattice (restrictToSpan L₁) (restrictToSpan L₂)) =
      minNormalizedDet (tensorLattice L₁ L₂) := by
  let R₁ := restrictToSpan L₁
  let R₂ := restrictToSpan L₂
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : DiscreteTopology R₂ := discreteTopology_restrictToSpan L₂
  have : DiscreteTopology (tensorLattice R₁ R₂) := discreteTopology_tensorLattice R₁ R₂
  let ι := TensorProduct.mapInclIsometry (Submodule.span ℝ (L₁ : Set E₁))
    (Submodule.span ℝ (L₂ : Set E₂))
  rw [← minNormalizedDet_map_isometry ι (tensorLattice R₁ R₂),
    map_tensorLattice_restrictToSpan]

/-- **Bost `(2, 2)` tensor-product semistability theorem** (the `(2, 2)` case of Bost's conjecture,
[Andre2011] Conjecture 0.1 eq. (2), p. 631; semistable case proved in
[deShalitParzanchevski2012] Corollary 1.4, `arXiv:1211.3454v1`, p. 7, extended here to arbitrary
discrete rank-2 lattices via unstable-factor descent): for arbitrary discrete rank-2 Euclidean
lattices `L₁, L₂`, `nd_min(L₁ ⊗ L₂) = nd_min(L₁) · nd_min(L₂)`. -/
theorem bost_tensor_two_two (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : finrank ℤ L₂ = 2) :
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ := by
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have hL₂0 : L₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₂; omega
  refine le_antisymm (minNormalizedDet_tensorLattice_le hL₁0 hL₂0) ?_
  by_cases hss₁ : minNormalizedDet L₁ < normalizedDet L₁
  · exact (minNormalizedDet_tensorLattice_rank_two_of_lt L₁ L₂ hL₁ hL₂0 hss₁).ge
  · by_cases hss₂ : minNormalizedDet L₂ < normalizedDet L₂
    · let c := (TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry
      have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
      rw [← minNormalizedDet_map_isometry c (tensorLattice L₁ L₂),
        map_tensorLattice_commIsometry, mul_comm]
      exact (minNormalizedDet_tensorLattice_rank_two_of_lt L₂ L₁ hL₂ hL₁0 hss₂).ge
    · have hss₁_eq : minNormalizedDet L₁ = normalizedDet L₁ :=
        le_antisymm (minNormalizedDet_le_normalizedDet le_rfl hL₁0) (le_of_not_gt hss₁)
      have hss₂_eq : minNormalizedDet L₂ = normalizedDet L₂ :=
        le_antisymm (minNormalizedDet_le_normalizedDet le_rfl hL₂0) (le_of_not_gt hss₂)
      have : DiscreteTopology (restrictToSpan L₁) := discreteTopology_restrictToSpan L₁
      have : IsZLattice ℝ (restrictToSpan L₁) := isZLattice_restrictToSpan L₁
      have : DiscreteTopology (restrictToSpan L₂) := discreteTopology_restrictToSpan L₂
      have : IsZLattice ℝ (restrictToSpan L₂) := isZLattice_restrictToSpan L₂
      rw [← minNormalizedDet_tensorLattice_restrictToSpan L₁ L₂,
        ← minNormalizedDet_restrictToSpan L₁, ← minNormalizedDet_restrictToSpan L₂]
      exact bost_tensor_two_two_semistable (restrictToSpan L₁) (restrictToSpan L₂)
        ((finrank_restrictToSpan L₁).trans hL₁) ((finrank_restrictToSpan L₂).trans hL₂)
        (by rw [minNormalizedDet_restrictToSpan L₁, normalizedDet_restrictToSpan L₁, hss₁_eq])
        (by rw [minNormalizedDet_restrictToSpan L₂, normalizedDet_restrictToSpan L₂, hss₂_eq])

/-- Semistable tensor product of two semistable rank-2 discrete lattices
([deShalitParzanchevski2012] Corollary 1.4, `arXiv:1211.3454v1`, p. 7, under
`μ(L) = -log (nd L)`): `nd_min(L₁ ⊗ L₂) = nd(L₁ ⊗ L₂) = nd(L₁) · nd(L₂)`. -/
theorem bost_tensor_two_two_of_semistable (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : finrank ℤ L₂ = 2)
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂) :
    minNormalizedDet (tensorLattice L₁ L₂) = normalizedDet (tensorLattice L₁ L₂) := by
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have hL₂0 : L₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₂; omega
  rw [bost_tensor_two_two L₁ L₂ hL₁ hL₂, hss₁, hss₂, normalizedDet_tensorLattice hL₁0 hL₂0]

end SaturationAndTwoTwo

section BinaryCubic

/-- Discriminant of the binary cubic form `a x^3 + b x^2 y + c x y^2 + d y^3`. -/
@[expose] def discCubic {R : Type*} [Ring R] (a b c d : R) : R :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

/-- `discCubic` commutes with `ℤ → ℝ`. -/
theorem discCubic_intCast (a b c d : ℤ) :
    ((discCubic a b c d : ℤ) : ℝ) = discCubic (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) := by
  simp only [discCubic, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

/-- Leading `x^3` coefficient of `det (x • A + y • B)` for `3 × 3` matrices. -/
@[expose] def pencilA {R : Type*} [CommRing R] (A _ : Matrix (Fin 3) (Fin 3) R) : R :=
  A.det

/-- `x^2 y` coefficient of `det (x • A + y • B)` for `3 × 3` matrices. -/
@[expose] def pencilB {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R) : R :=
  ∑ k : Fin 3, (Matrix.of fun i j => if j = k then B i j else A i j).det

/-- `x y^2` coefficient of `det (x • A + y • B)` for `3 × 3` matrices. -/
@[expose] def pencilC {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R) : R :=
  ∑ k : Fin 3, (Matrix.of fun i j => if j = k then A i j else B i j).det

/-- Trailing `y^3` coefficient of `det (x • A + y • B)` for `3 × 3` matrices. -/
@[expose] def pencilD {R : Type*} [CommRing R] (_ B : Matrix (Fin 3) (Fin 3) R) : R :=
  B.det

/-- Determinant expansion of a `3 × 3` matrix pencil `x • A + y • B`. -/
theorem det_smul_add_smul {R : Type*} [CommRing R]
    (A B : Matrix (Fin 3) (Fin 3) R) (x y : R) :
    (x • A + y • B).det =
      pencilA A B * x ^ 3 + pencilB A B * x ^ 2 * y +
        pencilC A B * x * y ^ 2 + pencilD A B * y ^ 3 := by
  simp only [pencilA, pencilB, pencilC, pencilD, Matrix.det_fin_three, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue]
  norm_num
  ring

/-- The pencil coefficients of integer matrices commute with `ℤ → ℝ`. -/
theorem pencil_map_intCast (M₀ M₁ : Matrix (Fin 3) (Fin 3) ℤ) :
    ((pencilA M₀ M₁ : ℤ) : ℝ) = pencilA (M₀.map Int.cast) (M₁.map Int.cast) ∧
      ((pencilB M₀ M₁ : ℤ) : ℝ) = pencilB (M₀.map Int.cast) (M₁.map Int.cast) ∧
      ((pencilC M₀ M₁ : ℤ) : ℝ) = pencilC (M₀.map Int.cast) (M₁.map Int.cast) ∧
      ((pencilD M₀ M₁ : ℤ) : ℝ) = pencilD (M₀.map Int.cast) (M₁.map Int.cast) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [pencilA, pencilB, pencilC, pencilD, Matrix.det_fin_three, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.map_apply, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Fin.isValue] <;>
    norm_num

/-- Discriminant covariance under linear substitution and scalar rescaling of a `3 × 3` pencil. -/
theorem discCubic_of_pencil_subst {A' B' A B : Matrix (Fin 3) (Fin 3) ℝ}
    {c p q r s : ℝ}
    (h : ∀ x y : ℝ, (x • A' + y • B').det = c * ((p * x + q * y) • A + (r * x + s * y) • B).det) :
    discCubic (pencilA A' B') (pencilB A' B') (pencilC A' B') (pencilD A' B') =
      c ^ 4 * (p * s - q * r) ^ 6 *
        discCubic (pencilA A B) (pencilB A B) (pencilC A B) (pencilD A B) := by
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have hm11 := h (-1) 1
  simp only [det_smul_add_smul] at h10 h01 h11 hm11
  have ha' : pencilA A' B' = c * (pencilA A B * p ^ 3 + pencilB A B * p ^ 2 * r +
      pencilC A B * p * r ^ 2 + pencilD A B * r ^ 3) := by
    simpa using h10
  have hd' : pencilD A' B' = c * (pencilA A B * q ^ 3 + pencilB A B * q ^ 2 * s +
      pencilC A B * q * s ^ 2 + pencilD A B * s ^ 3) := by
    simpa using h01
  have hb' : pencilB A' B' =
      c * (3 * pencilA A B * p ^ 2 * q + pencilB A B * (2 * p * q * r + p ^ 2 * s) +
        pencilC A B * (q * r ^ 2 + 2 * p * r * s) + 3 * pencilD A B * r ^ 2 * s) := by
    linarith [h10, h01, h11, hm11]
  have hc' : pencilC A' B' =
      c * (3 * pencilA A B * p * q ^ 2 + pencilB A B * (q ^ 2 * r + 2 * p * q * s) +
        pencilC A B * (2 * q * r * s + p * s ^ 2) + 3 * pencilD A B * r * s ^ 2) := by
    linarith [h10, h01, h11, hm11]
  simp only [discCubic, ha', hb', hc', hd']
  ring

/-- An integer binary cubic with zero discriminant admits a nontrivial integer root `(p, q)`. -/
theorem exists_int_root_of_discCubic_eq_zero {a b c d : ℤ}
    (hdisc : discCubic a b c d = 0) :
    ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧
      a * p ^ 3 + b * p ^ 2 * q + c * p * q ^ 2 + d * q ^ 3 = 0 := by
  by_cases ha0 : a = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha0]⟩
  by_cases hpq0 : 9 * a * d - b * c = 0 ∧ b ^ 2 - 3 * a * c = 0
  · refine ⟨-b, 3 * a, Or.inr (mul_ne_zero (by decide) ha0), ?_⟩
    linear_combination 3 * a ^ 2 * hpq0.1 + 2 * a * b * hpq0.2
  · refine ⟨9 * a * d - b * c, 2 * (b ^ 2 - 3 * a * c), ?_, ?_⟩
    · by_contra hzero
      push Not at hzero
      exact hpq0 ⟨hzero.1, by omega⟩
    · have hid :
          a * (9 * a * d - b * c) ^ 3 +
            b * (9 * a * d - b * c) ^ 2 * (2 * (b ^ 2 - 3 * a * c)) +
            c * (9 * a * d - b * c) * (2 * (b ^ 2 - 3 * a * c)) ^ 2 +
            d * (2 * (b ^ 2 - 3 * a * c)) ^ 3 =
            -(27 * a ^ 2 * d - 9 * a * b * c + 2 * b ^ 3) * discCubic a b c d := by
        simp only [discCubic]
        ring
      rw [hid, hdisc, mul_zero]

private theorem cubic_tail_lt_lead {a b c d t : ℝ} (ha : a ≠ 0)
    (ht : (|b| + |c| + |d|) / |a| + 2 ≤ |t|) :
    |b * t ^ 2 + c * t + d| < |a * t ^ 3| := by
  have hM2 : (2 : ℝ) ≤ (|b| + |c| + |d|) / |a| + 2 := by
    have hnn : 0 ≤ (|b| + |c| + |d|) / |a| := by positivity
    linarith
  have ht2 : 2 ≤ |t| := hM2.trans ht
  have ht_pos : 0 < |t| := by linarith
  have hM_mul : |b| + |c| + |d| < |a| * (|t| - 1) := by
    rw [mul_comm, ← div_lt_iff₀ (abs_pos.mpr ha)]
    linarith
  have h1 : |b * t ^ 2 + c * t + d| ≤ (|b| + |c| + |d|) * |t| ^ 2 := by
    have hbt : |b * t ^ 2| = |b| * |t| ^ 2 := by rw [abs_mul, abs_pow]
    have hct : |c * t| ≤ |c| * |t| ^ 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg c, (by nlinarith : |t| ≤ |t| ^ 2)]
    have hd' : |d| ≤ |d| * |t| ^ 2 := by
      nlinarith [abs_nonneg d, (by nlinarith : (1 : ℝ) ≤ |t| ^ 2)]
    linarith [abs_add_le (b * t ^ 2) (c * t), abs_add_le (b * t ^ 2 + c * t) d]
  have h2 : (|b| + |c| + |d|) * |t| ^ 2 < |a| * |t| ^ 3 := by
    have hm := mul_lt_mul_of_pos_right hM_mul (sq_pos_of_pos ht_pos)
    have hsub_le : (|t| - 1) * |t| ^ 2 ≤ |t| ^ 3 := by nlinarith [sq_nonneg |t|]
    nlinarith [mul_le_mul_of_nonneg_left hsub_le (abs_nonneg a)]
  simpa only [abs_mul, abs_pow] using h1.trans_lt h2

private theorem exists_root_cubic_pos {a b c d : ℝ} (ha : 0 < a) :
    ∃ t₀ : ℝ, a * t₀ ^ 3 + b * t₀ ^ 2 + c * t₀ + d = 0 := by
  let f : ℝ → ℝ := fun t => a * t ^ 3 + b * t ^ 2 + c * t + d
  have hcont : Continuous f := by fun_prop
  let M : ℝ := (|b| + |c| + |d|) / |a| + 2
  have hM0 : 0 ≤ M := by positivity
  have hbL := cubic_tail_lt_lead ha.ne' (show M ≤ |(-M)| by rw [abs_neg]; exact le_abs_self M)
  have hbR := cubic_tail_lt_lead ha.ne' (le_abs_self M)
  have hL0 : f (-M) ≤ 0 := by
    have haM : |a * (-M) ^ 3| = -(a * (-M) ^ 3) := by
      rw [abs_mul, abs_of_pos ha, abs_pow, abs_neg, abs_of_nonneg hM0]
      ring
    linarith [(abs_lt.mp (haM ▸ hbL)).2]
  have hR0 : 0 ≤ f M := by
    have haM : |a * M ^ 3| = a * M ^ 3 := by
      rw [abs_mul, abs_of_pos ha, abs_pow, abs_of_nonneg hM0]
    linarith [(abs_lt.mp (haM ▸ hbR)).1]
  exact (intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn ⟨hL0, hR0⟩).imp
    fun _ hx => hx.2

private theorem exists_real_root_pencil (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧ (p • A + q • B).det = 0 := by
  by_cases hA : A.det = 0
  · exact ⟨1, 0, by norm_num, by simpa⟩
  have hroot : ∃ t₀ : ℝ, (t₀ • A + B).det = 0 := by
    have ht : ∀ t : ℝ, (t • A + B).det =
        pencilA A B * t ^ 3 + pencilB A B * t ^ 2 + pencilC A B * t + pencilD A B := fun t => by
      simpa [one_smul, mul_one, one_pow] using det_smul_add_smul A B t 1
    rcases lt_or_gt_of_ne hA with ha_neg | ha_pos
    · obtain ⟨t₀, ht₀⟩ := exists_root_cubic_pos (a := -pencilA A B) (b := -pencilB A B)
        (c := -pencilC A B) (d := -pencilD A B) (neg_pos.mpr ha_neg)
      exact ⟨t₀, by rw [ht]; linarith⟩
    · obtain ⟨t₀, ht₀⟩ := exists_root_cubic_pos (a := pencilA A B) (b := pencilB A B)
        (c := pencilC A B) (d := pencilD A B) ha_pos
      exact ⟨t₀, by rw [ht]; exact ht₀⟩
  obtain ⟨t₀, ht₀⟩ := hroot
  let r := √(t₀ ^ 2 + 1)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  refine ⟨t₀ / r, 1 / r, ?_, ?_⟩
  · field_simp [hr_pos.ne']
    rw [Real.sq_sqrt (by positivity)]
  · have hmat : (t₀ / r) • A + (1 / r) • B = r⁻¹ • (t₀ • A + B) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [hmat, Matrix.det_smul, Fintype.card_fin, ht₀, mul_zero]

private theorem hadamard_det_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.det ^ 2 ≤ (∑ i, M i 0 ^ 2) * (∑ i, M i 1 ^ 2) * (∑ i, M i 2 ^ 2) := by
  let c : Fin 3 → ℝ :=
    ![M 1 0 * M 2 1 - M 2 0 * M 1 1,
      M 2 0 * M 0 1 - M 0 0 * M 2 1,
      M 0 0 * M 1 1 - M 1 0 * M 0 1]
  have hdet : M.det = ∑ i, c i * M i 2 := by
    simp only [Matrix.det_fin_three, Fin.sum_univ_three, c, Fin.isValue]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hlag : (∑ i, c i ^ 2) + (∑ i, M i 0 * M i 1) ^ 2 =
      (∑ i, M i 0 ^ 2) * (∑ i, M i 1 ^ 2) := by
    simp only [Fin.sum_univ_three, c, Fin.isValue]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i => M i 2)
  rw [← hdet] at hcs
  have hc_le : ∑ i, c i ^ 2 ≤ (∑ i, M i 0 ^ 2) * (∑ i, M i 1 ^ 2) := by
    nlinarith [sq_nonneg (∑ i, M i 0 * M i 1)]
  exact hcs.trans (mul_le_mul_of_nonneg_right hc_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem sos_cubic_poly_bound {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    2 * p * q * (p * (1 - q) + q * (1 - p)) ≤ 1 / 2 := by
  nlinarith [sq_nonneg (1 - 2 * p * q),
    mul_nonneg (mul_nonneg hp0 hq0) (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1))]

private theorem col2_zero_of_AA {A : Matrix (Fin 3) (Fin 3) ℝ} {σ : Fin 3 → ℝ}
    (hAA : Aᵀ * A = Matrix.diagonal σ) (hσ2 : σ 2 = 0) (i : Fin 3) :
    A i 2 = 0 := by
  have hA2 : ∑ k, A k 2 ^ 2 = 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq, Matrix.diagonal_apply_eq, hσ2] using
      congrFun (congrFun hAA 2) 2
  exact sq_eq_zero_iff.mp <| le_antisymm
    ((Finset.single_le_sum (fun k _ => sq_nonneg (A k 2)) (Finset.mem_univ i)).trans_eq hA2)
    (sq_nonneg _)

private theorem det_eq_zero_of_col_sum_sq_zero {M : Matrix (Fin 3) (Fin 3) ℝ} {k : Fin 3}
    (hk : ∑ i, M i k ^ 2 = 0) : M.det = 0 := by
  have hh := hadamard_det_fin_three M
  have hzero : M.det ^ 2 ≤ 0 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simpa [hk] using hh
    · simpa [hk] using hh
    · simpa [hk] using hh
  exact sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))

private theorem pencilB_sq_of_col2_zero {A B : Matrix (Fin 3) (Fin 3) ℝ} {σ : Fin 3 → ℝ}
    (hAA : Aᵀ * A = Matrix.diagonal σ) (hBB : Bᵀ * B = Matrix.diagonal (1 - σ))
    (hσ2 : σ 2 = 0) :
    pencilA A B = 0 ∧ pencilB A B ^ 2 ≤ σ 0 * σ 1 := by
  have hAcol (j : Fin 3) : ∑ i, A i j ^ 2 = σ j := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq, Matrix.diagonal_apply_eq] using
      congrFun (congrFun hAA j) j
  have hBcol2 : ∑ i, B i 2 ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq, Matrix.diagonal_apply_eq,
      Pi.sub_apply, Pi.one_apply, hσ2, sub_zero] using congrFun (congrFun hBB 2) 2
  have hA2 := col2_zero_of_AA hAA hσ2
  have ha0 : pencilA A B = 0 := det_eq_zero_of_col_sum_sq_zero (k := 2) (by simp [hA2])
  have hkill (k : Fin 3) (hk : k ≠ 2) :
      (Matrix.of fun i j => if j = k then B i j else A i j).det = 0 :=
    det_eq_zero_of_col_sum_sq_zero (k := 2) (by simp [hk.symm, hA2])
  have hb_eq : pencilB A B = (Matrix.of fun i j => if j = 2 then B i j else A i j).det := by
    simp only [pencilB, Fin.sum_univ_three, Fin.isValue,
      hkill 0 (by decide), hkill 1 (by decide), zero_add]
  refine ⟨ha0, ?_⟩
  rw [hb_eq]
  have hh := hadamard_det_fin_three (Matrix.of fun i j => if j = (2 : Fin 3) then B i j else A i j)
  simpa only [Matrix.of_apply, (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2),
    ↓reduceIte, hAcol 0, hAcol 1, hBcol2, mul_one] using hh

private theorem abs_discCubic_diag_col2_edge_side {A B : Matrix (Fin 3) (Fin 3) ℝ} {σ : Fin 3 → ℝ}
    (hAA : Aᵀ * A = Matrix.diagonal σ) (hBB : Bᵀ * B = Matrix.diagonal (1 - σ))
    (hσ2 : σ 2 = 0) {k : Fin 3} (hk01 : k = 0 ∨ k = 1) (hσk : σ k = 1)
    {j : Fin 3} (hj : j ≠ k ∧ j ≠ 2) :
    abs (discCubic (pencilA A B) (pencilB A B) (pencilC A B) (pencilD A B)) ≤ 1 / 2 := by
  have hAcol (m : Fin 3) : ∑ i, A i m ^ 2 = σ m := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq, Matrix.diagonal_apply_eq] using
      congrFun (congrFun hAA m) m
  have hBcol (m : Fin 3) : ∑ i, B i m ^ 2 = 1 - σ m := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq, Matrix.diagonal_apply_eq,
      Pi.sub_apply, Pi.one_apply] using congrFun (congrFun hBB m) m
  have hσj0 : 0 ≤ σ j := hAcol j ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨ha0, hb_sq⟩ := pencilB_sq_of_col2_zero hAA hBB hσ2
  have hb_sq' : pencilB A B ^ 2 ≤ σ j := by
    rcases hk01 with rfl | rfl
    · obtain rfl : j = 1 := by omega
      simpa [hσk] using hb_sq
    · obtain rfl : j = 0 := by omega
      simpa [hσk] using hb_sq
  have hBk_sum : ∑ m, B m k ^ 2 = 0 := by rw [hBcol k, hσk, sub_self]
  have hd0 : pencilD A B = 0 := det_eq_zero_of_col_sum_sq_zero hBk_sum
  have hkill : ∀ m : Fin 3, m ≠ k →
      (Matrix.of fun i c => if c = m then A i c else B i c).det = 0 := fun m hm =>
    det_eq_zero_of_col_sum_sq_zero (k := k) (by simpa [hm.symm] using hBk_sum)
  have hc_eq : pencilC A B = (Matrix.of fun i c => if c = k then A i c else B i c).det := by
    simp only [pencilC, Fin.sum_univ_three]
    rcases hk01 with rfl | rfl
    · rw [hkill 1 (by decide), hkill 2 (by decide)]
      ring
    · rw [hkill 0 (by decide), hkill 2 (by decide)]
      ring
  have hc_sq : pencilC A B ^ 2 ≤ 1 - σ j := by
    rw [hc_eq]
    have hh := hadamard_det_fin_three (Matrix.of fun i c => if c = k then A i c else B i c)
    rcases hk01 with rfl | rfl
    · obtain rfl : j = 1 := by omega
      simpa [hAcol, hBcol, hσk, hσ2] using hh
    · obtain rfl : j = 0 := by omega
      simpa [hAcol, hBcol, hσk, hσ2] using hh
  have hdisc : discCubic (pencilA A B) (pencilB A B) (pencilC A B) (pencilD A B) =
      pencilB A B ^ 2 * pencilC A B ^ 2 := by
    simp only [discCubic, ha0, hd0]
    ring
  rw [hdisc, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hmul : pencilB A B ^ 2 * pencilC A B ^ 2 ≤ σ j * (1 - σ j) :=
    mul_le_mul hb_sq' hc_sq (sq_nonneg _) hσj0
  nlinarith [sq_nonneg (σ j - 1 / 2)]

private theorem two_by_two_disc_bound {x₀ y₀ x₁ y₁ S₀ S₁ σ₀ σ₁ : ℝ}
    (hx₀ : x₀ ^ 2 + y₀ ^ 2 ≤ σ₀) (hx₁ : x₁ ^ 2 + y₁ ^ 2 ≤ σ₁)
    (hS₀ : S₀ ^ 2 = 1 - σ₀) (hS₁ : S₁ ^ 2 = 1 - σ₁) (hS₀_nn : 0 ≤ S₀) (hS₁_nn : 0 ≤ S₁) :
    abs ((x₀ * y₁ - x₁ * y₀) ^ 2 *
      ((x₀ * S₁ + y₁ * S₀) ^ 2 - 4 * (x₀ * y₁ - x₁ * y₀) * (S₀ * S₁))) ≤ 1 / 2 := by
  let b := x₀ * y₁ - x₁ * y₀
  let c := x₀ * S₁ + y₁ * S₀
  let d := S₀ * S₁
  let p := x₀ ^ 2 + y₀ ^ 2
  let q := x₁ ^ 2 + y₁ ^ 2
  let r₀ := √p
  let r₁ := √q
  have hp0 : 0 ≤ p := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hq0 : 0 ≤ q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp1 : p ≤ 1 := by linarith [sq_nonneg S₀]
  have hq1 : q ≤ 1 := by linarith [sq_nonneg S₁]
  have hr₀_sq : r₀ ^ 2 = p := Real.sq_sqrt hp0
  have hr₁_sq : r₁ ^ 2 = q := Real.sq_sqrt hq0
  have hr₀_nn : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hb_sq : b ^ 2 ≤ p * q := by
    have hid : b ^ 2 + (x₀ * x₁ + y₀ * y₁) ^ 2 = p * q := by dsimp [b, p, q]; ring
    nlinarith [sq_nonneg (x₀ * x₁ + y₀ * y₁)]
  have hb_abs : |b| ≤ r₀ * r₁ := by
    rw [← abs_of_nonneg (mul_nonneg hr₀_nn hr₁_nn)]
    exact sq_le_sq.mp (by rw [mul_pow, hr₀_sq, hr₁_sq]; exact hb_sq)
  have hsub_nn : 0 ≤ r₀ * r₁ + b := by linarith [(abs_le.mp hb_abs).1]
  have hadd_nn : 0 ≤ r₀ * r₁ - b := by linarith [(abs_le.mp hb_abs).2]
  have hup : c ^ 2 - 4 * b * d ≤ (r₀ * S₁ + r₁ * S₀) ^ 2 := by
    have hid : (r₀ * S₁ + r₁ * S₀) ^ 2 - (c ^ 2 - 4 * b * d) =
        (y₀ * S₁ - x₁ * S₀) ^ 2 + 2 * (r₀ * r₁ + b) * (S₀ * S₁) := by
      have hp' : r₀ ^ 2 = x₀ ^ 2 + y₀ ^ 2 := hr₀_sq
      have hq' : r₁ ^ 2 = x₁ ^ 2 + y₁ ^ 2 := hr₁_sq
      dsimp only [b, c, d]
      nlinarith [hp', hq']
    nlinarith [sq_nonneg (y₀ * S₁ - x₁ * S₀),
      mul_nonneg hsub_nn (mul_nonneg hS₀_nn hS₁_nn)]
  have hlo : -(r₀ * S₁ + r₁ * S₀) ^ 2 ≤ c ^ 2 - 4 * b * d := by
    have hid : (c ^ 2 - 4 * b * d) + (r₀ * S₁ + r₁ * S₀) ^ 2 =
        c ^ 2 + (r₀ * S₁ - r₁ * S₀) ^ 2 + 4 * (r₀ * r₁ - b) * (S₀ * S₁) := by
      ring
    nlinarith [sq_nonneg c, sq_nonneg (r₀ * S₁ - r₁ * S₀),
      mul_nonneg hadd_nn (mul_nonneg hS₀_nn hS₁_nn)]
  have hmid : abs (c ^ 2 - 4 * b * d) ≤ (r₀ * S₁ + r₁ * S₀) ^ 2 := abs_le.mpr ⟨hlo, hup⟩
  have hrs : (r₀ * S₁ + r₁ * S₀) ^ 2 ≤ 2 * (p * (1 - q) + q * (1 - p)) := by
    have h2 : (r₀ * S₁ + r₁ * S₀) ^ 2 ≤ 2 * (r₀ ^ 2 * S₁ ^ 2 + r₁ ^ 2 * S₀ ^ 2) := by
      nlinarith [sq_nonneg (r₀ * S₁ - r₁ * S₀)]
    have hS₀_le : S₀ ^ 2 ≤ 1 - p := by linarith
    have hS₁_le : S₁ ^ 2 ≤ 1 - q := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hS₁_le hp0, mul_le_mul_of_nonneg_left hS₀_le hq0]
  rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
  calc b ^ 2 * abs (c ^ 2 - 4 * b * d)
      ≤ (p * q) * (2 * (p * (1 - q) + q * (1 - p))) :=
        mul_le_mul hb_sq (hmid.trans hrs) (abs_nonneg _) (mul_nonneg hp0 hq0)
    _ = 2 * p * q * (p * (1 - q) + q * (1 - p)) := by ring
    _ ≤ 1 / 2 := sos_cubic_poly_bound hp0 hp1 hq0 hq1

private theorem ortho_U_of_BB {B : Matrix (Fin 3) (Fin 3) ℝ} {σ : Fin 3 → ℝ}
    (hBB : Bᵀ * B = Matrix.diagonal (1 - σ)) (hσ2 : σ 2 = 0)
    (hσ0 : σ 0 < 1) (hσ1 : σ 1 < 1) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℝ,
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
        U * B = Matrix.of ![![√(1 - σ 0), 0, 0], ![0, √(1 - σ 1), 0], ![0, 0, 1]] := by
  let S₀ := √(1 - σ 0)
  let S₁ := √(1 - σ 1)
  have hS₀_pos : 0 < S₀ := Real.sqrt_pos.mpr (sub_pos.mpr hσ0)
  have hS₁_pos : 0 < S₁ := Real.sqrt_pos.mpr (sub_pos.mpr hσ1)
  have hS₀_sq : S₀ ^ 2 = 1 - σ 0 := Real.sq_sqrt (sub_pos.mpr hσ0).le
  have hS₁_sq : S₁ ^ 2 = 1 - σ 1 := Real.sq_sqrt (sub_pos.mpr hσ1).le
  let c : Fin 3 → ℝ := ![S₀⁻¹, S₁⁻¹, 1]
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r i => c r * B i r
  have hBB_ent (r s : Fin 3) : ∑ i, B i r * B i s = if r = s then 1 - σ r else 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] using
      congrFun (congrFun hBB r) s
  have hUU : U * Uᵀ = 1 := by
    ext r s
    have hdot : (U * Uᵀ) r s = c r * c s * ∑ i, B i r * B i s := by
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, hBB_ent r s, Matrix.one_apply]
    fin_cases r <;> fin_cases s <;> norm_num [c, hσ2]
    · rw [← hS₀_sq]
      field_simp [hS₀_pos.ne']
    · rw [← hS₁_sq]
      field_simp [hS₁_pos.ne']
  have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr fun hdet0 => by
    have hd := congrArg Matrix.det hUU
    rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at hd
    exact one_ne_zero hd.symm
  have hUU' : Uᵀ * U = 1 := by
    rw [← Matrix.inv_eq_right_inv hUU]
    exact Matrix.nonsing_inv_mul U hU_unit
  have hUB : U * B = Matrix.of ![![S₀, 0, 0], ![0, S₁, 0], ![0, 0, 1]] := by
    ext r s
    have hdot : (U * B) r s = c r * ∑ i, B i r * B i s := by
      simp only [U, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, mul_assoc]
    rw [hdot, hBB_ent r s]
    fin_cases r <;> fin_cases s <;> norm_num [c, hσ2]
    · rw [← hS₀_sq, sq, ← mul_assoc, inv_mul_cancel₀ hS₀_pos.ne', one_mul]
    · rw [← hS₁_sq, sq, ← mul_assoc, inv_mul_cancel₀ hS₁_pos.ne', one_mul]
  exact ⟨U, hUU, hUU', hUB⟩

private theorem abs_discCubic_diag_col2_interior {A B : Matrix (Fin 3) (Fin 3) ℝ} {σ : Fin 3 → ℝ}
    (hAA : Aᵀ * A = Matrix.diagonal σ) (hBB : Bᵀ * B = Matrix.diagonal (1 - σ))
    (hσ2 : σ 2 = 0) (hσ0_lt : σ 0 < 1) (hσ1_lt : σ 1 < 1) :
    abs (discCubic (pencilA A B) (pencilB A B) (pencilC A B) (pencilD A B)) ≤ 1 / 2 := by
  let S₀ := √(1 - σ 0)
  let S₁ := √(1 - σ 1)
  have hS₀_sq : S₀ ^ 2 = 1 - σ 0 := Real.sq_sqrt (sub_pos.mpr hσ0_lt).le
  have hS₁_sq : S₁ ^ 2 = 1 - σ 1 := Real.sq_sqrt (sub_pos.mpr hσ1_lt).le
  obtain ⟨U, hUU, hUU', hUB⟩ := ortho_U_of_BB hBB hσ2 hσ0_lt hσ1_lt
  have hU_det_sq : U.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det hUU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    nlinarith [hd]
  let A₂ := U * A
  let B₂ := U * B
  have hA₂_AA : A₂ᵀ * A₂ = Matrix.diagonal σ := by
    calc (U * A)ᵀ * (U * A) = Aᵀ * (Uᵀ * U) * A := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Aᵀ * A := by rw [hUU', Matrix.mul_one]
      _ = Matrix.diagonal σ := hAA
  have hA₂_col (j : Fin 3) : A₂ 0 j ^ 2 + A₂ 1 j ^ 2 ≤ σ j := by
    have hjj : ∑ i, A₂ i j ^ 2 = σ j := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrFun (congrFun hA₂_AA j) j
    have hle : A₂ 0 j ^ 2 + A₂ 1 j ^ 2 ≤ ∑ i, A₂ i j ^ 2 := by
      rw [Fin.sum_univ_three]
      nlinarith [sq_nonneg (A₂ 2 j)]
    exact hle.trans_eq hjj
  have hA₂_col2 : ∀ i, A₂ i 2 = 0 := col2_zero_of_AA hA₂_AA hσ2
  have hdisc_rel : discCubic (pencilA A₂ B₂) (pencilB A₂ B₂) (pencilC A₂ B₂) (pencilD A₂ B₂) =
      discCubic (pencilA A B) (pencilB A B) (pencilC A B) (pencilD A B) := by
    have hdet2 : ∀ x y : ℝ, (x • A₂ + y • B₂).det =
        U.det * ((1 * x + 0 * y) • A + (0 * x + 1 * y) • B).det := fun x y => by
      have hm : x • A₂ + y • B₂ = U * (x • A + y • B) := by
        simp only [A₂, B₂, Matrix.mul_add, Matrix.mul_smul]
      rw [hm, Matrix.det_mul]
      simp only [one_mul, zero_mul, add_zero, zero_add]
    have h := discCubic_of_pencil_subst (A' := A₂) (B' := B₂) (A := A) (B := B) hdet2
    have hU4 : U.det ^ 4 = 1 := by nlinarith [hU_det_sq]
    rw [hU4] at h
    simpa only [one_mul, mul_zero, sub_zero, one_pow] using h
  have hpen : pencilA A₂ B₂ = 0 ∧
      pencilB A₂ B₂ = A₂ 0 0 * A₂ 1 1 - A₂ 0 1 * A₂ 1 0 ∧
      pencilC A₂ B₂ = A₂ 0 0 * S₁ + A₂ 1 1 * S₀ ∧
      pencilD A₂ B₂ = S₀ * S₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [pencilA, Matrix.det_fin_three, hA₂_col2]
    · simp [pencilB, Matrix.det_fin_three, B₂, hUB, hA₂_col2]
    · simp [pencilC, Matrix.det_fin_three, Fin.sum_univ_three, B₂, hUB, hA₂_col2, S₀, S₁]
      ring
    · simp [pencilD, Matrix.det_fin_three, B₂, hUB, S₀, S₁]
  rw [← hdisc_rel, hpen.1, hpen.2.1, hpen.2.2.1, hpen.2.2.2]
  have hdisc0 : discCubic 0 (A₂ 0 0 * A₂ 1 1 - A₂ 0 1 * A₂ 1 0) (A₂ 0 0 * S₁ + A₂ 1 1 * S₀)
      (S₀ * S₁) = (A₂ 0 0 * A₂ 1 1 - A₂ 0 1 * A₂ 1 0) ^ 2 *
        ((A₂ 0 0 * S₁ + A₂ 1 1 * S₀) ^ 2 -
          4 * (A₂ 0 0 * A₂ 1 1 - A₂ 0 1 * A₂ 1 0) * (S₀ * S₁)) := by
    simp only [discCubic]
    ring
  rw [hdisc0]
  exact two_by_two_disc_bound (hA₂_col 0) (hA₂_col 1) hS₀_sq hS₁_sq
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem abs_discCubic_diag_zero_col2 {A B : Matrix (Fin 3) (Fin 3) ℝ} {σ : Fin 3 → ℝ}
    (hAA : Aᵀ * A = Matrix.diagonal σ) (hBB : Bᵀ * B = Matrix.diagonal (1 - σ))
    (hσ2 : σ 2 = 0) :
    abs (discCubic (pencilA A B) (pencilB A B) (pencilC A B) (pencilD A B)) ≤ 1 / 2 := by
  have hBcol (m : Fin 3) : ∑ i, B i m ^ 2 = 1 - σ m := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq, Matrix.diagonal_apply_eq,
      Pi.sub_apply, Pi.one_apply] using congrFun (congrFun hBB m) m
  have hσ01 : σ 0 ≤ 1 := by
    have hnn : 0 ≤ ∑ i : Fin 3, B i 0 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hBcol 0]
  have hσ11 : σ 1 ≤ 1 := by
    have hnn : 0 ≤ ∑ i : Fin 3, B i 1 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hBcol 1]
  by_cases h0 : σ 0 = 1
  · exact abs_discCubic_diag_col2_edge_side hAA hBB hσ2 (Or.inl rfl) h0 (j := 1) (by decide)
  · by_cases h1 : σ 1 = 1
    · exact abs_discCubic_diag_col2_edge_side hAA hBB hσ2 (Or.inr rfl) h1 (j := 0) (by decide)
    · exact abs_discCubic_diag_col2_interior hAA hBB hσ2
        (lt_of_le_of_ne hσ01 h0) (lt_of_le_of_ne hσ11 h1)

private theorem abs_discCubic_mul_right_submatrix {A B Q : Matrix (Fin 3) (Fin 3) ℝ}
    (π : Equiv.Perm (Fin 3)) (hQ : Q.det ^ 2 = 1) :
    discCubic (pencilA ((A * Q).submatrix id π) ((B * Q).submatrix id π))
      (pencilB ((A * Q).submatrix id π) ((B * Q).submatrix id π))
      (pencilC ((A * Q).submatrix id π) ((B * Q).submatrix id π))
      (pencilD ((A * Q).submatrix id π) ((B * Q).submatrix id π)) =
      discCubic (pencilA A B) (pencilB A B) (pencilC A B) (pencilD A B) := by
  have hc : ∀ x y : ℝ,
      (x • ((A * Q).submatrix id π) + y • ((B * Q).submatrix id π)).det =
        ((Equiv.Perm.sign π : ℝ) * Q.det) *
          ((1 * x + 0 * y) • A + (0 * x + 1 * y) • B).det := fun x y => by
    have hm : x • ((A * Q).submatrix id π) + y • ((B * Q).submatrix id π) =
        (x • (A * Q) + y • (B * Q)).submatrix id π := rfl
    have hmul : x • (A * Q) + y • (B * Q) = (x • A + y • B) * Q := by
      simp only [← Matrix.smul_mul, ← Matrix.add_mul]
    rw [hm, Matrix.det_permute' π, hmul, Matrix.det_mul, mul_assoc, mul_comm _ Q.det]
    simp only [one_mul, zero_mul, add_zero, zero_add]
  have h := discCubic_of_pencil_subst hc
  have hsign_sq : (Equiv.Perm.sign π : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs1 | hsm1
    · simp [hs1]
    · simp [hsm1]
  have hc4 : ((Equiv.Perm.sign π : ℝ) * Q.det) ^ 4 = 1 := by
    calc ((Equiv.Perm.sign π : ℝ) * Q.det) ^ 4 =
          ((Equiv.Perm.sign π : ℝ) ^ 2) ^ 2 * (Q.det ^ 2) ^ 2 := by ring
      _ = 1 := by
        rw [hsign_sq, hQ]
        ring
  rw [hc4] at h
  simpa only [one_mul, mul_zero, sub_zero, one_pow] using h

private theorem abs_discCubic_pencil_of_det_zero {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hAB : Aᵀ * A + Bᵀ * B = 1) (hdetA : A.det = 0) :
    abs (discCubic (pencilA A B) (pencilB A B) (pencilC A B) (pencilD A B)) ≤ 1 / 2 := by
  have hH : (Aᵀ * A).IsHermitian := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hQQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hQ_sq : Q.det ^ 2 = 1 := by
    have hdet := congrArg Matrix.det hQQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    nlinarith [hdet]
  have hQ_diag : Qᵀ * (Aᵀ * A) * Q = Matrix.diagonal hH.eigenvalues := by
    simpa [Q, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_star_apply] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  let A₁ := A * Q
  let B₁ := B * Q
  have hA₁_diag : A₁ᵀ * A₁ = Matrix.diagonal hH.eigenvalues := by
    calc (A * Q)ᵀ * (A * Q) = Qᵀ * (Aᵀ * A) * Q := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal hH.eigenvalues := hQ_diag
  have hB₁_diag : B₁ᵀ * B₁ = Matrix.diagonal (1 - hH.eigenvalues) := by
    have hsum : A₁ᵀ * A₁ + B₁ᵀ * B₁ = 1 := by
      calc (A * Q)ᵀ * (A * Q) + (B * Q)ᵀ * (B * Q) = Qᵀ * (Aᵀ * A + Bᵀ * B) * Q := by
            simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Qᵀ * Q := by rw [hAB, Matrix.mul_one]
        _ = 1 := hQQ
    ext i j
    have hij := congrFun (congrFun hsum i) j
    have ha := congrFun (congrFun hA₁_diag i) j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, Pi.sub_apply,
      Pi.one_apply] at hij ha ⊢
    split_ifs at hij ha ⊢ <;> linarith
  have hprod0 : hH.eigenvalues 0 * hH.eigenvalues 1 * hH.eigenvalues 2 = 0 := by
    have hdet1 : A₁.det = 0 := by simp [A₁, Matrix.det_mul, hdetA]
    have hdet_sq : (A₁ᵀ * A₁).det = 0 := by
      rw [Matrix.det_mul, Matrix.det_transpose, hdet1, mul_zero]
    rw [hA₁_diag, Matrix.det_diagonal, Fin.prod_univ_three] at hdet_sq
    linarith
  have hk : ∃ k : Fin 3, hH.eigenvalues k = 0 := by
    rcases mul_eq_zero.mp hprod0 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  obtain ⟨k, hk0⟩ := hk
  let π := Equiv.swap k (2 : Fin 3)
  let A₂ := A₁.submatrix id π
  let B₂ := B₁.submatrix id π
  have hA₂_diag : A₂ᵀ * A₂ = Matrix.diagonal (hH.eigenvalues ∘ π) := by
    ext i j
    have := congrFun (congrFun hA₁_diag (π i)) (π j)
    simpa [A₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] using this
  have hB₂_diag : B₂ᵀ * B₂ = Matrix.diagonal (1 - hH.eigenvalues ∘ π) := by
    ext i j
    have := congrFun (congrFun hB₁_diag (π i)) (π j)
    simpa [B₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Pi.sub_apply,
      Pi.one_apply] using this
  have hπ2 : (hH.eigenvalues ∘ π) 2 = 0 := by simpa [π] using hk0
  rw [← abs_discCubic_mul_right_submatrix (A := A) (B := B) π hQ_sq]
  exact abs_discCubic_diag_zero_col2 hA₂_diag hB₂_diag hπ2

/-- **Binary-cubic matrix-pencil discriminant bound** used for Bost's `(2, 3)` rank-3 kernel
bound (self-contained explicit realization of Bost's `SL(N)_ℤ`-invariant-polynomial technique,
[Bost1994] §2.1 Proposition 2.2, p. 237; §4.1, pp. 244–245): if `A, B ∈ M₃(ℝ)` satisfy
`Aᵀ A + Bᵀ B = I₃`, then `|disc (det (x A + y B))| ≤ 1 / 2`. -/
theorem abs_discCubic_pencil_le_half (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (hAB : Aᵀ * A + Bᵀ * B = 1) :
    abs (discCubic (pencilA A B) (pencilB A B) (pencilC A B) (pencilD A B)) ≤ 1 / 2 := by
  obtain ⟨p, q, hpq, hdet0⟩ := exists_real_root_pencil A B
  let A' := p • A + q • B
  let B' := (-q) • A + p • B
  have hAB' : A'ᵀ * A' + B'ᵀ * B' = 1 := by
    calc (p • A + q • B)ᵀ * (p • A + q • B) + ((-q) • A + p • B)ᵀ * ((-q) • A + p • B)
        = (p ^ 2 + q ^ 2) • (Aᵀ * A + Bᵀ * B) := by
          ext i j
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
          ring
      _ = 1 := by rw [hpq, hAB, one_smul]
  have hdisc_eq : discCubic (pencilA A' B') (pencilB A' B') (pencilC A' B') (pencilD A' B') =
      discCubic (pencilA A B) (pencilB A B) (pencilC A B) (pencilD A B) := by
    have hc : ∀ x y : ℝ, (x • A' + y • B').det =
        1 * ((p * x + (-q) * y) • A + (q * x + p * y) • B).det := fun x y => by
      have hm : x • A' + y • B' = (p * x + (-q) * y) • A + (q * x + p * y) • B := by
        ext i j
        simp only [A', B', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hm, one_mul]
    have h := discCubic_of_pencil_subst hc
    have hdet1 : p * p - (-q) * q = 1 := by nlinarith [hpq]
    rw [hdet1] at h
    simpa only [one_pow, one_mul] using h
  rw [← hdisc_eq]
  exact abs_discCubic_pencil_of_det_zero hAB' hdet0

end BinaryCubic

/-! ### Checked inline examples -/

private example : discCubic (1 : ℤ) 0 (-1) 0 = 4 := by
  decide

end Cslib.ForMathlib.ZLattice
