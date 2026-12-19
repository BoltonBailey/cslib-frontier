/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.ExteriorSquare

import CslibFrontier.Foundations.Analysis.Lattice.BostLowRank
import CslibFrontier.Foundations.Analysis.Lattice.ExteriorSquareKlein
import CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet
import CslibFrontier.Foundations.Analysis.Lattice.TensorProductRankTwo

/-!
# Low-rank exterior-square semistability in ranks `2 ≤ a ≤ 4`

This module completes the proof of exterior-square slope semistability for Euclidean lattices of
rank `2 ≤ a ≤ 4`, building on the `4 × 4` Klein-involution and cross-tensor infrastructure of
`CslibFrontier.Foundations.Analysis.Lattice.ExteriorSquareKlein`:

## Main results

* `Cslib.ForMathlib.ZLattice.minNormalizedDet_sq_le_wedge2Lattice_four`: rank-4 exterior-square
  slope semistability `nd_min(L)^2 ≤ nd_min(∧² L)`.
* `Cslib.ForMathlib.ZLattice.minNormalizedDet_sq_le_wedge2Lattice` and
  `Cslib.ForMathlib.ZLattice.minNormalizedDet_wedge2Lattice_of_semistable`: unified slope
  semistability for `2 ≤ a ≤ 4`.

## References

In slope coordinates `μ(L) = -log (nd L)` and `μ_max(L) = -log (nd_min L)`, the lossless inequality
`nd_min(L)^2 ≤ nd_min(∧² L)` (i.e. `μ_max(∧² L) ≤ 2 μ_max(L)`) for `2 ≤ rk L ≤ 4` answers
[Andre2011] §3.5 Question (1) (p. 638) over `ℤ` in those ranks and improves [GaudronRemond2013]
Théorème 7.1 (p. 585) by eliminating the `(1 / 2) log (a (a - 1))` error term; the rank-4
Klein-involution / cross-tensor proof is self-contained here (using `bost_tensor_two_two` from
`BostLowRank`) and is not directly proved in the four cited papers:

* Y. André, *On nef and semistable hermitian lattices, and their behaviour under tensor product*
  [Andre2011], *Tohoku Math. J.* (2) 63(4): §3.1 (p. 636, `Alt^p Ē` inner product) and §3.5
  Question (1) (p. 638, whether alternate powers of a semistable Hermitian lattice are semistable).
* É. Gaudron and G. Rémond, *Minima, pentes et algèbre tensorielle* [GaudronRemond2013],
  *Israel J. Math.* 195: §2.7 (p. 572, `μ̂(∧^ℓ E) = ℓ μ̂(E)`) and §7 Théorème 7.1 (p. 585, general
  bound `μ̂_max(∧^ℓ E) ≤ ℓ μ̂_max(E) + (1 / 2) log(n! / (n - ℓ)!)`).
* J.-B. Bost, *Semi-stability and heights of cycles* [Bost1994], published *Invent. Math.* 118(2)
  GDZ scan: §2.1 Proposition 2.2 (p. 237, eq. (2.3)) and §2.3 (pp. 238–239, `SL(N)_ℤ`-invariant
  polynomial background; does not prove exterior-square semistability).
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields* [Bost2001], published
  *Publ. Math. IHÉS* 93 (Numdam PDF): §4.1.1 eq. (4.2) and Lemma 4.2(i) eq. (4.4) (pp. 195–196) and
  §4.1.4 Propositions 4.5–4.6 (pp. 199–201, duality and filtered slope inequalities; does not prove
  the rank-`≤ 4` `∧²` bound).
-/

public section

open Module InnerProductSpace TensorProduct
open scoped BigOperators Matrix Pointwise RealInnerProductSpace TensorProduct

open ZLattice

namespace Cslib.ForMathlib.ZLattice

/-! ### 1. Auxiliary geometric and cross-tensor filtration lemmas -/

section RankFourHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every `2 × 2` integer matrix with vanishing determinant factors as an outer product
`A i j = x i * y j` over `ℤ`. -/
private theorem int_mat2_factor_of_det_eq_zero (A : Fin 2 → Fin 2 → ℤ)
    (hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0) :
    ∃ x y : Fin 2 → ℤ, ∀ i j, A i j = x i * y j := by
  by_cases hrow0 : A 0 0 = 0 ∧ A 0 1 = 0
  · refine ⟨![0, 1], ![A 1 0, A 1 1], fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [hrow0.left, hrow0.right]
  · let g : ℤ := Int.gcd (A 0 0) (A 0 1)
    have hg0 : g ≠ 0 := fun hg => hrow0 <| (Int.gcd_eq_zero_iff).mp (Int.natCast_eq_zero.mp hg)
    have hbez : g = A 0 0 * Int.gcdA (A 0 0) (A 0 1) + A 0 1 * Int.gcdB (A 0 0) (A 0 1) :=
      Int.gcd_eq_gcd_ab (A 0 0) (A 0 1)
    have hd0 : g ∣ A 0 0 := Int.gcd_dvd_left (A 0 0) (A 0 1)
    have hd1 : g ∣ A 0 1 := Int.gcd_dvd_right (A 0 0) (A 0 1)
    refine ⟨![g, A 1 0 * Int.gcdA (A 0 0) (A 0 1) + A 1 1 * Int.gcdB (A 0 0) (A 0 1)],
      ![A 0 0 / g, A 0 1 / g], fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · exact (Int.mul_ediv_cancel' hd0).symm
    · exact (Int.mul_ediv_cancel' hd1).symm
    · apply Int.eq_of_mul_eq_mul_left hg0
      dsimp; rw [mul_comm _ (A 0 0 / g), ← mul_assoc g, Int.mul_ediv_cancel' hd0]
      linear_combination -(Int.gcdB (A 0 0) (A 0 1) * hdet) + A 1 0 * hbez
    · apply Int.eq_of_mul_eq_mul_left hg0
      dsimp; rw [mul_comm _ (A 0 1 / g), ← mul_assoc g, Int.mul_ediv_cancel' hd1]
      linear_combination Int.gcdA (A 0 0) (A 0 1) * hdet + A 1 1 * hbez

/-- Isometric embedding `Wedge2Space 3 →ₗᵢ[ℝ] Wedge2Space 4` induced by an orthonormal basis
`e₃` of a 3-dimensional subspace `S ⊆ E`. -/
private noncomputable def wedgeSub3Isometry (e : OrthonormalBasis (Fin 4) ℝ E)
    {S : Submodule ℝ E} (e₃ : OrthonormalBasis (Fin 3) ℝ S) :
    Wedge2Space 3 →ₗᵢ[ℝ] Wedge2Space 4 :=
  let v : UpperPairs 3 → Wedge2Space 4 := fun p => wedgeVec e (e₃ p.fst : E) (e₃ p.snd : E)
  have hv : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun p q => by
    rw [inner_wedgeVec_wedgeVec]
    have hEq (i j : Fin 3) : ⟪(e₃ i : E), (e₃ j : E)⟫_ℝ = if i = j then 1 else 0 := by
      simpa using orthonormal_iff_ite.mp e₃.orthonormal i j
    rw [hEq p.fst q.fst, hEq p.snd q.snd, hEq p.fst q.snd, hEq p.snd q.fst]
    rcases p with ⟨i, j, hij⟩
    rcases q with ⟨k, l, hkl⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first | exact absurd hij (by decide) | exact absurd hkl (by decide) |
        simp [UpperPairs.ext_iff]
  { toLinearMap := (EuclideanSpace.basisFun (UpperPairs 3) ℝ).toBasis.constr ℝ v
    norm_map' x := by
      have hx : ((EuclideanSpace.basisFun (UpperPairs 3) ℝ).toBasis.constr ℝ v) x =
          ∑ p : UpperPairs 3, x p • v p := by
        rw [Basis.constr_apply_fintype, EuclideanSpace.basisFun_toBasis]
        simp [PiLp.basisFun_equivFun]
      have hsq : ‖∑ p : UpperPairs 3, x p • v p‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
          orthonormal_iff_ite.mp hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, ← sq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rwa [hx]) }

/-- `wedgeSub3Isometry e e₃` sends `wedgeVec e₃ x y` to `wedgeVec e x.val y.val`. -/
private theorem wedgeSub3Isometry_wedgeVec (e : OrthonormalBasis (Fin 4) ℝ E)
    {S : Submodule ℝ E} (e₃ : OrthonormalBasis (Fin 3) ℝ S) (x y : S) :
    wedgeSub3Isometry e e₃ (wedgeVec e₃ x y) = wedgeVec e x.val y.val := by
  have hlt {a b : Fin 3} (hab : a < b) :
      wedgeSub3Isometry e e₃ (wedgeVec e₃ (e₃ a) (e₃ b)) = wedgeVec e (e₃ a : E) (e₃ b : E) := by
    have hwe :
        wedgeVec e₃ (e₃ a) (e₃ b) = EuclideanSpace.basisFun (UpperPairs 3) ℝ ⟨a, b, hab⟩ := by
      ext ⟨q1, q2, hq⟩
      simp only [wedgeVec_apply, OrthonormalBasis.repr_self, EuclideanSpace.basisFun_apply,
        PiLp.single_apply]
      fin_cases a <;> fin_cases b <;> fin_cases q1 <;> fin_cases q2 <;>
        first | exact absurd hab (by decide) | exact absurd hq (by decide) |
          simp [UpperPairs.ext_iff]
    rw [hwe]
    simp [wedgeSub3Isometry]
  have hw (i j : Fin 3) :
      wedgeSub3Isometry e e₃ (wedgeVec e₃ (e₃ i) (e₃ j)) = wedgeVec e (e₃ i : E) (e₃ j : E) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt hij
    · simp
    · rw [wedgeVec_swap e₃, wedgeVec_swap e, map_neg, hlt hji]
  conv_lhs => rw [← e₃.sum_repr x, ← e₃.sum_repr y]
  conv_rhs => rw [← e₃.sum_repr x, ← e₃.sum_repr y]
  simp only [Fin.sum_univ_three, Submodule.coe_add, SetLike.val_smul, wedgeVec_add_left,
    wedgeVec_add_right, wedgeVec_smul_left, wedgeVec_smul_right, map_add, map_smul, hw]

/-- Any rank-3 sublattice `U ≤ wedge2Lattice e S₃` of a discrete rank-3 lattice `S₃` satisfies
`det S₃ ^ 2 ≤ det U`. -/
private theorem latticeDet_wedge2Lattice_rank_three [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin 4) ℝ E) {S₃ : Submodule ℤ E} [DiscreteTopology S₃]
    (hS₃ : finrank ℤ S₃ = 3) {U : Submodule ℤ (Wedge2Space 4)} (hU : U ≤ wedge2Lattice e S₃)
    (hUrk : finrank ℤ U = 3) : latticeDet S₃ ^ 2 ≤ latticeDet U := by
  let S₃_sub := Submodule.span ℝ (S₃ : Set E)
  have hS₃_dim : finrank ℝ S₃_sub = 3 := by
    rw [← hS₃]
    exact (finrank_eq_finrank_span S₃).symm
  let e₃ : OrthonormalBasis (Fin 3) ℝ S₃_sub :=
    (stdOrthonormalBasis ℝ S₃_sub).reindex (finCongr hS₃_dim)
  let T₃ := wedgeSub3Isometry e e₃
  let R₃ := restrictToSpan S₃
  have : DiscreteTopology R₃ := discreteTopology_restrictToSpan S₃
  have : IsZLattice ℝ R₃ := isZLattice_restrictToSpan S₃
  have : DiscreteTopology (wedge2Lattice e₃ R₃) := discreteTopology_wedge2Lattice e₃ R₃
  have himg : (wedge2Lattice e₃ R₃).map (T₃.toLinearMap.restrictScalars ℤ) =
      wedge2Lattice e S₃ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
      (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      change T₃ (wedgeVec e₃ x y) ∈ wedge2Lattice e S₃
      rw [wedgeSub3Isometry_wedgeVec]
      exact wedgeVec_mem_wedge2Lattice e hx hy
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      refine ⟨wedgeVec e₃ ⟨x, Submodule.subset_span hx⟩ ⟨y, Submodule.subset_span hy⟩,
        wedgeVec_mem_wedge2Lattice e₃ hx hy, ?_⟩
      exact wedgeSub3Isometry_wedgeVec e e₃ _ _
  have hW₃_rk : finrank ℤ (wedge2Lattice e S₃) = 3 := by
    rw [← himg, finrank_map_isometry T₃, finrank_wedge2Lattice e₃ R₃]
    decide
  have hW₃_det : latticeDet (wedge2Lattice e S₃) = latticeDet S₃ ^ 2 := by
    rw [← himg, latticeDet_map_isometry T₃, latticeDet_wedge2Lattice e₃ R₃,
      latticeDet_restrictToSpan]
  rw [← hW₃_det]
  exact latticeDet_le_of_le_of_finrank_eq hU (hUrk.trans hW₃_rk.symm)

/-- Every unstable discrete rank-2 lattice `Q` (`nd_min Q < nd Q`) contains a saturated rank-1
sublattice `Q₁ ≤ Q` attaining `nd Q₁ = nd_min Q` with `det Q₁ ≤ det (Q / Q₁)`. -/
private theorem exists_destabilizing_rank_one_of_rank_two [FiniteDimensional ℝ E]
    (Q : Submodule ℤ E) [DiscreteTopology Q] (hQ : finrank ℤ Q = 2)
    (hlt : minNormalizedDet Q < normalizedDet Q) :
    ∃ Q₁ ≤ Q, Q₁ ≠ ⊥ ∧ IsSaturated Q₁ Q ∧ finrank ℤ Q₁ = 1 ∧
      normalizedDet Q₁ < normalizedDet Q ∧ latticeDet Q₁ ≤ latticeDet (quotientLattice Q₁ Q) := by
  have hQ_ne : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hQ; omega
  obtain ⟨Q₁, hQ₁_le, hQ₁_ne, hQ₁_sat, hQ₁_nd⟩ :=
    exists_isSaturated_normalizedDet_eq_minNormalizedDet Q hQ_ne
  have : DiscreteTopology Q₁ := DiscreteTopology.of_subset inferInstance hQ₁_le
  have hQ₁_rk : finrank ℤ Q₁ = 1 := by
    have hpos : 0 < finrank ℤ Q₁ := finrank_pos_of_ne_bot hQ₁_ne
    have hle : finrank ℤ Q₁ ≤ 2 := by
      rw [← hQ, finrank_eq_finrank_span Q₁, finrank_eq_finrank_span Q]
      exact Submodule.finrank_mono (Submodule.span_mono hQ₁_le)
    by_contra hne1
    have h2 : finrank ℤ Q₁ = 2 := by omega
    have hnd_le : normalizedDet Q ≤ normalizedDet Q₁ := by
      rw [normalizedDet_eq Q, normalizedDet_eq Q₁, hQ, h2]
      exact Real.rpow_le_rpow (latticeDet_nonneg Q)
        (latticeDet_le_of_le_of_finrank_eq hQ₁_le (h2.trans hQ.symm)) (by positivity)
    linarith [hQ₁_nd.symm ▸ hlt]
  have hlt1 : normalizedDet Q₁ < normalizedDet Q := hQ₁_nd.symm ▸ hlt
  have h1 : normalizedDet Q₁ ^ 1 = latticeDet Q₁ := by
    simpa [hQ₁_rk] using normalizedDet_pow_finrank (by rw [hQ₁_rk]; decide : 0 < finrank ℤ Q₁)
  have h2 : normalizedDet Q ^ 2 = latticeDet Q := by
    simpa [hQ] using normalizedDet_pow_finrank (by rw [hQ]; decide : 0 < finrank ℤ Q)
  have hlt2 : latticeDet Q₁ ^ 2 < latticeDet Q := by
    rw [← h1, pow_one, ← h2]
    exact pow_lt_pow_left₀ hlt1 (normalizedDet_nonneg Q₁) (by decide)
  rw [latticeDet_eq_mul_of_isSaturated hQ₁_sat] at hlt2
  exact ⟨Q₁, hQ₁_le, hQ₁_ne, hQ₁_sat, hQ₁_rk, hlt1, by nlinarith [latticeDet_pos Q₁]⟩

/-- Restriction to `span ℝ Q` preserves a saturated sublattice `Q₁ ≤ Q` together with its rank,
determinant, quotient rank, and quotient determinant. -/
private theorem restrictToSpan_pair_sat [FiniteDimensional ℝ E] {Q₁ Q : Submodule ℤ E}
    [DiscreteTopology Q] (hQ₁_sat : IsSaturated Q₁ Q) :
    let Q_sub := Submodule.span ℝ (Q : Set E)
    let Q₁_in_Q : Submodule ℤ Q_sub := Q₁.comap (Q_sub.subtype.restrictScalars ℤ)
    let Q' := restrictToSpan Q
    Q₁_in_Q.map (Q_sub.subtype.restrictScalars ℤ) = Q₁ ∧ IsSaturated Q₁_in_Q Q' ∧
      finrank ℤ Q₁_in_Q = finrank ℤ Q₁ ∧ latticeDet Q₁_in_Q = latticeDet Q₁ ∧
      finrank ℤ (quotientLattice Q₁_in_Q Q') = finrank ℤ (quotientLattice Q₁ Q) ∧
      latticeDet (quotientLattice Q₁_in_Q Q') = latticeDet (quotientLattice Q₁ Q) := by
  intro Q_sub Q₁_in_Q Q'
  have : DiscreteTopology Q₁ := DiscreteTopology.of_subset inferInstance hQ₁_sat.left
  have : DiscreteTopology Q' := discreteTopology_restrictToSpan Q
  have : DiscreteTopology Q₁_in_Q :=
    DiscreteTopology.of_subset (inferInstance : DiscreteTopology Q') (fun _ hx => hQ₁_sat.left hx)
  have hmap : Q₁_in_Q.map (Q_sub.subtype.restrictScalars ℤ) = Q₁ := by
    ext x
    exact ⟨fun ⟨_, hy, hyx⟩ => hyx ▸ hy,
      fun hx => ⟨⟨x, Submodule.subset_span (hQ₁_sat.left hx)⟩, hx, rfl⟩⟩
  have hsat' : IsSaturated Q₁_in_Q Q' :=
    ⟨fun _ hx => hQ₁_sat.left hx, fun x hx hsp => hQ₁_sat.right x hx <| by
      have hm := Submodule.mem_map_of_mem (f := Q_sub.subtype) hsp
      rwa [← span_map_restrictScalars, hmap] at hm⟩
  have hsub_eq : Q_sub.subtypeₗᵢ.toLinearMap = Q_sub.subtype := rfl
  have hrk₁ : finrank ℤ Q₁_in_Q = finrank ℤ Q₁ := by
    have h := finrank_map_isometry Q_sub.subtypeₗᵢ Q₁_in_Q
    rwa [hsub_eq, hmap, eq_comm] at h
  have hdet₁ : latticeDet Q₁_in_Q = latticeDet Q₁ := by
    have h := latticeDet_map_isometry Q_sub.subtypeₗᵢ Q₁_in_Q
    rwa [hsub_eq, hmap, eq_comm] at h
  have hrk₂ : finrank ℤ (quotientLattice Q₁_in_Q Q') = finrank ℤ (quotientLattice Q₁ Q) := by
    have ha := finrank_add_quotientLattice hQ₁_sat.left
    have hb := finrank_add_quotientLattice hsat'.left
    rw [finrank_restrictToSpan Q, hrk₁] at hb
    omega
  have hdet₂ : latticeDet (quotientLattice Q₁_in_Q Q') = latticeDet (quotientLattice Q₁ Q) := by
    have ha := latticeDet_eq_mul_of_isSaturated hQ₁_sat
    have hb := latticeDet_eq_mul_of_isSaturated hsat'
    rw [latticeDet_restrictToSpan Q, ha, hdet₁] at hb
    exact (mul_left_cancel₀ (latticeDet_pos Q₁).ne' hb).symm
  exact ⟨hmap, hsat', hrk₁, hdet₁, hrk₂, hdet₂⟩

private theorem tensorLattice_two_two_rk2_setup {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {S'' : Submodule ℤ E₁} {Q₁' Q' : Submodule ℤ E₂}
    [DiscreteTopology S''] [IsZLattice ℝ S''] [DiscreteTopology Q']
    (hQ₁'_sat : IsSaturated Q₁' Q')
    {Q_U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hQU_le : Q_U ≤ tensorLattice S'' Q') :
    let V₁ := Submodule.span ℝ (tensorLattice S'' Q₁' : Set (E₁ ⊗[ℝ] E₂))
    let K := Q_U ⊓ V₁.restrictScalars ℤ
    let Mq := Q_U.map
      ((V₁ᗮ.starProjection : (E₁ ⊗[ℝ] E₂) →L[ℝ] (E₁ ⊗[ℝ] E₂)).toLinearMap.restrictScalars ℤ)
    let Q₂' := quotientLattice Q₁' Q'
    finrank ℤ K + finrank ℤ Mq = finrank ℤ Q_U ∧
      latticeDet K * latticeDet Mq ≤ latticeDet Q_U ∧
      K ≤ tensorLattice S'' Q₁' ∧
      Mq ≤ tensorLattice S'' Q₂' := by
  intro V₁ K Mq Q₂'
  obtain ⟨hΛ_sat, hΛ_quot⟩ := tensorLattice_lTensor_isSaturated S'' hQ₁'_sat
  have : DiscreteTopology Q_U :=
    DiscreteTopology.of_subset (discreteTopology_tensorLattice S'' Q') hQU_le
  obtain ⟨hrk_add, hdet_mul⟩ := latticeDet_filtration_le V₁ Q_U
  have hK_le : K ≤ tensorLattice S'' Q₁' := fun x hx => hΛ_sat.right x (hQU_le hx.left) hx.right
  have hMq_le : Mq ≤ tensorLattice S'' Q₂' := by
    rw [← hΛ_quot]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hQU_le hx, rfl⟩
  exact ⟨hrk_add, hdet_mul, hK_le, hMq_le⟩

private theorem det_tensor_right_rk_one_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {S'' : Submodule ℤ E₁} {R : Submodule ℤ E₂} [DiscreteTopology S'']
    [DiscreteTopology R] (hS_min : 1 ≤ minNormalizedDet S'') (hR : finrank ℤ R = 1)
    {X : Submodule ℤ (E₁ ⊗[ℝ] E₂)} [DiscreteTopology X]
    (hX : X ≤ tensorLattice S'' R) (hX0 : X ≠ ⊥) :
    latticeDet R ^ finrank ℤ X ≤ latticeDet X := by
  have hnd := (minNormalizedDet_tensorLattice_rank_one_right S'' R hR).symm.le.trans
    (minNormalizedDet_le_normalizedDet hX hX0)
  rw [minNormalizedDet_eq_latticeDet_of_finrank_eq_one hR] at hnd
  exact pow_finrank_le_latticeDet hX0 (latticeDet_nonneg R)
    ((le_mul_of_one_le_left (latticeDet_nonneg R) hS_min).trans hnd)

/-- Rank-`≤ 1` kernel filtration bound inside `S'' ⊗ Q'` when `1 ≤ nd_min S''` and
`det Q₁' ≤ det (quotientLattice Q₁' Q')`. -/
private theorem tensorLattice_two_two_rk2_ge_of_ker_le_one {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {S'' : Submodule ℤ E₁} {Q₁' Q' : Submodule ℤ E₂}
    [DiscreteTopology S''] [IsZLattice ℝ S''] [DiscreteTopology Q']
    (hS_min : 1 ≤ minNormalizedDet S'') (hQ₁'_sat : IsSaturated Q₁' Q')
    (hQ₁'_rk : finrank ℤ Q₁' = 1) (hQ₂'_rk : finrank ℤ (quotientLattice Q₁' Q') = 1)
    (hdet_le : latticeDet Q₁' ≤ latticeDet (quotientLattice Q₁' Q'))
    {Q_U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hQU_le : Q_U ≤ tensorLattice S'' Q')
    (hQU_rk : finrank ℤ Q_U = 2)
    (hK_le : finrank ℤ ((Q_U ⊓ (Submodule.span ℝ (tensorLattice S'' Q₁' :
      Set (E₁ ⊗[ℝ] E₂))).restrictScalars ℤ : Submodule ℤ (E₁ ⊗[ℝ] E₂))) ≤ 1) :
    latticeDet Q' ≤ latticeDet Q_U := by
  let V₁ := Submodule.span ℝ (tensorLattice S'' Q₁' : Set (E₁ ⊗[ℝ] E₂))
  let K := Q_U ⊓ V₁.restrictScalars ℤ
  let Mq := Q_U.map
    ((V₁ᗮ.starProjection : (E₁ ⊗[ℝ] E₂) →L[ℝ] (E₁ ⊗[ℝ] E₂)).toLinearMap.restrictScalars ℤ)
  let Q₂' := quotientLattice Q₁' Q'
  obtain ⟨hrk_add, hdet_mul, hK_sub, hMq_le⟩ := tensorLattice_two_two_rk2_setup hQ₁'_sat hQU_le
  change finrank ℤ K + finrank ℤ Mq = finrank ℤ Q_U at hrk_add
  change latticeDet K * latticeDet Mq ≤ latticeDet Q_U at hdet_mul
  have : DiscreteTopology Q₁' := DiscreteTopology.of_subset inferInstance hQ₁'_sat.left
  have : DiscreteTopology Q₂' := discreteTopology_quotientLattice hQ₁'_sat.left
  have : DiscreteTopology Q_U :=
    DiscreteTopology.of_subset (discreteTopology_tensorLattice S'' Q') hQU_le
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology Mq :=
    DiscreteTopology.of_subset (discreteTopology_tensorLattice S'' Q₂') hMq_le
  have hK_le' : finrank ℤ K ≤ 1 := hK_le
  rcases (by omega : finrank ℤ K = 0 ∨ finrank ℤ K = 1) with hK0 | hK1
  · have hMq_rk : finrank ℤ Mq = 2 := by omega
    have hMq_ne : Mq ≠ ⊥ := fun h => by rw [h, finrank_bot] at hMq_rk; omega
    have hK_det : latticeDet K = 1 := by
      let b0 : Basis (Fin 0) ℤ K := Module.finBasisOfFinrankEq ℤ K hK0
      rw [latticeDet_eq_prod_norm_gramSchmidt b0, Fin.prod_univ_zero]
    have h2 : latticeDet Q₂' ^ 2 ≤ latticeDet Mq :=
      hMq_rk ▸ det_tensor_right_rk_one_le hS_min hQ₂'_rk hMq_le hMq_ne
    calc latticeDet Q' = latticeDet Q₁' * latticeDet Q₂' :=
          latticeDet_eq_mul_of_isSaturated hQ₁'_sat
      _ ≤ latticeDet Q₂' * latticeDet Q₂' :=
          mul_le_mul_of_nonneg_right hdet_le (latticeDet_nonneg Q₂')
      _ = latticeDet Q₂' ^ 2 := (sq _).symm
      _ ≤ latticeDet K * latticeDet Mq := by rw [hK_det, one_mul]; exact h2
      _ ≤ latticeDet Q_U := hdet_mul
  · have hMq_rk : finrank ℤ Mq = 1 := by omega
    have hK_ne : K ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK1; omega
    have hMq_ne : Mq ≠ ⊥ := fun h => by rw [h, finrank_bot] at hMq_rk; omega
    have h1 : latticeDet Q₁' ≤ latticeDet K := by
      have h := det_tensor_right_rk_one_le hS_min hQ₁'_rk hK_sub hK_ne
      rwa [hK1, pow_one] at h
    have h2 : latticeDet Q₂' ≤ latticeDet Mq := by
      have h := det_tensor_right_rk_one_le hS_min hQ₂'_rk hMq_le hMq_ne
      rwa [hMq_rk, pow_one] at h
    calc latticeDet Q' = latticeDet Q₁' * latticeDet Q₂' :=
          latticeDet_eq_mul_of_isSaturated hQ₁'_sat
      _ ≤ latticeDet K * latticeDet Mq :=
          mul_le_mul h1 h2 (latticeDet_nonneg Q₂') (latticeDet_nonneg K)
      _ ≤ latticeDet Q_U := hdet_mul

/-- Lifting criterion along a rank-3 sublattice `S₃ ≤ L'`: if the cross-tensor quotient `Q_U`
lies in `S' ⊗ Q₁'`, then `U ≤ wedge2Lattice e S₃`. -/
private theorem wedge2Lattice_three_of_tensor_filtration [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin 4) ℝ E) {L' S S₃ : Submodule ℤ E}
    [DiscreteTopology L'] [IsZLattice ℝ L'] (hS_L' : S ≤ L')
    {s : Fin 4 → E} (hs_li : LinearIndependent ℝ s) (hs_sp : Submodule.span ℤ (Set.range s) = L')
    (hS_sp : Submodule.span ℤ (Set.range ![s 0, s 1]) = S)
    (hS_S₃ : S ≤ S₃) (hS₃_L' : S₃ ≤ L')
    {U : Submodule ℤ (Wedge2Space 4)} (hU : U ≤ wedge2Lattice e L')
    (hv0 : ∃ m : ℤ, m ≠ 0 ∧ m • wedgeVec e (s 0) (s 1) ∈ U)
    {Q_U : Submodule ℤ (Submodule.span ℝ (S : Set E) ⊗[ℝ]
      Submodule.span ℝ ((quotientLattice S L' : Submodule ℤ E) : Set E))}
    (hQU :
      let S_sub := Submodule.span ℝ (S : Set E)
      let Q := quotientLattice S L'
      let Q_sub := Submodule.span ℝ (Q : Set E)
      have hQS : Q_sub ≤ S_subᗮ := (span_quotientLattice hS_L').le.trans inf_le_right
      let Q₁_in_Q : Submodule ℤ Q_sub :=
        (quotientLattice S S₃).comap (Q_sub.subtype.restrictScalars ℤ)
      let φ := tensorWedgeIsometry e hQS
      let U₁ := U ⊓ (Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} :
        Set (Wedge2Space 4))).restrictScalars ℤ
      Q_U.map (φ.toLinearMap.restrictScalars ℤ) = quotientLattice U₁ U ∧
        Q_U ≤ tensorLattice (restrictToSpan S) Q₁_in_Q) :
    U ≤ wedge2Lattice e S₃ := by
  let S_sub := Submodule.span ℝ (S : Set E)
  let W₁ := Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} : Set (Wedge2Space 4))
  let U₁ := U ⊓ W₁.restrictScalars ℤ
  have hS_sub : S_sub = Submodule.span ℝ (Set.range ![s 0, s 1]) := by
    dsimp only [S_sub]; rw [← hS_sp, Submodule.span_span_of_tower ℤ ℝ]
  have hs0_S : s 0 ∈ S := hS_sp ▸ Submodule.subset_span ⟨0, rfl⟩
  have hs1_S : s 1 ∈ S := hS_sp ▸ Submodule.subset_span ⟨1, rfl⟩
  let s'0 : S_sub := ⟨s 0, Submodule.subset_span hs0_S⟩
  let s'1 : S_sub := ⟨s 1, Submodule.subset_span hs1_S⟩
  have hS_pair : ∀ x ∈ restrictToSpan S, ∃ c₀ c₁ : ℤ, x = c₀ • s'0 + c₁ • s'1 := fun x hx => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hS_sp.ge hx)
    exact ⟨c 0, c 1, Subtype.ext (by simpa [Fin.sum_univ_two, s'0, s'1] using hc.symm)⟩
  intro u huU
  have hproj_mem : W₁ᗮ.starProjection u ∈ quotientLattice U₁ U :=
    ⟨u, huU, congrArg (fun V : Submodule ℝ (Wedge2Space 4) => Vᗮ.starProjection u)
      (span_inf_span_singleton_eq hv0)⟩
  obtain ⟨X, hX_mem, hX_eq⟩ := hQU.left ▸ hproj_mem
  obtain ⟨y₁, ⟨n₁, hn₁, hn₁_eq⟩, y₂, ⟨n₂, hn₂, hn₂_eq⟩, rfl⟩ :=
    mem_tensorLattice_pair_span hS_pair (hQU.right hX_mem)
  let base := wedgeVec e (s 0) n₁ + wedgeVec e (s 1) n₂
  have hbase_mem : base ∈ wedge2Lattice e S₃ :=
    add_mem (wedgeVec_mem_wedge2Lattice e (hS_S₃ hs0_S) hn₁)
      (wedgeVec_mem_wedge2Lattice e (hS_S₃ hs1_S) hn₂)
  have hdiff_W₁ : u - base ∈ W₁ := by
    have hproj_eq : W₁ᗮ.starProjection u =
        wedgeVec e (s 0) (y₁ : E) + wedgeVec e (s 1) (y₂ : E) := by
      simpa [map_add, tensorWedgeIsometry_tmul] using hX_eq.symm
    change S_subᗮ.starProjection n₁ = (y₁ : E) at hn₁_eq
    change S_subᗮ.starProjection n₂ = (y₂ : E) at hn₂_eq
    have hsub_add : W₁ᗮ.starProjection u - base =
        (wedgeVec e (s 0) (S_subᗮ.starProjection n₁) - wedgeVec e (s 0) n₁) +
          (wedgeVec e (s 1) (S_subᗮ.starProjection n₂) - wedgeVec e (s 1) n₂) := by
      rw [hproj_eq, ← hn₁_eq, ← hn₂_eq]; simp only [base]; abel
    have h2 : u - base = W₁.starProjection u + (W₁ᗮ.starProjection u - base) := by
      conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := W₁) u]
      abel
    exact h2 ▸ add_mem (Submodule.starProjection_apply_mem W₁ u)
      (hsub_add ▸ add_mem (wedgeVec_starProjection_sub_mem e hS_sub s'0.property n₁)
        (wedgeVec_starProjection_sub_mem e hS_sub s'1.property n₂))
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdiff_W₁
  have ht_mem : t • wedgeVec e (s 0) (s 1) ∈ wedge2Lattice e L' := ht ▸ sub_mem (hU huU)
    (Submodule.span_mono (Set.image2_subset (fun _ hx => hS₃_L' hx) fun _ hy => hS₃_L' hy)
      hbase_mem)
  have ht_S := (wedge2Lattice_pair_det_le e hs_li hs_sp hS_sp _ ht_mem
    (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩)).1
  rw [show u = base + t • wedgeVec e (s 0) (s 1) from by rw [ht]; abel]
  exact add_mem hbase_mem (Submodule.span_mono (Set.image2_subset hS_S₃ hS_S₃) ht_S)

end RankFourHelpers

/-! ### 2. Rank-four exterior-square slope semistability -/

section RankFourExteriorSquare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coordinate expansion of a cross-tensor lattice element `X ∈ S' ⊗ Q'` in the integer basis
`(s 0, s 1) ⊗ (q₂, q₃)`. -/
private theorem wedge4_rk2_cross_matrix {N S : Submodule ℤ E} {s : Fin 4 → E}
    (hs_sp : Submodule.span ℤ (Set.range s) = N)
    (hS_sp : Submodule.span ℤ (Set.range ![s 0, s 1]) = S)
    {X : Submodule.span ℝ (S : Set E) ⊗[ℝ]
      Submodule.span ℝ ((quotientLattice S N : Submodule ℤ E) : Set E)}
    (hX_mem : X ∈ tensorLattice (restrictToSpan S) (restrictToSpan (quotientLattice S N))) :
    let S_sub := Submodule.span ℝ (S : Set E)
    let Q_sub := Submodule.span ℝ ((quotientLattice S N : Submodule ℤ E) : Set E)
    let s'0 : S_sub := ⟨s 0, Submodule.subset_span (hS_sp ▸ Submodule.subset_span ⟨0, rfl⟩)⟩
    let s'1 : S_sub := ⟨s 1, Submodule.subset_span (hS_sp ▸ Submodule.subset_span ⟨1, rfl⟩)⟩
    let q'2 : Q_sub := ⟨S_subᗮ.starProjection (s 2),
      Submodule.subset_span ⟨s 2, hs_sp ▸ Submodule.subset_span ⟨2, rfl⟩, rfl⟩⟩
    let q'3 : Q_sub := ⟨S_subᗮ.starProjection (s 3),
      Submodule.subset_span ⟨s 3, hs_sp ▸ Submodule.subset_span ⟨3, rfl⟩, rfl⟩⟩
    ∃ A : Fin 2 → Fin 2 → ℤ,
      X = A 0 0 • (s'0 ⊗ₜ[ℝ] q'2) + A 0 1 • (s'0 ⊗ₜ[ℝ] q'3) +
        A 1 0 • (s'1 ⊗ₜ[ℝ] q'2) + A 1 1 • (s'1 ⊗ₜ[ℝ] q'3) := by
  intro S_sub Q_sub s'0 s'1 q'2 q'3
  have hS_pair : ∀ x ∈ restrictToSpan S, ∃ c₀ c₁ : ℤ, x = c₀ • s'0 + c₁ • s'1 := by
    intro x hx
    have hxS : (x : E) ∈ Submodule.span ℤ (Set.range ![s 0, s 1]) := by rw [hS_sp]; exact hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxS
    exact ⟨c 0, c 1, Subtype.ext (by simpa [Fin.sum_univ_two, s'0, s'1] using hc.symm)⟩
  have hQ_pair :
      ∀ y ∈ restrictToSpan (quotientLattice S N), ∃ d₀ d₁ : ℤ, y = d₀ • q'2 + d₁ • q'3 := by
    intro y hy
    have hQ_sp := span_starProjection_eq_quotientLattice (c := ![s 2, s 3]) hs_sp
      (fun j => hs_sp ▸ Submodule.subset_span (by fin_cases j <;> simp))
      (fun i => by
        fin_cases i
        · exact Or.inl (show s 0 ∈ S from hS_sp ▸ Submodule.subset_span ⟨0, rfl⟩)
        · exact Or.inl (show s 1 ∈ S from hS_sp ▸ Submodule.subset_span ⟨1, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inr ⟨1, rfl⟩)
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hQ_sp.ge hy)
    exact ⟨d 0, d 1, Subtype.ext (by simpa [Fin.sum_univ_two, q'2, q'3] using hd.symm)⟩
  obtain ⟨y₀, hy₀, y₁, hy₁, hXy⟩ := mem_tensorLattice_pair_span hS_pair hX_mem
  obtain ⟨a₀₀, a₀₁, hy₀_eq⟩ := hQ_pair y₀ hy₀
  obtain ⟨a₁₀, a₁₁, hy₁_eq⟩ := hQ_pair y₁ hy₁
  refine ⟨![![a₀₀, a₀₁], ![a₁₀, a₁₁]], ?_⟩
  rw [hXy, hy₀_eq, hy₁_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, tmul_add, ← Int.cast_smul_eq_zsmul ℝ,
    tmul_smul]
  module

private structure RankFourAssumptions (N : Submodule ℤ E) (D : ℝ) : Prop where
  one_le_D : 1 ≤ D
  pow_le_det : D ^ 3 ≤ latticeDet N
  rk1 : ∀ W ≤ N, W ≠ ⊥ → finrank ℤ W = 1 → 1 ≤ latticeDet W
  rk2 : ∀ W ≤ N, finrank ℤ W = 2 → D ≤ latticeDet W
  rk3 : ∀ W ≤ N, finrank ℤ W = 3 → D ^ 2 ≤ latticeDet W

/-- Rank-2 exterior-square lower bound in the singular (`det A = 0`) cross-tensor case:
factoring `X = x' ⊗ₜ y'` bounds `‖x'‖` via `rk 1` and `det S * ‖y'‖` via `rk 3`. -/
private theorem wedge4_rk2_cross_singular {N S : Submodule ℤ E} [DiscreteTopology N]
    (hSN : S ≤ N) (hS_rk : finrank ℤ S = 2) {D : ℝ} (hA : RankFourAssumptions N D)
    {U : Submodule ℤ (Wedge2Space 4)} {dQ : ℝ}
    {x' : Submodule.span ℝ (S : Set E)} {n₀ : E} (hx'_mem : (x' : E) ∈ N) (hx'0 : (x' : E) ≠ 0)
    (hn₀ : n₀ ∈ N) (hX0 : (x' ⊗ₜ[ℝ] (⟨(Submodule.span ℝ (S : Set E))ᗮ.starProjection n₀,
      Submodule.subset_span ⟨n₀, hn₀, rfl⟩⟩ :
        Submodule.span ℝ ((quotientLattice S N : Submodule ℤ E) : Set E))) ≠ 0)
    (hX_norm : dQ = ‖x'‖ * ‖(Submodule.span ℝ (S : Set E))ᗮ.starProjection n₀‖)
    (hdet_mul : latticeDet S * dQ ≤ latticeDet U) :
    D ^ 2 ≤ latticeDet U := by
  let y := (Submodule.span ℝ (S : Set E))ᗮ.starProjection n₀
  have hy0 : y ≠ 0 := fun h => hX0 (by
    have hy' : (⟨y, Submodule.subset_span ⟨n₀, hn₀, rfl⟩⟩ :
        Submodule.span ℝ ((quotientLattice S N : Submodule ℤ E) : Set E)) = 0 := Subtype.ext h
    rw [hy', tmul_zero])
  have hx_ge : 1 ≤ ‖x'‖ := by
    let Lx := Submodule.span ℤ ({(x' : E)} : Set E)
    have hLx_le : Lx ≤ N := (Submodule.span_singleton_le_iff_mem _ N).mpr hx'_mem
    have : DiscreteTopology Lx := DiscreteTopology.of_subset inferInstance hLx_le
    have hrk : finrank ℤ Lx = 1 := by
      rw [finrank_eq_finrank_span, Submodule.span_span_of_tower, finrank_span_singleton hx'0]
    have h1 := hA.rk1 Lx hLx_le (by simpa [Lx] using hx'0) hrk
    rwa [← normalizedDet_eq_of_finrank_eq_one hrk, normalizedDet_span_singleton hx'0] at h1
  let I := Submodule.span ℤ ({y} : Set E)
  have hI_le : I ≤ quotientLattice S N :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨n₀, hn₀, rfl⟩
  have : DiscreteTopology (quotientLattice S N) := discreteTopology_quotientLattice hSN
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI_le
  have hI_rk : finrank ℤ I = 1 := by
    rw [finrank_eq_finrank_span, Submodule.span_span_of_tower, finrank_span_singleton hy0]
  have hI_det : latticeDet I = ‖y‖ := by
    rw [← normalizedDet_eq_of_finrank_eq_one hI_rk, normalizedDet_span_singleton hy0]
  obtain ⟨M, hM_le, _, _, hM_rk, hM_det⟩ := exists_lift_of_le_quotient hSN hI_le
  have hMy : D ^ 2 ≤ latticeDet S * ‖y‖ :=
    (hI_det ▸ hM_det) ▸ hA.rk3 M hM_le (by omega : finrank ℤ M = 3)
  calc D ^ 2 = 1 * D ^ 2 := (one_mul _).symm
    _ ≤ ‖x'‖ * (latticeDet S * ‖y‖) := mul_le_mul hx_ge hMy (sq_nonneg D) (norm_nonneg x')
    _ = latticeDet S * dQ := by rw [hX_norm]; ring
    _ ≤ latticeDet U := hdet_mul

private theorem wedge4_rk1 (e : OrthonormalBasis (Fin 4) ℝ E)
    {N : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {D : ℝ} (hA : RankFourAssumptions N D) {U : Submodule ℤ (Wedge2Space 4)}
    [DiscreteTopology U] (hU : U ≤ wedge2Lattice e N) (hU1 : finrank ℤ U = 1) :
    D ≤ latticeDet U := by
  let bU : Basis (Fin 1) ℤ U := (Module.finBasis ℤ U).reindex (finCongr hU1)
  let w : Wedge2Space 4 := bU 0
  have hwN : w ∈ wedge2Lattice e N := hU (bU 0).property
  have hw0 : w ≠ 0 := fun h => bU.ne_zero 0 (Subtype.ext h)
  have hDet : latticeDet U = ‖w‖ := latticeDet_eq_norm_of_basis_one bU
  by_cases hk : kleinQ w = 0
  · obtain ⟨S, s, m, hsat, hs_li, _, hS_sp, hS_rk, hm0, hw_eq⟩ :=
      decomposable_of_kleinQ_eq_zero e hwN hw0 hk
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have hS_det : latticeDet S = ‖wedgeVec e (s 0) (s 1)‖ :=
      hS_sp ▸ latticeDet_pair_eq_norm_wedgeVec e
        ((by ext i; fin_cases i <;> rfl : s ∘ ![0, 1] = ![s 0, s 1]) ▸
          hs_li.comp ![0, 1] (by decide))
    have hnorm_ge : latticeDet S ≤ ‖w‖ := by
      rw [hw_eq, ← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs, hS_det]
      exact le_mul_of_one_le_left (norm_nonneg _) hm1
    exact (hA.rk2 S hsat.left hS_rk).trans (hDet ▸ hnorm_ge)
  · have hq1 := abs_kleinQ_mem_ge_latticeDet e hwN hk
    have hq2 := abs_kleinQ_le w
    have hD2 : D ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [hA.one_le_D, hA.pow_le_det, sq_nonneg (D - 1)]
    rw [hDet]
    exact (sq_le_sq₀ (by linarith [hA.one_le_D]) (norm_nonneg w)).mp hD2

private theorem wedge4_rk2_cross_nonsingular (e : OrthonormalBasis (Fin 4) ℝ E)
    {N S : Submodule ℤ E} {D : ℝ} (hA : RankFourAssumptions N D) (hS_det : D ≤ latticeDet S)
    {s : Fin 4 → E} (hs_li : LinearIndependent ℝ s) (hs_sp : Submodule.span ℤ (Set.range s) = N)
    (hS_sp : Submodule.span ℤ (Set.range ![s 0, s 1]) = S) {U : Submodule ℤ (Wedge2Space 4)}
    {hQS : Submodule.span ℝ ((quotientLattice S N : Submodule ℤ E) : Set E) ≤
      (Submodule.span ℝ (S : Set E))ᗮ}
    {X : Submodule.span ℝ (S : Set E) ⊗[ℝ]
      Submodule.span ℝ ((quotientLattice S N : Submodule ℤ E) : Set E)}
    (dQ : ℝ) (hdQ_eq : dQ = ‖X‖) (hdet_mul : latticeDet S * dQ ≤ latticeDet U)
    {A : Fin 2 → Fin 2 → ℤ} (hdetA : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0)
    (hX_eq : X =
      A 0 0 • (⟨s 0, Submodule.subset_span (hS_sp ▸ Submodule.subset_span ⟨0, rfl⟩)⟩ ⊗ₜ[ℝ]
        ⟨(Submodule.span ℝ (S : Set E))ᗮ.starProjection (s 2),
          Submodule.subset_span ⟨s 2, hs_sp ▸ Submodule.subset_span ⟨2, rfl⟩, rfl⟩⟩) +
      A 0 1 • (⟨s 0, Submodule.subset_span (hS_sp ▸ Submodule.subset_span ⟨0, rfl⟩)⟩ ⊗ₜ[ℝ]
        ⟨(Submodule.span ℝ (S : Set E))ᗮ.starProjection (s 3),
          Submodule.subset_span ⟨s 3, hs_sp ▸ Submodule.subset_span ⟨3, rfl⟩, rfl⟩⟩) +
      A 1 0 • (⟨s 1, Submodule.subset_span (hS_sp ▸ Submodule.subset_span ⟨1, rfl⟩)⟩ ⊗ₜ[ℝ]
        ⟨(Submodule.span ℝ (S : Set E))ᗮ.starProjection (s 2),
          Submodule.subset_span ⟨s 2, hs_sp ▸ Submodule.subset_span ⟨2, rfl⟩, rfl⟩⟩) +
      A 1 1 • (⟨s 1, Submodule.subset_span (hS_sp ▸ Submodule.subset_span ⟨1, rfl⟩)⟩ ⊗ₜ[ℝ]
        ⟨(Submodule.span ℝ (S : Set E))ᗮ.starProjection (s 3),
          Submodule.subset_span ⟨s 3, hs_sp ▸ Submodule.subset_span ⟨3, rfl⟩, rfl⟩⟩)) :
    D ^ 2 ≤ latticeDet U := by
  let bN : Basis (Fin 4) ℤ N :=
    (Basis.span (hs_li.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hs_sp)
  let φ := tensorWedgeIsometry e hQS
  have hkq : latticeDet N ≤ |kleinQ (φ X)| := by
    rw [congrArg kleinQ (congrArg φ hX_eq), kleinQ_tensorWedge_det e hs_sp hS_sp A, abs_mul,
      abs_neg, ← show (fun i => (bN i : E)) = s from funext fun i => by simp [bN],
      lattice_toMatrix_det_eq_latticeDet e bN]
    exact le_mul_of_one_le_right (latticeDet_nonneg N) (by exact_mod_cast Int.one_le_abs hdetA)
  have hX_sq : 2 * D ^ 3 ≤ ‖X‖ ^ 2 := by
    have hle := hkq.trans (abs_kleinQ_le (φ X))
    rw [φ.norm_map] at hle
    nlinarith [hA.one_le_D, hA.pow_le_det]
  have hU_ge : D * ‖X‖ ≤ latticeDet U :=
    (mul_le_mul_of_nonneg_right hS_det (norm_nonneg X)).trans (hdQ_eq ▸ hdet_mul)
  have hsq : (D ^ 2) ^ 2 ≤ (D * ‖X‖) ^ 2 := by
    rw [mul_pow]
    nlinarith [hA.one_le_D, hX_sq, sq_nonneg D]
  exact (sq_le_sq₀ (sq_nonneg D) (latticeDet_nonneg U)).mp
    (hsq.trans (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hA.one_le_D) (norm_nonneg X))
      hU_ge 2))

/-- Cross-tensor rank-2 exterior-square lower bound when the `kleinB`-Gram determinant on `U`
vanishes (`det G = 0`). -/
private theorem wedge4_rk2_cross (e : OrthonormalBasis (Fin 4) ℝ E)
    {N : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {D : ℝ} (hA : RankFourAssumptions N D)
    {U : Submodule ℤ (Wedge2Space 4)} (hU : U ≤ wedge2Lattice e N)
    (hU2 : finrank ℤ U = 2) (bU : Basis (Fin 2) ℤ U)
    (hdet : (Matrix.of fun i j => kleinB (bU i : Wedge2Space 4) (bU j : Wedge2Space 4)).det = 0) :
    D ^ 2 ≤ latticeDet U := by
  obtain ⟨w₀, hw₀U, hw₀0, hq₀, horth⟩ := exists_null_int_of_kleinB_det_eq_zero e hU bU hdet
  obtain ⟨S, s, m, hsat, hs_li, hs_sp, hS_sp, hS_rk, hm0, hw₀_eq⟩ :=
    decomposable_of_kleinQ_eq_zero e (hU hw₀U) hw₀0 hq₀
  obtain ⟨_, _, _, hQU_le, _, hQU_rk, hdet_mul⟩ := wedgeCross_decomp e hs_li hs_sp hS_sp hU
    (fun u hu => (mul_eq_zero.mp (by
      simpa [hw₀_eq, ← Int.cast_smul_eq_zsmul ℝ, kleinB_smul_left] using horth u hu)).resolve_left
      (Int.cast_ne_zero.mpr hm0)) ⟨m, hm0, hw₀_eq ▸ hw₀U⟩
  let S_sub := Submodule.span ℝ (S : Set E)
  let Q := quotientLattice S N
  let Q_sub := Submodule.span ℝ (Q : Set E)
  have hQS : Q_sub ≤ S_subᗮ := (span_quotientLattice hsat.left).le.trans inf_le_right
  let Q_U := (quotientLattice (U ⊓ (Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} :
    Set (Wedge2Space 4))).restrictScalars ℤ) U).comap
    ((tensorWedgeIsometry e hQS).toLinearMap.restrictScalars ℤ)
  have : DiscreteTopology Q := discreteTopology_quotientLattice hsat.left
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hsat.left
  have : DiscreteTopology (restrictToSpan S) := discreteTopology_restrictToSpan S
  have : DiscreteTopology (restrictToSpan Q) := discreteTopology_restrictToSpan Q
  have : DiscreteTopology Q_U :=
    DiscreteTopology.of_subset (discreteTopology_tensorLattice _ _) hQU_le
  have hQU1 : finrank ℤ Q_U = 1 := Nat.succ_injective (by simpa [hU2] using hQU_rk)
  let bQ : Basis (Fin 1) ℤ Q_U := (Module.finBasis ℤ Q_U).reindex (finCongr hQU1)
  have hX0 : (bQ 0 : S_sub ⊗[ℝ] Q_sub) ≠ 0 := fun h => bQ.ne_zero 0 (Subtype.ext h)
  obtain ⟨A, hX_eq⟩ := wedge4_rk2_cross_matrix hs_sp hS_sp (hQU_le (bQ 0).property)
  by_cases hdetA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0
  · obtain ⟨x, y, hAxy⟩ := int_mat2_factor_of_det_eq_zero A hdetA
    have hs0 : s 0 ∈ S := hS_sp ▸ Submodule.subset_span ⟨0, rfl⟩
    have hs1 : s 1 ∈ S := hS_sp ▸ Submodule.subset_span ⟨1, rfl⟩
    have hs2 : s 2 ∈ N := hs_sp ▸ Submodule.subset_span ⟨2, rfl⟩
    have hs3 : s 3 ∈ N := hs_sp ▸ Submodule.subset_span ⟨3, rfl⟩
    let x' : S_sub :=
      x 0 • ⟨s 0, Submodule.subset_span hs0⟩ + x 1 • ⟨s 1, Submodule.subset_span hs1⟩
    let y' : Q_sub := y 0 • ⟨S_subᗮ.starProjection (s 2), Submodule.subset_span ⟨s 2, hs2, rfl⟩⟩ +
      y 1 • ⟨S_subᗮ.starProjection (s 3), Submodule.subset_span ⟨s 3, hs3, rfl⟩⟩
    have hX_tmul : (bQ 0 : S_sub ⊗[ℝ] Q_sub) = x' ⊗ₜ[ℝ] y' := by
      rw [hX_eq]
      simp only [x', y', hAxy, ← Int.cast_smul_eq_zsmul ℝ, add_tmul, tmul_add,
        smul_tmul, tmul_smul, Int.cast_mul]
      module
    have hx'0 : (x' : E) ≠ 0 :=
      fun h => hX0 (hX_tmul.trans (by rw [show x' = 0 from Subtype.ext h, zero_tmul]))
    have hn₀ : y 0 • s 2 + y 1 • s 3 ∈ N := add_mem (N.smul_mem _ hs2) (N.smul_mem _ hs3)
    have hy'_eq : (⟨S_subᗮ.starProjection (y 0 • s 2 + y 1 • s 3),
        Submodule.subset_span ⟨_, hn₀, rfl⟩⟩ : Q_sub) = y' :=
      Subtype.ext (by
        simp only [y', ← Int.cast_smul_eq_zsmul ℝ, map_add, map_smul,
          Submodule.coe_add, Submodule.coe_smul])
    exact wedge4_rk2_cross_singular hsat.left hS_rk hA
      (hsat.left (add_mem (S.smul_mem _ hs0) (S.smul_mem _ hs1))) hx'0 hn₀
      (hy'_eq ▸ hX_tmul ▸ hX0) (by
        rw [latticeDet_eq_norm_of_basis_one bQ, hX_tmul, TensorProduct.norm_tmul, ← hy'_eq]
        rfl) hdet_mul
  · exact wedge4_rk2_cross_nonsingular e hA (hA.rk2 S hsat.left hS_rk) hs_li hs_sp hS_sp
      (hQS := hQS) (latticeDet Q_U) (latticeDet_eq_norm_of_basis_one bQ) hdet_mul hdetA hX_eq

private theorem wedge4_rk2 (e : OrthonormalBasis (Fin 4) ℝ E)
    {N : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {D : ℝ} (hA : RankFourAssumptions N D) {U : Submodule ℤ (Wedge2Space 4)}
    [DiscreteTopology U] (hU : U ≤ wedge2Lattice e N) (hU2 : finrank ℤ U = 2) :
    D ^ 2 ≤ latticeDet U := by
  let bU : Basis (Fin 2) ℤ U := (Module.finBasis ℤ U).reindex (finCongr hU2)
  by_cases hdet :
      (Matrix.of fun i j => kleinB (bU i : Wedge2Space 4) (bU j : Wedge2Space 4)).det ≠ 0
  · have hge := det_kleinB_basis_ge_of_ne_zero e hU bU hdet
    have hD0 : 0 ≤ D := zero_le_one.trans hA.one_le_D
    have hD46 : (D ^ 2) ^ 2 ≤ (D ^ 3) ^ 2 := by
      have : D ^ 4 ≤ D ^ 4 * D ^ 2 := (mul_one (D ^ 4)).symm.trans_le
        (mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hA.one_le_D) (pow_nonneg hD0 4))
      linarith [show (D ^ 2) ^ 2 = D ^ 4 by ring, show (D ^ 3) ^ 2 = D ^ 4 * D ^ 2 by ring]
    have hD4 := hD46.trans ((pow_le_pow_left₀ (pow_nonneg hD0 3) hA.pow_le_det 2).trans hge)
    exact (sq_le_sq₀ (sq_nonneg D) (latticeDet_nonneg U)).mp hD4
  · exact wedge4_rk2_cross e hA hU hU2 bU (not_not.mp hdet)

/-- Rank-2 cross-tensor kernel case (`finrank ℤ K = 2`) for the rank-3 sublattice bound in
rank 4: `Q_U` factors through `S' ⊗ Q₁'`, lifting `U` to `wedge2Lattice e S₃`. -/
private theorem wedge4_rk3_unstable_ker_two_det_ge (e : OrthonormalBasis (Fin 4) ℝ E)
    {L' S Q₁ : Submodule ℤ E} [DiscreteTopology L'] [IsZLattice ℝ L'] [DiscreteTopology S]
    (hmin : minNormalizedDet L' = 1) (hsat : IsSaturated S L') (hQ₁_le : Q₁ ≤ quotientLattice S L')
    (hQ₁_rk : finrank ℤ Q₁ = 1)
    {s : Fin 4 → E} (hs_li : LinearIndependent ℝ s) (hs_sp : Submodule.span ℤ (Set.range s) = L')
    (hS_sp : Submodule.span ℤ (Set.range ![s 0, s 1]) = S)
    {U : Submodule ℤ (Wedge2Space 4)} (hU : U ≤ wedge2Lattice e L') (hU3 : finrank ℤ U = 3)
    (hv0 : ∃ m : ℤ, m ≠ 0 ∧ m • wedgeVec e (s 0) (s 1) ∈ U)
    {Q_U : Submodule ℤ (Submodule.span ℝ (S : Set E) ⊗[ℝ]
      Submodule.span ℝ ((quotientLattice S L' : Submodule ℤ E) : Set E))}
    (hQU_map : Q_U.map ((tensorWedgeIsometry e
      ((span_quotientLattice hsat.left).le.trans inf_le_right)).toLinearMap.restrictScalars ℤ) =
      quotientLattice (U ⊓ (Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} :
        Set (Wedge2Space 4))).restrictScalars ℤ) U)
    (hQU_sub : Q_U ≤ tensorLattice (restrictToSpan S) (Q₁.comap ((Submodule.span ℝ
      ((quotientLattice S L' : Submodule ℤ E) : Set E)).subtype.restrictScalars ℤ))) :
    1 ≤ latticeDet U := by
  obtain ⟨S₃, hS₃_L', hS_S₃, hS₃_quot, hS₃_rk, _⟩ := exists_lift_of_le_quotient hsat.1 hQ₁_le
  have hS_rk : finrank ℤ S = 2 := by
    rw [finrank_eq_finrank_span S, ← hS_sp, Submodule.span_span_of_tower,
      finrank_span_eq_card
        ((by ext i; fin_cases i <;> rfl : s ∘ ![0, 1] = ![s 0, s 1]) ▸
          hs_li.comp ![0, 1] (by decide)), Fintype.card_fin]
  have hS₃_rk3 : finrank ℤ S₃ = 3 := by omega
  have hU_S₃ : U ≤ wedge2Lattice e S₃ :=
    wedge2Lattice_three_of_tensor_filtration e hsat.left hs_li hs_sp hS_sp hS_S₃.left hS₃_L' hU hv0
      ⟨hQU_map, hS₃_quot ▸ hQU_sub⟩
  have : DiscreteTopology S₃ := DiscreteTopology.of_subset inferInstance hS₃_L'
  have hS₃_det : 1 ≤ latticeDet S₃ := by
    simpa [hS₃_rk3] using pow_finrank_le_latticeDet
      (fun h => by rw [h, finrank_bot] at hS₃_rk3; omega) zero_le_one
      (hmin ▸ minNormalizedDet_le_normalizedDet hS₃_L'
        (fun h => by rw [h, finrank_bot] at hS₃_rk3; omega))
  exact (one_le_pow₀ hS₃_det).trans (latticeDet_wedge2Lattice_rank_three e hS₃_rk3 hU_S₃ hU3)

/-- Unstable-quotient subcase of the rank-3 sublattice bound in rank 4: when `Q = L' / S` is
destabilized by `Q₁`, filtration yields either `det S * det Q ≤ det U` or a lift to `∧² S₃`. -/
private theorem wedge4_rk3_unstable_det_ge (e : OrthonormalBasis (Fin 4) ℝ E)
    {L' S : Submodule ℤ E} [DiscreteTopology L'] [IsZLattice ℝ L'] [DiscreteTopology S]
    (hmin : minNormalizedDet L' = 1) (hsat : IsSaturated S L')
    (hQ_rk : finrank ℤ (quotientLattice S L') = 2) {s : Fin 4 → E}
    (hs_li : LinearIndependent ℝ s) (hs_sp : Submodule.span ℤ (Set.range s) = L')
    (hS_sp : Submodule.span ℤ (Set.range ![s 0, s 1]) = S)
    {U : Submodule ℤ (Wedge2Space 4)} (hU : U ≤ wedge2Lattice e L')
    (hU3 : finrank ℤ U = 3) (hv0 : ∃ m : ℤ, m ≠ 0 ∧ m • wedgeVec e (s 0) (s 1) ∈ U)
    (hS_min : 1 ≤ minNormalizedDet S)
    (hdet_SQ : 1 ≤ latticeDet S * latticeDet (quotientLattice S L'))
    (hQ_lt : minNormalizedDet (quotientLattice S L') < normalizedDet (quotientLattice S L'))
    (hcross :
      let S_sub := Submodule.span ℝ (S : Set E)
      let Q := quotientLattice S L'
      let Q_sub := Submodule.span ℝ (Q : Set E)
      have hQS : Q_sub ≤ S_subᗮ := (span_quotientLattice hsat.left).le.trans inf_le_right
      let φ := tensorWedgeIsometry e hQS
      let U₁ := U ⊓ (Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} :
        Set (Wedge2Space 4))).restrictScalars ℤ
      let Q_U := (quotientLattice U₁ U).comap (φ.toLinearMap.restrictScalars ℤ)
      Q_U ≤ tensorLattice (restrictToSpan S) (restrictToSpan Q) ∧
        Q_U.map (φ.toLinearMap.restrictScalars ℤ) = quotientLattice U₁ U ∧
        finrank ℤ Q_U + 1 = finrank ℤ U ∧ latticeDet S * latticeDet Q_U ≤ latticeDet U) :
    1 ≤ latticeDet U := by
  let S_sub := Submodule.span ℝ (S : Set E)
  let Q := quotientLattice S L'
  let Q_sub := Submodule.span ℝ (Q : Set E)
  let hQS : Q_sub ≤ S_subᗮ := (span_quotientLattice hsat.left).le.trans inf_le_right
  let φ := tensorWedgeIsometry e hQS
  let U₁ := U ⊓ (Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} :
    Set (Wedge2Space 4))).restrictScalars ℤ
  let Q_U := (quotientLattice U₁ U).comap (φ.toLinearMap.restrictScalars ℤ)
  obtain ⟨hQU_le, hQU_map, hQU_rk, hdet_mul⟩ := hcross
  have hQU2 : finrank ℤ Q_U = 2 := by change finrank ℤ Q_U + 1 = finrank ℤ U at hQU_rk; omega
  have : DiscreteTopology Q := discreteTopology_quotientLattice hsat.left
  obtain ⟨Q₁, hQ₁_le, _, hQ₁_sat, hQ₁_rk, _, hQ₁_le_Q₂⟩ :=
    exists_destabilizing_rank_one_of_rank_two Q hQ_rk hQ_lt
  have : DiscreteTopology Q₁ := DiscreteTopology.of_subset inferInstance hQ₁_le
  obtain ⟨_, hQ₁'_sat, hQ₁'_rk, hQ₁'_det, hQ₂'_rk, hQ₂'_det⟩ := restrictToSpan_pair_sat hQ₁_sat
  let S' := restrictToSpan S
  let Q' := restrictToSpan Q
  let Q₁' : Submodule ℤ Q_sub := Q₁.comap (Q_sub.subtype.restrictScalars ℤ)
  let V₁ : Submodule ℝ (S_sub ⊗[ℝ] Q_sub) := Submodule.span ℝ (tensorLattice S' Q₁' : Set _)
  let K := Q_U ⊓ V₁.restrictScalars ℤ
  have : DiscreteTopology S' := discreteTopology_restrictToSpan S
  have : IsZLattice ℝ S' := isZLattice_restrictToSpan S
  have : DiscreteTopology Q' := discreteTopology_restrictToSpan Q
  have : DiscreteTopology (tensorLattice S' Q') := discreteTopology_tensorLattice S' Q'
  have : DiscreteTopology Q_U := DiscreteTopology.of_subset inferInstance hQU_le
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have hK_le : finrank ℤ K ≤ 2 := by
    rw [finrank_eq_finrank_span K, ← hQU2, finrank_eq_finrank_span Q_U]
    exact Submodule.finrank_mono (Submodule.span_mono inf_le_left)
  have hS'_min : 1 ≤ minNormalizedDet S' := (minNormalizedDet_restrictToSpan S) ▸ hS_min
  have hQ₁'_rk1 : finrank ℤ Q₁' = 1 := hQ₁'_rk.trans hQ₁_rk
  have hQ₂'_rk1 : finrank ℤ (quotientLattice Q₁' Q') = 1 := by
    have hadd := finrank_add_quotientLattice hQ₁_sat.left
    rw [hQ₁_rk, show finrank ℤ Q = 2 from hQ_rk] at hadd
    rw [hQ₂'_rk]; omega
  by_cases hK2 : finrank ℤ K = 2
  · obtain ⟨hΛ_sat, _⟩ := tensorLattice_lTensor_isSaturated S' hQ₁'_sat
    have hKQ : K = Q_U := (isSaturated_inf Q_U V₁).eq_of_finrank_span_le
      (by rw [← finrank_eq_finrank_span K, ← finrank_eq_finrank_span Q_U, hK2, hQU2])
    have hQU_Q₁ : Q_U ≤ tensorLattice S' Q₁' := fun x hx =>
      hΛ_sat.right x (hQU_le hx) (hKQ.symm ▸ hx).right
    exact wedge4_rk3_unstable_ker_two_det_ge e hmin hsat hQ₁_le hQ₁_rk hs_li hs_sp hS_sp
      hU hU3 hv0 hQU_map hQU_Q₁
  · have hK_le1 : finrank ℤ K ≤ 1 := by omega
    have hdetQ : latticeDet Q ≤ latticeDet Q_U := (latticeDet_restrictToSpan Q) ▸
      tensorLattice_two_two_rk2_ge_of_ker_le_one hS'_min hQ₁'_sat hQ₁'_rk1 hQ₂'_rk1
        (hQ₁'_det ▸ hQ₂'_det ▸ hQ₁_le_Q₂) hQU_le hQU2 hK_le1
    exact (hdet_SQ.trans (mul_le_mul_of_nonneg_left hdetQ (latticeDet_nonneg S))).trans hdet_mul

/-- Rank-3 sublattice bound in rank 4: if `minNormalizedDet L' = 1`, every rank-3 sublattice
`U ≤ wedge2Lattice e L'` satisfies `1 ≤ latticeDet U`. -/
private theorem latticeDet_wedge2Lattice_four_rk3 (e : OrthonormalBasis (Fin 4) ℝ E)
    {L' : Submodule ℤ E} [DiscreteTopology L'] [IsZLattice ℝ L'] (hL' : finrank ℤ L' = 4)
    (hmin : minNormalizedDet L' = 1) {U : Submodule ℤ (Wedge2Space 4)}
    [DiscreteTopology U] (hU : U ≤ wedge2Lattice e L') (hU3 : finrank ℤ U = 3) :
    1 ≤ latticeDet U := by
  let bU : Basis (Fin 3) ℤ U := (Module.finBasis ℤ U).reindex (finCongr hU3)
  have hL'_ne : L' ≠ ⊥ := fun h => (by decide : (4 : ℕ) ≠ 0) (by rw [← hL', h, finrank_bot])
  have hL'_det : 1 ≤ latticeDet L' := by
    simpa [hL'] using pow_finrank_le_latticeDet hL'_ne zero_le_one
      (hmin ▸ minNormalizedDet_le_normalizedDet le_rfl hL'_ne)
  by_cases hdet :
      (Matrix.of fun i j => kleinB (bU i : Wedge2Space 4) (bU j : Wedge2Space 4)).det ≠ 0
  · exact (sq_le_sq₀ zero_le_one (latticeDet_nonneg U)).mp
      (show (1 : ℝ) ^ 2 ≤ latticeDet U ^ 2 by
        simpa using (one_le_pow₀ hL'_det).trans (det_kleinB_basis_ge_of_ne_zero e hU bU hdet))
  · obtain ⟨w₀, hw₀U, hw₀0, hq₀, horth⟩ :=
      exists_null_int_of_kleinB_det_eq_zero e hU bU (not_not.mp hdet)
    obtain ⟨S, s, m, hsat, hs_li, hs_sp, hS_sp, hS_rk, hm0, hw₀_eq⟩ :=
      decomposable_of_kleinQ_eq_zero e (hU hw₀U) hw₀0 hq₀
    obtain ⟨_, _, _, hQU_le, hQU_map, hQU_rk, hdet_mul⟩ :=
      wedgeCross_decomp e hs_li hs_sp hS_sp hU (fun u hu =>
        (mul_eq_zero.mp (by
          rw [← kleinB_smul_left, Int.cast_smul_eq_zsmul ℝ, ← hw₀_eq]
          exact horth u hu)).resolve_left (Int.cast_ne_zero.mpr hm0)) ⟨m, hm0, hw₀_eq ▸ hw₀U⟩
    let Q := quotientLattice S L'
    have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hsat.left
    have : DiscreteTopology Q := discreteTopology_quotientLattice hsat.left
    have : DiscreteTopology (restrictToSpan S) := discreteTopology_restrictToSpan S
    have : DiscreteTopology (restrictToSpan Q) := discreteTopology_restrictToSpan Q
    have hS_ne : S ≠ ⊥ := fun h => (by decide : 2 ≠ 0) (by rw [← hS_rk, h, finrank_bot])
    have hQ_rk : finrank ℤ Q = 2 := by
      have hadd := finrank_add_quotientLattice hsat.left
      change finrank ℤ S + finrank ℤ Q = finrank ℤ L' at hadd
      omega
    have hQ_ne : Q ≠ ⊥ := fun h => (by decide : 2 ≠ 0) (by rw [← hQ_rk, h, finrank_bot])
    have hS_min : 1 ≤ minNormalizedDet S := hmin ▸ minNormalizedDet_anti hsat.left hS_ne
    have hdet_SQ : 1 ≤ latticeDet S * latticeDet Q :=
      (latticeDet_eq_mul_of_isSaturated hsat).symm ▸ hL'_det
    by_cases hQ_ss : minNormalizedDet Q = normalizedDet Q
    · have hQS : Submodule.span ℝ ((Q : Submodule ℤ E) : Set E) ≤
          (Submodule.span ℝ (S : Set E))ᗮ := (span_quotientLattice hsat.left).le.trans inf_le_right
      let Q_U := (quotientLattice (U ⊓ (Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} :
        Set (Wedge2Space 4))).restrictScalars ℤ) U).comap
        ((tensorWedgeIsometry e hQS).toLinearMap.restrictScalars ℤ)
      have : DiscreteTopology Q_U :=
        DiscreteTopology.of_subset (discreteTopology_tensorLattice _ _) hQU_le
      have hQU2 : finrank ℤ Q_U = 2 := Nat.succ_injective (by simpa [hU3] using hQU_rk)
      have hQU_ne : Q_U ≠ ⊥ := fun h => (by decide : 2 ≠ 0) (by rw [← hQU2, h, finrank_bot])
      have hbost := bost_tensor_two_two (restrictToSpan S) (restrictToSpan Q)
        ((finrank_restrictToSpan S).trans hS_rk) ((finrank_restrictToSpan Q).trans hQ_rk)
      have hnd := hbost.ge.trans (minNormalizedDet_le_normalizedDet hQU_le hQU_ne)
      rw [minNormalizedDet_restrictToSpan S, minNormalizedDet_restrictToSpan Q, hQ_ss] at hnd
      have hndQ : normalizedDet Q ≤ normalizedDet Q_U := (one_mul (normalizedDet Q)).symm.trans_le
        ((mul_le_mul_of_nonneg_right hS_min (normalizedDet_nonneg Q)).trans hnd)
      have hpowQ := hQ_rk ▸ normalizedDet_pow_finrank (hQ_rk.symm ▸ Nat.two_pos)
      have hpowQU := hQU2 ▸ normalizedDet_pow_finrank (hQU2.symm ▸ Nat.two_pos)
      have hQQ_U : latticeDet Q ≤ latticeDet Q_U := hpowQ ▸ hpowQU ▸
        pow_le_pow_left₀ (normalizedDet_nonneg Q) hndQ 2
      exact (hdet_SQ.trans (mul_le_mul_of_nonneg_left hQQ_U (latticeDet_nonneg S))).trans hdet_mul
    · exact wedge4_rk3_unstable_det_ge e hmin hsat hQ_rk hs_li hs_sp hS_sp hU hU3
        ⟨m, hm0, hw₀_eq ▸ hw₀U⟩ hS_min hdet_SQ
        (lt_of_le_of_ne (minNormalizedDet_le_normalizedDet le_rfl hQ_ne) hQ_ss)
        ⟨hQU_le, hQU_map, hQU_rk, hdet_mul⟩

/-- Determinant growth on sublattices of the scaled dual `N := (det L') • (L')*` when
`minNormalizedDet L' = 1` in dimension 4. -/
private theorem dual_scaled_sublattice_det_ge (e : OrthonormalBasis (Fin 4) ℝ E)
    {L' : Submodule ℤ E} [DiscreteTopology L'] [IsZLattice ℝ L'] (hL' : finrank ℤ L' = 4)
    (hmin : minNormalizedDet L' = 1) :
    let D := latticeDet L'
    let N := D • LinearMap.BilinForm.dualSubmodule (innerₗ E) L'
    1 ≤ D ∧ D ^ 3 ≤ latticeDet N ∧
      ∀ W ≤ N, W ≠ ⊥ → finrank ℤ W ≤ 3 → D ^ (finrank ℤ W - 1) ≤ latticeDet W := by
  intro D LStar_mul
  let LStar := LinearMap.BilinForm.dualSubmodule (innerₗ E) L'
  let N : Submodule ℤ E := D • LStar
  have hL'_ne : L' ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL'; omega
  have hD1 : 1 ≤ D := by
    simpa [hL'] using pow_finrank_le_latticeDet hL'_ne zero_le_one
      (hmin ▸ minNormalizedDet_le_normalizedDet le_rfl hL'_ne)
  have hD0 : D ≠ 0 := by linarith
  have : DiscreteTopology LStar := discreteTopology_dualSubmodule L'
  have : IsZLattice ℝ LStar := isZLattice_dualSubmodule L'
  have : DiscreteTopology N := discreteTopology_smul LStar D
  have hN_pow : D ^ 3 ≤ latticeDet N := by
    have hrkStar : finrank ℤ LStar = 4 :=
      (ZLattice.rank ℝ LStar).trans ((finrank_eq_card_basis e.toBasis).trans (Fintype.card_fin 4))
    rw [latticeDet_smul LStar hD0, hrkStar, abs_of_nonneg (zero_le_one.trans hD1),
      latticeDet_dualSubmodule L']
    rw [show D ^ 4 * D⁻¹ = D ^ 3 by field_simp [hD0]]
  refine ⟨hD1, hN_pow, fun W hW hW0 hW_le => ?_⟩
  let W₀ : Submodule ℤ E := D⁻¹ • W
  have hW₀_le : W₀ ≤ LStar := by
    simpa [W₀, N, LStar_mul, smul_smul, inv_mul_cancel₀ hD0, one_smul] using smul_mono_right D⁻¹ hW
  have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hW
  have : DiscreteTopology W₀ := discreteTopology_smul W D⁻¹
  have hW₀_rk : finrank ℤ W₀ = finrank ℤ W := finrank_smul W (inv_ne_zero hD0)
  let K := L' ⊓ (Submodule.span ℝ (W₀ : Set E))ᗮ.restrictScalars ℤ
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have hsum := finrank_inf_orthogonal_add hW₀_le
  change finrank ℤ K + finrank ℤ W₀ = finrank ℝ E at hsum
  rw [(ZLattice.rank ℝ L').symm.trans hL', hW₀_rk] at hsum
  have hK_pos : 0 < finrank ℤ K := by omega
  have hK_ne : K ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK_pos; omega
  have hK_ge : 1 ≤ latticeDet K := by
    simpa using pow_finrank_le_latticeDet hK_ne zero_le_one
      (hmin ▸ minNormalizedDet_le_normalizedDet inf_le_left hK_ne)
  have hmul := hK_ge.trans (latticeDet_inf_orthogonal_le_mul hW₀_le)
  have hdetW : latticeDet W = D ^ finrank ℤ W * latticeDet W₀ := by
    conv_lhs => rw [show W = D • W₀ by simp [W₀, smul_smul, mul_inv_cancel₀ hD0]]
    rw [latticeDet_smul W₀ hD0, hW₀_rk, abs_of_nonneg (zero_le_one.trans hD1)]
  rw [hdetW]
  calc D ^ (finrank ℤ W - 1) = D ^ (finrank ℤ W - 1) * 1 := (mul_one _).symm
    _ ≤ D ^ (finrank ℤ W - 1) * (D * latticeDet W₀) :=
        mul_le_mul_of_nonneg_left hmul (pow_nonneg (zero_le_one.trans hD1) (finrank ℤ W - 1))
    _ = D ^ (finrank ℤ W - 1 + 1) * latticeDet W₀ := by rw [pow_succ]; ring
    _ = D ^ finrank ℤ W * latticeDet W₀ := by rw [Nat.sub_add_cancel (finrank_pos_of_ne_bot hW0)]

/-- Dual sublattice normalized-determinant lower bound in rank 4: every rank-`1` or rank-`2`
sublattice `W ≤ (∧² L')*` satisfies `(det L')⁻¹ ≤ nd W` when `minNormalizedDet L' = 1`. -/
private theorem dual_corank_wedge_inv_le (e : OrthonormalBasis (Fin 4) ℝ E)
    {L' : Submodule ℤ E} [DiscreteTopology L'] [IsZLattice ℝ L'] (hL' : finrank ℤ L' = 4)
    (hmin : minNormalizedDet L' = 1)
    {W : Submodule ℤ (Wedge2Space 4)}
    (hW : W ≤ LinearMap.BilinForm.dualSubmodule (innerₗ (Wedge2Space 4)) (wedge2Lattice e L'))
    (hW1 : 1 ≤ finrank ℤ W) (hW2 : finrank ℤ W ≤ 2) :
    (latticeDet L')⁻¹ ≤ normalizedDet W := by
  let D : ℝ := latticeDet L'
  let LStar := LinearMap.BilinForm.dualSubmodule (innerₗ E) L'
  let N : Submodule ℤ E := D • LStar
  obtain ⟨hD1, hN_pow, hsub_dual⟩ := dual_scaled_sublattice_det_ge e hL' hmin
  have hD0 : D ≠ 0 := by linarith
  have : DiscreteTopology LStar := discreteTopology_dualSubmodule L'
  have : IsZLattice ℝ LStar := isZLattice_dualSubmodule L'
  have : DiscreteTopology N := discreteTopology_smul LStar D
  have : IsZLattice ℝ N := isZLattice_smul LStar hD0
  have hsub_rk (k : ℕ) (hk0 : 0 < k) (hk3 : k ≤ 3) {K : Submodule ℤ E}
      (hK : K ≤ N) (hk : finrank ℤ K = k) : D ^ (k - 1) ≤ latticeDet K := by
    simpa [hk] using hsub_dual K hK (fun h => hk0.ne' (by rw [← hk, h, finrank_bot])) (hk ▸ hk3)
  have hA : RankFourAssumptions N D :=
    ⟨hD1, hN_pow, fun _ hK _ h1 => by simpa using hsub_rk 1 Nat.one_pos (by decide) hK h1,
      fun _ hK h2 => by simpa using hsub_rk 2 Nat.two_pos (by decide) hK h2,
      fun _ hK h3 => hsub_rk 3 (by decide) le_rfl hK h3⟩
  have : DiscreteTopology (wedge2Lattice e L') := discreteTopology_wedge2Lattice e L'
  have : IsZLattice ℝ (wedge2Lattice e L') := isZLattice_wedge2Lattice e L'
  have : DiscreteTopology (LinearMap.BilinForm.dualSubmodule (innerₗ (Wedge2Space 4))
    (wedge2Lattice e L')) := discreteTopology_dualSubmodule (wedge2Lattice e L')
  have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hW
  have hW_ne : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hW1; omega
  let V := (D ^ 2) • W
  have hV_sub : V ≤ wedge2Lattice e N := by
    rw [wedge2Lattice_smul e LStar D]
    exact smul_mono_right (D ^ 2) ((dualSubmodule_wedge2Lattice e L') ▸ hW)
  have : DiscreteTopology V := discreteTopology_smul W (D ^ 2)
  have hD_le_ndV : D ≤ normalizedDet V := by
    rcases (by omega : finrank ℤ W = 1 ∨ finrank ℤ W = 2) with h1 | h2
    · have hV1 : finrank ℤ V = 1 := by rw [finrank_smul W (pow_ne_zero 2 hD0), h1]
      exact (normalizedDet_eq_of_finrank_eq_one hV1).symm ▸ wedge4_rk1 e hA hV_sub hV1
    · have hV2 : finrank ℤ V = 2 := by rw [finrank_smul W (pow_ne_zero 2 hD0), h2]
      have hpow := hV2 ▸ normalizedDet_pow_finrank (hV2.symm ▸ Nat.two_pos)
      exact (sq_le_sq₀ (by linarith) (normalizedDet_nonneg V)).mp
        (hpow.symm ▸ wedge4_rk2 e hA hV_sub hV2)
  rw [normalizedDet_smul W hW_ne (pow_ne_zero 2 hD0), abs_of_nonneg (sq_nonneg D)] at hD_le_ndV
  have hmul := mul_le_mul_of_nonneg_left hD_le_ndV
    (pow_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ D)) 2)
  rwa [show (D⁻¹) ^ 2 * D = D⁻¹ by field_simp [hD0],
    show (D⁻¹) ^ 2 * (D ^ 2 * normalizedDet W) = normalizedDet W by field_simp [hD0]] at hmul

/-- Corank `≤ 2` duality bound in rank 4: if `minNormalizedDet L' = 1`, every sublattice
`U ≤ wedge2Lattice e L'` of rank `4` or `5` satisfies `1 ≤ latticeDet U`. -/
private theorem latticeDet_wedge2Lattice_four_corank_le_two (e : OrthonormalBasis (Fin 4) ℝ E)
    {L' : Submodule ℤ E} [DiscreteTopology L'] [IsZLattice ℝ L'] (hL' : finrank ℤ L' = 4)
    (hmin : minNormalizedDet L' = 1) {U : Submodule ℤ (Wedge2Space 4)}
    (hU : U ≤ wedge2Lattice e L') (hU4 : 4 ≤ finrank ℤ U) (hU5 : finrank ℤ U ≤ 5) :
    1 ≤ latticeDet U := by
  let D : ℝ := latticeDet L'
  have hL'_ne : L' ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL'; omega
  have hD1 : 1 ≤ D := by
    simpa [hL'] using pow_finrank_le_latticeDet hL'_ne zero_le_one
      (hmin ▸ minNormalizedDet_le_normalizedDet le_rfl hL'_ne)
  have hD0 : D ≠ 0 := by linarith
  let Γ := wedge2Lattice e L'
  have : DiscreteTopology Γ := discreteTopology_wedge2Lattice e L'
  have : IsZLattice ℝ Γ := isZLattice_wedge2Lattice e L'
  have hΓ_rk : finrank ℤ Γ = 6 := by rw [finrank_wedge2Lattice e L']; decide
  have hduality := latticeDet_mul_le_latticeDet_of_duality Γ hU
    (by omega : finrank ℤ U < finrank ℤ Γ)
    (inv_nonneg.mpr (by linarith : 0 ≤ D)) fun W hW hWrk =>
      dual_corank_wedge_inv_le e hL' hmin hW (by omega) (by omega)
  rw [latticeDet_wedge2Lattice e L', hΓ_rk] at hduality
  have hleft : 1 ≤ D ^ 3 * D⁻¹ ^ (6 - finrank ℤ U) := by
    rcases (by omega : finrank ℤ U = 4 ∨ finrank ℤ U = 5) with h | h <;> rw [h]
    · rw [show (6 - 4 : ℕ) = 2 by decide, show D ^ 3 * D⁻¹ ^ 2 = D by field_simp [hD0]]
      linarith
    · rw [show (6 - 5 : ℕ) = 1 by decide, show D ^ 3 * D⁻¹ ^ 1 = D ^ 2 by field_simp [hD0]]
      nlinarith [sq_nonneg (D - 1)]
  exact hleft.trans hduality

/-- Normalized rank-4 exterior-square semistability: if `minNormalizedDet L' = 1`, then
`1 ≤ minNormalizedDet (wedge2Lattice e L')`. -/
private theorem minNormalizedDet_sq_le_wedge2Lattice_four_unit
    (e : OrthonormalBasis (Fin 4) ℝ E) {L' : Submodule ℤ E}
    [DiscreteTopology L'] [IsZLattice ℝ L'] (hmin : minNormalizedDet L' = 1) :
    1 ≤ minNormalizedDet (wedge2Lattice e L') := by
  have : DiscreteTopology (wedge2Lattice e L') := discreteTopology_wedge2Lattice e L'
  have : IsZLattice ℝ (wedge2Lattice e L') := isZLattice_wedge2Lattice e L'
  have hL'_rk : finrank ℤ L' = 4 :=
    (ZLattice.rank ℝ L').trans ((finrank_eq_card_basis e.toBasis).trans (Fintype.card_fin 4))
  have hL'_ne : L' ≠ ⊥ := fun h => (by decide : (4 : ℕ) ≠ 0) (by rw [← hL'_rk, h, finrank_bot])
  have hW_rk : finrank ℤ (wedge2Lattice e L') = 6 := by rw [finrank_wedge2Lattice e L']; decide
  have hW_ne : wedge2Lattice e L' ≠ ⊥ :=
    fun h => (by decide : (6 : ℕ) ≠ 0) (by rw [← hW_rk, h, finrank_bot])
  have hL'_det : 1 ≤ latticeDet L' := by
    simpa [hL'_rk] using pow_finrank_le_latticeDet hL'_ne zero_le_one
      (hmin ▸ minNormalizedDet_le_normalizedDet le_rfl hL'_ne)
  have hsub (k : ℕ) (hk0 : 0 < k) {W : Submodule ℤ E} (hW : W ≤ L') (hk : finrank ℤ W = k) :
      1 ≤ latticeDet W := by
    have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hW
    have hW0 : W ≠ ⊥ := fun h => hk0.ne' (by rw [← hk, h, finrank_bot])
    simpa [hk] using pow_finrank_le_latticeDet hW0 zero_le_one
      (hmin ▸ minNormalizedDet_le_normalizedDet hW hW0)
  have hA : RankFourAssumptions L' 1 :=
    ⟨le_rfl, by simpa using hL'_det, fun _ hW _ h1 => hsub 1 Nat.one_pos hW h1,
      fun _ hW h2 => hsub 2 Nat.two_pos hW h2,
      fun _ hW h3 => by simpa using hsub 3 (by decide) hW h3⟩
  refine (le_minNormalizedDet_iff hW_ne).mpr fun U hU hU0 => ?_
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU
  have hU_pos : 0 < finrank ℤ U := finrank_pos_of_ne_bot hU0
  have hU_le : finrank ℤ U ≤ 6 := by
    rw [← hW_rk, finrank_eq_finrank_span U, finrank_eq_finrank_span (wedge2Lattice e L')]
    exact Submodule.finrank_mono (Submodule.span_mono hU)
  suffices hdet : 1 ≤ latticeDet U from
    not_lt.mp fun hlt => not_le_of_gt (by
      simpa [normalizedDet_pow_finrank hU_pos] using
        pow_lt_pow_left₀ hlt (normalizedDet_nonneg U) hU_pos.ne') hdet
  rcases (by omega : finrank ℤ U = 1 ∨ finrank ℤ U = 2 ∨ finrank ℤ U = 3 ∨
      (4 ≤ finrank ℤ U ∧ finrank ℤ U ≤ 5) ∨ finrank ℤ U = 6) with
    h1 | h2 | h3 | ⟨h4, h5⟩ | h6
  · exact wedge4_rk1 e hA hU h1
  · simpa using wedge4_rk2 e hA hU h2
  · exact latticeDet_wedge2Lattice_four_rk3 e hL'_rk hmin hU h3
  · exact latticeDet_wedge2Lattice_four_corank_le_two e hL'_rk hmin hU h4 h5
  · exact (one_le_pow₀ hL'_det).trans
      ((latticeDet_wedge2Lattice e L') ▸ latticeDet_le_of_le_of_finrank_eq hU (h6.trans hW_rk.symm))

/-- Unconditional exterior-square slope semistability for rank `a = 4`:
`nd_min(L)^2 ≤ nd_min(∧² L)`. -/
theorem minNormalizedDet_sq_le_wedge2Lattice_four (e : OrthonormalBasis (Fin 4) ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    minNormalizedDet L ^ 2 ≤ minNormalizedDet (wedge2Lattice e L) := by
  have : DiscreteTopology (wedge2Lattice e L) := discreteTopology_wedge2Lattice e L
  have hL_rk : finrank ℤ L = 4 :=
    (ZLattice.rank ℝ L).trans ((finrank_eq_card_basis e.toBasis).trans (Fintype.card_fin 4))
  have hL0 : L ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL_rk; omega
  have hpos : 0 < minNormalizedDet L := minNormalizedDet_pos hL0
  let c : ℝ := (minNormalizedDet L)⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero hpos.ne'
  let L' : Submodule ℤ E := c • L
  have : DiscreteTopology L' := discreteTopology_smul L c
  have : IsZLattice ℝ L' := isZLattice_smul L hc0
  have hmin1 : minNormalizedDet L' = 1 := by
    rw [minNormalizedDet_smul L hc0, abs_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hunit := minNormalizedDet_sq_le_wedge2Lattice_four_unit e hmin1
  rw [show wedge2Lattice e L' = (c ^ 2) • wedge2Lattice e L from wedge2Lattice_smul e L c,
    minNormalizedDet_smul (wedge2Lattice e L) (pow_ne_zero 2 hc0),
    abs_of_nonneg (sq_nonneg c)] at hunit
  have hmul := mul_le_mul_of_nonneg_left hunit (sq_nonneg (minNormalizedDet L))
  calc minNormalizedDet L ^ 2 = minNormalizedDet L ^ 2 * 1 := (mul_one _).symm
    _ ≤ minNormalizedDet L ^ 2 * (c ^ 2 * minNormalizedDet (wedge2Lattice e L)) := hmul
    _ = minNormalizedDet (wedge2Lattice e L) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow, one_mul]

end RankFourExteriorSquare

/-! ### 3. Unified low-rank exterior-square theorem -/

section UnifiedLowRank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Unconditional exterior-square slope semistability for ranks `2 ≤ a ≤ 4`:
`nd_min(L)^2 ≤ nd_min(∧² L)` (equivalently `μ_max(∧² L) ≤ 2 μ_max(L)`, removing the
`(1 / 2) log (a (a - 1))` error term of [GaudronRemond2013] §7 Théorème 7.1 (p. 585), and answering
[Andre2011] §3.5 Question (1) (p. 638) for `∧²` over `ℤ` in ranks `2 ≤ a ≤ 4`; self-contained proof
in this module and `ExteriorSquareKlein`). -/
theorem minNormalizedDet_sq_le_wedge2Lattice {a : ℕ} (ha2 : 2 ≤ a) (ha4 : a ≤ 4)
    (e : OrthonormalBasis (Fin a) ℝ E) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    minNormalizedDet L ^ 2 ≤ minNormalizedDet (wedge2Lattice e L) := by
  rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl
  · exact (minNormalizedDet_sq_le_wedge2Lattice_two e L).left
  · exact minNormalizedDet_sq_le_wedge2Lattice_three e L
  · exact minNormalizedDet_sq_le_wedge2Lattice_four e L

/-- Preservation of slope semistability under `∧²` in ranks `2 ≤ a ≤ 4`: if `L` is semistable
(`nd_min L = nd L`), then `∧² L` is semistable with `nd_min(∧² L) = nd(∧² L) = nd(L)^2`. -/
theorem minNormalizedDet_wedge2Lattice_of_semistable {a : ℕ} (ha2 : 2 ≤ a) (ha4 : a ≤ 4)
    (e : OrthonormalBasis (Fin a) ℝ E) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hss : minNormalizedDet L = normalizedDet L) :
    minNormalizedDet (wedge2Lattice e L) = normalizedDet (wedge2Lattice e L) ∧
      normalizedDet (wedge2Lattice e L) = normalizedDet L ^ 2 := by
  have : DiscreteTopology (wedge2Lattice e L) := discreteTopology_wedge2Lattice e L
  have hW_rk : finrank ℤ (wedge2Lattice e L) = Nat.choose a 2 := finrank_wedge2Lattice e L
  have hch : 0 < Nat.choose a 2 := by
    rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl <;> decide
  have hW0 : wedge2Lattice e L ≠ ⊥ := fun h => by rw [h, finrank_bot] at hW_rk; omega
  have hnd := normalizedDet_wedge2Lattice ha2 e L
  refine ⟨le_antisymm (minNormalizedDet_le_normalizedDet le_rfl hW0) ?_, hnd⟩
  rw [hnd, ← hss]
  exact minNormalizedDet_sq_le_wedge2Lattice ha2 ha4 e L

end UnifiedLowRank

end Cslib.ForMathlib.ZLattice
