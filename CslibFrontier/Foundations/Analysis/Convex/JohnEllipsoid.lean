/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.GramLeverage
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Analysis.Convex.PolyhedralKKT
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IsotropicPosition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDefCalculus
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-dimensional Loewner–John maximum-volume ellipsoid and trace-leverage bounds

For a centrally symmetric, compact, convex body `K ⊆ ℝᵈ` with nonempty interior, Fritz John's
theorem (1948) establishes the existence and uniqueness of a maximum-volume origin-centered
ellipsoid `E(A, 0) ⊆ K`, together with the rounding inclusion `K ⊆ √d • E(A, 0)` (see
[GrotschelLovaszSchrijver1988]). We give an elementary finite-dimensional proof using compactness
in `Matrix (Fin d) (Fin d) ℝ`, a single-rank radial-stretch variation (avoiding Banach-space
machinery), and spectral AM–GM for uniqueness.

Specializing to a symmetric polytope `K_φ = {v | ∀ x, |φ x ⬝ᵥ v| ≤ 1}` defined by a spanning
finite feature map `φ : X → Fin d → ℝ`, Jacobi's determinant derivative and
`Cslib.ForMathlib.LinearMap.exists_kkt_of_forall_tight_le` yield nonnegative John weights
`w : X → ℝ` supported on
contact points (`φ x ⬝ᵥ (A *ᵥ φ x) = 1`) such that `gramMatrix φ w = A⁻¹`, `∑ x, w x = d`, and
every leverage score satisfies `leverageScore φ w x ≤ 1`. When `0 < d`, normalizing `μ = d⁻¹ • w`
yields a probability distribution with uniform leverage bound `leverageScore φ μ x ≤ d` everywhere,
matching the exact Foster / trace-leverage identity `∑ x, μ x * leverageScore φ μ x = d` and Markov
peeling bound `∑_{L ≥ t} μ ≤ d / t` (see [Forster2002], [AlonMoranYehudayoff2016]).

## Main results

* `Cslib.ForMathlib.Matrix.exists_johnEllipsoid_symm`: existence, volume maximality, and
  `√d`-rounding of the Loewner–John ellipsoid for any closed convex symmetric body `K ⊆ ℝᵈ` with
  `B(0, r) ⊆ K ⊆ B(0, R)`.
* `Cslib.ForMathlib.Matrix.johnEllipsoid_unique`: uniqueness of the maximum-volume origin-centered
  ellipsoid in `K`.
* `Cslib.ForMathlib.Matrix.exists_johnWeights_of_spanning`: John KKT decomposition
  `gramMatrix φ w = A⁻¹` with complementary slackness, `∑ x, w x = d`, and
  `leverageScore φ w x ≤ 1`.
* `Cslib.ForMathlib.Matrix.exists_johnProb_leverageScore_le`: probability measure `μ` with
  `leverageScore φ μ x ≤ d` everywhere.

The general `[Fintype ι]` weighted Gram-matrix and leverage-score API (`Matrix.gramMatrix`,
`Matrix.leverageScore`, `Matrix.sq_dotProduct_le_leverageScore_mul`,
`Matrix.sum_mul_leverageScore_eq_card`, `Matrix.sum_filter_ge_le_div_of_leverageScore`,
`Matrix.leverageScore_convexComb_le`) is defined in and publicly re-exported from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.GramLeverage`.

## References

* [N. Alon, S. Moran and A. Yehudayoff, *Sign rank versus VC dimension*][AlonMoranYehudayoff2016]
* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*][GrotschelLovaszSchrijver1988]
-/

set_option autoImplicit false

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset MeasureTheory Set
open Cslib.ForMathlib.LinearMap (exists_kkt_of_forall_tight_le)
open scoped BigOperators MatrixOrder

section LoewnerJohn

variable {d : ℕ}

/-- Linear maps `B : ℝᵈ → ℝᵈ` sending the closed Euclidean unit ball into `K`. -/
private def admissibleLinearMaps (K : Set (Fin d → ℝ)) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {M | ∀ u : Fin d → ℝ, u ⬝ᵥ u ≤ 1 → M *ᵥ u ∈ K}

private lemma isCompact_admissibleLinearMaps {K : Set (Fin d → ℝ)} (hK : IsClosed K)
    {R₀ : ℝ} (hK_bdd : ∀ x ∈ K, x ⬝ᵥ x ≤ R₀ ^ 2) :
    IsCompact (admissibleLinearMaps K) := by
  refine IsCompact.of_isClosed_subset
    (IsCompact.matrix (isCompact_Icc (a := -|R₀|) (b := |R₀|))) ?_
    fun M hM => Set.mem_matrix.mpr fun i j => ?_
  · rw [show admissibleLinearMaps K = ⋂ u : {u : Fin d → ℝ // u ⬝ᵥ u ≤ 1},
        (fun M : Matrix (Fin d) (Fin d) ℝ => M *ᵥ u.val) ⁻¹' K by
      ext M
      simp only [admissibleLinearMaps, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
        Subtype.forall]]
    exact isClosed_iInter fun _ => hK.preimage (continuous_id.matrix_mulVec continuous_const)
  · have hcol := hK_bdd _ (hM (Pi.single j 1)
      (by simp only [dotProduct_single, mul_one, Pi.single_eq_same, le_refl]))
    rw [mulVec_single_one] at hcol
    have hsq : (M i j) ^ 2 ≤ R₀ ^ 2 :=
      (single_le_sum (f := fun k => (M k j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
        (by simpa only [dotProduct, col_apply, ← sq] using hcol)
    exact Set.mem_Icc.mpr (abs_le.mp (sq_le_sq.mp (by simpa only [sq_abs] using hsq)))

private lemma exists_maxDet_admissibleLinearMap {K : Set (Fin d → ℝ)} (hK_closed : IsClosed K)
    {r R₀ : ℝ} (hr : 0 < r) (hK_ball : ∀ u : Fin d → ℝ, u ⬝ᵥ u ≤ 1 → r • u ∈ K)
    (hK_bdd : ∀ x ∈ K, x ⬝ᵥ x ≤ R₀ ^ 2) :
    ∃ B ∈ admissibleLinearMaps K,
      0 < B.det ∧ ∀ M ∈ admissibleLinearMaps K, M.det ≤ B.det := by
  have hr_mem : r • (1 : Matrix (Fin d) (Fin d) ℝ) ∈ admissibleLinearMaps K := fun u hu => by
    simpa only [smul_mulVec, one_mulVec] using hK_ball u hu
  obtain ⟨B, hB_mem, hB_max⟩ := (isCompact_admissibleLinearMaps hK_closed hK_bdd).exists_isMaxOn
    ⟨r • 1, hr_mem⟩ continuous_id.matrix_det.continuousOn
  have hdet_pos : 0 < B.det := lt_of_lt_of_le (by
    simpa only [id_eq, det_smul, det_one, mul_one, Fintype.card_fin] using pow_pos hr d)
    (hB_max hr_mem)
  exact ⟨B, hB_mem, hdet_pos, fun M hM => hB_max hM⟩

private lemma posDef_mul_transpose_of_isUnit {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsUnit B.det) : (B * Bᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosDef.mul_conjTranspose_self B (Function.LeftInverse.injective (g := (· ᵥ* B⁻¹)) fun v => by
      simp only [vecMul_vecMul, mul_nonsing_inv _ hB, vecMul_one])

private lemma mem_ellipsoid_mul_transpose_iff {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsUnit B.det) (x : Fin d → ℝ) :
    x ∈ ellipsoid (B * Bᵀ) 0 ↔ ∃ u : Fin d → ℝ, u ⬝ᵥ u ≤ 1 ∧ B *ᵥ u = x := by
  have hdot (v : Fin d → ℝ) : v ⬝ᵥ ((B * Bᵀ)⁻¹ *ᵥ v) = (B⁻¹ *ᵥ v) ⬝ᵥ (B⁻¹ *ᵥ v) := by
    rw [_root_.Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← mulVec_mulVec,
      dotProduct_transpose_mulVec, dotProduct_comm]
  refine ⟨fun hx => ⟨B⁻¹ *ᵥ x, by simpa only [mem_ellipsoid, sub_zero, hdot] using hx,
    by rw [mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩
  rw [mem_ellipsoid, sub_zero, hdot, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
  exact hu

private lemma sqrt_mem_admissible {K : Set (Fin d → ℝ)} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosDef) (hsub : ellipsoid C 0 ⊆ K) :
    CFC.sqrt C ∈ admissibleLinearMaps K := fun u hu => by
  set S := CFC.sqrt C
  have hS := IsStrictlyPositive.posDef hC.isStrictlyPositive.sqrt
  have hSS : S * Sᵀ = C := by
    rw [hS.isHermitian.isSymm.eq, CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg]
  refine hsub ?_
  rw [← hSS]
  exact (mem_ellipsoid_mul_transpose_iff hS.det_pos.ne'.isUnit _).mpr ⟨u, hu, rfl⟩

private lemma rankOneStretch_det_eq {d : ℕ} (hd : 1 ≤ d) {z : Fin d → ℝ}
    {a c : ℝ} (hR2 : z ⬝ᵥ z ≠ 0) (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ) + ((a - c) / (z ⬝ᵥ z)) • vecMulVec z z).det =
      c ^ (d - 1) * a := by
  have hfac : c • (1 : Matrix (Fin d) (Fin d) ℝ) + ((a - c) / (z ⬝ᵥ z)) • vecMulVec z z =
      c • ((1 : Matrix (Fin d) (Fin d) ℝ) + ((a - c) / ((z ⬝ᵥ z) * c)) • vecMulVec z z) := by
    ext i j
    simp only [_root_.Matrix.add_apply, _root_.Matrix.smul_apply, smul_eq_mul]
    field_simp
  rw [hfac, det_smul, det_add_smul_vecMulVec (by simp),
    Fintype.card_fin, det_one, one_mul, inv_one, one_mulVec]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_sub_one, pow_succ']
  field_simp
  ring

private lemma rankOneStretch_params {d : ℕ} (hd : 1 ≤ d) {R2 : ℝ} (hR2 : (d : ℝ) < R2) :
    let δ := (R2 - d) / (2 * d)
    let a := Real.sqrt (1 + δ)
    let c := Real.sqrt ((R2 - a ^ 2) / (R2 - 1))
    1 < R2 ∧ 0 < δ ∧ δ < R2 - 1 ∧ a ^ 2 = 1 + δ ∧ 1 < a ∧ a ^ 2 < R2 ∧
      c ^ 2 = (R2 - a ^ 2) / (R2 - 1) ∧ 0 < c := by
  intro δ a c
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hR2_gt1 : 1 < R2 := hd1.trans_lt hR2
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  have hδ_lt : δ < R2 - 1 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have ha2 : a ^ 2 = 1 + δ := Real.sq_sqrt (by positivity)
  exact ⟨hR2_gt1, hδ_pos, hδ_lt, ha2, Real.lt_sqrt_of_sq_lt (by linarith), by linarith,
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),
    Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))⟩

private lemma rankOneStretch_det_gt_one {d : ℕ} (hd : 1 ≤ d) {z : Fin d → ℝ}
    (hR2 : (d : ℝ) < z ⬝ᵥ z) :
    let R2 := z ⬝ᵥ z
    let δ := (R2 - d) / (2 * d)
    let a := Real.sqrt (1 + δ)
    let c := Real.sqrt ((R2 - a ^ 2) / (R2 - 1))
    1 < (c • (1 : Matrix (Fin d) (Fin d) ℝ) + ((a - c) / R2) • vecMulVec z z).det := by
  intro R2 δ a c
  obtain ⟨hR2_gt1, hδ_pos, hδ_lt, ha2, ha_gt1, -, hc2, hc_pos⟩ := rankOneStretch_params hd hR2
  rw [rankOneStretch_det_eq hd (by linarith : R2 ≠ 0) hc_pos.ne']
  have hsub : 0 < R2 - 1 := sub_pos.mpr hR2_gt1
  have hbern : 1 - ((d - 1 : ℕ) : ℝ) * (δ / (R2 - 1)) ≤ (1 - δ / (R2 - 1)) ^ (d - 1) := by
    have hlt1 : δ / (R2 - 1) < 1 := (div_lt_one hsub).mpr hδ_lt
    simpa only [sub_eq_add_neg, mul_neg] using
      one_add_mul_le_pow (by linarith : -2 ≤ -(δ / (R2 - 1))) (d - 1)
  have hhalf : (d : ℝ) * δ = (R2 - d) / 2 := by
    dsimp only [δ]
    have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hlin_gt : 1 < (1 - ((d - 1 : ℕ) : ℝ) * (δ / (R2 - 1))) * (1 + δ) := by
    rw [Nat.cast_sub hd, Nat.cast_one, ← sub_pos]
    have heq : (1 - ((d : ℝ) - 1) * (δ / (R2 - 1))) * (1 + δ) - 1 =
        δ * ((R2 - d) - ((d : ℝ) - 1) * δ) / (R2 - 1) := by
      field_simp
      ring
    rw [heq]
    exact div_pos (mul_pos hδ_pos (by nlinarith)) hsub
  have hfrac : (R2 - (1 + δ)) / (R2 - 1) = 1 - δ / (R2 - 1) := by
    field_simp
    ring
  have hsq_gt1 : 1 < (c ^ (d - 1) * a) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm (d - 1) 2, pow_mul, hc2, ha2, hfrac]
    exact hlin_gt.trans_le (mul_le_mul_of_nonneg_right hbern (by positivity))
  nlinarith [mul_pos (pow_pos hc_pos (d - 1)) (by linarith : 0 < a)]

private lemma rankOneStretch_norm_le_one_of_le {a c R2 s p : ℝ}
    (hR2_gt1 : 1 < R2) (ha1 : 1 < a)
    (hc2 : c ^ 2 = (R2 - a ^ 2) / (R2 - 1)) (hs0 : 0 ≤ s) (hp : p ≤ 1 - s ^ 2)
    (hcut : a * s ≤ 1 / Real.sqrt R2) :
    c ^ 2 * p + (a * s) ^ 2 ≤ 1 := by
  have hc_mul : c ^ 2 * (R2 - 1) = R2 - a ^ 2 := by rw [hc2, div_mul_cancel₀ _ (by linarith)]
  have hsr : a * s * Real.sqrt R2 ≤ 1 := (le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))).mp hcut
  have has_sq : (a * s) ^ 2 * R2 ≤ 1 := by
    have : (a * s * Real.sqrt R2) ^ 2 ≤ 1 ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ a) hs0) (Real.sqrt_nonneg R2)]
    rwa [mul_pow, Real.sq_sqrt (by linarith), one_pow] at this
  have hsR : R2 * s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg c),
    mul_nonneg (show 0 ≤ a ^ 2 - 1 by nlinarith) (sub_nonneg.mpr hsR)]

private lemma rankOneStretch_conv_quad_le {a c R2 s p : ℝ}
    (hR2_gt1 : 1 < R2)
    (hc2 : c ^ 2 = (R2 - a ^ 2) / (R2 - 1)) (hp : p ≤ 1 - s ^ 2) :
    let rZ := Real.sqrt R2
    let θ := (rZ * (a * s) - 1) / (R2 - 1)
    c ^ 2 * p + (a * s - θ * rZ) ^ 2 ≤ (1 - θ) ^ 2 := by
  intro rZ θ
  have hrZ_sq : rZ ^ 2 = R2 := Real.sq_sqrt (by linarith)
  have hc_mul : c ^ 2 * (R2 - 1) = R2 - a ^ 2 := by rw [hc2, div_mul_cancel₀ _ (by linarith)]
  have hθ_mul : θ * (R2 - 1) = rZ * (a * s) - 1 := div_mul_cancel₀ _ (by linarith)
  have hθ_ident : ((1 - θ) ^ 2 - (a * s - θ * rZ) ^ 2) * (R2 - 1) = (rZ - a * s) ^ 2 := by
    have h1 : (1 - θ) * (R2 - 1) = rZ * (rZ - a * s) := by linear_combination -hθ_mul - hrZ_sq
    have h2 : (a * s - θ * rZ) * (R2 - 1) = rZ - a * s := by
      linear_combination -rZ * hθ_mul - a * s * hrZ_sq
    apply mul_right_cancel₀ (by linarith : R2 - 1 ≠ 0)
    calc ((1 - θ) ^ 2 - (a * s - θ * rZ) ^ 2) * (R2 - 1) * (R2 - 1)
        = ((1 - θ) * (R2 - 1)) ^ 2 - ((a * s - θ * rZ) * (R2 - 1)) ^ 2 := by ring
      _ = (rZ * (rZ - a * s)) ^ 2 - (rZ - a * s) ^ 2 := by rw [h1, h2]
      _ = (rZ - a * s) ^ 2 * (R2 - 1) := by linear_combination (rZ - a * s) ^ 2 * hrZ_sq
  nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg c), sq_nonneg (rZ * s - a), hrZ_sq]

private lemma rankOneStretch_mulVec_mem_conv {d : ℕ} {z u : Fin d → ℝ}
    {a c R2 : ℝ} (hR2_eq : z ⬝ᵥ z = R2) (hR2_gt1 : 1 < R2) (ha1 : 1 < a) (haR : a ^ 2 < R2)
    (hc2 : c ^ 2 = (R2 - a ^ 2) / (R2 - 1)) (hu : u ⬝ᵥ u ≤ 1) (hzu : 0 ≤ z ⬝ᵥ u) :
    let M : Matrix (Fin d) (Fin d) ℝ :=
      c • (1 : Matrix (Fin d) (Fin d) ℝ) + ((a - c) / R2) • vecMulVec z z
    (M *ᵥ u) ⬝ᵥ (M *ᵥ u) ≤ 1 ∨
      ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ v : Fin d → ℝ,
        v ⬝ᵥ v ≤ 1 ∧ M *ᵥ u = (1 - θ) • v + θ • z := by
  intro M
  set rZ := Real.sqrt R2
  have hrZ_pos : 0 < rZ := Real.sqrt_pos.mpr (by linarith)
  have hrZ_sq : rZ ^ 2 = R2 := Real.sq_sqrt (by linarith)
  set s := (z ⬝ᵥ u) / rZ
  have hs0 : 0 ≤ s := div_nonneg hzu hrZ_pos.le
  set uPerp := u - (s / rZ) • z
  have huPerp_dot_z : uPerp ⬝ᵥ z = 0 := by
    simp only [uPerp, sub_dotProduct, smul_dotProduct, smul_eq_mul, s, dotProduct_comm z u,
      hR2_eq, ← hrZ_sq]
    field_simp
    ring
  have hpyth (α β : ℝ) : (α • uPerp + β • z) ⬝ᵥ (α • uPerp + β • z) =
      α ^ 2 * (uPerp ⬝ᵥ uPerp) + (β * rZ) ^ 2 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      huPerp_dot_z, dotProduct_comm z uPerp, hR2_eq, ← hrZ_sq]
    ring
  have huPerp_sq : uPerp ⬝ᵥ uPerp + s ^ 2 = u ⬝ᵥ u := by
    have h := hpyth 1 (s / rZ)
    rw [one_smul, one_pow, one_mul, div_mul_cancel₀ _ hrZ_pos.ne', sub_add_cancel] at h
    exact h.symm
  have hs_le1 : s ^ 2 ≤ 1 := by
    linarith [show 0 ≤ uPerp ⬝ᵥ uPerp by
      simpa only [star_trivial] using dotProduct_self_star_nonneg uPerp]
  have hMu : M *ᵥ u = c • uPerp + ((a * s) / rZ) • z := by
    simp only [M, add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      uPerp, smul_sub, smul_smul, s]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hrZ_sq]
    field_simp
    ring
  by_cases hcut : a * s ≤ 1 / rZ
  · left
    rw [hMu, hpyth, div_mul_cancel₀ _ hrZ_pos.ne']
    exact rankOneStretch_norm_le_one_of_le hR2_gt1 ha1 hc2 hs0 (by linarith) hcut
  · right
    push Not at hcut
    set θ : ℝ := (rZ * (a * s) - 1) / (R2 - 1)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith [(div_lt_iff₀ hrZ_pos).mp hcut]) (by linarith)
    have hθ1 : θ < 1 := (div_lt_one (sub_pos.mpr hR2_gt1)).mpr
      (by nlinarith [show a * s < rZ by
            nlinarith [Real.lt_sqrt_of_sq_lt haR, show s ≤ 1 by nlinarith],
        hrZ_sq])
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
    refine ⟨θ, ⟨hθ0, hθ1⟩, (1 - θ)⁻¹ • (M *ᵥ u - θ • z), ?_,
      by rw [smul_smul, mul_inv_cancel₀ h1θ_pos.ne', one_smul, sub_add_cancel]⟩
    have hdiff_le : (M *ᵥ u - θ • z) ⬝ᵥ (M *ᵥ u - θ • z) ≤ (1 - θ) ^ 2 := by
      rw [hMu, add_sub_assoc, ← sub_smul, hpyth, sub_mul, div_mul_cancel₀ _ hrZ_pos.ne']
      exact rankOneStretch_conv_quad_le hR2_gt1 hc2 (by linarith)
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    calc (1 - θ)⁻¹ * ((1 - θ)⁻¹ * ((M *ᵥ u - θ • z) ⬝ᵥ (M *ᵥ u - θ • z)))
        ≤ (1 - θ)⁻¹ * ((1 - θ)⁻¹ * (1 - θ) ^ 2) := by gcongr
      _ = 1 := by field_simp

private lemma stretch_mem_admissible {K : Set (Fin d → ℝ)}
    (hK_conv : Convex ℝ K) (hK_symm : ∀ y ∈ K, -y ∈ K)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB_mem : B ∈ admissibleLinearMaps K) (hB_unit : IsUnit B.det)
    {x : Fin d → ℝ} (hxK : x ∈ K) (hd : 1 ≤ d)
    (hgt : (d : ℝ) < (B⁻¹ *ᵥ x) ⬝ᵥ (B⁻¹ *ᵥ x)) :
    let z := B⁻¹ *ᵥ x
    let R2 := z ⬝ᵥ z
    let δ := (R2 - d) / (2 * d)
    let a := Real.sqrt (1 + δ)
    let c := Real.sqrt ((R2 - a ^ 2) / (R2 - 1))
    let M : Matrix (Fin d) (Fin d) ℝ :=
      c • (1 : Matrix (Fin d) (Fin d) ℝ) + ((a - c) / R2) • vecMulVec z z
    B * M ∈ admissibleLinearMaps K := by
  intro z R2 δ a c M u hu
  obtain ⟨hR2_gt1, -, -, -, ha1, haR, hc2, -⟩ := rankOneStretch_params hd hgt
  have hBz : B *ᵥ z = x := by
    simp only [z, mulVec_mulVec, mul_nonsing_inv _ hB_unit, one_mulVec]
  have hhalf (u' : Fin d → ℝ) (hu' : u' ⬝ᵥ u' ≤ 1) (hzu' : 0 ≤ z ⬝ᵥ u') :
      B *ᵥ (M *ᵥ u') ∈ K := by
    rcases rankOneStretch_mulVec_mem_conv rfl hR2_gt1 ha1 haR hc2 hu' hzu' with hball |
      ⟨θ, hθ, v, hv, hcomb⟩
    · exact hB_mem _ hball
    · rw [hcomb, mulVec_add, mulVec_smul, mulVec_smul, hBz]
      exact hK_conv (hB_mem v hv) hxK (sub_nonneg.mpr hθ.2.le) hθ.1 (by ring)
  rw [← mulVec_mulVec]
  by_cases hzu : 0 ≤ z ⬝ᵥ u
  · exact hhalf u hu hzu
  · have hneg := hhalf (-u) (by simpa only [neg_dotProduct, dotProduct_neg, neg_neg] using hu)
      (by rw [dotProduct_neg]; linarith)
    simpa only [mulVec_neg, neg_neg] using hK_symm _ hneg

/-- **Loewner–John maximum-volume ellipsoid theorem (symmetric body)**: for any closed, convex,
centrally symmetric set `K ⊆ ℝᵈ` containing a ball `B(0, r)` (`0 < r`) and contained in a ball
`B(0, R₀)`, there exists a positive definite matrix `A : Matrix (Fin d) (Fin d) ℝ` such that
`ellipsoid A 0 ⊆ K`, `ellipsoid A 0` has maximum Lebesgue volume among all positive definite
origin-centered ellipsoids contained in `K`, and `K ⊆ √d • ellipsoid A 0`, expressed equivalently
as `x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ d` for every `x ∈ K` [GrotschelLovaszSchrijver1988]. -/
theorem exists_johnEllipsoid_symm {K : Set (Fin d → ℝ)}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    {r R₀ : ℝ} (hr : 0 < r) (hK_ball : ∀ u : Fin d → ℝ, u ⬝ᵥ u ≤ 1 → r • u ∈ K)
    (hK_bdd : ∀ x ∈ K, x ⬝ᵥ x ≤ R₀ ^ 2) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ,
      A.PosDef ∧
      ellipsoid A 0 ⊆ K ∧
      (∀ B : Matrix (Fin d) (Fin d) ℝ, B.PosDef → ellipsoid B 0 ⊆ K →
        volume (ellipsoid B 0) ≤ volume (ellipsoid A 0) ∧ B.det ≤ A.det) ∧
      (∀ x ∈ K, x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ d) := by
  obtain ⟨B, hB_mem, hB_det, hB_max⟩ :=
    exists_maxDet_admissibleLinearMap hK_closed hr hK_ball hK_bdd
  have hB_unit : IsUnit B.det := hB_det.ne'.isUnit
  set A : Matrix (Fin d) (Fin d) ℝ := B * Bᵀ
  have hA_pd : A.PosDef := posDef_mul_transpose_of_isUnit hB_unit
  have hA_sub : ellipsoid A 0 ⊆ K := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := (mem_ellipsoid_mul_transpose_iff hB_unit x).mp hx
    exact hB_mem u hu
  have hA_det : A.det = B.det ^ 2 := by simp only [A, det_mul, det_transpose, sq]
  refine ⟨A, hA_pd, hA_sub, ?_, ?_⟩
  · intro C hC_pd hC_sub
    set S := CFC.sqrt C
    have hS_pd : S.PosDef := IsStrictlyPositive.posDef hC_pd.isStrictlyPositive.sqrt
    have hS_det_le : S.det ≤ B.det := hB_max S (sqrt_mem_admissible hC_pd hC_sub)
    have hS_det_sq : C.det = S.det ^ 2 := by
      rw [sq, ← det_mul, CFC.sqrt_mul_sqrt_self C hC_pd.posSemidef.nonneg]
    have hC_det_le : C.det ≤ A.det := by nlinarith [hS_pd.det_pos, hB_det]
    refine ⟨?_, hC_det_le⟩
    rw [volume_ellipsoid hC_pd, volume_ellipsoid hA_pd]
    gcongr
  · intro x hx
    have hdot_eq : x ⬝ᵥ (A⁻¹ *ᵥ x) = (B⁻¹ *ᵥ x) ⬝ᵥ (B⁻¹ *ᵥ x) := by
      rw [_root_.Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← mulVec_mulVec,
        dotProduct_transpose_mulVec, dotProduct_comm]
    rw [hdot_eq]
    by_contra! hgt
    have hd : 1 ≤ d := by
      by_contra! hd0
      obtain rfl : d = 0 := by omega
      simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero] at hgt
      exact lt_irrefl 0 hgt
    have hBM_mem := stretch_mem_admissible hK_conv hK_symm hB_mem hB_unit hx hd hgt
    have hM_gt := rankOneStretch_det_gt_one hd hgt
    exact (det_mul B _ ▸ lt_mul_of_one_lt_right hB_det hM_gt).not_ge (hB_max _ hBM_mem)

/-- Uniqueness of the maximum-volume origin-centered ellipsoid in a convex body `K`: any two
positive definite matrices `A₁, A₂` whose ellipsoids lie in `K` and achieve equal maximal
determinant must coincide (`A₁ = A₂`). -/
theorem johnEllipsoid_unique {K : Set (Fin d → ℝ)} (hK_conv : Convex ℝ K)
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℝ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (hsub₁ : ellipsoid A₁ 0 ⊆ K) (hsub₂ : ellipsoid A₂ 0 ⊆ K)
    (hmax : ∀ B : Matrix (Fin d) (Fin d) ℝ, B.PosDef → ellipsoid B 0 ⊆ K →
      B.det ≤ A₁.det)
    (heq : A₂.det = A₁.det) : A₁ = A₂ := by
  set B₁ := CFC.sqrt A₁
  set B₂ := CFC.sqrt A₂
  have hB₁_pd : B₁.PosDef := IsStrictlyPositive.posDef hA₁.isStrictlyPositive.sqrt
  have hB₂_pd : B₂.PosDef := IsStrictlyPositive.posDef hA₂.isStrictlyPositive.sqrt
  have hB₁_sq : B₁ * B₁ = A₁ := CFC.sqrt_mul_sqrt_self A₁ hA₁.posSemidef.nonneg
  have hB₂_sq : B₂ * B₂ = A₂ := CFC.sqrt_mul_sqrt_self A₂ hA₂.posSemidef.nonneg
  have hB_det_eq : B₁.det = B₂.det := by
    have h1 : B₁.det ^ 2 = A₁.det := by rw [sq, ← det_mul, hB₁_sq]
    have h2 : B₂.det ^ 2 = A₂.det := by rw [sq, ← det_mul, hB₂_sq]
    nlinarith [hB₁_pd.det_pos, hB₂_pd.det_pos]
  set M : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • B₁ + (1 / 2 : ℝ) • B₂
  have hM_pd : M.PosDef := hB₁_pd.convex_combo hB₂_pd (by norm_num) (by norm_num) (by norm_num)
  have hM_sub : ellipsoid (M * M) 0 ⊆ K := fun x hx => by
    have hM_symm : M * Mᵀ = M * M := by rw [hM_pd.isHermitian.isSymm.eq]
    rw [← hM_symm] at hx
    obtain ⟨u, hu, rfl⟩ := (mem_ellipsoid_mul_transpose_iff hM_pd.det_pos.ne'.isUnit x).mp hx
    simpa only [M, add_mulVec, smul_mulVec] using
      hK_conv (sqrt_mem_admissible hA₁ hsub₁ u hu) (sqrt_mem_admissible hA₂ hsub₂ u hu)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hM_det_le : M.det ≤ B₁.det := by
    have hMM_le := hmax (M * M) (by
      simpa only [hM_pd.isHermitian.isSymm.eq] using
        posDef_mul_transpose_of_isUnit hM_pd.det_pos.ne'.isUnit) hM_sub
    rw [det_mul, ← hB₁_sq, det_mul, ← sq, ← sq] at hMM_le
    nlinarith [hM_pd.det_pos, hB₁_pd.det_pos]
  have hlog_eq : (1 / 2 : ℝ) * Real.log B₁.det + (1 / 2 : ℝ) * Real.log B₂.det =
      Real.log M.det := by
    have hconc := hB₁_pd.log_det_concave hB₂_pd (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hle := Real.log_le_log hM_pd.det_pos hM_det_le
    rw [← hB_det_eq] at hconc ⊢
    linarith
  have hB_eq : B₁ = B₂ := hB₁_pd.log_det_strictConcave hB₂_pd (by norm_num) (by norm_num)
    (by norm_num) hlog_eq
  rw [← hB₁_sq, ← hB₂_sq, hB_eq]

end LoewnerJohn

section JohnWeights

private lemma mem_ellipsoid_polytope_iff {X : Type*} {d : ℕ}
    (φ : X → Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ellipsoid A 0 ⊆ {v | ∀ x : X, |φ x ⬝ᵥ v| ≤ 1} ↔ ∀ x : X, φ x ⬝ᵥ (A *ᵥ φ x) ≤ 1 := by
  have hunit : IsUnit A.det := hA.det_pos.ne'.isUnit
  constructor
  · intro hsub x
    set s := φ x ⬝ᵥ (A *ᵥ φ x)
    have hs_nn : 0 ≤ s := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg _
    rcases hs_nn.eq_or_lt with hs0 | hs_pos
    · linarith
    · set v := (Real.sqrt s)⁻¹ • (A *ᵥ φ x)
      have hv_ell : v ∈ ellipsoid A 0 := by
        rw [mem_ellipsoid, sub_zero]
        simp only [v, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm (A *ᵥ φ x) (φ x)]
        rw [show (Real.sqrt s)⁻¹ * ((Real.sqrt s)⁻¹ * s) = 1 by
          rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']]
      have hv_mem := hsub hv_ell x
      have hdot : φ x ⬝ᵥ v = Real.sqrt s := by
        simp only [v, dotProduct_smul, smul_eq_mul]
        change (Real.sqrt s)⁻¹ * s = Real.sqrt s
        rw [show (Real.sqrt s)⁻¹ * s = (Real.sqrt s)⁻¹ * (Real.sqrt s * Real.sqrt s) by
          rw [Real.mul_self_sqrt hs_pos.le], ← mul_assoc,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr hs_pos).ne', one_mul]
      rw [hdot, abs_of_pos (Real.sqrt_pos.mpr hs_pos)] at hv_mem
      nlinarith [Real.sq_sqrt hs_pos.le, Real.sqrt_nonneg s]
  · intro hle v hv x
    rw [mem_ellipsoid, sub_zero] at hv
    have hcs := hA.inv.star_dotProduct_mulVec_mul_le (A *ᵥ φ x) v
    have h1 : (A *ᵥ φ x) ⬝ᵥ (A⁻¹ *ᵥ v) = φ x ⬝ᵥ v := by
      rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hA.isHermitian.isSymm.eq, mulVec_mulVec,
        mul_nonsing_inv _ hunit, one_mulVec]
    have h2 : (A *ᵥ φ x) ⬝ᵥ (A⁻¹ *ᵥ (A *ᵥ φ x)) = φ x ⬝ᵥ (A *ᵥ φ x) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec, dotProduct_comm]
    simp only [star_trivial, h1, h2] at hcs
    have hv_nn : 0 ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
      simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg v
    exact abs_le.mpr ⟨by nlinarith [hle x], by nlinarith [hle x]⟩

private lemma johnPolytope_exists_ellipsoid {X : Type*} [Finite X] {d : ℕ}
    (φ : X → Fin d → ℝ) (hspan : ∀ v : Fin d → ℝ, (∀ x, φ x ⬝ᵥ v = 0) → v = 0) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ,
      A.PosDef ∧
      (∀ x, φ x ⬝ᵥ (A *ᵥ φ x) ≤ 1) ∧
      (∀ B : Matrix (Fin d) (Fin d) ℝ, B.PosDef →
        (∀ x, φ x ⬝ᵥ (B *ᵥ φ x) ≤ 1) → B.det ≤ A.det) := by
  have := Fintype.ofFinite X
  let K : Set (Fin d → ℝ) := {v | ∀ x : X, |φ x ⬝ᵥ v| ≤ 1}
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ x : X, {v : Fin d → ℝ | |φ x ⬝ᵥ v| ≤ 1} by
      ext v
      simp only [K, Set.mem_ofPred_eq, Set.mem_iInter]]
    exact isClosed_iInter fun x =>
      isClosed_le (continuous_const.dotProduct continuous_id).abs continuous_const
  have hK_conv : Convex ℝ K := fun v₁ hv₁ v₂ hv₂ a b ha hb hab x => by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have htri := abs_add_le (a * (φ x ⬝ᵥ v₁)) (b * (φ x ⬝ᵥ v₂))
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    nlinarith [hv₁ x, hv₂ x]
  have hK_symm : ∀ v ∈ K, -v ∈ K := fun v hv x => by
    simpa only [dotProduct_neg, abs_neg] using hv x
  set r := (1 + ∑ x : X, Real.sqrt (φ x ⬝ᵥ φ x))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  have hK_ball : ∀ u : Fin d → ℝ, u ⬝ᵥ u ≤ 1 → r • u ∈ K := fun u hu x => by
    have hnn : 0 ≤ φ x ⬝ᵥ φ x := by
      simpa only [star_trivial] using dotProduct_self_star_nonneg (φ x)
    have hcs : (φ x ⬝ᵥ u) ^ 2 ≤ (φ x ⬝ᵥ φ x) * (u ⬝ᵥ u) := by
      simpa only [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (φ x) u
    have hnorm : |φ x ⬝ᵥ u| ≤ Real.sqrt (φ x ⬝ᵥ φ x) := by
      nlinarith [sq_abs (φ x ⬝ᵥ u), Real.sq_sqrt hnn, abs_nonneg (φ x ⬝ᵥ u),
        Real.sqrt_nonneg (φ x ⬝ᵥ φ x), mul_le_of_le_one_right hnn hu]
    have hsum : Real.sqrt (φ x ⬝ᵥ φ x) ≤ 1 + ∑ y : X, Real.sqrt (φ y ⬝ᵥ φ y) :=
      le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (fun y _ => Real.sqrt_nonneg (φ y ⬝ᵥ φ y)) (Finset.mem_univ x))
    rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hr_pos]
    exact (mul_le_mul_of_nonneg_left (hnorm.trans hsum) hr_pos.le).trans_eq
      (inv_mul_cancel₀ (by positivity))
  obtain ⟨m, hm_pos, hm_lb⟩ :
      ∃ m > 0, ∀ v : Fin d → ℝ, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (gramMatrix φ (fun _ => 1) *ᵥ v) := by
    simpa only [RCLike.re_to_real, star_trivial] using
      (gramMatrix_posDef_of_spanning φ (fun _ => one_pos)
        hspan).exists_pos_mul_re_dotProduct_self_le
  set R₀ := Real.sqrt ((Fintype.card X : ℝ) / m)
  have hK_bdd : ∀ v ∈ K, v ⬝ᵥ v ≤ R₀ ^ 2 := fun v hv => by
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ hm_pos, mul_comm]
    refine (hm_lb v).trans ?_
    rw [dotProduct_gramMatrix_mulVec]
    refine (sum_le_sum (g := fun _ : X => (1 : ℝ)) fun x _ => ?_).trans_eq
      (by simp only [sum_const, card_univ, nsmul_eq_mul, mul_one])
    nlinarith [abs_le.mp (hv x)]
  obtain ⟨A, hA_pd, hA_sub, hA_max, _⟩ :=
    exists_johnEllipsoid_symm hK_closed hK_conv hK_symm hr_pos hK_ball hK_bdd
  exact ⟨A, hA_pd, (mem_ellipsoid_polytope_iff φ hA_pd).mp hA_sub, fun B hB_pd hB_poly =>
    (hA_max B hB_pd ((mem_ellipsoid_polytope_iff φ hB_pd).mpr hB_poly)).2⟩

private noncomputable def symmQuadMap {X : Type*} {d : ℕ} (φ : X → Fin d → ℝ) :
    (Fin d × Fin d → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun M x := φ x ⬝ᵥ (((1 / 2 : ℝ) • (of (Function.curry M) +
    (of (Function.curry M))ᵀ)) *ᵥ φ x)
  map_add' M₁ M₂ := by
    ext x
    have h1 : of (Function.curry (M₁ + M₂)) =
        of (Function.curry M₁) + of (Function.curry M₂) := rfl
    rw [h1, transpose_add]
    simp only [Pi.add_apply, add_add_add_comm, smul_add, add_mulVec, dotProduct_add]
  map_smul' c M := by
    ext x
    have h1 : of (Function.curry (c • M)) = c • of (Function.curry M) := rfl
    rw [h1, transpose_smul, ← smul_add, smul_smul, mul_comm (1 / 2 : ℝ) c, ← smul_smul]
    simp only [Pi.smul_apply, RingHom.id_apply, smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma symmQuadMap_single {X : Type*} {d : ℕ} (φ : X → Fin d → ℝ)
    (i j : Fin d) (x : X) :
    symmQuadMap φ (fun p => if p = (i, j) then 1 else 0) x = φ x i * φ x j := by
  have hME : of (Function.curry (fun p : Fin d × Fin d =>
      if p = (i, j) then (1 : ℝ) else 0)) = single i j 1 := by
    ext a b
    simp only [of_apply, Function.curry_apply, single_apply, Prod.ext_iff, eq_comm]
  have hsingle (a b : Fin d) : φ x ⬝ᵥ (single a b (1 : ℝ) *ᵥ φ x) = φ x a * φ x b := by
    simp only [dotProduct, mulVec, single_apply, ite_and, ite_mul, zero_mul, one_mul,
      sum_ite_irrel, sum_const_zero, mul_ite, mul_zero, sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [symmQuadMap, LinearMap.coe_mk, AddHom.coe_mk, hME, transpose_single, smul_mulVec,
    dotProduct_smul, smul_eq_mul, add_mulVec, dotProduct_add, hsingle]
  ring

private lemma symmQuadMap_of_posDef {X : Type*} {d : ℕ} (φ : X → Fin d → ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA_pd : A.PosDef) (x : X) :
    symmQuadMap φ (fun p => A p.1 p.2) x = φ x ⬝ᵥ (A *ᵥ φ x) := by
  have hAsymm : of (Function.curry (fun p : Fin d × Fin d => A p.1 p.2)) = A := rfl
  have hH : (1 / 2 : ℝ) • (A + Aᵀ) = A := by
    rw [hA_pd.isHermitian.isSymm.eq, ← two_smul ℝ A, smul_smul]
    norm_num
  simp only [symmQuadMap, LinearMap.coe_mk, AddHom.coe_mk, hAsymm, hH]

private lemma johnPolytope_kkt_gradient {X : Type*} [Finite X] {d : ℕ}
    (φ : X → Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ} (hA_pd : A.PosDef)
    (hA_poly : ∀ x, φ x ⬝ᵥ (A *ᵥ φ x) ≤ 1)
    (hA_max : ∀ B : Matrix (Fin d) (Fin d) ℝ, B.PosDef →
      (∀ x, φ x ⬝ᵥ (B *ᵥ φ x) ≤ 1) → B.det ≤ A.det) :
    ∀ dir : Fin d × Fin d → ℝ,
      (∀ x, symmQuadMap φ (fun p => A p.1 p.2) x = 1 → symmQuadMap φ dir x ≤ 0) →
      (fun p => A⁻¹ p.2 p.1) ⬝ᵥ dir ≤ 0 := by
  intro dir hdir
  set M : Matrix (Fin d) (Fin d) ℝ := of (Function.curry dir)
  set H : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (M + Mᵀ)
  have hH_symm : Hᵀ = H := by
    simp only [H, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hH_tight : ∀ x, φ x ⬝ᵥ (A *ᵥ φ x) = 1 → φ x ⬝ᵥ (H *ᵥ φ x) ≤ 0 := fun x hx =>
    hdir x (by rwa [symmQuadMap_of_posDef φ hA_pd])
  have hev_pd : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0), (A + t • H).PosDef :=
    nhdsWithin_le_nhds (hA_pd.eventually_posDef_add_smul hH_symm)
  have hev_poly : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0),
      ∀ x : X, φ x ⬝ᵥ ((A + t • H) *ᵥ φ x) ≤ 1 :=
    Filter.eventually_all.mpr fun x => by
      simpa only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] using
        eventually_add_mul_le_nhdsGE (hA_poly x) (hH_tight x)
  have hev_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0), (A + t • H).det ≤ (A + (0 : ℝ) • H).det :=
    (hev_pd.and hev_poly).mono fun t ⟨ht_pd, ht_poly⟩ => by
      simpa only [zero_smul, add_zero] using hA_max (A + t • H) ht_pd ht_poly
  have hnonpos := hasDerivWithinAt_nonpos_of_eventually_le
    ((hasDerivAt_det_add_smul hA_pd.det_pos.ne'.isUnit H).hasDerivWithinAt (s := Set.Ici 0)) hev_le
  have htr_T : (A⁻¹ * Mᵀ).trace = (A⁻¹ * M).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, hA_pd.inv.isHermitian.isSymm.eq,
      trace_mul_comm]
  have htr_eq : (A⁻¹ * H).trace = (fun p : Fin d × Fin d => A⁻¹ p.2 p.1) ⬝ᵥ dir := by
    rw [show H = (1 / 2 : ℝ) • (M + Mᵀ) from rfl, _root_.Matrix.mul_smul, trace_smul,
      smul_eq_mul, _root_.Matrix.mul_add, trace_add, htr_T, ← two_mul, ← mul_assoc,
      one_div_mul_cancel two_ne_zero, one_mul]
    simp only [trace, _root_.Matrix.diag, _root_.Matrix.mul_apply, M, of_apply,
      Function.curry_apply, dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [htr_eq] at hnonpos
  exact nonpos_of_mul_nonpos_right hnonpos hA_pd.det_pos

/-- **John ellipsoid KKT weights & trace-leverage duality**: for any spanning finite feature family
`φ : X → Fin d → ℝ`, there exist a positive definite shape `A : Matrix (Fin d) (Fin d) ℝ` of
maximum-volume ellipsoid inside `{v | ∀ x, |φ x ⬝ᵥ v| ≤ 1}` and nonnegative contact weights
`w : X → ℝ` satisfying complementary slackness `w x * (φ x ⬝ᵥ (A *ᵥ φ x) - 1) = 0`, the exact
John decomposition `gramMatrix φ w = A⁻¹`, total mass `∑ x, w x = d`, and universal leverage
bound `leverageScore φ w x ≤ 1`. -/
theorem exists_johnWeights_of_spanning {X : Type*} [Fintype X] {d : ℕ}
    (φ : X → Fin d → ℝ) (hspan : ∀ v : Fin d → ℝ, (∀ x, φ x ⬝ᵥ v = 0) → v = 0) :
    ∃ (A : Matrix (Fin d) (Fin d) ℝ) (w : X → ℝ),
      A.PosDef ∧
      (∀ x, φ x ⬝ᵥ (A *ᵥ φ x) ≤ 1) ∧
      (∀ x, 0 ≤ w x) ∧
      (∀ x, w x * (φ x ⬝ᵥ (A *ᵥ φ x) - 1) = 0) ∧
      gramMatrix φ w = A⁻¹ ∧
      (∑ x, w x = (d : ℝ)) ∧
      (gramMatrix φ w).PosDef ∧
      (∀ x, leverageScore φ w x ≤ 1) := by
  classical
  obtain ⟨A, hA_pd, hA_poly, hA_max⟩ := johnPolytope_exists_ellipsoid φ hspan
  obtain ⟨w, hw0, hw_cs, hw_eq⟩ :=
    exists_kkt_of_forall_tight_le (symmQuadMap φ) (johnPolytope_kkt_gradient φ hA_pd hA_poly hA_max)
  have hw_cs' : ∀ x, w x * (φ x ⬝ᵥ (A *ᵥ φ x) - 1) = 0 := fun x => by
    simpa only [symmQuadMap_of_posDef φ hA_pd] using hw_cs x
  have hgram_eq : gramMatrix φ w = A⁻¹ := by
    ext i j
    have hE := hw_eq (fun p => if p = (i, j) then 1 else 0)
    simp only [dotProduct, symmQuadMap_single, mul_ite, mul_one, mul_zero, sum_ite_eq',
      Finset.mem_univ, ite_true] at hE
    simpa only [gramMatrix_apply, mul_assoc, ← transpose_apply A⁻¹ i j,
      hA_pd.inv.isHermitian.isSymm.eq] using hE
  have hG_pd : (gramMatrix φ w).PosDef := hgram_eq ▸ hA_pd.inv
  have hinv_back : (gramMatrix φ w)⁻¹ = A := by
    rw [hgram_eq, nonsing_inv_nonsing_inv A hA_pd.det_pos.ne'.isUnit]
  have hsum_w : ∑ x : X, w x = (d : ℝ) := by
    have htr := sum_mul_leverageScore_eq_card hG_pd.det_pos.ne'.isUnit
    rw [Fintype.card_fin] at htr
    refine (Finset.sum_congr rfl fun x _ => ?_).symm.trans htr
    simp only [leverageScore, hinv_back]
    linarith [hw_cs' x]
  exact ⟨A, w, hA_pd, hA_poly, hw0, hw_cs', hgram_eq, hsum_w, hG_pd,
    fun x => by simpa only [leverageScore, hinv_back] using hA_poly x⟩

/-- **John probability measure with uniform leverage bound `≤ d`**: normalizing `μ = d⁻¹ • w` gives
a probability distribution (`0 ≤ μ`, `∑ x, μ x = 1`) with `(gramMatrix φ μ).PosDef`,
`leverageScore φ μ x ≤ d` for every `x : X`, and `∑ x, μ x * leverageScore φ μ x = d`. -/
theorem exists_johnProb_leverageScore_le {X : Type*} [Fintype X] {d : ℕ} (hd : 0 < d)
    (φ : X → Fin d → ℝ) (hspan : ∀ v : Fin d → ℝ, (∀ x, φ x ⬝ᵥ v = 0) → v = 0) :
    ∃ μ : X → ℝ,
      (∀ x, 0 ≤ μ x) ∧
      (∑ x, μ x = 1) ∧
      (gramMatrix φ μ).PosDef ∧
      (∀ x, leverageScore φ μ x ≤ (d : ℝ)) ∧
      (∑ x, μ x * leverageScore φ μ x = (d : ℝ)) := by
  obtain ⟨_, w, -, -, hw0, -, -, hw_sum, hw_pd, hlev_w⟩ :=
    exists_johnWeights_of_spanning φ hspan
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set μ : X → ℝ := fun x => (d : ℝ)⁻¹ * w x
  have hgram_eq : gramMatrix φ μ = (d : ℝ)⁻¹ • gramMatrix φ w := gramMatrix_smul φ (d : ℝ)⁻¹ w
  have hμ_pd : (gramMatrix φ μ).PosDef := hgram_eq ▸ hw_pd.smul (inv_pos.mpr hd_pos)
  have hμ_inv : (gramMatrix φ μ)⁻¹ = (d : ℝ) • (gramMatrix φ w)⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [hgram_eq, smul_mul_smul_comm, mul_inv_cancel₀ hd_pos.ne', one_smul,
      nonsing_inv_mul _ hw_pd.det_pos.ne'.isUnit]
  refine ⟨μ, fun x => mul_nonneg (inv_nonneg.mpr hd_pos.le) (hw0 x),
    by simp only [μ, ← Finset.mul_sum, hw_sum, inv_mul_cancel₀ hd_pos.ne'], hμ_pd, fun x => ?_,
    by simpa only [Fintype.card_fin] using sum_mul_leverageScore_eq_card hμ_pd.det_pos.ne'.isUnit⟩
  simpa only [leverageScore, hμ_inv, smul_mulVec, dotProduct_smul, smul_eq_mul] using
    mul_le_of_le_one_right hd_pos.le (hlev_w x)

end JohnWeights

end Cslib.ForMathlib.Matrix
