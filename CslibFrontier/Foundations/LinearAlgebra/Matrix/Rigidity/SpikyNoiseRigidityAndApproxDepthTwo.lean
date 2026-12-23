/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.Combinatorics.KovariSosTuran
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Hadamard
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.TotallyRegular
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Families
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spiky-Noise Matrix Rigidity and Approximate Depth-Two Linear Circuit Lower Bounds

This module formalizes `(r, s, θ)` approximate ("spiky-noise") matrix rigidity over `ℝ` and `ℂ`
(`[RCLike K]`), where a low-rank matrix `L` of rank at most `r` may approximate `A` within entrywise
tolerance `θ ≥ 0` everywhere outside at most `s` arbitrary ("spiky") outlier entries, and derives
unbounded-weight approximate depth-`2` linear circuit wire lower bounds.

## Main definitions

* `Cslib.ForMathlib.Matrix.spikyApproxErrorCount A L θ`: number of entries `(i, j)` with
  `θ < ‖A i j - L i j‖`.
* `Cslib.ForMathlib.Matrix.spikyApproxRigidity A r θ`: minimum `spikyApproxErrorCount A L θ` over
  `L.rank ≤ r`.
* `Cslib.ForMathlib.Matrix.cauchyAddOne K N`: the `N × N` Hilbert–Cauchy matrix
  `(i, j) ↦ 1 / (i + j + 1)`.
* `Cslib.ForMathlib.Matrix.cauchyNoiseMargin N r`: explicit singular-perturbation tolerance margin
  for `(r + 1) × (r + 1)` submatrices of the `N × N` Hilbert–Cauchy matrix
  `Cslib.ForMathlib.Matrix.cauchyAddOne K N`.

## Main results

* `Cslib.ForMathlib.Matrix.spikyApproxRigidity_le`,
  `Cslib.ForMathlib.Matrix.exists_spikyApproxRigidity_eq`: upper-bound and `sInf`-attainment
  interface for `Cslib.ForMathlib.Matrix.spikyApproxRigidity`.
* `Cslib.ForMathlib.Matrix.unitaryFlat_spikeFree_rect_bound`: orthogonal-projection energy bound
  `|U| |W| (1 - θ²) ≤ r N` on any `θ`-clean rectangle `U × W` of a flat scaled-unitary matrix.
* `Cslib.ForMathlib.Matrix.unitaryFlat_spikyApproxRigidity_ge`: row-averaging `(r, s, θ)`-rigidity
  lower bound `N² (1 - θ²) / (4 (r + 1 - θ²))` and exact `r = 0` value `N²`.
* `Cslib.ForMathlib.Matrix.unitaryFlat_spikyApproxRigidity_kovariSosTuran`: Kővári–Sós–Turán
  polynomial trade-off between `spikyApproxRigidity H r θ` and target rank `r`.
* `Cslib.ForMathlib.Matrix.cauchyAddOne_spikyApproxRigidity_ge`: perturbed Cauchy determinant +
  Hadamard inequality lower bounds `(N - r) (N / (r + 1))` and `(N² / (8 r)) log₂ (N / r)` on
  `Cslib.ForMathlib.Matrix.cauchyAddOne K N` below `cauchyNoiseMargin N r`.
* `Cslib.ForMathlib.Matrix.approx_depthTwo_factor_wires_ge_of_spikyApproxRigidity`,
  `Cslib.ForMathlib.Matrix.approx_depthTwo_skip_wires_ge_of_spikyApproxRigidity`,
  `Cslib.ForMathlib.Matrix.unitaryFlat_approx_depthTwo_wires_ge`: Abel-summation lower bounds on
  `diffCount` wire size for unbounded-weight `θ`-approximate depth-`2` factorizations `A * B` and
  `A * B + S`, giving `(1 / 2) √(1 - θ²) N log ⌊(1 - θ²) N / (8 max 1 (log N))⌋₊` on flat unitary
  matrices.

## References

* [A. A. Razborov, *On Rigid Matrices*][Razborov1989Rigid]
* P. Pudlák and Z. Vavřín, *Computation of rigidity of order n²/r for one simple matrix*,
  Comment. Math. Univ. Carolin. 32(2):213–218 (1991); see also
  [P. Pudlák, *Communication in Bounded Depth Circuits*][Pudlak1994]
* B. S. Kashin and A. A. Razborov, *Improved lower bounds on the rigidity of Hadamard matrices*
  (1998)
* N. Alon, R. Panigrahy, and S. Yekhanin, *Deterministic approximation algorithms for the nearest
  codeword problem* (2009)
* H. Wunderlich, *On a theorem of Razborov* (2012)
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009]
* [R. de Wolf, *Lower Bounds on Matrix Rigidity via a Quantum Argument*][deWolf2006]
* [J. Friedman, *A note on matrix rigidity*][Friedman1993];
  [M. A. Shokrollahi, D. A. Spielman, and V. Stemann, *A remark on matrix
  rigidity*][ShokrollahiSpielmanStemann1997];
  [B. Bollobás, *Modern Graph Theory*][Bollobas1998];
  [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977];
  transitive rank infrastructure from `CslibFrontier/Foundations/LinearAlgebra/Matrix/Rank.lean`
  ([Schlesinger2026Algebraic], unrefereed formalization archive).
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Cslib.ForMathlib.Matrix

open scoped Classical in
/-- Number of outlier ("spike") entries `(i, j)` where `L` fails to approximate `A` within `θ`. -/
@[expose] noncomputable def spikyApproxErrorCount {K m n : Type*} [RCLike K]
    [Fintype m] [Fintype n] (A L : Matrix m n K) (θ : ℝ) : ℕ :=
  #(univ.filter fun p : m × n => θ < ‖A p.1 p.2 - L p.1 p.2‖)

/-- Approximate `(r, θ)`-rigidity: the minimum number of outlier entries with error strictly above
`θ` over all matrices `L` of rank at most `r`. -/
@[expose] noncomputable def spikyApproxRigidity {K m n : Type*} [RCLike K]
    [Fintype m] [Fintype n] (A : Matrix m n K) (r : ℕ) (θ : ℝ) : ℕ :=
  sInf {s : ℕ | ∃ L : Matrix m n K, L.rank ≤ r ∧ spikyApproxErrorCount A L θ ≤ s}

/-- The `N × N` Hilbert–Cauchy matrix `(i, j) ↦ 1 / ((i : K) + (j : K) + 1)`. -/
@[expose] def cauchyAddOne (K : Type*) [Field K] (N : ℕ) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j => 1 / ((i.val : K) + (j.val : K) + 1)

/-- Entrywise formula for `Cslib.ForMathlib.Matrix.cauchyAddOne`. -/
@[simp] theorem cauchyAddOne_apply {K : Type*} [Field K] {N : ℕ} (i j : Fin N) :
    cauchyAddOne K N i j = 1 / ((i.val : K) + (j.val : K) + 1) :=
  rfl

/-- Explicit singular-perturbation entrywise tolerance margin below which every `(r + 1) × (r + 1)`
submatrix of `cauchyAddOne K N` stays nonsingular. -/
@[expose] noncomputable def cauchyNoiseMargin (N r : ℕ) : ℝ :=
  ((∏ k ∈ range r, ((k + 1).factorial : ℝ)) ^ 2) /
    (((r + 1 : ℕ) : ℝ) ^ (r + 1) * ((2 * N : ℕ) : ℝ) ^ ((r + 1) ^ 2))

/-! ### Section 1: Attainment, orthogonal projection, and unitary-flat `(r, s, θ)`-rigidity -/

/-- Any matrix `L` of rank at most `r` upper-bounds `spikyApproxRigidity A r θ` by
`spikyApproxErrorCount A L θ`. -/
theorem spikyApproxRigidity_le {K m n : Type*} [RCLike K] [Fintype m] [Fintype n]
    {A L : Matrix m n K} {r : ℕ} {θ : ℝ} (hL : L.rank ≤ r) :
    spikyApproxRigidity A r θ ≤ spikyApproxErrorCount A L θ :=
  Nat.sInf_le ⟨L, hL, le_rfl⟩

/-- Attainment of `spikyApproxRigidity A r θ` by a matrix `L` of rank at most `r`. -/
theorem exists_spikyApproxRigidity_eq {K m n : Type*} [RCLike K]
    [Fintype m] [Fintype n] (A : Matrix m n K) (r : ℕ) (θ : ℝ) :
    ∃ L : Matrix m n K, L.rank ≤ r ∧ spikyApproxErrorCount A L θ = spikyApproxRigidity A r θ := by
  obtain ⟨L, hL, hle⟩ := Nat.sInf_mem
    (s := {s : ℕ | ∃ L : Matrix m n K, L.rank ≤ r ∧ spikyApproxErrorCount A L θ ≤ s})
    ⟨spikyApproxErrorCount A 0 θ, 0, by simp only [rank_zero, zero_le], le_rfl⟩
  exact ⟨L, hL, le_antisymm hle (spikyApproxRigidity_le hL)⟩

private theorem spikyApproxErrorCount_eq_sum_rows {K m n : Type*} [RCLike K]
    [Fintype m] [Fintype n] (A L : Matrix m n K) (θ : ℝ) :
    spikyApproxErrorCount A L θ =
      open scoped Classical in ∑ i : m, #(univ.filter fun j : n => θ < ‖A i j - L i j‖) := by
  classical
  simpa only [spikyApproxErrorCount, card_filter] using
    Fintype.sum_prod_type (fun p : m × n => if θ < ‖A p.1 p.2 - L p.1 p.2‖ then 1 else 0)

/-- Fin-indexed lightest-subset averaging lemma; parallels private `exists_card_eq_and_mul_sum_le`
in `CslibFrontier/Foundations/LinearAlgebra/Matrix/Rigidity/Hadamard.lean` (unexported). -/
private theorem exists_fin_subset_card_and_mul_sum_le {N a : ℕ} (c : Fin N → ℕ) (ha : a ≤ N) :
    ∃ U : Finset (Fin N), U.card = a ∧ N * ∑ i ∈ U, c i ≤ a * ∑ i : Fin N, c i := by
  let σ : Equiv.Perm (Fin N) := Tuple.sort c
  let S : Finset (Fin N) := univ.filter fun k : Fin N => k.val < a
  have hS : S.card = a := Fin.card_filter_val_lt.trans (min_eq_right ha)
  have hcross : Sᶜ.card * ∑ x ∈ S, c (σ x) ≤ S.card * ∑ y ∈ Sᶜ, c (σ y) := by
    calc Sᶜ.card * ∑ x ∈ S, c (σ x)
        = ∑ x ∈ S, ∑ _y ∈ Sᶜ, c (σ x) := by sum_ring
      _ ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, c (σ y) := sum_le_sum fun x hx => sum_le_sum fun y hy =>
            Tuple.monotone_sort c <| Fin.mk_le_mk.mpr <|
              (mem_filter.mp hx).2.le.trans (not_lt.mp (by simpa [S] using hy))
      _ = S.card * ∑ y ∈ Sᶜ, c (σ y) := by sum_ring
  refine ⟨S.map σ.toEmbedding, by rw [card_map, hS], ?_⟩
  rw [sum_map, Equiv.coe_toEmbedding,
    ← (sum_add_sum_compl S _).trans (Equiv.sum_comp σ c)]
  have hN : a + Sᶜ.card = N := hS ▸ (card_add_card_compl S).trans (Fintype.card_fin N)
  calc N * ∑ x ∈ S, c (σ x)
      = a * ∑ x ∈ S, c (σ x) + Sᶜ.card * ∑ x ∈ S, c (σ x) :=
        (congrArg (· * _) hN.symm).trans (add_mul _ _ _)
    _ ≤ a * (∑ x ∈ S, c (σ x) + ∑ y ∈ Sᶜ, c (σ y)) :=
        mul_add a _ _ ▸ Nat.add_le_add_left (hS ▸ hcross) _

private theorem sum_norm_mulVec_sq_of_conjTranspose_mul {K : Type*} [RCLike K] {N : ℕ}
    {H : Matrix (Fin N) (Fin N) K} (hunit : H.conjTranspose * H = (N : K) • 1)
    (w : Fin N → K) :
    ∑ i : Fin N, ‖(H *ᵥ w) i‖ ^ 2 = (N : ℝ) * ∑ j : Fin N, ‖w j‖ ^ 2 := by
  rw [sum_norm_sq_mulVec_eq_re_dotProduct, hunit, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, ← RCLike.ofReal_natCast N, RCLike.re_ofReal_mul, re_star_dotProduct_self]

/-- Orthogonal-projection Frobenius energy bound on any `θ`-clean rectangle `U × W` of a flat
scaled-unitary matrix `H`. -/
theorem unitaryFlat_spikeFree_rect_bound {K : Type*} [RCLike K] {N r : ℕ} {θ : ℝ}
    {H L : Matrix (Fin N) (Fin N) K} (hunit : H.conjTranspose * H = (N : K) • 1)
    (hflat : ∀ i j, ‖H i j‖ = 1) (hrk : L.rank ≤ r) (U W : Finset (Fin N))
    (hclean : ∀ i ∈ U, ∀ j ∈ W, ‖H i j - L i j‖ ≤ θ) :
    (U.card : ℝ) * (W.card : ℝ) * (1 - θ ^ 2) ≤ (r : ℝ) * (N : ℝ) := by
  let E := EuclideanSpace K W
  let ML : Matrix U W K := L.submatrix Subtype.val Subtype.val
  let rH : U → E := fun i => WithLp.toLp 2 (fun j : W => H i.val j.val)
  let rL : U → E := fun i => WithLp.toLp 2 (fun j : W => L i.val j.val)
  let V₀ : Submodule K E := Submodule.span K (Set.range rL)
  have hdim_V₀ : Module.finrank K V₀ ≤ r := by
    have hV₀ : V₀ = (Submodule.span K (Set.range ML.row)).map
        (EuclideanSpace.equiv W K).symm.toLinearMap := by
      rw [LinearMap.map_span, ← Set.range_comp]
      rfl
    rw [hV₀, LinearEquiv.finrank_map_eq, ML.finrank_span_range_row]
    exact (rank_submatrix_le_of_finite_width L Subtype.val Subtype.val).trans hrk
  have hrH_norm (i : U) : ‖rH i‖ ^ 2 = (W.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [rH, hflat, one_pow, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  have herr_le (i : U) : ‖V₀ᗮ.starProjection (rH i)‖ ^ 2 ≤ (W.card : ℝ) * θ ^ 2 := by
    have hsub : V₀ᗮ.starProjection (rH i) = V₀ᗮ.starProjection (rH i - rL i) := by
      simp only [map_sub, V₀.starProjection_orthogonal_val,
        V₀.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨i, rfl⟩),
        sub_sub_sub_cancel_right]
    rw [hsub]
    refine (pow_le_pow_left₀ (norm_nonneg _) (V₀ᗮ.norm_starProjection_apply_le _) 2).trans ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine (sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hclean i.val i.property j.val j.property) 2).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  let d := Module.finrank K V₀
  let b : OrthonormalBasis (Fin d) K V₀ := stdOrthonormalBasis K V₀
  have hproj_parseval (i : U) :
      ‖V₀.starProjection (rH i)‖ ^ 2 = ∑ t : Fin d, ‖inner K (b t : E) (rH i)‖ ^ 2 := by
    change ‖V₀.orthogonalProjectionOnto (rH i)‖ ^ 2 = _
    simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using
      (b.sum_sq_norm_inner_right (V₀.orthogonalProjectionOnto (rH i))).symm
  have hbasis_energy (t : Fin d) : ∑ i : U, ‖inner K (b t : E) (rH i)‖ ^ 2 ≤ (N : ℝ) := by
    let w : Fin N → K := fun j => if hj : j ∈ W then star ((b t : E).ofLp ⟨j, hj⟩) else 0
    have hw_norm : ∑ j : Fin N, ‖w j‖ ^ 2 = 1 := by
      rw [← sum_subset (subset_univ W) fun j _ hj => by
            simp only [w, hj, ↓reduceDIte, norm_zero, sq, mul_zero],
        ← sum_coe_sort W]
      have heq : (∑ j : W, ‖w j.val‖ ^ 2) = ∑ j : W, ‖(b t : E).ofLp j‖ ^ 2 :=
        sum_congr rfl fun j _ => by simp only [w, j.property, ↓reduceDIte, norm_star]
      rw [heq, ← EuclideanSpace.norm_sq_eq, show ‖(b t : E)‖ = 1 from b.orthonormal.1 t, one_pow]
    have hinner_eq (i : U) : inner K (b t : E) (rH i) = (H *ᵥ w) i.val := by
      rw [PiLp.inner_apply, mulVec, dotProduct,
        ← sum_subset (subset_univ W) fun j _ hj => by simp only [w, hj, ↓reduceDIte, mul_zero],
        ← sum_attach W]
      exact sum_congr rfl fun j _ => by
        simp only [rH, RCLike.inner_apply, w, j.property, ↓reduceDIte, RCLike.star_def]
    simp_rw [hinner_eq]
    rw [sum_coe_sort U (fun i => ‖(H *ᵥ w) i‖ ^ 2)]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ => sq_nonneg _).trans ?_
    rw [sum_norm_mulVec_sq_of_conjTranspose_mul hunit w, hw_norm, mul_one]
  have hsum_proj : ∑ i : U, ‖V₀.starProjection (rH i)‖ ^ 2 ≤ (r : ℝ) * (N : ℝ) := by
    simp_rw [hproj_parseval]
    rw [sum_comm]
    calc ∑ t : Fin d, ∑ i : U, ‖inner K (b t : E) (rH i)‖ ^ 2
        ≤ ∑ _t : Fin d, (N : ℝ) := sum_le_sum fun t _ => hbasis_energy t
      _ = (d : ℝ) * (N : ℝ) := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (N : ℝ) := by gcongr
  have hsum_tot :
      (U.card : ℝ) * (W.card : ℝ) ≤
        (U.card : ℝ) * ((W.card : ℝ) * θ ^ 2) + ∑ i : U, ‖V₀.starProjection (rH i)‖ ^ 2 := by
    have hpyth : (U.card : ℝ) * (W.card : ℝ) =
        ∑ i : U, ‖V₀.starProjection (rH i)‖ ^ 2 + ∑ i : U, ‖V₀ᗮ.starProjection (rH i)‖ ^ 2 := by
      rw [← sum_add_distrib]
      simp_rw [← V₀.norm_sq_eq_add_norm_sq_starProjection, hrH_norm]
      simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    have h2 : ∑ i : U, ‖V₀ᗮ.starProjection (rH i)‖ ^ 2 ≤ (U.card : ℝ) * ((W.card : ℝ) * θ ^ 2) :=
      (sum_le_sum fun i _ => herr_le i).trans_eq (by
        simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul])
    linarith
  linarith

/-- Row-averaging `(r, θ)`-rigidity lower bound `N² (1 - θ²) / (4 (r + 1 - θ²))` (and exact `N²`
value at `r = 0`) for flat scaled-unitary matrices. -/
theorem unitaryFlat_spikyApproxRigidity_ge {K : Type*} [RCLike K] {N r : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {H : Matrix (Fin N) (Fin N) K}
    (hunit : H.conjTranspose * H = (N : K) • 1) (hflat : ∀ i j, ‖H i j‖ = 1)
    (hr : 2 * (r : ℝ) + (1 - θ ^ 2) ≤ (1 - θ ^ 2) * (N : ℝ)) :
    (N : ℝ) ^ 2 * (1 - θ ^ 2) / (4 * ((r : ℝ) + (1 - θ ^ 2))) ≤
      (spikyApproxRigidity H r θ : ℝ) ∧
    (r = 0 → spikyApproxRigidity H 0 θ = N ^ 2) := by
  classical
  set δ : ℝ := 1 - θ ^ 2
  have hδ : 0 < δ := by nlinarith
  refine ⟨?_, ?_⟩
  · let k : ℕ := ⌊2 * (r : ℝ) / δ⌋₊ + 1
    have hk_pos : 0 < (k : ℝ) := by positivity
    have h2r_lt : 2 * (r : ℝ) < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp <| by
      simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * (r : ℝ) / δ)
    have hkδ_le : (k : ℝ) * δ ≤ 2 * (r : ℝ) + δ := by
      have hfl : (⌊2 * (r : ℝ) / δ⌋₊ : ℝ) * δ ≤ 2 * (r : ℝ) :=
        (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
      dsimp only [k]
      push_cast
      linarith
    have hkN : k ≤ N := by
      exact_mod_cast (show (k : ℝ) ≤ N by nlinarith)
    obtain ⟨L, hL, hLs⟩ := exists_spikyApproxRigidity_eq H r θ
    set s := spikyApproxRigidity H r θ
    let c (i : Fin N) : ℕ := #(univ.filter fun j : Fin N => θ < ‖H i j - L i j‖)
    obtain ⟨U, hUcard, hUsum⟩ := exists_fin_subset_card_and_mul_sum_le c hkN
    rw [← spikyApproxErrorCount_eq_sum_rows H L θ, hLs] at hUsum
    let badCols : Finset (Fin N) :=
      U.biUnion fun i => univ.filter fun j : Fin N => θ < ‖H i j - L i j‖
    let W : Finset (Fin N) := badColsᶜ
    have hbad_le : N * badCols.card ≤ k * s :=
      (Nat.mul_le_mul_left N card_biUnion_le).trans hUsum
    have hclean : ∀ i ∈ U, ∀ j ∈ W, ‖H i j - L i j‖ ≤ θ := fun i hi j hj =>
      by_contra fun hgt =>
        mem_compl.mp hj (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ j, not_le.mp hgt⟩⟩)
    have hrect := unitaryFlat_spikeFree_rect_bound hunit hflat hL U W hclean
    rw [hUcard] at hrect
    have h2W : 2 * (W.card : ℝ) ≤ (N : ℝ) := by
      nlinarith [mul_pos hk_pos hδ, Nat.cast_nonneg (α := ℝ) N]
    have hcompl : W.card + badCols.card = N := by
      simpa only [W, Fintype.card_fin] using card_compl_add_card badCols
    have hbad_ge : (N : ℝ) ≤ 2 * (badCols.card : ℝ) := by cast_linarith [hcompl, h2W]
    have hNsq : (N : ℝ) ^ 2 ≤ 2 * (k : ℝ) * (s : ℝ) := by
      cast_nlinarith [hbad_le, hbad_ge]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  · intro _
    obtain ⟨L, hL, hLs⟩ := exists_spikyApproxRigidity_eq H 0 θ
    rw [← hLs, rank_eq_zero_iff.mp (Nat.le_zero.mp hL)]
    have hfilt : (univ.filter fun p : Fin N × Fin N =>
        θ < ‖H p.1 p.2 - (0 : Matrix (Fin N) (Fin N) K) p.1 p.2‖) = univ :=
      filter_true_of_mem fun p _ => by simpa only [Matrix.zero_apply, sub_zero, hflat] using hθ1
    rw [spikyApproxErrorCount, hfilt, card_univ, Fintype.card_prod, Fintype.card_fin, sq]

/-- Kővári–Sós–Turán polynomial bound on clean entries of a flat scaled-unitary matrix.

For constant rank `r = O(1)`, the symmetric `k × k` forbidden-rectangle bound yields an asymptotic
`Ω(N ^ (3 / 2) log N)` lower bound on `spikyApproxRigidity H r θ` (and `N ^ 2` at `r = 0`), which
is subsumed by `unitaryFlat_spikyApproxRigidity_ge` (`Ω((1 - θ²) N² / r)`) for every `r ≥ 1`. -/
theorem unitaryFlat_spikyApproxRigidity_kovariSosTuran {K : Type*} [RCLike K] {N r : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {H : Matrix (Fin N) (Fin N) K}
    (hunit : H.conjTranspose * H = (N : K) • 1) (hflat : ∀ i j, ‖H i j‖ = 1) :
    let k := ⌊Real.sqrt ((r : ℝ) * (N : ℝ) / (1 - θ ^ 2))⌋₊ + 1
    ((N ^ 2 - spikyApproxRigidity H r θ - (k - 1) * N : ℕ) : ℝ) ^ k ≤
      ((k - 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * k - 1) := by
  classical
  intro k
  have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp [zero_pow (by omega : k ≠ 0), zero_pow (by omega : 2 * k - 1 ≠ 0)]
  set δ : ℝ := 1 - θ ^ 2
  have hδ : 0 < δ := by nlinarith
  obtain ⟨L, hL, hLs⟩ := exists_spikyApproxRigidity_eq H r θ
  let Sbad : Finset (Fin N × Fin N) := univ.filter fun p => θ < ‖H p.1 p.2 - L p.1 p.2‖
  let Sclean : Finset (Fin N × Fin N) := univ \ Sbad
  have hSclean_card : Sclean.card = N ^ 2 - spikyApproxRigidity H r θ := by
    rw [card_univ_sdiff, Fintype.card_prod, Fintype.card_fin, ← sq]
    exact congrArg (N ^ 2 - ·) hLs
  have hno_rect : ∀ U W : Finset (Fin N), U.card = k → W.card = k → ¬ U ×ˢ W ⊆ Sclean := by
    intro U W hU hW hsub
    have hrect := unitaryFlat_spikeFree_rect_bound hunit hflat hL U W fun i hi j hj => by
      simpa only [Sbad, mem_filter, mem_univ, true_and, not_lt] using
        (mem_sdiff.mp (hsub ((mem_product (p := (i, j))).mpr ⟨hi, hj⟩))).2
    rw [hU, hW] at hrect
    have hk_gt : Real.sqrt ((r : ℝ) * (N : ℝ) / δ) < (k : ℝ) := by
      simpa only [k, δ, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one _
    have hsq_lt : (r : ℝ) * (N : ℝ) / δ < (k : ℝ) ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_lt
        (pow_lt_pow_left₀ hk_gt (Real.sqrt_nonneg _) two_ne_zero)
    have hmul_lt := (div_lt_iff₀ hδ).mp hsq_lt
    nlinarith
  have hkst := Cslib.kovari_sos_turan Sclean hno_rect
  simp only [Fintype.card_fin, hSclean_card] at hkst
  have hpow_le : (N * (N + 1 - k)) ^ k ≤ N * N ^ (2 * k - 1) := by
    calc (N * (N + 1 - k)) ^ k
        ≤ (N * N) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul_left N (by omega)) k
      _ = N ^ (2 * k) := by rw [← sq, ← pow_mul]
      _ = N * N ^ (2 * k - 1) := by
            conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  have hnat : N * (N ^ 2 - spikyApproxRigidity H r θ - (k - 1) * N) ^ k ≤
      N * ((k - 1) * N ^ (2 * k - 1)) :=
    hkst.trans ((Nat.mul_le_mul_left (k - 1) hpow_le).trans_eq (by ring))
  exact_mod_cast Nat.le_of_mul_le_mul_left hnat hNpos

/-! ### Section 2: Cauchy noise margin and perturbed regularity -/

private theorem vandermonde_abs_prod_ge_factorials
    (r : ℕ) (z : Fin (r + 1) → ℕ) (hz : Function.Injective z) :
    ∏ k ∈ range r, ((k + 1).factorial : ℝ) ≤
      ∏ a : Fin (r + 1), ∏ a' ∈ univ.filter (a < ·), |((z a' : ℕ) : ℝ) - ((z a : ℕ) : ℝ)| := by
  let P (u : Fin (r + 1) → ℕ) : ℝ :=
    ∏ a : Fin (r + 1), ∏ a' ∈ univ.filter (a < ·), |((u a' : ℕ) : ℝ) - ((u a : ℕ) : ℝ)|
  have hsq (u : Fin (r + 1) → ℕ) :
      P u ^ 2 = ∏ p ∈ (univ : Finset (Fin (r + 1) × Fin (r + 1))).filter (fun p => p.1 ≠ p.2),
        |((u p.2 : ℕ) : ℝ) - ((u p.1 : ℕ) : ℝ)| := by
    have hP : P u = ∏ p ∈ univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.1 < p.2),
        |((u p.2 : ℕ) : ℝ) - ((u p.1 : ℕ) : ℝ)| := by
      simp only [P, prod_filter, Fintype.prod_prod_type]
    have hswap : ∏ p ∈ univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.2 < p.1),
        |((u p.2 : ℕ) : ℝ) - ((u p.1 : ℕ) : ℝ)| = P u := by
      rw [hP]
      refine prod_bij (fun p _ => p.swap)
        (fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h => Prod.swap_injective h)
        (fun p hp => ⟨p.swap, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, Prod.swap_swap p⟩)
        (fun p _ => abs_sub_comm _ _)
    have hunion : (univ : Finset (Fin (r + 1) × Fin (r + 1))).filter (fun p => p.1 ≠ p.2) =
        univ.filter (fun p => p.1 < p.2) ∪ univ.filter (fun p => p.2 < p.1) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_union, ne_iff_lt_or_gt]
    have hdisj : Disjoint (univ.filter fun p : Fin (r + 1) × Fin (r + 1) => p.1 < p.2)
        (univ.filter fun p => p.2 < p.1) :=
      disjoint_left.mpr fun p h1 h2 => lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [hunion, prod_union hdisj, ← hP, hswap, sq]
  let σ : Equiv.Perm (Fin (r + 1)) := Tuple.sort z
  let z' : Fin (r + 1) → ℕ := z ∘ σ
  have hPz_eq : P z = P z' := by
    have hsq_eq : P z ^ 2 = P z' ^ 2 := by
      rw [hsq z, hsq z']
      simp only [prod_filter]
      exact (Equiv.prod_comp (Equiv.prodCongr σ σ) _).symm.trans <|
        prod_congr rfl fun ⟨a, b⟩ _ => by
          simp only [Equiv.prodCongr_apply, Prod.map_apply, z', Function.comp_apply,
            σ.injective.ne_iff]
    have hnn : 0 ≤ P z := prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _
    have hnn' : 0 ≤ P z' := prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _
    nlinarith
  have hz'_strict : StrictMono z' :=
    (Tuple.monotone_sort z).strictMono_of_injective (hz.comp σ.injective)
  have hgap : ∀ (b a : Fin (r + 1)), a ≤ b → b.val - a.val ≤ z' b - z' a := by
    intro b
    refine Fin.induction (fun a ha => by simp [Fin.le_zero_iff.mp ha]) (fun b ih a ha => ?_) b
    rcases eq_or_lt_of_le ha with rfl | hlt
    · simp
    · have hab : a ≤ b.castSucc := Fin.le_castSucc_iff.mpr hlt
      have h1 := ih a hab
      have h2 : z' b.castSucc < z' b.succ := hz'_strict Fin.castSucc_lt_succ
      have h3 : z' a ≤ z' b.castSucc := hz'_strict.monotone hab
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 ⊢
      omega
  change _ ≤ P z
  rw [hPz_eq]
  have hcomm : P z' = ∏ a' : Fin (r + 1), ∏ a ∈ univ.filter (· < a'),
      |((z' a' : ℕ) : ℝ) - ((z' a : ℕ) : ℝ)| := by
    simp only [P, prod_filter]
    exact prod_comm
  rw [hcomm]
  have hfac_eq : ∏ k ∈ range r, ((k + 1).factorial : ℝ) =
      ∏ a' : Fin (r + 1), ((a'.val.factorial : ℕ) : ℝ) := by
    rw [Fin.prod_univ_eq_prod_range (fun k => ((k.factorial : ℕ) : ℝ)), prod_range_succ',
      Nat.factorial_zero, Nat.cast_one, mul_one]
  rw [hfac_eq]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun a' _ => ?_
  have hprod_fac : ((a'.val.factorial : ℕ) : ℝ) =
      ∏ a ∈ univ.filter (· < a'), ((a'.val - a.val : ℕ) : ℝ) := by
    rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect (· + 1) a'.val, Nat.cast_prod]
    refine prod_bij (fun k hk => ⟨k, (mem_range.mp hk).trans a'.isLt⟩)
      (fun k hk => mem_filter.mpr ⟨mem_univ _, Fin.mk_lt_mk.mpr (mem_range.mp hk)⟩)
      (fun _ _ _ _ h => Fin.mk.inj h)
      (fun a ha => ⟨a.val, mem_range.mpr (mem_filter.mp ha).2, Fin.eta a _⟩)
      (fun k hk => ?_)
    have hk' := mem_range.mp hk
    congr 1
    dsimp only
    omega
  rw [hprod_fac]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun a ha => ?_
  have hle : a ≤ a' := (mem_filter.mp ha).2.le
  have hzle : z' a ≤ z' a' := hz'_strict.monotone hle
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hzle)), ← Nat.cast_sub hzle]
  exact Nat.cast_le.mpr (hgap a' a hle)

private theorem cauchyAddOne_no_clean_submatrix {K : Type*} [RCLike K] {N r : ℕ}
    (hN : 1 ≤ N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < cauchyNoiseMargin N r)
    {L : Matrix (Fin N) (Fin N) K} (hL : L.rank ≤ r)
    {f g : Fin (r + 1) → Fin N} (hf : Function.Injective f) (hg : Function.Injective g) :
    ¬ ∀ a b : Fin (r + 1),
        ‖cauchyAddOne K N (f a) (g b) - L (f a) (g b)‖ ≤ θ := by
  intro hclean
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) K := (cauchyAddOne K N).submatrix f g
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) K := L.submatrix f g
  let x : Fin (r + 1) → ℝ := fun a => (((f a).val + 1 : ℕ) : ℝ)
  let y : Fin (r + 1) → ℝ := fun b => ((g b).val : ℝ)
  have hxy_pos (a b : Fin (r + 1)) : 0 < x a + y b :=
    add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_nonneg _)
  have hM_map : M = (algebraMap ℝ K).mapMatrix
      (Cslib.LinearAlgebra.TotalPositivity.ordCauchyMatrix x y) := by
    ext a b
    simp only [M, Cslib.LinearAlgebra.TotalPositivity.ordCauchyMatrix, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.submatrix_apply, cauchyAddOne_apply, one_div, of_apply, map_inv₀,
      x, y, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one, add_right_comm]
  have hdet_lower :
      ((∏ k ∈ range r, ((k + 1).factorial : ℝ)) ^ 2) / ((2 * N : ℕ) : ℝ) ^ ((r + 1) ^ 2) ≤
        ‖M.det‖ := by
    rw [hM_map, ← RingHom.map_det, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal,
      Cslib.LinearAlgebra.TotalPositivity.det_ordCauchyMatrix_div x y
        (fun a b => (hxy_pos a b).ne'),
      abs_div, abs_mul, abs_prod, abs_prod,
      abs_of_pos (prod_pos fun a _ => prod_pos fun b _ => hxy_pos a b), sq]
    simp_rw [abs_prod]
    exact div_le_div₀ (by positivity)
      (mul_le_mul (vandermonde_abs_prod_ge_factorials r (fun a => (f a).val + 1)
          fun a₁ a₂ (h : (f a₁).val + 1 = (f a₂).val + 1) => hf (Fin.ext (by omega)))
        (vandermonde_abs_prod_ge_factorials r (fun b => (g b).val) fun _ _ h => hg (Fin.ext h))
        (by positivity) (by positivity))
      (prod_pos fun a _ => prod_pos fun b _ => hxy_pos a b)
      ((prod_le_prod₀ (fun a _ => prod_nonneg fun b _ => (hxy_pos a b).le) fun a _ =>
        prod_le_prod₀ (fun b _ => (hxy_pos a b).le) fun b _ => (Nat.cast_add _ _).symm.trans_le <|
          Nat.cast_le.mpr ((Nat.add_le_add (f a).isLt (g b).isLt.le).trans_eq (two_mul N).symm))
        |>.trans_eq (by simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul, sq]))
  have hBdet : B.det = 0 := by_contra fun h => by
    have := rank_of_isUnit B ((isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr h))
    linarith [(rank_submatrix_le_of_finite_width L f g).trans hL, Fintype.card_fin (r + 1)]
  obtain ⟨v₀_raw, hv₀_ne, hBv₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hBdet
  let v₀ : EuclideanSpace K (Fin (r + 1)) := WithLp.toLp 2 v₀_raw
  let w₀ : EuclideanSpace K (Fin (r + 1)) := (((‖v₀‖ : ℝ) : K)⁻¹) • v₀
  obtain ⟨u, hu0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := K) (ι := Fin (r + 1))) (s := {0}) (v := fun _ => w₀)
    ⟨fun _ => by
        have h : 0 < ‖v₀‖ := norm_pos_iff.mpr fun h => hv₀_ne (congrArg WithLp.ofLp h)
        simp only [w₀, Set.domRestrict_apply, norm_smul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos h, inv_mul_cancel₀ h.ne'],
      fun ⟨_, hi⟩ ⟨_, hj⟩ hij => (hij <| Subtype.ext <|
        (Set.mem_singleton_iff.mp hi).trans (Set.mem_singleton_iff.mp hj).symm).elim⟩
  let U : Matrix (Fin (r + 1)) (Fin (r + 1)) K := Matrix.of fun b c => (u c).ofLp b
  have hUU : U.conjTranspose * U = 1 := by
    ext c₁ c₂
    simpa only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.one_apply,
      PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm] using
      orthonormal_iff_ite.mp u.orthonormal c₁ c₂
  have hMU_det : ‖(M * U).det‖ = ‖M.det‖ := by
    have h1 := congrArg (fun X => ‖X.det‖) hUU
    rw [det_mul, det_conjTranspose, det_one, norm_mul, norm_star, norm_one, ← sq] at h1
    rw [det_mul, norm_mul, show ‖U.det‖ = 1 by nlinarith [norm_nonneg U.det], mul_one]
  have hcs_vec (X : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (v : EuclideanSpace K (Fin (r + 1)))
      (hv : ‖v‖ = 1) {Bnd : ℝ} (hX : ∀ a b, ‖X a b‖ ≤ Bnd) :
      ∑ a : Fin (r + 1), ‖(X *ᵥ v.ofLp) a‖ ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * Bnd ^ 2 := by
    refine (sum_le_sum (g := fun _ => ((r + 1 : ℕ) : ℝ) * Bnd ^ 2) fun a _ => ?_).trans_eq
      (by simp [sq, mul_assoc])
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [mulVec, dotProduct, norm_mul] using
        norm_sum_le univ fun b => X a b * v.ofLp b) 2).trans <|
      (sum_mul_sq_le_sq_mul_sq univ (fun b => ‖X a b‖) (fun b => ‖v.ofLp b‖)).trans <| by
        rw [← EuclideanSpace.norm_sq_eq v, hv, one_pow, mul_one]
        exact (sum_le_sum (g := fun _ => Bnd ^ 2) fun b _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hX a b) 2).trans_eq (by simp)
  have hcol0 : ∑ a : Fin (r + 1), ‖(M * U) a 0‖ ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * θ ^ 2 := by
    have hBu0 : B *ᵥ (u 0).ofLp = 0 := by
      rw [hu0 0 (Set.mem_singleton 0),
        show w₀.ofLp = (((‖v₀‖ : ℝ) : K)⁻¹) • v₀_raw from rfl, mulVec_smul, hBv₀, smul_zero]
    change ∑ a : Fin (r + 1), ‖(M *ᵥ (u 0).ofLp) a‖ ^ 2 ≤ _
    simpa only [sub_mulVec, hBu0, sub_zero] using hcs_vec (M - B) (u 0) (u.orthonormal.1 0) hclean
  have hcol_succ (c : Fin r) :
      ∑ a : Fin (r + 1), ‖(M * U) a c.succ‖ ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
    change ∑ a : Fin (r + 1), ‖(M *ᵥ (u c.succ).ofLp) a‖ ^ 2 ≤ _
    refine (hcs_vec M (u c.succ) (u.orthonormal.1 c.succ) (Bnd := 1) fun a b => ?_).trans_eq
      (by ring)
    rw [show M a b = ((((f a).val + (g b).val + 1 : ℕ) : K))⁻¹ by
      simp only [M, submatrix_apply, cauchyAddOne_apply, one_div, Nat.cast_add, Nat.cast_one],
      norm_inv, RCLike.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos _)
  have hsq_le : ‖M.det‖ ^ 2 ≤ (((r + 1 : ℕ) : ℝ) ^ (r + 1) * θ) ^ 2 := by
    have hhad := Matrix.hadamard_det_sq_le (M * U)ᵀ
    simp only [det_transpose, transpose_apply, hMU_det, Fin.prod_univ_succ] at hhad
    refine hhad.trans <| (mul_le_mul hcol0
      (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) fun c _ => hcol_succ c)
      (by positivity) (by positivity)).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul,
      show (r + 1) * 2 = 2 + 2 * r by omega, pow_add]
    ring
  rw [cauchyNoiseMargin, lt_div_iff₀ (by positivity)] at hθ
  rw [div_le_iff₀ (by positivity)] at hdet_lower
  nlinarith [le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le,
    show (0 : ℝ) < ((2 * N : ℕ) : ℝ) ^ ((r + 1) ^ 2) by positivity]

/-- Perturbed Cauchy determinant + Hadamard inequality `(r, θ)`-rigidity lower bounds for
`cauchyAddOne K N` below `cauchyNoiseMargin N r`. -/
theorem cauchyAddOne_spikyApproxRigidity_ge {K : Type*} [RCLike K] {N r : ℕ} (hN : 1 ≤ N)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < cauchyNoiseMargin N r) :
    (r < N → (N - r) * (N / (r + 1)) ≤ spikyApproxRigidity (cauchyAddOne K N) r θ) ∧
    (1 ≤ r → 2 * r ≤ N → N ≤ 2 ^ r →
      (N : ℝ) ^ 2 / (8 * (r : ℝ)) * (Real.log ((N : ℝ) / (r : ℝ)) / Real.log 2) ≤
        (spikyApproxRigidity (cauchyAddOne K N) r θ : ℝ)) := by
  classical
  let C := cauchyAddOne K N
  obtain ⟨L, hL, hLs⟩ := exists_spikyApproxRigidity_eq C r θ
  let Sbad : Finset (Fin N × Fin N) := univ.filter fun p => θ < ‖C p.1 p.2 - L p.1 p.2‖
  have hno_disj (I J : Finset (Fin N)) (hI : I.card = r + 1) (hJ : J.card = r + 1) :
      ¬ Disjoint (I ×ˢ J) Sbad := by
    intro hdisj
    refine cauchyAddOne_no_clean_submatrix hN hθ0 hθ hL
      (Subtype.val_injective.comp (I.equivFinOfCardEq hI).symm.injective)
      (Subtype.val_injective.comp (J.equivFinOfCardEq hJ).symm.injective) fun a b =>
      by_contra fun hgt => disjoint_left.mp hdisj
        (mem_product.mpr ⟨((I.equivFinOfCardEq hI).symm a).property,
          ((J.equivFinOfCardEq hJ).symm b).property⟩)
        ((mem_filter (a := (_, _))).mpr ⟨mem_univ _, not_le.mp hgt⟩)
  rw [← hLs]
  refine ⟨?_, ?_⟩
  · intro hrN
    let q := N / (r + 1)
    let Jblock (t : Fin q) : Finset (Fin N) :=
      univ.map ⟨fun k : Fin (r + 1) =>
        ⟨t.val * (r + 1) + k.val, by
          have h1 := (Nat.mul_le_mul_right (r + 1) (Nat.add_one_le_iff.mpr t.isLt)).trans
            (Nat.div_mul_le_self N (r + 1))
          have h2 : t.val * (r + 1) + (r + 1) = (t.val + 1) * (r + 1) := by ring
          have hk := k.isLt
          omega⟩,
        fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
    have hblock_spikes (t : Fin q) : N - r ≤ (Sbad.filter fun p => p.2 ∈ Jblock t).card := by
      let Ihit : Finset (Fin N) := (Sbad.filter fun p => p.2 ∈ Jblock t).image Prod.fst
      have hclean_le : Ihitᶜ.card ≤ r := by
        by_contra hgt
        obtain ⟨I', hI'sub, hI'card⟩ := exists_subset_card_eq (s := Ihitᶜ) (n := r + 1) (by omega)
        refine hno_disj I' (Jblock t) hI'card (by simp [Jblock])
          (disjoint_left.mpr fun p hp hbad => ?_)
        rw [mem_product] at hp
        exact mem_compl.mp (hI'sub hp.1) (mem_image.mpr ⟨p, mem_filter.mpr ⟨hbad, hp.2⟩, rfl⟩)
      have hc := card_add_card_compl Ihit
      rw [Fintype.card_fin] at hc
      exact (show N - r ≤ Ihit.card by omega).trans card_image_le
    have hdisj_blocks : ((univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
        (fun t => Sbad.filter fun p => p.2 ∈ Jblock t) := by
      intro t₁ _ t₂ _ hne
      refine disjoint_left.mpr fun p hp1 hp2 => hne (Fin.ext ?_)
      obtain ⟨k₁, _, hk₁⟩ := mem_map.mp (mem_filter.mp hp1).2
      obtain ⟨k₂, _, hk₂⟩ := mem_map.mp (mem_filter.mp hp2).2
      have hv := congrArg (fun j : Fin N => j.val / (r + 1)) (hk₁.trans hk₂.symm)
      change (t₁.val * (r + 1) + k₁.val) / (r + 1) = (t₂.val * (r + 1) + k₂.val) / (r + 1) at hv
      rwa [mul_comm t₁.val, mul_comm t₂.val, Nat.mul_add_div (by omega : 0 < r + 1),
        Nat.mul_add_div (by omega : 0 < r + 1), Nat.div_eq_of_lt k₁.isLt,
        Nat.div_eq_of_lt k₂.isLt, add_zero, add_zero] at hv
    calc (N - r) * q
        = ∑ _t : Fin q, (N - r) := by
            simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ t : Fin q, (Sbad.filter fun p => p.2 ∈ Jblock t).card :=
            sum_le_sum fun t _ => hblock_spikes t
      _ = (univ.biUnion fun t : Fin q => Sbad.filter fun p => p.2 ∈ Jblock t).card :=
            (card_biUnion hdisj_blocks).symm
      _ ≤ Sbad.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
  · intro hr1 h2r hNpow
    have hn_bound : Fintype.card (Fin N) ≤ r * 2 ^ (r + 1) := by
      rw [Fintype.card_fin]
      exact hNpow.trans ((Nat.le_mul_of_pos_left _ hr1).trans
        (Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by omega) (Nat.le_succ r))))
    have hge : (N : ℝ) * ((N - r : ℕ) : ℝ) / (2 * ((r : ℝ) + 1)) *
        (Real.log ((N : ℝ) / (r : ℝ)) / Real.log 2) ≤ (Sbad.card : ℝ) := by
      by_contra hlt
      obtain ⟨I, J, hI, hJ, hdisj⟩ := Cslib.exists_disjoint_product_of_card_lt Sbad hr1 hn_bound
        (by simpa only [Fintype.card_fin, Real.logb] using not_le.mp hlt)
      exact hno_disj I J hI hJ hdisj
    refine le_trans ?_ hge
    have hlog_nn : 0 ≤ Real.log ((N : ℝ) / (r : ℝ)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div (by exact_mod_cast hr1)).mpr (by cast_linarith)))
        (Real.log_pos one_lt_two).le
    refine mul_le_mul_of_nonneg_right ?_ hlog_nn
    have hNr_sub : (N : ℝ) / 2 ≤ ((N - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      cast_linarith
    have hden_le : 2 * ((r : ℝ) + 1) ≤ 4 * (r : ℝ) := by cast_linarith
    calc (N : ℝ) ^ 2 / (8 * (r : ℝ))
        = (N : ℝ) * ((N : ℝ) / 2) / (4 * (r : ℝ)) := by ring
      _ ≤ (N : ℝ) * ((N - r : ℕ) : ℝ) / (2 * ((r : ℝ) + 1)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hNr_sub (Nat.cast_nonneg N))
            (by positivity) hden_le

/-! ### Section 3: Abel summation + Cauchy–Schwarz potential and approximate depth-`2` wires -/

private theorem log_div_le_sub_div_sqrt_mul {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    Real.log (a / b) ≤ (a - b) / Real.sqrt (a * b) := by
  have ha : 0 < a := hb.trans_le hba
  let x : ℝ := Real.sqrt (a / b)
  have hx_ge1 : 1 ≤ x := Real.one_le_sqrt.mpr ((one_le_div hb).mpr hba)
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  let u : ℝ := (x - 1 / x) / 2
  have hu_nn : 0 ≤ u := by
    have : 1 / x ≤ 1 := div_le_one_of_le₀ hx_ge1 hx_pos.le
    dsimp only [u]
    linarith
  have hx_le_exp : x ≤ Real.exp u := by
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg hu_nn)
    have hid : 1 + u + u ^ 2 / 2 - x = (x - 1) ^ 4 / (8 * x ^ 2) := by
      dsimp only [u]
      field_simp [hx_pos.ne']
      ring
    nlinarith [show 0 ≤ (x - 1) ^ 4 / (8 * x ^ 2) by positivity]
  have hlog_x : Real.log x ≤ u := (Real.log_le_log hx_pos hx_le_exp).trans_eq (Real.log_exp u)
  have hlog_ab : Real.log (a / b) = 2 * Real.log x := by real_log [x]
  have hu_eq : 2 * u = (a - b) / Real.sqrt (a * b) := by
    dsimp only [u, x]
    rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  linarith

private theorem two_mul_log_le_self_of_pos {t : ℝ} (ht : 0 < t) : 2 * Real.log t ≤ t := by
  have h1 := Real.log_le_sub_one_of_pos (half_pos ht)
  rw [Real.log_div ht.ne' two_ne_zero] at h1
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_log two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq (Real.log_exp 1)
  linarith

private theorem abel_potential_tele_sum {r₀ : ℕ} (w S : ℕ → ℝ)
    (hS_step : ∀ r, S r - S (r + 1) = (w r) ^ 2) :
    ∀ d : ℕ, (∀ r ∈ Ico r₀ (r₀ + d + 1), w r ≠ 0) →
      (∑ r ∈ Ico r₀ (r₀ + d), ((r + 1 : ℕ) : ℝ) * (w r - w (r + 1)) +
          ((r₀ + d + 1 : ℕ) : ℝ) * w (r₀ + d)) +
        (S r₀ / w r₀ +
          ∑ r ∈ Ico r₀ (r₀ + d), S (r + 1) * (1 / w (r + 1) - 1 / w r)) =
      ((r₀ : ℝ) * w r₀ + ∑ k ∈ Ico r₀ (r₀ + d + 1), w k) +
        (∑ k ∈ Ico r₀ (r₀ + d), w k + S (r₀ + d) / w (r₀ + d))
  | 0, _ => by
    simp only [add_zero, Ico_self, sum_empty, zero_add, Nat.Ico_succ_singleton, sum_singleton]
    push_cast
    ring
  | d + 1, hw_ne => by
    have ih := abel_potential_tele_sum w S hS_step d fun r hr =>
      hw_ne r (mem_Ico.mpr ⟨(mem_Ico.mp hr).1, (mem_Ico.mp hr).2.trans (Nat.lt_succ_self _)⟩)
    have hle1 : r₀ ≤ r₀ + d := Nat.le_add_right r₀ d
    rw [show r₀ + (d + 1) = r₀ + d + 1 by omega, sum_Ico_succ_top hle1, sum_Ico_succ_top hle1,
      sum_Ico_succ_top (by omega : r₀ ≤ r₀ + d + 1), sum_Ico_succ_top hle1]
    rw [sum_Ico_succ_top hle1] at ih
    have hwn0 : w (r₀ + d) ≠ 0 := hw_ne (r₀ + d) (mem_Ico.mpr ⟨hle1, by omega⟩)
    have hS_rel : S (r₀ + d) / w (r₀ + d) = w (r₀ + d) + S (r₀ + d + 1) / w (r₀ + d) := by
      rw [show S (r₀ + d) = w (r₀ + d) ^ 2 + S (r₀ + d + 1) by linarith [hS_step (r₀ + d)],
        add_div, sq, mul_div_cancel_right₀ _ hwn0]
    have hfrac : S (r₀ + d + 1) * (1 / w (r₀ + d + 1) - 1 / w (r₀ + d)) =
        S (r₀ + d + 1) / w (r₀ + d + 1) - S (r₀ + d + 1) / w (r₀ + d) := by ring
    push_cast at ih ⊢
    linarith

private theorem log_tele_sum {r₀ : ℕ} (w : ℕ → ℝ) (d : ℕ)
    (hw : ∀ r ∈ Ico r₀ (r₀ + d + 1), 0 < w r) :
    ∑ r ∈ Ico r₀ (r₀ + d), Real.log (w r / w (r + 1)) = Real.log (w r₀ / w (r₀ + d)) := by
  have hcongr : ∑ r ∈ Ico r₀ (r₀ + d), Real.log (w r / w (r + 1)) =
      ∑ r ∈ range d, (Real.log (w (r₀ + r)) - Real.log (w (r₀ + (r + 1)))) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun k hk => Real.log_div
      (hw (r₀ + k) (mem_Ico.mpr ⟨Nat.le_add_right _ _, by linarith [mem_range.mp hk]⟩)).ne'
      (hw (r₀ + k + 1) (mem_Ico.mpr ⟨by omega, by linarith [mem_range.mp hk]⟩)).ne'
  rw [hcongr, sum_range_sub' (fun k => Real.log (w (r₀ + k))) d, add_zero,
    Real.log_div (hw r₀ (mem_Ico.mpr ⟨le_rfl, by omega⟩)).ne'
      (hw (r₀ + d) (mem_Ico.mpr ⟨by omega, by omega⟩)).ne']

private theorem antitone_tail_sq_sum_log_le_sum {M r₀ r₁ : ℕ} (hr₀ : 1 ≤ r₀) (hr₀₁ : r₀ < r₁)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k) (hw_anti : Antitone w)
    (hw_zero : ∀ k, M ≤ k → w k = 0)
    (htail : ∀ r ∈ Ico r₀ r₁, C₀ / (r : ℝ) ≤ ∑ k ∈ Ico r M, (w k) ^ 2) :
    Real.sqrt C₀ * Real.log ((r₁ : ℝ) / (r₀ : ℝ)) ≤ ∑ k ∈ range M, w k := by
  let S (r : ℕ) : ℝ := ∑ k ∈ Ico r M, (w k) ^ 2
  have hSr1_pos : 0 < S (r₁ - 1) :=
    (div_pos hC₀ (by exact_mod_cast (by omega : 0 < r₁ - 1))).trans_le
      (htail (r₁ - 1) (mem_Ico.mpr ⟨by omega, by omega⟩))
  have hr₁_le_M : r₁ ≤ M := by_contra fun hgt => by
    simp only [S, Ico_eq_empty (by omega : ¬ r₁ - 1 < M), sum_empty, lt_self_iff_false] at hSr1_pos
  have hwr1_pos : 0 < w (r₁ - 1) := by_contra fun hle => by
    have h0 : S (r₁ - 1) = 0 := sum_eq_zero fun k hk => by
      rw [le_antisymm ((hw_anti (mem_Ico.mp hk).1).trans (not_lt.mp hle)) (hw_nn k),
        zero_pow two_ne_zero]
    linarith
  let d : ℕ := r₁ - 1 - r₀
  have hr₁_eq : r₁ = r₀ + d + 1 := by omega
  have hw_pos : ∀ r ∈ Ico r₀ (r₀ + d + 1), 0 < w r := fun r hr =>
    hwr1_pos.trans_le (hw_anti (Nat.le_sub_one_of_lt (hr₁_eq ▸ (mem_Ico.mp hr).2)))
  have hS_step (r : ℕ) : S r - S (r + 1) = (w r) ^ 2 := by
    dsimp only [S]
    by_cases hrM : r < M
    · rw [← sum_Ico_consecutive (f := fun k => (w k) ^ 2) (Nat.le_succ r) hrM,
        Nat.Ico_succ_singleton, sum_singleton]
      ring
    · rw [Ico_eq_empty hrM, Ico_eq_empty (by omega), sum_empty, sub_zero,
        hw_zero r (not_lt.mp hrM), zero_pow two_ne_zero]
  have htele := abel_potential_tele_sum w S hS_step d (fun r hr => (hw_pos r hr).ne')
  have hRHS1 : (r₀ : ℝ) * w r₀ + ∑ k ∈ Ico r₀ (r₀ + d + 1), w k ≤ ∑ k ∈ range M, w k := by
    have hhead : (r₀ : ℝ) * w r₀ ≤ ∑ k ∈ Ico 0 r₀, w k := by
      simpa only [sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul] using
        sum_le_sum fun k (hk : k ∈ Ico 0 r₀) => hw_anti (mem_Ico.mp hk).2.le
    have hsub := range_eq_Ico M ▸ sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico_right (by omega : r₀ + d + 1 ≤ M)) fun k _ _ => hw_nn k
    linarith [sum_Ico_consecutive w (Nat.zero_le r₀) (by omega : r₀ ≤ r₀ + d + 1)]
  have hRHS2 : ∑ k ∈ Ico r₀ (r₀ + d), w k + S (r₀ + d) / w (r₀ + d) ≤ ∑ k ∈ range M, w k := by
    have hStail : S (r₀ + d) / w (r₀ + d) ≤ ∑ k ∈ Ico (r₀ + d) M, w k := by
      rw [sum_div]
      exact sum_le_sum fun k hk =>
        (div_le_iff₀ (hw_pos (r₀ + d) (mem_Ico.mpr ⟨by omega, by omega⟩))).mpr <| by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hw_anti (mem_Ico.mp hk).1) (hw_nn k)
    linarith [sum_Ico_consecutive w (Nat.le_add_right r₀ d) (by omega : r₀ + d ≤ M),
      range_eq_Ico M ▸ sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (Nat.zero_le r₀))
        fun k _ _ => hw_nn k]
  have hpair_lb : ∀ r ∈ Ico r₀ (r₀ + d),
      2 * Real.sqrt C₀ * Real.log (w r / w (r + 1)) ≤
        ((r + 1 : ℕ) : ℝ) * (w r - w (r + 1)) + S (r + 1) * (1 / w (r + 1) - 1 / w r) := by
    intro r hr
    obtain ⟨hr_lo, hr_hi⟩ := mem_Ico.mp hr
    have hwr : 0 < w r := hw_pos r (mem_Ico.mpr ⟨hr_lo, by omega⟩)
    have hwr1 : 0 < w (r + 1) := hw_pos (r + 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
    have hw_ge : w (r + 1) ≤ w r := hw_anti (Nat.le_succ r)
    have hamgm : 2 * Real.sqrt C₀ * Real.sqrt (w r * w (r + 1)) ≤
        ((r + 1 : ℕ) : ℝ) * (w r * w (r + 1)) + S (r + 1) := by
      have hC_le : C₀ ≤ S (r + 1) * ((r + 1 : ℕ) : ℝ) :=
        (div_le_iff₀ (by positivity)).mp (htail (r + 1) (mem_Ico.mpr ⟨by omega, by omega⟩))
      have hS_nn : 0 ≤ S (r + 1) := sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (2 * Real.sqrt C₀ * Real.sqrt (w r * w (r + 1))) ^ 2 ≤
          (((r + 1 : ℕ) : ℝ) * (w r * w (r + 1)) + S (r + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC₀.le, Real.sq_sqrt (mul_pos hwr hwr1).le]
        nlinarith [sq_nonneg (((r + 1 : ℕ) : ℝ) * (w r * w (r + 1)) - S (r + 1)), mul_pos hwr hwr1]
      nlinarith [show 0 ≤ ((r + 1 : ℕ) : ℝ) * (w r * w (r + 1)) + S (r + 1) by positivity]
    refine (mul_le_mul_of_nonneg_left (log_div_le_sub_div_sqrt_mul hwr1 hw_ge)
      (by positivity : 0 ≤ 2 * Real.sqrt C₀)).trans ?_
    refine le_of_eq_of_le ?_ <| (mul_le_mul_of_nonneg_left hamgm
      (div_nonneg (sub_nonneg.mpr hw_ge) (mul_pos hwr hwr1).le)).trans_eq ?_
    · have hs := (Real.sqrt_pos.mpr (mul_pos hwr hwr1)).ne'
      field_simp [hs, hwr.ne', hwr1.ne']
      rw [Real.sq_sqrt (mul_pos hwr hwr1).le]
      ring
    · field_simp [hwr.ne', hwr1.ne']
  have hsum_pairs :
      2 * Real.sqrt C₀ * Real.log (w r₀ / w (r₀ + d)) ≤
        ∑ r ∈ Ico r₀ (r₀ + d), ((r + 1 : ℕ) : ℝ) * (w r - w (r + 1)) +
          ∑ r ∈ Ico r₀ (r₀ + d), S (r + 1) * (1 / w (r + 1) - 1 / w r) := by
    rw [← log_tele_sum w d hw_pos, mul_sum, ← sum_add_distrib]
    exact sum_le_sum hpair_lb
  have hsc_pos : 0 < Real.sqrt C₀ := Real.sqrt_pos.mpr hC₀
  have hwr0_pos : 0 < w r₀ := hw_pos r₀ (mem_Ico.mpr ⟨le_rfl, by omega⟩)
  have hwnd_pos : 0 < w (r₀ + d) := hw_pos (r₀ + d) (mem_Ico.mpr ⟨by omega, by omega⟩)
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (by omega : 0 < r₀)
  let u_end : ℝ := ((r₀ + d + 1 : ℕ) : ℝ) * w (r₀ + d) / Real.sqrt C₀
  let v_end : ℝ := Real.sqrt C₀ / ((r₀ : ℝ) * w r₀)
  have hend1 : 2 * Real.sqrt C₀ * Real.log u_end ≤ ((r₀ + d + 1 : ℕ) : ℝ) * w (r₀ + d) := by
    have h := mul_le_mul_of_nonneg_left (two_mul_log_le_self_of_pos (by positivity : 0 < u_end))
      hsc_pos.le
    rw [mul_div_cancel₀ _ hsc_pos.ne'] at h
    linarith
  have hend2 : 2 * Real.sqrt C₀ * Real.log v_end ≤ S r₀ / w r₀ := by
    have h := mul_le_mul_of_nonneg_left
      (two_mul_log_le_self_of_pos (div_pos hsc_pos (mul_pos hr₀_pos hwr0_pos))) hsc_pos.le
    rw [mul_div_assoc', Real.mul_self_sqrt hC₀.le] at h
    linarith [div_le_div_of_nonneg_right (htail r₀ (mem_Ico.mpr ⟨le_rfl, hr₀₁⟩)) hwr0_pos.le,
      div_div C₀ (r₀ : ℝ) (w r₀)]
  have hlog_prod : Real.log (w r₀ / w (r₀ + d)) + Real.log u_end + Real.log v_end =
      Real.log ((r₁ : ℝ) / (r₀ : ℝ)) := by
    rw [hr₁_eq]
    real_log [u_end, v_end]
  rw [← hlog_prod]
  linarith

/-- Unbounded-weight `θ`-approximate depth-`2` factorization `A * B` wire lower bound from inverse-
rank `spikyApproxRigidity` lower bounds on `[r₀, r₁)` (`1 ≤ r₀ ≤ r₁`, `0 ≤ C₀`). -/
theorem approx_depthTwo_factor_wires_ge_of_spikyApproxRigidity {K : Type*} [RCLike K]
    {N M r₀ r₁ : ℕ} (hr₀ : 1 ≤ r₀) (hr : r₀ ≤ r₁) {C₀ θ : ℝ} (hC₀ : 0 ≤ C₀)
    (H : Matrix (Fin N) (Fin N) K)
    (A : Matrix (Fin N) (Fin M) K) (B : Matrix (Fin M) (Fin N) K)
    (happrox : ∀ i j, ‖H i j - (A * B) i j‖ ≤ θ)
    (hrig : ∀ r ∈ Ico r₀ r₁, C₀ / (r : ℝ) ≤ (spikyApproxRigidity H r θ : ℝ)) :
    2 * Real.sqrt C₀ * Real.log ((r₁ : ℝ) / (r₀ : ℝ)) ≤
      ((diffCount A 0 + diffCount B 0 : ℕ) : ℝ) := by
  classical
  rcases hC₀.eq_or_lt with rfl | hC₀
  · rw [Real.sqrt_zero, mul_zero, zero_mul]
    positivity
  rcases hr.eq_or_lt with rfl | hr₀₁
  · rw [div_self (Nat.cast_ne_zero.mpr (by omega)), Real.log_one, mul_zero]
    positivity
  let u (m : Fin M) : ℕ := #(univ.filter fun i : Fin N => A i m ≠ 0)
  let v (m : Fin M) : ℕ := #(univ.filter fun j : Fin N => B m j ≠ 0)
  let area (m : Fin M) : ℕ := u m * v m
  have hdiffA : diffCount A 0 = ∑ m : Fin M, u m := by
    rw [diffCount_eq_sum]
    simp_rw [card_filter, Matrix.zero_apply]
    rw [sum_comm]
    simp only [u, card_filter]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  let σ : Equiv.Perm (Fin M) := Fin.revPerm.trans (Tuple.sort area)
  have hσ_anti : Antitone (area ∘ σ) :=
    (Tuple.monotone_sort area).comp_antitone fun _ _ h => Fin.rev_anti h
  let w (k : ℕ) : ℝ := if hk : k < M then Real.sqrt ((area (σ ⟨k, hk⟩) : ℕ) : ℝ) else 0
  have hw_nn (k : ℕ) : 0 ≤ w k := by
    dsimp only [w]
    split_ifs <;> positivity
  have hw_anti : Antitone w := fun a b hab => by
    dsimp only [w]
    split_ifs with hb ha ha
    · exact Real.sqrt_le_sqrt (by exact_mod_cast hσ_anti (Fin.mk_le_mk.mpr hab))
    · exact absurd (hab.trans_lt hb) ha
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  have hw_sum_le : 2 * ∑ k ∈ range M, w k ≤ ((diffCount A 0 + diffCount B 0 : ℕ) : ℝ) := by
    have hrange : ∑ k ∈ range M, w k = ∑ t : Fin M, Real.sqrt ((area (σ t) : ℕ) : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range w]
      exact sum_congr rfl fun t _ => dite_eq_left t.isLt
    rw [hrange, Equiv.sum_comp σ (fun m => Real.sqrt ((area m : ℕ) : ℝ)), mul_sum, hdiffA,
      diffCount_eq_sum B 0, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
    refine sum_le_sum fun m _ => ?_
    change 2 * Real.sqrt ((u m * v m : ℕ) : ℝ) ≤ (u m : ℝ) + (v m : ℝ)
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    nlinarith [sq_nonneg (Real.sqrt (u m : ℝ) - Real.sqrt (v m : ℝ)),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (u m)), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (v m))]
  have htail : ∀ r ∈ Ico r₀ r₁, C₀ / (r : ℝ) ≤ ∑ k ∈ Ico r M, (w k) ^ 2 := by
    intro r hr
    refine (hrig r hr).trans ?_
    let term (t : Fin M) : Matrix (Fin N) (Fin N) K :=
      vecMulVec (fun i => A i (σ t)) (fun j => B (σ t) j)
    let Head : Finset (Fin M) := univ.filter fun t : Fin M => t.val < r
    let Tail : Finset (Fin M) := univ.filter fun t : Fin M => ¬t.val < r
    let Lr : Matrix (Fin N) (Fin N) K := ∑ t ∈ Head, term t
    have hsplit : A * B = Lr + ∑ t ∈ Tail, term t := by
      rw [show Lr + ∑ t ∈ Tail, term t = ∑ t : Fin M, term t from
        sum_filter_add_sum_filter_not univ (fun t : Fin M => t.val < r) term,
        Equiv.sum_comp σ (fun m => vecMulVec (fun i => A i m) (fun j => B m j))]
      ext i j
      simp only [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
    have hLr_rank : Lr.rank ≤ r :=
      (Matrix.rank_finset_sum_le Head term).trans <|
        (sum_le_card_nsmul Head _ 1 fun t _ => Matrix.rank_vecMulVec_le _ _).trans <| by
          rw [smul_eq_mul, mul_one, Fin.card_filter_val_lt]
          exact min_le_right M r
    let Supp (t : Fin M) : Finset (Fin N × Fin N) :=
      (univ.filter fun i : Fin N => A i (σ t) ≠ 0) ×ˢ (univ.filter fun j : Fin N => B (σ t) j ≠ 0)
    have herr_le : spikyApproxErrorCount H Lr θ ≤ ∑ t ∈ Tail, area (σ t) := by
      refine (card_le_card fun p hp => ?_).trans <| card_biUnion_le.trans_eq
        (sum_congr rfl fun t _ => card_product _ _)
      have hsum_ne : ∑ t ∈ Tail, term t p.1 p.2 ≠ 0 := fun h0 =>
        not_le.mpr (mem_filter.mp hp).2 <| by
          have : (A * B) p.1 p.2 = Lr p.1 p.2 := by
            rw [hsplit, Matrix.add_apply, Matrix.sum_apply, h0, add_zero]
          exact this ▸ happrox p.1 p.2
      obtain ⟨t, ht, ht_ne⟩ := exists_ne_zero_of_sum_ne_zero hsum_ne
      simp only [term, vecMulVec_apply, mul_ne_zero_iff] at ht_ne
      exact mem_biUnion.mpr ⟨t, ht, mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, ht_ne.1⟩, mem_filter.mpr ⟨mem_univ _, ht_ne.2⟩⟩⟩
    have hsum_eq : ((∑ t ∈ Tail, area (σ t) : ℕ) : ℝ) = ∑ k ∈ Ico r M, (w k) ^ 2 := by
      have h1 : ((∑ t ∈ Tail, area (σ t) : ℕ) : ℝ) =
          ∑ t : Fin M, if r ≤ t.val then (w t.val) ^ 2 else 0 := by
        rw [Nat.cast_sum, sum_filter]
        refine sum_congr rfl fun t _ => ?_
        simp only [not_lt, w, dite_eq_left t.isLt, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [h1, Fin.sum_univ_eq_sum_range (fun k => if r ≤ k then (w k) ^ 2 else 0), ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [mem_filter, mem_range, mem_Ico, and_comm]
    rw [← hsum_eq]
    exact_mod_cast (spikyApproxRigidity_le hLr_rank).trans herr_le
  linarith [antitone_tail_sq_sum_log_le_sum hr₀ hr₀₁ hC₀ w hw_nn hw_anti
    (fun k hk => dite_eq_right (not_lt.mpr hk)) htail]

/-- Unbounded-weight `θ`-approximate depth-`2` factorization `A * B + S` (with direct skip wires
`S`) wire lower bound from inverse-rank `spikyApproxRigidity` lower bounds on `[r₀, r₁)`
(`1 ≤ r₀ ≤ r₁`, `0 ≤ C₀`). -/
theorem approx_depthTwo_skip_wires_ge_of_spikyApproxRigidity {K : Type*} [RCLike K]
    {N M r₀ r₁ : ℕ} (hr₀ : 1 ≤ r₀) (hr : r₀ ≤ r₁) {C₀ θ ε : ℝ} (hC₀ : 0 ≤ C₀)
    (hε0 : 0 < ε) (hε1 : ε < 1) (H S : Matrix (Fin N) (Fin N) K)
    (A : Matrix (Fin N) (Fin M) K) (B : Matrix (Fin M) (Fin N) K)
    (happrox : ∀ i j, ‖H i j - (A * B + S) i j‖ ≤ θ)
    (hrig : ∀ r ∈ Ico r₀ r₁, C₀ / (r : ℝ) ≤ (spikyApproxRigidity H r θ : ℝ)) :
    min (ε * C₀ / (r₁ : ℝ))
      (2 * Real.sqrt (1 - ε) * Real.sqrt C₀ * Real.log ((r₁ : ℝ) / (r₀ : ℝ))) ≤
      ((diffCount S 0 + diffCount A 0 + diffCount B 0 : ℕ) : ℝ) := by
  classical
  by_cases hskip : ε * C₀ / (r₁ : ℝ) ≤ (diffCount S 0 : ℝ)
  · exact (min_le_left _ _).trans (hskip.trans (by cast_linarith))
  · push Not at hskip
    let H' : Matrix (Fin N) (Fin N) K := H - S
    have happrox' (i j : Fin N) : ‖H' i j - (A * B) i j‖ ≤ θ := by
      simpa only [H', Matrix.sub_apply, Matrix.add_apply, sub_sub, add_comm ((A * B) i j)] using
        happrox i j
    have hrig' : ∀ r ∈ Ico r₀ r₁,
        ((1 - ε) * C₀) / (r : ℝ) ≤ (spikyApproxRigidity H' r θ : ℝ) := by
      intro r hr_mem
      obtain ⟨L, hL, hLs⟩ := exists_spikyApproxRigidity_eq H' r θ
      have hrig_add : spikyApproxRigidity H r θ ≤ spikyApproxRigidity H' r θ + diffCount S 0 := by
        rw [← hLs, diffCount_eq_card_filter]
        refine (spikyApproxRigidity_le hL).trans <| (card_le_card fun p hp => ?_).trans
          (card_union_le _ _)
        by_cases hSp : S p.1 p.2 = 0
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ p, by
            simpa only [H', Matrix.sub_apply, hSp, sub_zero] using (mem_filter.mp hp).2⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ p, by simpa using hSp⟩)
      have hskip_r : (diffCount S 0 : ℝ) ≤ ε * C₀ / (r : ℝ) :=
        hskip.le.trans <| div_le_div_of_nonneg_left (by positivity)
          (by exact_mod_cast hr₀.trans (mem_Ico.mp hr_mem).1)
          (by exact_mod_cast (mem_Ico.mp hr_mem).2.le)
      have hH_lb := hrig r hr_mem
      have hdiff_div : (1 - ε) * C₀ / (r : ℝ) = C₀ / (r : ℝ) - ε * C₀ / (r : ℝ) := by ring
      cast_linarith [hrig_add, hskip_r, hH_lb, hdiff_div]
    have hfac := approx_depthTwo_factor_wires_ge_of_spikyApproxRigidity hr₀ hr
      (mul_nonneg (by linarith) hC₀) H' A B happrox' hrig'
    rw [Real.sqrt_mul (by linarith : 0 ≤ 1 - ε) C₀, ← mul_assoc] at hfac
    exact (min_le_right _ _).trans (hfac.trans (by cast_linarith))

/-- Unconditional `Ω(√(1 - θ²) N log N)` wire lower bound for unbounded-weight `θ`-approximate
depth-`2` decompositions `A * B + S` of any flat scaled-unitary `N × N` matrix over `[RCLike K]`
in the nondegenerate regime `8 * max 1 (Real.log N) ≤ (1 - θ²) * N`. -/
theorem unitaryFlat_approx_depthTwo_wires_ge {K : Type*} [RCLike K] {N M : ℕ}
    {θ : ℝ} (hN : 8 * max 1 (Real.log (N : ℝ)) ≤ (1 - θ ^ 2) * (N : ℝ))
    {H S : Matrix (Fin N) (Fin N) K}
    (hunit : H.conjTranspose * H = (N : K) • 1) (hflat : ∀ i j, ‖H i j‖ = 1)
    (A : Matrix (Fin N) (Fin M) K) (B : Matrix (Fin M) (Fin N) K)
    (happrox : ∀ i j, ‖H i j - (A * B + S) i j‖ ≤ θ) :
    (1 / 2 : ℝ) * Real.sqrt (1 - θ ^ 2) * (N : ℝ) *
      Real.log ((⌊(1 - θ ^ 2) * (N : ℝ) / (8 * max 1 (Real.log (N : ℝ)))⌋₊ : ℕ) : ℝ) ≤
      ((diffCount S 0 + diffCount A 0 + diffCount B 0 : ℕ) : ℝ) := by
  set δ : ℝ := 1 - θ ^ 2
  have hmax_ge1 : 1 ≤ max 1 (Real.log (N : ℝ)) := le_max_left 1 _
  have hδ_pos : 0 < δ := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hN_pos : 0 < N :=
    Nat.cast_pos.mp (pos_of_mul_pos_right (by linarith : 0 < δ * (N : ℝ)) hδ_pos.le)
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans (happrox ⟨0, hN_pos⟩ ⟨0, hN_pos⟩)
  have hθ1 : θ < 1 := by nlinarith
  have hδ_le1 : δ ≤ 1 := by nlinarith [sq_nonneg θ]
  set r₁ : ℕ := ⌊δ * (N : ℝ) / (8 * max 1 (Real.log (N : ℝ)))⌋₊
  have hr₁_ge1 : 1 ≤ r₁ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_div (by positivity)).mpr hN)
  rcases Nat.eq_or_lt_of_le hr₁_ge1 with h1 | hr₁_ge2
  · rw [← h1, Nat.cast_one, Real.log_one, mul_zero]
    positivity
  have hr₁_le_frac : (r₁ : ℝ) ≤ δ * (N : ℝ) / (8 * max 1 (Real.log (N : ℝ))) :=
    Nat.floor_le (by positivity)
  have hmul_r₁ : 8 * max 1 (Real.log (N : ℝ)) * (r₁ : ℝ) ≤ δ * (N : ℝ) := by
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * max 1 (Real.log (N : ℝ)))).mp hr₁_le_frac]
  have hδN_ge16 : 16 ≤ δ * (N : ℝ) := by nlinarith [(Nat.ofNat_le_cast (α := ℝ)).mpr hr₁_ge2]
  let C₀ : ℝ := (N : ℝ) ^ 2 * δ / 8
  have hrig_Ico : ∀ r ∈ Ico 1 r₁, C₀ / (r : ℝ) ≤ (spikyApproxRigidity H r θ : ℝ) := by
    intro r hr_mem
    obtain ⟨hr1, hrr₁⟩ := mem_Ico.mp hr_mem
    have hr_cond : 2 * (r : ℝ) + δ ≤ δ * (N : ℝ) := by cast_nlinarith [hrr₁, hmul_r₁, hmax_ge1]
    refine le_trans ?_ (unitaryFlat_spikyApproxRigidity_ge hθ0 hθ1 hunit hflat hr_cond).1
    have hden : 4 * ((r : ℝ) + δ) ≤ 8 * (r : ℝ) := by cast_linarith
    rw [show C₀ / (r : ℝ) = (N : ℝ) ^ 2 * δ / (8 * (r : ℝ)) from div_div _ _ _]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  refine le_trans ?_ (approx_depthTwo_skip_wires_ge_of_spikyApproxRigidity le_rfl
    (by omega : 1 ≤ r₁) (by positivity) (ε := 1 / 2) (by norm_num) (by norm_num)
    H S A B happrox hrig_Ico)
  refine le_min ?_ ?_
  · have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast (by omega : 0 < r₁)
    have hbranch1 : (1 / 2 : ℝ) * (N : ℝ) * max 1 (Real.log (N : ℝ)) ≤
        (1 / 2 : ℝ) * C₀ / (r₁ : ℝ) := by
      rw [le_div_iff₀ hr₁_pos]
      dsimp only [C₀]
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hlog_le : Real.log (r₁ : ℝ) ≤ max 1 (Real.log (N : ℝ)) :=
      (Real.log_le_log hr₁_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) N])).trans (le_max_right 1 _)
    have hlog_nn : 0 ≤ Real.log (r₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hr₁_ge1)
    have hsqrt_le1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ_le1
    exact (calc (1 / 2 : ℝ) * Real.sqrt δ * (N : ℝ) * Real.log (r₁ : ℝ)
        ≤ (1 / 2 : ℝ) * 1 * (N : ℝ) * Real.log (r₁ : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * (N : ℝ) * Real.log (r₁ : ℝ) := by ring
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) * max 1 (Real.log (N : ℝ)) := by gcongr).trans hbranch1
  · have hsqrt_eq : 2 * Real.sqrt (1 - 1 / 2) * Real.sqrt C₀ =
        (1 / 2 : ℝ) * Real.sqrt δ * (N : ℝ) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      real_log [C₀, show (0 : ℝ) < (N : ℝ) by exact_mod_cast hN_pos]
    rw [hsqrt_eq, Nat.cast_one, div_one]

end Cslib.ForMathlib.Matrix
end
