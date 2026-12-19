/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.SumRing

/-!
# Bipartite correlation SDP, strong duality, and Kronecker multiplicativity

Formalizes the semidefinite program for
`β*(W) = sup_{‖u_x‖ = 1, ‖v_y‖ = 1} ∑_{x,y} W(x, y) ⟪u_x, v_y⟫`
([Cleve, Slofstra, Unger, Upadhyay, §3][CleveSlofstraUngerUpadhyay2008]): weak and strong duality,
AM–GM dual balancing, exact Kronecker multiplicativity
`bilinearOpt (W₁ ⊗ₖ W₂) = bilinearOpt W₁ * bilinearOpt W₂`, and the XOR-game bridge
`bilinearOpt G.xorWeightMatrix = G.xorBias`.

## Main definitions

* `Cslib.PCP.TwoProverGame.sdpDualFeasible`, `Cslib.PCP.TwoProverGame.sdpPrimalObj`,
  `Cslib.PCP.TwoProverGame.bilinearOpt`: primal/dual bipartite correlation SDP.

## Main results

* `Cslib.PCP.TwoProverGame.sdpPrimalObj_le_sdpDual`: weak SDP duality.
* `Cslib.PCP.TwoProverGame.exists_sdpDual_lt_of_gt`,
  `Cslib.PCP.TwoProverGame.exists_sdpDual_eq_bilinearOpt`: strong SDP duality and dual attainment.
* `Cslib.PCP.TwoProverGame.bilinearOpt_kronecker`: exact Kronecker multiplicativity.
* `Cslib.PCP.TwoProverGame.bilinearOpt_xorWeightMatrix`:
  `bilinearOpt G.xorWeightMatrix = G.xorBias`.

## References

* [R. Cleve, W. Slofstra, F. Unger, S. Upadhyay, *Perfect parallel repetition theorem for quantum
  XOR proof systems*][CleveSlofstraUngerUpadhyay2008]
-/

public section

namespace Cslib.PCP.TwoProverGame

open Matrix Finset Real
open scoped Kronecker MatrixOrder

section BilinearSDP

variable {X Y : Type*}

/-- Dual certificate matrix `[[Diag(a), -W], [-Wᵀ, Diag(b)]]` for the bipartite correlation SDP. -/
private noncomputable def sdpDualMat (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) :
    Matrix (X ⊕ Y) (X ⊕ Y) ℝ :=
  open scoped Classical in
  Matrix.fromBlocks (Matrix.diagonal a) (-W) (-Wᵀ) (Matrix.diagonal b)

/-- Dual feasibility in the CSUU XOR-game SDP: `[[Diag(a), -W], [-Wᵀ, Diag(b)]] ≽ 0`. -/
def sdpDualFeasible [Finite X] [Finite Y] (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) : Prop :=
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  (sdpDualMat W a b).PosSemidef

theorem sdpDualFeasible_iff_posSemidef [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ} :
    sdpDualFeasible W a b ↔
      let _ := Fintype.ofFinite X
      let _ := Fintype.ofFinite Y
      open scoped Classical in
      (Matrix.fromBlocks (Matrix.diagonal a) (-W) (-Wᵀ) (Matrix.diagonal b)).PosSemidef := by
  rfl

/-- Primal correlation objective `∑ x y, W x y * ⟪u x, v y⟫`. -/
noncomputable def sdpPrimalObj [Fintype X] [Fintype Y] (W : Matrix X Y ℝ) {m : ℕ}
    (u : X → EuclideanSpace ℝ (Fin m)) (v : Y → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ x : X, ∑ y : Y, W x y * inner ℝ (u x) (v y)

@[simp] theorem sdpPrimalObj_eq [Fintype X] [Fintype Y] (W : Matrix X Y ℝ) {m : ℕ}
    (u : X → EuclideanSpace ℝ (Fin m)) (v : Y → EuclideanSpace ℝ (Fin m)) :
    sdpPrimalObj W u v = ∑ x : X, ∑ y : Y, W x y * inner ℝ (u x) (v y) := by
  rw [sdpPrimalObj]

private theorem sdpDualMat_dotProduct_mulVec [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    star (Sum.elim f g) ⬝ᵥ (sdpDualMat W a b *ᵥ Sum.elim f g) =
      ∑ x : X, a x * f x ^ 2 + ∑ y : Y, b y * g y ^ 2 -
        2 * ∑ x : X, ∑ y : Y, W x y * f x * g y := by
  classical
  simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    sdpDualMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  sum_ring

private theorem sdpDualFeasible.eval_nonneg [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) (f : X → ℝ) (g : Y → ℝ) :
    0 ≤ ∑ x : X, a x * f x ^ 2 + ∑ y : Y, b y * g y ^ 2 -
      2 * ∑ x : X, ∑ y : Y, W x y * f x * g y := by
  have hpsd : (sdpDualMat W a b).PosSemidef := by
    rw [sdpDualFeasible] at h
    convert h
  simpa only [sdpDualMat_dotProduct_mulVec] using
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Sum.elim f g)

theorem sdpDualFeasible.nonneg_left [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) (x : X) : 0 ≤ a x := by
  classical
  simpa [sdpDualMat] using h.diag_nonneg (i := Sum.inl x)

theorem sdpDualFeasible.nonneg_right [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) (y : Y) : 0 ≤ b y := by
  classical
  simpa [sdpDualMat] using h.diag_nonneg (i := Sum.inr y)

private theorem sum_le_of_norm_le_one {ι : Type*} [Fintype ι] {m : ℕ}
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (u : ι → EuclideanSpace ℝ (Fin m))
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    (∑ k : Fin m, ∑ i : ι, c i * (u i).ofLp k ^ 2) ≤ ∑ i : ι, c i := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  have hnorm : ∑ k : Fin m, (u i).ofLp k ^ 2 ≤ 1 := by
    have hsq : ‖u i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u i), hu i]
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hsq
  exact (mul_le_mul_of_nonneg_left hnorm (hc i)).trans_eq (mul_one _)

/-- **Weak SDP duality**: every dual certificate `(a, b)` bounds `sdpPrimalObj W u v` by
`(∑ a + ∑ b) / 2` for vectors of norm at most `1`. -/
theorem sdpPrimalObj_le_sdpDual [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) {m : ℕ} (u : X → EuclideanSpace ℝ (Fin m))
    (v : Y → EuclideanSpace ℝ (Fin m)) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    sdpPrimalObj W u v ≤ ((∑ x : X, a x) + ∑ y : Y, b y) / 2 := by
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    sub_nonneg.mp (h.eval_nonneg (fun x => (u x).ofLp k) (fun y => (v y).ofLp k))
  have hlhs : (∑ k : Fin m, 2 * ∑ x : X, ∑ y : Y, W x y * (u x).ofLp k * (v y).ofLp k) =
      2 * sdpPrimalObj W u v := by
    sum_ring [sdpPrimalObj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [hlhs, Finset.sum_add_distrib] at hsum
  linarith [sum_le_of_norm_le_one h.nonneg_left u hu, sum_le_of_norm_le_one h.nonneg_right v hv]

private theorem sdpDualFeasible.of_eval_nonneg [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : ∀ (f : X → ℝ) (g : Y → ℝ),
      0 ≤ ∑ x : X, a x * f x ^ 2 + ∑ y : Y, b y * g y ^ 2 -
        2 * ∑ x : X, ∑ y : Y, W x y * f x * g y) :
    sdpDualFeasible W a b := by
  classical
  have hpsd : (sdpDualMat W a b).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [sdpDualMat, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.diagonal_transpose], fun z => ?_⟩
    have hrep : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := funext fun p => by cases p <;> rfl
    rw [hrep, sdpDualMat_dotProduct_mulVec]
    exact h _ _
  rw [sdpDualFeasible]
  convert hpsd

/-- Quadratic-form characterization of `sdpDualFeasible`: `[[Diag(a), -W], [-Wᵀ, Diag(b)]] ≽ 0`
holds iff `2 ∑_{x,y} W_{xy} f_x g_y ≤ ∑_x a_x f_x² + ∑_y b_y g_y²` for all real vectors `f, g`. -/
theorem sdpDualFeasible_iff_eval_nonneg [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ} :
    sdpDualFeasible W a b ↔
      ∀ (f : X → ℝ) (g : Y → ℝ),
        0 ≤ ∑ x : X, a x * f x ^ 2 + ∑ y : Y, b y * g y ^ 2 -
          2 * ∑ x : X, ∑ y : Y, W x y * f x * g y :=
  ⟨fun h => h.eval_nonneg, sdpDualFeasible.of_eval_nonneg⟩

theorem sdpDualFeasible.neg [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) : sdpDualFeasible (-W) a b := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  exact sdpDualFeasible.of_eval_nonneg fun f g => by
    simpa [neg_mul, mul_neg, neg_sq] using h.eval_nonneg f (-g)

theorem sdpDualFeasible.kronecker {X₁ Y₁ X₂ Y₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    {W₁ : Matrix X₁ Y₁ ℝ} {a₁ : X₁ → ℝ} {b₁ : Y₁ → ℝ}
    {W₂ : Matrix X₂ Y₂ ℝ} {a₂ : X₂ → ℝ} {b₂ : Y₂ → ℝ}
    (h₁ : sdpDualFeasible W₁ a₁ b₁) (h₂ : sdpDualFeasible W₂ a₂ b₂) :
    sdpDualFeasible (W₁ ⊗ₖ W₂) (fun x => a₁ x.1 * a₂ x.2) (fun y => b₁ y.1 * b₂ y.2) := by
  classical
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  let Q : Matrix ((X₁ ⊕ Y₁) × (X₂ ⊕ Y₂)) ((X₁ ⊕ Y₁) × (X₂ ⊕ Y₂)) ℝ :=
    (1 / 2 : ℝ) • ((sdpDualMat (-W₁) a₁ b₁ ⊗ₖ sdpDualMat W₂ a₂ b₂) +
      (sdpDualMat W₁ a₁ b₁ ⊗ₖ sdpDualMat (-W₂) a₂ b₂))
  have hQ : Q.PosSemidef :=
    ((Matrix.PosSemidef.kronecker h₁.neg h₂).add
      (Matrix.PosSemidef.kronecker h₁ h₂.neg)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let emb : (X₁ × X₂) ⊕ (Y₁ × Y₂) → (X₁ ⊕ Y₁) × (X₂ ⊕ Y₂)
    | Sum.inl x => (Sum.inl x.1, Sum.inl x.2)
    | Sum.inr y => (Sum.inr y.1, Sum.inr y.2)
  have heq : Q.submatrix emb emb =
      sdpDualMat (W₁ ⊗ₖ W₂) (fun x => a₁ x.1 * a₂ x.2) (fun y => b₁ y.1 * b₂ y.2) := by
    ext p q
    cases p <;> cases q <;> simp [Q, emb, sdpDualMat, Matrix.diagonal_apply, Prod.ext_iff]
    · split_ifs <;> simp_all
      ring
    · ring
    · ring
    · split_ifs <;> simp_all
      ring
  rw [sdpDualFeasible, ← heq]
  exact hQ.submatrix emb

theorem sdpDualFeasible.rescale [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) {c : ℝ} (hc : 0 < c) :
    sdpDualFeasible W (c • a) (c⁻¹ • b) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  refine sdpDualFeasible.of_eval_nonneg fun f g => ?_
  have hz := h.eval_nonneg (fun x => √c * f x) (fun y => (√c)⁻¹ * g y)
  have hsq : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hinv : √c * (√c)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne'
  have h1 (x : X) : a x * (√c * f x) ^ 2 = (c • a) x * f x ^ 2 := by
    rw [mul_pow, hsq, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 (y : Y) : b y * ((√c)⁻¹ * g y) ^ 2 = (c⁻¹ • b) y * g y ^ 2 := by
    rw [mul_pow, inv_pow, hsq, Pi.smul_apply, smul_eq_mul]
    ring
  have h3 (x : X) (y : Y) : W x y * (√c * f x) * ((√c)⁻¹ * g y) = W x y * f x * g y := by
    linear_combination W x y * f x * g y * hinv
  simpa only [h1, h2, h3] using hz

/-- **AM–GM dual balancing**
([Cleve, Slofstra, Unger, Upadhyay, §3][CleveSlofstraUngerUpadhyay2008]):
any dual certificate with objective at most `t` rescales to a balanced certificate with
`∑ a' ≤ t` and `∑ b' ≤ t`. -/
theorem exists_balanced_sdpDual [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) {t : ℝ}
    (hle : ((∑ x : X, a x) + ∑ y : Y, b y) / 2 ≤ t) :
    ∃ a' : X → ℝ, ∃ b' : Y → ℝ,
      sdpDualFeasible W a' b' ∧ (∑ x : X, a' x) ≤ t ∧ (∑ y : Y, b' y) ≤ t := by
  classical
  set A : ℝ := ∑ x : X, a x
  set B : ℝ := ∑ y : Y, b y
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun x _ => h.nonneg_left x
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun y _ => h.nonneg_right y
  have ht_nn : 0 ≤ t := by linarith
  by_cases h0 : A = 0 ∨ B = 0
  · have hW0 : W = 0 := by
      ext x y
      have hnorm := h.norm_apply_le_sqrt_mul_sqrt (Sum.inl x) (Sum.inr y)
      simp only [sdpDualMat, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.diagonal_apply_eq,
        Real.norm_eq_abs, RCLike.re_to_real, abs_neg] at hnorm
      have hzero : √(a x) * √(b y) = 0 := by
        rcases h0 with hA0 | hB0
        · rw [(Finset.sum_eq_zero_iff_of_nonneg fun x' _ => h.nonneg_left x').mp
            hA0 x (Finset.mem_univ x), Real.sqrt_zero, zero_mul]
        · rw [(Finset.sum_eq_zero_iff_of_nonneg fun y' _ => h.nonneg_right y').mp
            hB0 y (Finset.mem_univ y), Real.sqrt_zero, mul_zero]
      exact abs_eq_zero.mp (le_antisymm (hnorm.trans_eq hzero) (abs_nonneg _))
    exact ⟨0, 0, hW0 ▸ sdpDualFeasible.of_eval_nonneg fun _ _ => by simp,
      by simp [ht_nn], by simp [ht_nn]⟩
  · push Not at h0
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm h0.1)
    have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm h0.2)
    have hscale (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : √(v / u) * u = √(u * v) := by
      rw [Real.sqrt_div hv.le, Real.sqrt_mul hu.le, div_mul_eq_mul_div,
        div_eq_iff (Real.sqrt_pos.mpr hu).ne']
      linear_combination -√v * Real.mul_self_sqrt hu.le
    have hgm : √(A * B) ≤ t := (Real.sqrt_le_left ht_nn).mpr (by nlinarith [sq_nonneg (A - B)])
    refine ⟨√(B / A) • a, (√(B / A))⁻¹ • b, h.rescale (Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)),
      ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact (hscale A B hA_pos hB_pos).trans_le hgm
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [← Real.sqrt_inv, inv_div, hscale B A hB_pos hA_pos, mul_comm B A]
      exact hgm

variable [Fintype X] [Fintype Y]

/-- Maximum bipartite correlation value `β*(W) = sup_{‖u_x‖ = 1, ‖v_y‖ = 1} ∑ x y, W x y ⟪u_x, v_y⟫`
realized over Euclidean space of dimension `|X| + |Y|`. -/
noncomputable def bilinearOpt (W : Matrix X Y ℝ) : ℝ :=
  ⨆ (p : (X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1) ×
      (Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1)),
    ∑ x : X, ∑ y : Y, W x y * inner ℝ (p.1 x : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))))
      (p.2 y)

theorem bilinearOpt_eq_ciSup (W : Matrix X Y ℝ) :
    bilinearOpt W =
      ⨆ (p : (X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1) ×
          (Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1)),
        ∑ x : X, ∑ y : Y, W x y *
          inner ℝ (p.1 x : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) (p.2 y) := by
  rfl

private abbrev VecSpace (X Y : Type*) [Fintype X] [Fintype Y] :=
  EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))

private noncomputable abbrev UnitSphere (X Y : Type*) [Fintype X] [Fintype Y] :=
  Metric.sphere (0 : VecSpace X Y) 1

private theorem bddAbove_bilinear_sphere (W : Matrix X Y ℝ) :
    BddAbove (Set.range fun p : (X → UnitSphere X Y) × (Y → UnitSphere X Y) =>
      ∑ x : X, ∑ y : Y, W x y * inner ℝ (p.1 x : VecSpace X Y) (p.2 y)) := by
  have : CompactSpace (UnitSphere X Y) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (Set.image_univ ▸ isCompact_univ.image (by fun_prop)).bddAbove

private theorem bilinearOpt_eq_zero_of_isEmpty {X Y : Type*} [Fintype X] [Fintype Y]
    (h : IsEmpty (X ⊕ Y)) (W : Matrix X Y ℝ) : bilinearOpt W = 0 := by
  have : Nonempty ((X → UnitSphere X Y) × (Y → UnitSphere X Y)) :=
    ⟨(fun x => h.elim (Sum.inl x), fun y => h.elim (Sum.inr y))⟩
  have h0 : ∀ p : (X → UnitSphere X Y) × (Y → UnitSphere X Y),
      ∑ x : X, ∑ y : Y, W x y * inner ℝ (p.1 x : VecSpace X Y) (p.2 y) = 0 :=
    fun _ => Finset.sum_eq_zero fun x _ => h.elim (Sum.inl x)
  simp only [bilinearOpt, h0, ciSup_const]

theorem exists_bilinearOpt_attained (W : Matrix X Y ℝ) :
    ∃ (u : X → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))))
      (v : Y → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))),
      (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧ sdpPrimalObj W u v = bilinearOpt W := by
  rcases isEmpty_or_nonempty (X ⊕ Y) with hE | _
  · refine ⟨fun x => hE.elim (Sum.inl x), fun y => hE.elim (Sum.inr y),
      fun x => hE.elim (Sum.inl x), fun y => hE.elim (Sum.inr y), ?_⟩
    rw [bilinearOpt_eq_zero_of_isEmpty hE]
    exact Finset.sum_eq_zero fun x _ => hE.elim (Sum.inl x)
  have : Nonempty (UnitSphere X Y) :=
    ⟨⟨EuclideanSpace.single ⟨0, Fintype.card_pos⟩ 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩⟩
  have : CompactSpace (UnitSphere X Y) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨⟨u₀, v₀⟩, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (by fun_prop : Continuous fun p : (X → UnitSphere X Y) × (Y → UnitSphere X Y) =>
      ∑ x : X, ∑ y : Y, W x y * inner ℝ (p.1 x : VecSpace X Y) (p.2 y)).continuousOn
  exact ⟨fun x => (u₀ x).val, fun y => (v₀ y).val,
    fun x => mem_sphere_zero_iff_norm.mp (u₀ x).property,
    fun y => mem_sphere_zero_iff_norm.mp (v₀ y).property,
    le_antisymm (le_ciSup (bddAbove_bilinear_sphere W) (u₀, v₀))
      (ciSup_le fun p => isMaxOn_iff.mp hmax p (Set.mem_univ p))⟩

private theorem sdpPrimalObj_unit_le_bilinearOpt (W : Matrix X Y ℝ)
    (u : X → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))))
    (v : Y → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))))
    (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ y, ‖v y‖ = 1) :
    sdpPrimalObj W u v ≤ bilinearOpt W :=
  le_ciSup (bddAbove_bilinear_sphere W)
    (fun x => ⟨u x, mem_sphere_zero_iff_norm.mpr (hu x)⟩,
     fun y => ⟨v y, mem_sphere_zero_iff_norm.mpr (hv y)⟩)

theorem sdpPrimalObj_le_bilinearOpt (W : Matrix X Y ℝ) {m : ℕ}
    (u : X → EuclideanSpace ℝ (Fin m)) (v : Y → EuclideanSpace ℝ (Fin m))
    (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    sdpPrimalObj W u v ≤ bilinearOpt W := by
  obtain ⟨u', v', hu', hv', hinner⟩ := exists_fin_unit_vectors_of_norm_le_one u v hu hv
  have hsum : sdpPrimalObj W u v = sdpPrimalObj W u' v' :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hinner x y]
  exact hsum ▸ sdpPrimalObj_unit_le_bilinearOpt W u' v' hu' hv'

theorem bilinearOpt_nonneg (W : Matrix X Y ℝ) : 0 ≤ bilinearOpt W := by
  by_cases hXY : Nonempty (X ⊕ Y)
  · let e : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))) :=
      EuclideanSpace.single ⟨0, Fintype.card_pos⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have hpos := sdpPrimalObj_le_bilinearOpt W (fun _ => e) (fun _ => e)
      (fun _ => he.le) (fun _ => he.le)
    have hneg := sdpPrimalObj_le_bilinearOpt W (fun _ => -e) (fun _ => e)
      (fun _ => by simpa [norm_neg] using he.le) (fun _ => he.le)
    have hopp : sdpPrimalObj W (fun _ => -e) (fun _ => e) =
        -sdpPrimalObj W (fun _ => e) (fun _ => e) := by
      simp only [sdpPrimalObj, inner_neg_left, mul_neg, Finset.sum_neg_distrib]
    linarith
  · rw [bilinearOpt_eq_zero_of_isEmpty (not_nonempty_iff.mp hXY)]

private def traceOnePSD (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℝ) :=
  {Z | Z.PosSemidef ∧ Z.trace = 1}

private theorem isCompact_traceOnePSD (ι : Type*) [Fintype ι] :
    Convex ℝ (traceOnePSD ι) ∧ IsCompact (traceOnePSD ι) := by
  classical
  have hB_conv : Convex ℝ (traceOnePSD ι) :=
    fun Z₁ ⟨h1_psd, h1_tr⟩ Z₂ ⟨h2_psd, h2_tr⟩ c d hc hd hcd =>
      ⟨(h1_psd.smul hc).add (h2_psd.smul hd), by
        simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, h1_tr, h2_tr]
        linarith⟩
  have hB_closed : IsClosed (traceOnePSD ι) :=
    isClosed_setOfPred_posSemidef.inter
      (isClosed_eq (f := fun Z : Matrix ι ι ℝ => ∑ i : ι, Z i i) (by fun_prop) continuous_const)
  have hB_sub : traceOnePSD ι ⊆
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
    rintro Z ⟨hZ_psd, hZ_tr⟩ i _ j _
    have hdiag_le (k : ι) : Z k k ≤ 1 :=
      hZ_tr ▸ Finset.single_le_sum (fun k' _ => hZ_psd.diag_nonneg (i := k')) (Finset.mem_univ k)
    have hnorm := hZ_psd.norm_apply_le_sqrt_mul_sqrt i j
    simp only [Real.norm_eq_abs, RCLike.re_to_real] at hnorm
    refine abs_le.mp (hnorm.trans ?_)
    simpa using mul_le_mul (Real.sqrt_le_one.mpr (hdiag_le i))
      (Real.sqrt_le_one.mpr (hdiag_le j)) (Real.sqrt_nonneg _) zero_le_one
  exact ⟨hB_conv, (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc).of_isClosed_subset hB_closed hB_sub⟩

private theorem clm_prod_pi_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ((ι → ℝ) × ℝ) →L[ℝ] ℝ) (d : ι → ℝ) (r : ℝ) :
    f (d, r) = (∑ i : ι, f (Pi.single (M := fun _ => ℝ) i 1, 0) * d i) + f (0, 1) * r := by
  have hsplit : (d, r) = (d, (0 : ℝ)) + r • ((0 : ι → ℝ), (1 : ℝ)) := Prod.ext (by simp) (by simp)
  have hd : (d, (0 : ℝ)) = ∑ i : ι, d i • (Pi.single (M := fun _ => ℝ) i (1 : ℝ), (0 : ℝ)) :=
    Prod.ext (funext fun j => by simp [Prod.fst_sum, Pi.single_apply]) (by simp [Prod.snd_sum])
  rw [hsplit, map_add, hd, map_sum, map_smul, smul_eq_mul, mul_comm r]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

private theorem sdpDualFeasible_of_traceOne_sep (W : Matrix X Y ℝ)
    {c : (X ⊕ Y) → ℝ} {α s : ℝ} (hα : 0 < α)
    (hsep : ∀ Z ∈ traceOnePSD (X ⊕ Y),
      (∑ i : X ⊕ Y, c i * Z i i) + α * ∑ x : X, ∑ y : Y, W x y * Z (Sum.inl x) (Sum.inr y) < s) :
    sdpDualFeasible W (fun x => 2 * ((s - c (Sum.inl x)) / α))
      (fun y => 2 * ((s - c (Sum.inr y)) / α)) := by
  let ι := X ⊕ Y
  let m : ι → ℝ := fun i => (s - c i) / α
  refine sdpDualFeasible.of_eval_nonneg fun f g => ?_
  let v : ι → ℝ := Sum.elim f g
  let nv : ℝ := ∑ i : ι, v i ^ 2
  have hnv_nn : 0 ≤ nv := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  rcases hnv_nn.eq_or_lt with hnv0 | hnv_pos
  · have hv0 (i : ι) : v i = 0 := sq_eq_zero_iff.mp <| le_antisymm
      ((Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i)).trans hnv0.symm.le)
      (sq_nonneg _)
    simp [show ∀ x, f x = 0 from fun x => hv0 (Sum.inl x),
      show ∀ y, g y = 0 from fun y => hv0 (Sum.inr y)]
  · let Zv : Matrix ι ι ℝ := nv⁻¹ • Matrix.vecMulVec v (star v)
    have hZv_mem : Zv ∈ traceOnePSD ι :=
      ⟨(Matrix.posSemidef_vecMulVec_self_star v).smul (inv_nonneg.mpr hnv_pos.le), by
        simp only [Zv, Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.vecMulVec_apply,
          star_trivial, smul_eq_mul, ← sq, ← Finset.mul_sum, nv, inv_mul_cancel₀ hnv_pos.ne']⟩
    have h2αm (i : ι) (r : ℝ) : α * (2 * m i * r) = 2 * (s - c i) * r := by
      rw [← mul_assoc, mul_left_comm α, mul_div_cancel₀ _ hα.ne']
    have hZv (r : ℝ) (i j : ι) : r * Zv i j * nv = r * (v i * v j) := by
      simp only [Zv, Matrix.smul_apply, Matrix.vecMulVec_apply, star_trivial, smul_eq_mul]
      rw [mul_assoc r, mul_right_comm nv⁻¹, inv_mul_cancel₀ hnv_pos.ne', one_mul]
    have hcomb :
        α * ((∑ x : X, 2 * m (Sum.inl x) * f x ^ 2) + (∑ y : Y, 2 * m (Sum.inr y) * g y ^ 2) -
            2 * ∑ x : X, ∑ y : Y, W x y * f x * g y) =
          2 * (s * nv - ((∑ i : ι, c i * Zv i i) +
            α * ∑ x : X, ∑ y : Y, W x y * Zv (Sum.inl x) (Sum.inr y)) * nv) := by
      rw [add_mul, mul_assoc α (∑ x : X, _)]
      simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_mul, hZv, h2αm]
      sum_ring [ι, nv, Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr]
    have hlt := mul_lt_mul_of_pos_right (hsep Zv hZv_mem) hnv_pos
    exact nonneg_of_mul_nonneg_right (by linarith) hα

/-- **SDP strong duality (strictly separating above `β*(W)`)** via Hahn–Banach separation on the
compact convex trace-1 slice of the positive semidefinite cone: for every `t > bilinearOpt W`,
there exists a dual certificate `(a, b)` with `(∑ a + ∑ b) / 2 < t`. -/
theorem exists_sdpDual_lt_of_gt (W : Matrix X Y ℝ) {t : ℝ}
    (ht : bilinearOpt W < t) :
    ∃ (a : X → ℝ) (b : Y → ℝ), sdpDualFeasible W a b ∧ ((∑ x : X, a x) + ∑ y : Y, b y) / 2 < t := by
  classical
  have ht_pos : 0 < t := (bilinearOpt_nonneg W).trans_lt ht
  rcases isEmpty_or_nonempty (X ⊕ Y) with hE | _
  · exact ⟨0, 0,
      (show W = 0 from Matrix.ext fun x _ => hE.elim (Sum.inl x)) ▸
        sdpDualFeasible.of_eval_nonneg fun _ _ => by simp,
      by simpa using ht_pos⟩
  let ι := X ⊕ Y
  obtain ⟨hB_conv, hB_compact⟩ := isCompact_traceOnePSD ι
  let Φ : Matrix ι ι ℝ →L[ℝ] ((ι → ℝ) × ℝ) :=
    { toFun := fun Z => (fun i => Z i i, ∑ x : X, ∑ y : Y, W x y * Z (Sum.inl x) (Sum.inr y))
      map_add' := fun _ _ => Prod.ext (funext fun _ => by simp)
        (by simp [mul_add, Finset.sum_add_distrib])
      map_smul' := fun _ _ => Prod.ext (funext fun _ => by simp)
        (by sum_ring [Prod.smul_snd, RingHom.id_apply, smul_eq_mul, Matrix.smul_apply])
      cont := by fun_prop }
  let n : ℝ := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hq_not : (fun _ : ι => n⁻¹, t * n⁻¹) ∉ Φ '' traceOnePSD ι := by
    rintro ⟨Z, ⟨hZ_psd, _⟩, hΦZ⟩
    obtain ⟨hZ_diag, hZ_obj⟩ := Prod.mk.inj hΦZ
    obtain ⟨u, v, hu, hv, huv⟩ := exists_fin_unit_vectors_of_posSemidef (hZ_psd.smul hn_pos.le)
      fun i => by simp [congrFun hZ_diag i, mul_inv_cancel₀ hn_pos.ne']
    have hle := sdpPrimalObj_unit_le_bilinearOpt W u v hu hv
    have hmul : sdpPrimalObj W u v = n * (t * n⁻¹) := by
      rw [← hZ_obj]
      simp_rw [sdpPrimalObj, huv]
      sum_ring [Matrix.smul_apply, smul_eq_mul]
    rw [mul_comm t n⁻¹, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    linarith
  obtain ⟨f, s, hfS, hfq⟩ := geometric_hahn_banach_closed_point
    (hB_conv.linear_image Φ.toLinearMap) (hB_compact.image Φ.continuous).isClosed hq_not
  let c : ι → ℝ := fun i => f (Pi.single (M := fun _ => ℝ) i 1, 0)
  let α : ℝ := f (0, 1)
  have hf_eq (d : ι → ℝ) (r : ℝ) : f (d, r) = (∑ i : ι, c i * d i) + α * r :=
    clm_prod_pi_eq f d r
  let Z₀ : Matrix ι ι ℝ := n⁻¹ • 1
  have hZ₀_mem : Z₀ ∈ traceOnePSD ι :=
    ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr hn_pos.le), by simp [Z₀, n]⟩
  have hf0 : (∑ i : ι, c i * n⁻¹) + α * 0 < s := by
    have hΦ0 : Φ Z₀ = (fun _ => n⁻¹, 0) :=
      Prod.ext (funext fun i => by simp [Φ, Z₀]) (by simp [Φ, Z₀])
    simpa only [hΦ0, hf_eq] using hfS (Φ Z₀) ⟨Z₀, hZ₀_mem, rfl⟩
  rw [hf_eq] at hfq
  have hα_pos : 0 < α :=
    (mul_pos_iff_of_pos_right (mul_pos ht_pos (inv_pos.mpr hn_pos))).mp (by linarith)
  refine ⟨fun x => 2 * ((s - c (Sum.inl x)) / α), fun y => 2 * ((s - c (Sum.inr y)) / α),
    sdpDualFeasible_of_traceOne_sep W hα_pos fun Z hZ => by
      simpa only [Φ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hf_eq] using
        hfS (Φ Z) ⟨Z, hZ, rfl⟩,
    ?_⟩
  have hsum : ((∑ x : X, 2 * ((s - c (Sum.inl x)) / α)) +
      ∑ y : Y, 2 * ((s - c (Sum.inr y)) / α)) / 2 = (n * s - ∑ i : ι, c i) / α := by
    have hcard : n * s = ∑ _ : ι, s := by simp [n]
    sum_ring [hcard, ι, Fintype.sum_sum_type, sub_div]
  have hfq_mul := mul_lt_mul_of_pos_right hfq hn_pos
  have hc_mul : ((∑ i : ι, c i * n⁻¹) + α * (t * n⁻¹)) * n = (∑ i : ι, c i) + α * t := by
    sum_ring [mul_assoc, inv_mul_cancel₀ hn_pos.ne']
  rw [hsum, div_lt_iff₀ hα_pos]
  linarith

/-- **SDP strong duality with dual attainment** for bipartite correlation optimization: there exists
a dual certificate `(a, b)` achieving exact objective `bilinearOpt W`. -/
theorem exists_sdpDual_eq_bilinearOpt (W : Matrix X Y ℝ) :
    ∃ (a : X → ℝ) (b : Y → ℝ),
      sdpDualFeasible W a b ∧ ((∑ x : X, a x) + ∑ y : Y, b y) / 2 = bilinearOpt W := by
  classical
  let M : ℝ := 2 * (bilinearOpt W + 1)
  obtain ⟨a₀, b₀, h0_feas, h0_lt⟩ :=
    exists_sdpDual_lt_of_gt W (by linarith : bilinearOpt W < bilinearOpt W + 1)
  let D : Set ((X → ℝ) × (Y → ℝ)) :=
    {ab | sdpDualFeasible W ab.1 ab.2 ∧ (∑ x : X, ab.1 x) + ∑ y : Y, ab.2 y ≤ M}
  have hD_closed : IsClosed D := by
    have hfeas : IsClosed {ab : (X → ℝ) × (Y → ℝ) | sdpDualFeasible W ab.1 ab.2} := by
      simp_rw [sdpDualFeasible_iff_eval_nonneg, Set.ofPred_forall]
      exact isClosed_iInter fun f => isClosed_iInter fun g =>
        isClosed_le continuous_const (by fun_prop)
    exact hfeas.inter
      (isClosed_le (f := fun ab : (X → ℝ) × (Y → ℝ) => (∑ x : X, ab.1 x) + ∑ y : Y, ab.2 y)
        (by fun_prop) continuous_const)
  have hD_compact : IsCompact D := by
    refine ((isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := M)).prod
      (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := M))).of_isClosed_subset
      hD_closed fun ⟨a, b⟩ ⟨hfeas, hsum⟩ => ?_
    have hA : ∑ x : X, a x ≤ M := by
      linarith [Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => hfeas.nonneg_right y]
    have hB : ∑ y : Y, b y ≤ M := by
      linarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => hfeas.nonneg_left x]
    exact ⟨fun x _ => ⟨hfeas.nonneg_left x,
        (Finset.single_le_sum (fun x' _ => hfeas.nonneg_left x') (Finset.mem_univ x)).trans hA⟩,
      fun y _ => ⟨hfeas.nonneg_right y,
        (Finset.single_le_sum (fun y' _ => hfeas.nonneg_right y') (Finset.mem_univ y)).trans hB⟩⟩
  obtain ⟨⟨a, b⟩, ⟨hab_feas, _⟩, hmin⟩ :=
    hD_compact.exists_isMinOn ⟨(a₀, b₀), h0_feas, by linarith⟩
      (by fun_prop : Continuous fun ab : (X → ℝ) × (Y → ℝ) =>
        ((∑ x : X, ab.1 x) + ∑ y : Y, ab.2 y) / 2).continuousOn
  refine ⟨a, b, hab_feas, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ_pos : 0 < min ε 1 := lt_min hε zero_lt_one
    obtain ⟨a', b', h'_feas, h'_lt⟩ :=
      exists_sdpDual_lt_of_gt W (by linarith : bilinearOpt W < bilinearOpt W + min ε 1)
    have hle := isMinOn_iff.mp hmin (a', b') ⟨h'_feas, by linarith [min_le_right ε 1]⟩
    linarith [min_le_left ε 1]
  · obtain ⟨u, v, hu, hv, hopt⟩ := exists_bilinearOpt_attained W
    exact hopt ▸ sdpPrimalObj_le_sdpDual hab_feas u v (fun x => (hu x).le) (fun y => (hv y).le)

private theorem bilinearOpt_submatrix_le {X' Y' : Type*} [Fintype X'] [Fintype Y']
    (W : Matrix X Y ℝ) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    bilinearOpt (W.submatrix eX eY) ≤ bilinearOpt W := by
  obtain ⟨u', v', hu', hv', hopt'⟩ := exists_bilinearOpt_attained (W.submatrix eX eY)
  have hsum : sdpPrimalObj (W.submatrix eX eY) u' v' =
      sdpPrimalObj W (fun x => u' (eX.symm x)) (fun y => v' (eY.symm y)) := by
    simp only [sdpPrimalObj, Matrix.submatrix_apply]
    exact Fintype.sum_equiv eX _ _ fun x' => Fintype.sum_equiv eY _ _ fun y' => by simp
  rw [← hopt', hsum]
  exact sdpPrimalObj_le_bilinearOpt W _ _ (fun x => (hu' _).le) (fun y => (hv' _).le)

theorem bilinearOpt_submatrix {X' Y' : Type*} [Fintype X'] [Fintype Y']
    (W : Matrix X Y ℝ) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    bilinearOpt (W.submatrix eX eY) = bilinearOpt W := by
  refine le_antisymm (bilinearOpt_submatrix_le W eX eY) ?_
  have hW : (W.submatrix eX eY).submatrix eX.symm eY.symm = W := by
    ext x y
    simp
  simpa only [hW] using bilinearOpt_submatrix_le (W.submatrix eX eY) eX.symm eY.symm

/-- **Tensor-product multiplicativity of bipartite correlation optimization**:
`bilinearOpt (W₁ ⊗ₖ W₂) = bilinearOpt W₁ · bilinearOpt W₂` for any finite real matrices `W₁, W₂`
([Cleve, Slofstra, Unger, Upadhyay, §3][CleveSlofstraUngerUpadhyay2008]). -/
theorem bilinearOpt_kronecker {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (W₁ : Matrix X₁ Y₁ ℝ) (W₂ : Matrix X₂ Y₂ ℝ) :
    bilinearOpt (W₁ ⊗ₖ W₂) = bilinearOpt W₁ * bilinearOpt W₂ := by
  apply le_antisymm
  · obtain ⟨u, v, hu, hv, hopt⟩ := exists_bilinearOpt_attained (W₁ ⊗ₖ W₂)
    obtain ⟨a₁, b₁, h₁, heq₁⟩ := exists_sdpDual_eq_bilinearOpt W₁
    obtain ⟨a₂, b₂, h₂, heq₂⟩ := exists_sdpDual_eq_bilinearOpt W₂
    obtain ⟨a₁', b₁', h₁', ha₁', hb₁'⟩ := exists_balanced_sdpDual h₁ heq₁.le
    obtain ⟨a₂', b₂', h₂', ha₂', hb₂'⟩ := exists_balanced_sdpDual h₂ heq₂.le
    have hweak := sdpPrimalObj_le_sdpDual (h₁'.kronecker h₂') u v
      (fun x => (hu x).le) (fun y => (hv y).le)
    have ha_sum : (∑ x : X₁ × X₂, a₁' x.1 * a₂' x.2) ≤ bilinearOpt W₁ * bilinearOpt W₂ := by
      rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
      exact mul_le_mul ha₁' ha₂'
        (Finset.sum_nonneg fun x₂ _ => h₂'.nonneg_left x₂) (bilinearOpt_nonneg W₁)
    have hb_sum : (∑ y : Y₁ × Y₂, b₁' y.1 * b₂' y.2) ≤ bilinearOpt W₁ * bilinearOpt W₂ := by
      rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
      exact mul_le_mul hb₁' hb₂'
        (Finset.sum_nonneg fun y₂ _ => h₂'.nonneg_right y₂) (bilinearOpt_nonneg W₁)
    linarith
  · obtain ⟨u₁, v₁, hu₁, hv₁, hopt₁⟩ := exists_bilinearOpt_attained W₁
    obtain ⟨u₂, v₂, hu₂, hv₂, hopt₂⟩ := exists_bilinearOpt_attained W₂
    let d₁ := Fintype.card (X₁ ⊕ Y₁)
    let d₂ := Fintype.card (X₂ ⊕ Y₂)
    let e : (Fin d₁ × Fin d₂) ≃ Fin (d₁ * d₂) := Fintype.equivFinOfCardEq (by simp)
    let tens (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
        EuclideanSpace ℝ (Fin (d₁ * d₂)) :=
      WithLp.toLp 2 fun k => a.ofLp (e.symm k).1 * b.ofLp (e.symm k).2
    have htens_inner (a₁ b₁ : EuclideanSpace ℝ (Fin d₁)) (a₂ b₂ : EuclideanSpace ℝ (Fin d₂)) :
        inner ℝ (tens a₁ a₂) (tens b₁ b₂) = inner ℝ a₁ b₁ * inner ℝ a₂ b₂ := by
      rw [PiLp.inner_apply, Fintype.sum_equiv e.symm _
        (fun p => (a₁.ofLp p.1 * a₂.ofLp p.2) * (b₁.ofLp p.1 * b₂.ofLp p.2)) (fun k => by
          simp only [tens, RCLike.inner_apply, conj_trivial]
          ring)]
      sum_ring [Fintype.sum_prod_type, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have htens_norm {a : EuclideanSpace ℝ (Fin d₁)} {b : EuclideanSpace ℝ (Fin d₂)}
        (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖tens a b‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
        htens_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb, one_pow,
        mul_one]
    have hle := sdpPrimalObj_le_bilinearOpt (W₁ ⊗ₖ W₂)
      (fun x => tens (u₁ x.1) (u₂ x.2)) (fun y => tens (v₁ y.1) (v₂ y.2))
      (fun x => (htens_norm (hu₁ x.1) (hu₂ x.2)).le)
      (fun y => (htens_norm (hv₁ y.1) (hv₂ y.2)).le)
    have hmul : sdpPrimalObj (W₁ ⊗ₖ W₂)
        (fun x => tens (u₁ x.1) (u₂ x.2)) (fun y => tens (v₁ y.1) (v₂ y.2)) =
        sdpPrimalObj W₁ u₁ v₁ * sdpPrimalObj W₂ u₂ v₂ := by
      sum_ring [sdpPrimalObj, htens_inner, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    rwa [hmul, hopt₁, hopt₂] at hle

theorem bilinearOpt_xorWeightMatrix {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsXORGame) :
    bilinearOpt G.xorWeightMatrix = G.xorBias := by
  obtain ⟨⟨x₀, y₀⟩, _⟩ := G.questions.support_nonempty
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  obtain ⟨u, v, hu, hv, hmax, hopt⟩ := exists_max_unit_vectors_xorGame hG
  obtain ⟨u', v', hu', hv', hopt'⟩ := exists_bilinearOpt_attained G.xorWeightMatrix
  have hbias : G.xorBias = sdpPrimalObj G.xorWeightMatrix u v := by
    rw [xorBias_eq, hopt]
    simp only [sdpPrimalObj, xorWeightMatrix_apply]
    ring
  refine le_antisymm ?_ ?_
  · rw [← hopt', hbias]
    simpa only [sdpPrimalObj, xorWeightMatrix_apply] using hmax u' v' hu' hv'
  · rw [hbias]
    exact sdpPrimalObj_le_bilinearOpt G.xorWeightMatrix u v
      (fun x => (hu x).le) (fun y => (hv y).le)

end BilinearSDP

end Cslib.PCP.TwoProverGame
