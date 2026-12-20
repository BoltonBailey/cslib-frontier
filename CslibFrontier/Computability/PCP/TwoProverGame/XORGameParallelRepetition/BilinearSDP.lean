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

/-- Quadratic-form characterization of `sdpDualFeasible`: `[[Diag(a), -W], [-Wᵀ, Diag(b)]] ≽ 0`
holds iff `2 ∑_{x,y} W_{xy} f_x g_y ≤ ∑_x a_x f_x² + ∑_y b_y g_y²` for all real vectors `f, g`. -/
theorem sdpDualFeasible_iff_eval_nonneg [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ} :
    sdpDualFeasible W a b ↔
      ∀ (f : X → ℝ) (g : Y → ℝ),
        0 ≤ ∑ x : X, a x * f x ^ 2 + ∑ y : Y, b y * g y ^ 2 -
          2 * ∑ x : X, ∑ y : Y, W x y * f x * g y := by
  classical
  rw [sdpDualFeasible, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h f g => by simpa only [sdpDualMat_dotProduct_mulVec] using h.2 (Sum.elim f g),
    fun h => ⟨by simp [sdpDualMat, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.diagonal_transpose], fun z => by
      have hrep : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := funext fun p => by cases p <;> rfl
      rw [hrep, sdpDualMat_dotProduct_mulVec]
      exact h _ _⟩⟩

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
  rw [sum_comm]
  refine sum_le_sum fun i _ =>
    (mul_sum (univ : Finset (Fin m)) _ (c i)).symm ▸ mul_le_of_le_one_right (hc i) ?_
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
    (by nlinarith [norm_nonneg (u i), hu i] : ‖u i‖ ^ 2 ≤ 1)

/-- **Weak SDP duality**: every dual certificate `(a, b)` bounds `sdpPrimalObj W u v` by
`(∑ a + ∑ b) / 2` for vectors of norm at most `1`. -/
theorem sdpPrimalObj_le_sdpDual [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) {m : ℕ} (u : X → EuclideanSpace ℝ (Fin m))
    (v : Y → EuclideanSpace ℝ (Fin m)) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    sdpPrimalObj W u v ≤ ((∑ x : X, a x) + ∑ y : Y, b y) / 2 := by
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    sub_nonneg.mp (sdpDualFeasible_iff_eval_nonneg.mp h
      (fun x => (u x).ofLp k) (fun y => (v y).ofLp k))
  have hlhs : (∑ k : Fin m, 2 * ∑ x : X, ∑ y : Y, W x y * (u x).ofLp k * (v y).ofLp k) =
      2 * sdpPrimalObj W u v := by
    sum_ring [sdpPrimalObj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [hlhs, Finset.sum_add_distrib] at hsum
  linarith [sum_le_of_norm_le_one h.nonneg_left u hu, sum_le_of_norm_le_one h.nonneg_right v hv]

theorem sdpDualFeasible.neg [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) : sdpDualFeasible (-W) a b := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  exact sdpDualFeasible_iff_eval_nonneg.mpr fun f g => by
    simpa [neg_mul, mul_neg, neg_sq] using sdpDualFeasible_iff_eval_nonneg.mp h f (-g)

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
  let Q := (1 / 2 : ℝ) • ((sdpDualMat (-W₁) a₁ b₁ ⊗ₖ sdpDualMat W₂ a₂ b₂) +
      (sdpDualMat W₁ a₁ b₁ ⊗ₖ sdpDualMat (-W₂) a₂ b₂))
  let emb : (X₁ × X₂) ⊕ (Y₁ × Y₂) → (X₁ ⊕ Y₁) × (X₂ ⊕ Y₂) :=
    Sum.elim (fun x => (Sum.inl x.1, Sum.inl x.2)) (fun y => (Sum.inr y.1, Sum.inr y.2))
  have heq : Q.submatrix emb emb =
      sdpDualMat (W₁ ⊗ₖ W₂) (fun x => a₁ x.1 * a₂ x.2) (fun y => b₁ y.1 * b₂ y.2) := by
    ext (x | y) (x' | y') <;>
      simp only [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.diagonal_apply, smul_eq_mul,
        Prod.ext_iff] <;>
      (try split_ifs) <;>
      first | tauto | ring
  rw [sdpDualFeasible, ← heq]
  exact (((Matrix.PosSemidef.kronecker h₁.neg h₂).add
    (Matrix.PosSemidef.kronecker h₁ h₂.neg)).smul (by positivity)).submatrix emb

theorem sdpDualFeasible.rescale [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) {c : ℝ} (hc : 0 < c) :
    sdpDualFeasible W (c • a) (c⁻¹ • b) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  refine sdpDualFeasible_iff_eval_nonneg.mpr fun f g =>
    (sdpDualFeasible_iff_eval_nonneg.mp h (fun x => √c * f x)
      (fun y => (√c)⁻¹ * g y)).trans_eq ?_
  have hsc : √c ≠ 0 := by positivity
  simp_rw [show ∀ x y, W x y * (√c * f x) * ((√c)⁻¹ * g y) = W x y * f x * g y from
    fun _ _ => by field_simp]
  sum_ring [mul_pow, inv_pow, Real.sq_sqrt hc.le, Pi.smul_apply, smul_eq_mul]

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
  · have hW0 : W = 0 := Matrix.ext fun x y => by
      have hnorm := h.norm_apply_le_sqrt_mul_sqrt (Sum.inl x) (Sum.inr y)
      rcases h0 with hA0 | hB0
      · simpa [sdpDualMat, (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => h.nonneg_left _).mp
          hA0 x (Finset.mem_univ _)] using hnorm
      · simpa [sdpDualMat, (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => h.nonneg_right _).mp
          hB0 y (Finset.mem_univ _)] using hnorm
    exact ⟨0, 0, hW0 ▸ sdpDualFeasible_iff_eval_nonneg.mpr fun _ _ => by simp,
      by simp [ht_nn], by simp [ht_nn]⟩
  · push Not at h0
    have hA_pos : 0 < A := hA_nn.lt_of_ne' h0.1
    have hB_pos : 0 < B := hB_nn.lt_of_ne' h0.2
    have hscale (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : √(v / u) * u = √(u * v) := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      field_simp
    have hgm : √(A * B) ≤ t := (Real.sqrt_le_left ht_nn).mpr (by nlinarith [sq_nonneg (A - B)])
    refine ⟨√(B / A) • a, (√(B / A))⁻¹ • b, h.rescale (by positivity), ?_, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] using
        (hscale A B hA_pos hB_pos).trans_le hgm
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← Real.sqrt_inv, inv_div]
      exact (hscale B A hB_pos hA_pos).trans_le (mul_comm B A ▸ hgm)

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
  have ⟨_, _⟩ := isEmpty_sum.mp h
  simp [bilinearOpt]

theorem exists_bilinearOpt_attained (W : Matrix X Y ℝ) :
    ∃ (u : X → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))))
      (v : Y → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))),
      (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧ sdpPrimalObj W u v = bilinearOpt W := by
  rcases isEmpty_or_nonempty (X ⊕ Y) with hE | _
  · have ⟨_, _⟩ := isEmpty_sum.mp hE
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      by simp [bilinearOpt_eq_zero_of_isEmpty hE]⟩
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

theorem sdpPrimalObj_le_bilinearOpt (W : Matrix X Y ℝ) {m : ℕ}
    (u : X → EuclideanSpace ℝ (Fin m)) (v : Y → EuclideanSpace ℝ (Fin m))
    (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    sdpPrimalObj W u v ≤ bilinearOpt W := by
  obtain ⟨u', v', hu', hv', hinner⟩ := exists_fin_unit_vectors_of_norm_le_one u v hu hv
  simpa only [sdpPrimalObj, bilinearOpt, hinner] using le_ciSup (bddAbove_bilinear_sphere W)
    (fun x => ⟨u' x, mem_sphere_zero_iff_norm.mpr (hu' x)⟩,
     fun y => ⟨v' y, mem_sphere_zero_iff_norm.mpr (hv' y)⟩)

theorem bilinearOpt_nonneg (W : Matrix X Y ℝ) : 0 ≤ bilinearOpt W := by
  simpa [sdpPrimalObj] using sdpPrimalObj_le_bilinearOpt W (m := 0) 0 0 (by simp) (by simp)

private def traceOnePSD (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℝ) :=
  {Z | Z.PosSemidef ∧ Z.trace = 1}

private theorem isCompact_traceOnePSD (ι : Type*) [Fintype ι] :
    Convex ℝ (traceOnePSD ι) ∧ IsCompact (traceOnePSD ι) := by
  classical
  refine ⟨fun Z₁ ⟨h1_psd, h1_tr⟩ Z₂ ⟨h2_psd, h2_tr⟩ c d hc hd hcd =>
      ⟨(h1_psd.smul hc).add (h2_psd.smul hd), by simp [h1_tr, h2_tr, hcd]⟩,
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
        isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_setOfPred_posSemidef.inter
        (isClosed_eq (f := fun Z : Matrix ι ι ℝ => ∑ i : ι, Z i i) (by fun_prop) continuous_const))
      ?_⟩
  rintro Z ⟨hZ_psd, hZ_tr⟩ i _ j _
  have hdiag (k : ι) : Z k k ≤ 1 :=
    hZ_tr ▸ single_le_sum (fun k' _ => hZ_psd.diag_nonneg (i := k')) (mem_univ k)
  refine abs_le.mp <|
    (by simpa using hZ_psd.norm_apply_le_sqrt_mul_sqrt i j : |Z i j| ≤ _).trans <| by
      simpa using mul_le_mul (Real.sqrt_le_one.mpr (hdiag i))
        (Real.sqrt_le_one.mpr (hdiag j)) (by positivity) zero_le_one

private theorem sdpDualFeasible_of_traceOne_sep (W : Matrix X Y ℝ)
    {c : (X ⊕ Y) → ℝ} {α s : ℝ} (hα : 0 < α)
    (hsep : ∀ Z ∈ traceOnePSD (X ⊕ Y),
      (∑ i : X ⊕ Y, c i * Z i i) + α * ∑ x : X, ∑ y : Y, W x y * Z (Sum.inl x) (Sum.inr y) < s) :
    sdpDualFeasible W (fun x => 2 * ((s - c (Sum.inl x)) / α))
      (fun y => 2 * ((s - c (Sum.inr y)) / α)) := by
  let ι := X ⊕ Y
  refine sdpDualFeasible_iff_eval_nonneg.mpr fun f g => ?_
  let v : ι → ℝ := Sum.elim f g
  let nv : ℝ := ∑ i : ι, v i ^ 2
  rcases (Finset.sum_nonneg fun i _ => sq_nonneg (v i) : 0 ≤ nv).eq_or_lt with hnv0 | hnv_pos
  · have hv0 (i : ι) : v i = 0 := sq_eq_zero_iff.mp <|
      (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (v k)).mp hnv0.symm i (mem_univ i)
    simp [show ∀ x, f x = 0 from fun x => hv0 (Sum.inl x),
      show ∀ y, g y = 0 from fun y => hv0 (Sum.inr y)]
  · let Zv : Matrix ι ι ℝ := nv⁻¹ • Matrix.vecMulVec v (star v)
    have hlt := hsep Zv ⟨(Matrix.posSemidef_vecMulVec_self_star v).smul (by positivity), by
      simp only [Zv, Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.vecMulVec_apply,
        star_trivial, smul_eq_mul, ← sq, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hnv_pos.ne'⟩
    rw [show (∑ i : ι, c i * Zv i i) +
        α * ∑ x : X, ∑ y : Y, W x y * Zv (Sum.inl x) (Sum.inr y) =
        nv⁻¹ * ((∑ i : ι, c i * v i ^ 2) + α * ∑ x : X, ∑ y : Y, W x y * f x * g y) by
      sum_ring [Zv, Matrix.smul_apply, Matrix.vecMulVec_apply, star_trivial, smul_eq_mul,
        v, Sum.elim_inl, Sum.elim_inr], inv_mul_lt_iff₀ hnv_pos] at hlt
    rw [show (∑ x : X, 2 * ((s - c (Sum.inl x)) / α) * f x ^ 2) +
        (∑ y : Y, 2 * ((s - c (Sum.inr y)) / α) * g y ^ 2) =
        2 * (nv * s - ∑ i : ι, c i * v i ^ 2) / α by
      sum_ring [ι, div_eq_mul_inv, nv, Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr],
      sub_nonneg, le_div_iff₀ hα]
    linarith

/-- **SDP strong duality (strictly separating above `β*(W)`)** via Hahn–Banach separation on the
compact convex trace-1 slice of the positive semidefinite cone: for every `t > bilinearOpt W`,
there exists a dual certificate `(a, b)` with `(∑ a + ∑ b) / 2 < t`. -/
theorem exists_sdpDual_lt_of_gt (W : Matrix X Y ℝ) {t : ℝ}
    (ht : bilinearOpt W < t) :
    ∃ (a : X → ℝ) (b : Y → ℝ), sdpDualFeasible W a b ∧ ((∑ x : X, a x) + ∑ y : Y, b y) / 2 < t := by
  classical
  have ht_pos : 0 < t := (bilinearOpt_nonneg W).trans_lt ht
  rcases isEmpty_or_nonempty (X ⊕ Y) with hE | _
  · have ⟨_, _⟩ := isEmpty_sum.mp hE
    exact ⟨0, 0, sdpDualFeasible_iff_eval_nonneg.mpr fun _ _ => by simp, by simpa using ht_pos⟩
  let ι := X ⊕ Y
  obtain ⟨hB_conv, hB_compact⟩ := isCompact_traceOnePSD ι
  let Φ : Matrix ι ι ℝ →L[ℝ] ((ι → ℝ) × ℝ) :=
    { toFun := fun Z => (fun i => Z i i, ∑ x : X, ∑ y : Y, W x y * Z (Sum.inl x) (Sum.inr y))
      map_add' := fun _ _ => by ext <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext <;> simp [Finset.mul_sum, mul_left_comm]
      cont := by fun_prop }
  let n : ℝ := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hq_not : (fun _ : ι => n⁻¹, t * n⁻¹) ∉ Φ '' traceOnePSD ι := by
    rintro ⟨Z, ⟨hZ_psd, _⟩, hΦZ⟩
    obtain ⟨hZ_diag, hZ_obj⟩ := Prod.mk.inj hΦZ
    obtain ⟨u, v, hu, hv, huv⟩ := exists_fin_unit_vectors_of_posSemidef (hZ_psd.smul hn_pos.le)
      fun i => by simp [congrFun hZ_diag i, mul_inv_cancel₀ hn_pos.ne']
    have h1 : sdpPrimalObj W u v = n * (t * n⁻¹) := by
      rw [← hZ_obj]
      sum_ring [sdpPrimalObj, huv, Matrix.smul_apply, smul_eq_mul]
    rw [mul_left_comm, mul_inv_cancel₀ hn_pos.ne', mul_one] at h1
    linarith [sdpPrimalObj_le_bilinearOpt W u v (fun x => (hu x).le) (fun y => (hv y).le)]
  obtain ⟨f, s, hfS, hfq⟩ := geometric_hahn_banach_closed_point
    (hB_conv.linear_image Φ.toLinearMap) (hB_compact.image Φ.continuous).isClosed hq_not
  let c : ι → ℝ := fun i => f (Pi.single (M := fun _ => ℝ) i 1, 0)
  let α : ℝ := f (0, 1)
  have hf_eq (d : ι → ℝ) (r : ℝ) : f (d, r) = (∑ i : ι, c i * d i) + α * r := by
    conv_lhs => rw [show (d, r) =
        (∑ i : ι, d i • (Pi.single (M := fun _ => ℝ) i (1 : ℝ), (0 : ℝ))) +
        r • ((0 : ι → ℝ), (1 : ℝ)) from
      Prod.ext (funext fun j => by simp [Prod.fst_sum, Pi.single_apply]) (by simp [Prod.snd_sum])]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_comm, c, α]
  have hf0 : (∑ i : ι, c i * n⁻¹) + α * 0 < s := by
    simpa only [Φ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hf_eq,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one, mul_zero,
      Finset.sum_const_zero, Sum.inl_ne_inr, ↓reduceIte] using
      hfS (Φ (n⁻¹ • 1)) ⟨n⁻¹ • 1, ⟨Matrix.PosSemidef.one.smul (by positivity), by simp [n]⟩, rfl⟩
  rw [hf_eq] at hfq
  have hα_pos : 0 < α := (mul_pos_iff_of_pos_right (by positivity : 0 < t * n⁻¹)).mp (by linarith)
  refine ⟨fun x => 2 * ((s - c (Sum.inl x)) / α), fun y => 2 * ((s - c (Sum.inr y)) / α),
    sdpDualFeasible_of_traceOne_sep W hα_pos fun Z hZ => by
      simpa only [Φ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hf_eq] using
        hfS (Φ Z) ⟨Z, hZ, rfl⟩,
    ?_⟩
  rw [show ((∑ x : X, 2 * ((s - c (Sum.inl x)) / α)) +
      ∑ y : Y, 2 * ((s - c (Sum.inr y)) / α)) / 2 = (n * s - ∑ i : ι, c i) / α by
    sum_ring [show n * s = ∑ _ : ι, s by simp [n], ι, Fintype.sum_sum_type, sub_div],
    div_lt_iff₀ hα_pos]
  rw [show (∑ i : ι, c i * n⁻¹) + α * (t * n⁻¹) = n⁻¹ * ((∑ i : ι, c i) + α * t) by sum_ring,
    lt_inv_mul_iff₀ hn_pos] at hfq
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
    change IsClosed ({ab : (X → ℝ) × (Y → ℝ) | sdpDualFeasible W ab.1 ab.2} ∩
      {ab | (∑ x : X, ab.1 x) + ∑ y : Y, ab.2 y ≤ M})
    refine IsClosed.inter ?_ (isClosed_le (by fun_prop) continuous_const)
    simp_rw [sdpDualFeasible_iff_eval_nonneg, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  have hD_compact : IsCompact D :=
    ((isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := M)).prod
      (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := M))).of_isClosed_subset
      hD_closed fun ⟨a, b⟩ ⟨hfeas, hsum⟩ =>
        ⟨fun x _ => ⟨hfeas.nonneg_left x,
            (Finset.single_le_sum (fun x' _ => hfeas.nonneg_left x') (Finset.mem_univ x)).trans
              (by linarith [sum_nonneg fun y (_ : y ∈ univ) => hfeas.nonneg_right y])⟩,
         fun y _ => ⟨hfeas.nonneg_right y,
            (Finset.single_le_sum (fun y' _ => hfeas.nonneg_right y') (Finset.mem_univ y)).trans
              (by linarith [sum_nonneg fun x (_ : x ∈ univ) => hfeas.nonneg_left x])⟩⟩
  obtain ⟨⟨a, b⟩, ⟨hab_feas, _⟩, hmin⟩ :=
    hD_compact.exists_isMinOn ⟨(a₀, b₀), h0_feas, by linarith⟩
      (by fun_prop : Continuous fun ab : (X → ℝ) × (Y → ℝ) =>
        ((∑ x : X, ab.1 x) + ∑ y : Y, ab.2 y) / 2).continuousOn
  refine ⟨a, b, hab_feas, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a', b', h'_feas, h'_lt⟩ := exists_sdpDual_lt_of_gt W
      (by linarith [lt_min hε zero_lt_one] : bilinearOpt W < bilinearOpt W + min ε 1)
    linarith [isMinOn_iff.mp hmin (a', b') ⟨h'_feas, by linarith [min_le_right ε 1]⟩,
      min_le_left ε 1]
  · obtain ⟨u, v, hu, hv, hopt⟩ := exists_bilinearOpt_attained W
    exact hopt ▸ sdpPrimalObj_le_sdpDual hab_feas u v (fun x => (hu x).le) (fun y => (hv y).le)

private theorem bilinearOpt_submatrix_le {X' Y' : Type*} [Fintype X'] [Fintype Y']
    (W : Matrix X Y ℝ) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    bilinearOpt (W.submatrix eX eY) ≤ bilinearOpt W := by
  obtain ⟨u', v', hu', hv', hopt'⟩ := exists_bilinearOpt_attained (W.submatrix eX eY)
  rw [← hopt', show sdpPrimalObj (W.submatrix eX eY) u' v' =
      sdpPrimalObj W (fun x => u' (eX.symm x)) (fun y => v' (eY.symm y)) from
    Fintype.sum_equiv eX _ _ fun _ => Fintype.sum_equiv eY _ _ fun _ => by simp]
  exact sdpPrimalObj_le_bilinearOpt W _ _ (fun _ => (hu' _).le) (fun _ => (hv' _).le)

theorem bilinearOpt_submatrix {X' Y' : Type*} [Fintype X'] [Fintype Y']
    (W : Matrix X Y ℝ) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    bilinearOpt (W.submatrix eX eY) = bilinearOpt W :=
  le_antisymm (bilinearOpt_submatrix_le W eX eY) <| by
    simpa [Matrix.submatrix_submatrix] using
      bilinearOpt_submatrix_le (W.submatrix eX eY) eX.symm eY.symm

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
    have hdual := sdpPrimalObj_le_sdpDual (h₁'.kronecker h₂') u v
      (fun x => (hu x).le) (fun y => (hv y).le)
    rw [hopt, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_mul_sum,
      ← Finset.sum_mul_sum] at hdual
    nlinarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => h₂'.nonneg_left x,
      Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => h₂'.nonneg_right y,
      bilinearOpt_nonneg W₁]
  · obtain ⟨u₁, v₁, hu₁, hv₁, hopt₁⟩ := exists_bilinearOpt_attained W₁
    obtain ⟨u₂, v₂, hu₂, hv₂, hopt₂⟩ := exists_bilinearOpt_attained W₂
    let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Fintype.equivFin (Fin (Fintype.card (X₁ ⊕ Y₁)) × Fin (Fintype.card (X₂ ⊕ Y₂))))
    let tens (a : VecSpace X₁ Y₁) (b : VecSpace X₂ Y₂) :=
      E (WithLp.toLp 2 fun p => a.ofLp p.1 * b.ofLp p.2)
    have htens_inner (a₁ b₁ : VecSpace X₁ Y₁) (a₂ b₂ : VecSpace X₂ Y₂) :
        inner ℝ (tens a₁ a₂) (tens b₁ b₂) = inner ℝ a₁ b₁ * inner ℝ a₂ b₂ := by
      rw [E.inner_map_map]
      sum_ring [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
    have htens_norm {a : VecSpace X₁ Y₁} {b : VecSpace X₂ Y₂} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
        ‖tens a b‖ ≤ 1 := by
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, htens_inner,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb]
      norm_num
    refine (show bilinearOpt W₁ * bilinearOpt W₂ = sdpPrimalObj (W₁ ⊗ₖ W₂)
        (fun x => tens (u₁ x.1) (u₂ x.2)) (fun y => tens (v₁ y.1) (v₂ y.2)) by
      rw [← hopt₁, ← hopt₂]
      sum_ring [sdpPrimalObj, htens_inner, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type]).trans_le
      (sdpPrimalObj_le_bilinearOpt _ _ _
        (fun x => htens_norm (hu₁ x.1) (hu₂ x.2)) (fun y => htens_norm (hv₁ y.1) (hv₂ y.2)))

theorem bilinearOpt_xorWeightMatrix {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsXORGame) :
    bilinearOpt G.xorWeightMatrix = G.xorBias := by
  obtain ⟨u, v, hu, hv, hmax, hopt⟩ := exists_max_unit_vectors_xorGame hG
  obtain ⟨u', v', hu', hv', hopt'⟩ := exists_bilinearOpt_attained G.xorWeightMatrix
  rw [show G.xorBias = sdpPrimalObj G.xorWeightMatrix u v by
    simp only [xorBias_eq, hopt, sdpPrimalObj, xorWeightMatrix_apply]
    ring]
  exact le_antisymm
    (hopt' ▸ by simpa only [sdpPrimalObj, xorWeightMatrix_apply] using hmax u' v' hu' hv')
    (sdpPrimalObj_le_bilinearOpt _ u v (fun x => (hu x).le) (fun y => (hv y).le))

end BilinearSDP

end Cslib.PCP.TwoProverGame
