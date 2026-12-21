/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.Grothendieck
import CslibFrontier.Computability.Communication.FactorizationNorm
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dual Factorization Norm `γ₂*`, Grothendieck Equivalence, and SDP/Bipolar Duality

Develops the dual factorization norm `gamma2Dual` (`γ₂*`), its equivalence with matrix cut norm and
discrepancy via Grothendieck's inequality, strong semidefinite-programming duality for `γ₂*`
(`exists_posSemidef_of_gamma2Dual_le`), and bipolar duality for `γ₂`
(`exists_gamma2Dual_le_one_lt_abs_sum`) via `geometric_hahn_banach_closed_point`.
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString Probability
open Cslib.ForMathlib.Matrix (abs_sum_inner_le_four_mul_krivineConstant_cutNorm cutNorm
  cutNorm_le_iff krivineConstant)
open scoped BigOperators RealInnerProductSpace Matrix.Norms.L2Operator Pointwise ComplexOrder

private theorem sum_smul_mul {X Y : Type*} [Fintype X] [Fintype Y]
    (c : ℝ) (A B : Matrix X Y ℝ) :
    ∑ x : X, ∑ y : Y, (c • A) x y * B x y = c * ∑ x : X, ∑ y : Y, A x y * B x y := by
  sum_ring [Matrix.smul_apply]

private theorem sum_mul_smul {X Y : Type*} [Fintype X] [Fintype Y]
    (c : ℝ) (A B : Matrix X Y ℝ) :
    ∑ x : X, ∑ y : Y, A x y * (c • B) x y = c * ∑ x : X, ∑ y : Y, A x y * B x y := by
  sum_ring [Matrix.smul_apply]

private theorem sum_mul_comm {X Y : Type*} [Fintype X] [Fintype Y] (A B : Matrix X Y ℝ) :
    ∑ x : X, ∑ y : Y, A x y * B x y = ∑ x : X, ∑ y : Y, B x y * A x y :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

private theorem norm_le_one_of_inner_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ⟪v, v⟫ ≤ 1) : ‖v‖ ≤ 1 := by
  have hsq : ‖v‖ ^ 2 ≤ 1 := by
    rwa [← real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg v]

/-- The **dual factorization norm `γ₂*(W)`** of a real matrix `W : Matrix X Y ℝ`
[LeeShraibmanSpalek2008]: the supremum of `|∑ x, ∑ y, W x y * F x y|` over all matrices `F`
admitting a unit factorization `HasFactorNorm 1 F`. -/
@[expose] noncomputable def gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) : ℝ :=
  sSup {r : ℝ | ∃ F : Matrix X Y ℝ, HasFactorNorm 1 F ∧ r = |∑ x : X, ∑ y : Y, W x y * F x y|}

private theorem gamma2Dual_set_nonempty {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) :
    {r : ℝ | ∃ F : Matrix X Y ℝ, HasFactorNorm 1 F ∧
      r = |∑ x : X, ∑ y : Y, W x y * F x y|}.Nonempty :=
  ⟨0, 0, HasFactorNorm.zero.mono zero_le_one, by simp⟩

private theorem gamma2Dual_set_bddAbove {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) :
    BddAbove {r : ℝ | ∃ F : Matrix X Y ℝ, HasFactorNorm 1 F ∧
      r = |∑ x : X, ∑ y : Y, W x y * F x y|} := by
  refine ⟨∑ x : X, ∑ y : Y, |W x y|, ?_⟩
  rintro r ⟨F, hF, rfl⟩
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF.abs_apply_le x y)

theorem gamma2Dual_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (W : Matrix X Y ℝ) :
    0 ≤ gamma2Dual W :=
  le_csSup (gamma2Dual_set_bddAbove W) ⟨0, HasFactorNorm.zero.mono zero_le_one, by simp⟩

theorem abs_sum_mul_le_gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) {F : Matrix X Y ℝ} (hF : HasFactorNorm 1 F) :
    |∑ x : X, ∑ y : Y, W x y * F x y| ≤ gamma2Dual W :=
  le_csSup (gamma2Dual_set_bddAbove W) ⟨F, hF, rfl⟩

theorem gamma2Dual_le {X Y : Type*} [Fintype X] [Fintype Y] {W : Matrix X Y ℝ} {C : ℝ}
    (hC : ∀ F : Matrix X Y ℝ, HasFactorNorm 1 F → |∑ x : X, ∑ y : Y, W x y * F x y| ≤ C) :
    gamma2Dual W ≤ C :=
  csSup_le (gamma2Dual_set_nonempty W) fun _ ⟨F, hF, hr⟩ => hr ▸ hC F hF

theorem abs_sum_mul_le_mul_gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) {B : ℝ} {F : Matrix X Y ℝ} (hF : HasFactorNorm B F) :
    |∑ x : X, ∑ y : Y, W x y * F x y| ≤ B * gamma2Dual W := by
  rcases hF.nonneg.eq_or_lt with hB0 | hBpos
  · have hF0 : F = 0 := by
      ext x y
      have h := hF.abs_apply_le x y
      rw [← hB0] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    rw [hF0, ← hB0, zero_mul]
    simp
  · have h1 : HasFactorNorm 1 (B⁻¹ • F) := by
      have h := hF.smul B⁻¹
      rwa [abs_inv, abs_of_pos hBpos, inv_mul_cancel₀ hBpos.ne'] at h
    have hle := abs_sum_mul_le_gamma2Dual W h1
    rw [sum_mul_smul, abs_mul, abs_inv, abs_of_pos hBpos, inv_mul_eq_div, div_le_iff₀ hBpos] at hle
    linarith

/-- Bilinear duality inequality `|⟨W, F⟩| ≤ γ₂(F) · γ₂*(W)`. -/
theorem abs_sum_mul_le_gamma2Norm_mul_gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y]
    (W F : Matrix X Y ℝ) :
    |∑ x : X, ∑ y : Y, W x y * F x y| ≤ gamma2Norm F * gamma2Dual W := by
  rcases (gamma2Dual_nonneg W).eq_or_lt with h0 | hpos
  · obtain ⟨B, hB⟩ := exists_hasFactorNorm F
    have h := abs_sum_mul_le_mul_gamma2Dual W hB
    rw [← h0, mul_zero] at h ⊢
    exact h
  · have hle : |∑ x : X, ∑ y : Y, W x y * F x y| / gamma2Dual W ≤ gamma2Norm F := by
      refine le_gamma2Norm fun B hB => ?_
      rw [div_le_iff₀ hpos]
      exact abs_sum_mul_le_mul_gamma2Dual W hB
    exact (div_le_iff₀ hpos).mp hle

theorem gamma2Dual_smul {X Y : Type*} [Fintype X] [Fintype Y] (c : ℝ) (W : Matrix X Y ℝ) :
    gamma2Dual (c • W) = |c| * gamma2Dual W := by
  apply le_antisymm
  · refine gamma2Dual_le fun F hF => ?_
    rw [sum_smul_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sum_mul_le_gamma2Dual W hF) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, gamma2Dual_nonneg]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hc_pos]
      refine gamma2Dual_le fun F hF => ?_
      rw [le_div_iff₀' hc_pos]
      have hle := abs_sum_mul_le_gamma2Dual (c • W) hF
      rwa [sum_smul_mul, abs_mul] at hle

private theorem gamma2Dual_submatrix_le {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (W : Matrix X Y ℝ) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    gamma2Dual (W.submatrix eX eY) ≤ gamma2Dual W := by
  refine gamma2Dual_le fun F hF => ?_
  have hrew : ∑ x' : X', ∑ y' : Y', W.submatrix eX eY x' y' * F x' y' =
      ∑ x : X, ∑ y : Y, W x y * (F.submatrix eX.symm eY.symm) x y := by
    rw [← Equiv.sum_comp eX]
    refine sum_congr rfl fun x' _ => ?_
    rw [← Equiv.sum_comp eY]
    exact sum_congr rfl fun y' _ => by simp
  rw [hrew]
  exact abs_sum_mul_le_gamma2Dual W (hF.submatrix eX.symm eY.symm)

/-- Bijective reindexing preserves `gamma2Dual`. -/
theorem gamma2Dual_submatrix_equiv {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (W : Matrix X Y ℝ) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    gamma2Dual (W.submatrix eX eY) = gamma2Dual W := by
  refine le_antisymm (gamma2Dual_submatrix_le W eX eY) ?_
  have hback : (W.submatrix eX eY).submatrix eX.symm eY.symm = W :=
    Matrix.ext fun _ _ => by simp
  simpa only [hback] using gamma2Dual_submatrix_le (W.submatrix eX eY) eX.symm eY.symm

/-- Bijective reindexing preserves `gamma2Norm`. -/
theorem gamma2Norm_submatrix_equiv {X Y X' Y' : Type*} [Finite X] [Finite Y] [Finite X'] [Finite Y']
    (A : Matrix X Y ℝ) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    gamma2Norm (A.submatrix eX eY) = gamma2Norm A := by
  apply le_antisymm
  · exact gamma2Norm_submatrix_le eX eY
  · have hback : (A.submatrix eX eY).submatrix eX.symm eY.symm = A :=
      Matrix.ext fun _ _ => by simp
    simpa only [hback] using gamma2Norm_submatrix_le (F := A.submatrix eX eY) eX.symm eY.symm

/-- Matrix cut norm is at most `gamma2Dual`. -/
theorem cutNorm_le_gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y] (W : Matrix X Y ℝ) :
    cutNorm W ≤ gamma2Dual W := by
  classical
  rw [cutNorm_le_iff]
  intro S T
  let F : Matrix X Y ℝ := Matrix.of fun x y => (if x ∈ S then (1 : ℝ) else 0) *
    (if y ∈ T then (1 : ℝ) else 0)
  have hF : HasFactorNorm 1 F :=
    HasFactorNorm.rankOne_unit
      (fun x => if x ∈ S then (1 : ℝ) else 0) (fun y => if y ∈ T then (1 : ℝ) else 0)
      (fun x => by split_ifs <;> norm_num) (fun y => by split_ifs <;> norm_num)
  have hrew : ∑ x ∈ S, ∑ y ∈ T, W x y = ∑ x : X, ∑ y : Y, W x y * F x y := by
    symm
    calc ∑ x : X, ∑ y : Y, W x y * F x y
        = ∑ x : X, if x ∈ S then ∑ y ∈ T, W x y else 0 := by
            refine sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ S
            · simp only [hx, ↓reduceIte, F, Matrix.of_apply, mul_ite, mul_one, mul_zero,
                sum_ite_mem, univ_inter]
            · simp only [hx, ↓reduceIte, F, Matrix.of_apply, zero_mul, mul_zero, sum_const_zero]
      _ = ∑ x ∈ S, ∑ y ∈ T, W x y := by simp [sum_ite_mem]
  rw [hrew]
  exact abs_sum_mul_le_gamma2Dual W hF

/-- Grothendieck's inequality bounds `gamma2Dual W` by `4 * krivineConstant * cutNorm W`. -/
theorem gamma2Dual_le_four_mul_krivineConstant_mul_cutNorm {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) :
    gamma2Dual W ≤ 4 * krivineConstant * cutNorm W := by
  refine gamma2Dual_le fun F hF => ?_
  rcases hF with ⟨_, d, u, v, hu, hv, hF_eq⟩
  have hrew : ∑ x : X, ∑ y : Y, W x y * F x y =
      ∑ x : X, ∑ y : Y, W x y * ⟪u x, v y⟫ :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hF_eq x y]
  rw [hrew]
  exact abs_sum_inner_le_four_mul_krivineConstant_cutNorm W u v hu hv

/-- `gamma2Dual` is bounded by the `ℓ₁` sum of matrix entries. -/
theorem gamma2Dual_le_sum_abs {X Y : Type*} [Fintype X] [Fintype Y] (W : Matrix X Y ℝ) :
    gamma2Dual W ≤ ∑ x : X, ∑ y : Y, |W x y| :=
  gamma2Dual_le fun _ hF =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ =>
        (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (hF.abs_apply_le x y))))

/-- The distribution-weighted sign matrix `W x y = (ν (x, y)).toReal * signMatrix ℝ f x y`. -/
@[expose] noncomputable def weightedSign {X Y : Type*} (ν : PMF (X × Y)) (f : X → Y → Bool) :
    Matrix X Y ℝ :=
  Matrix.of fun x y => (ν (x, y)).toReal * signMatrix ℝ f x y

theorem discrepancy_le_gamma2Dual_weightedSign {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) :
    discrepancy ν f ≤ gamma2Dual (weightedSign ν f) := by
  rw [← cutNorm_weighted_signMatrix_eq_discrepancy ν f]
  exact cutNorm_le_gamma2Dual (weightedSign ν f)

theorem gamma2Dual_weightedSign_le_four_mul_krivineConstant_mul_discrepancy
    {X Y : Type*} [Fintype X] [Fintype Y] (ν : PMF (X × Y)) (f : X → Y → Bool) :
    gamma2Dual (weightedSign ν f) ≤ 4 * krivineConstant * discrepancy ν f := by
  rw [← cutNorm_weighted_signMatrix_eq_discrepancy ν f]
  exact gamma2Dual_le_four_mul_krivineConstant_mul_cutNorm (weightedSign ν f)

theorem gamma2Dual_weightedSign_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) :
    gamma2Dual (weightedSign ν f) ≤ 1 := by
  refine (gamma2Dual_le_sum_abs (weightedSign ν f)).trans ?_
  have h1 : ∑ x : X, ∑ y : Y, |weightedSign ν f x y| = ∑ x : X, ∑ y : Y, (ν (x, y)).toReal := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [weightedSign, Matrix.of_apply, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      signMatrix_apply_eq_signVal, abs_signVal, mul_one]
  rw [h1, ← Fintype.sum_prod_type', Probability.PMF.sum_toReal ν]

/-- Weighted spectral upper bound for `gamma2Dual`:
`gamma2Dual (diag(a) · C · diag(b)) ≤ √(∑ a^2) * √(∑ b^2) * ‖C‖`. -/
theorem gamma2Dual_weighted_le_l2_opNorm {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (a : X → ℝ) (b : Y → ℝ) (C : Matrix X Y ℝ) :
    gamma2Dual (Matrix.of fun x y => a x * b y * C x y) ≤
      Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖C‖ := by
  refine gamma2Dual_le fun F hF => ?_
  have hrew :
      ∑ x : X, ∑ y : Y, (Matrix.of fun x y => a x * b y * C x y) x y * F x y =
        ∑ x : X, ∑ y : Y, F x y * (a x * b y * C x y) := by
    sum_ring [Matrix.of_apply]
  rw [hrew]
  simpa only [one_mul] using hF.abs_sum_mul_le_weighted_l2_opNorm (M := C) a b

/-! ### Conic/SDP and Bipolar Duality for `γ₂` and `γ₂*` -/

open scoped MatrixOrder in
/-- Every real positive semidefinite matrix `G` on a finite type `N` admits a Gram realization
`G i j = ⟪w i, w j⟫` via `CStarAlgebra.nonneg_iff_eq_star_mul_self`. -/
private theorem exists_gram_of_posSemidef {N : Type*} [Fintype N]
    {G : Matrix N N ℝ} (hG : G.PosSemidef) :
    ∃ w : N → EuclideanSpace ℝ (Fin (Fintype.card N)), ∀ i j, ⟪w i, w j⟫ = G i j := by
  classical
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  let e : N ≃ Fin (Fintype.card N) := Fintype.equivFin N
  refine ⟨fun i => WithLp.toLp 2 fun k => C (e.symm k) i, fun i j => ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Equiv.sum_comp e, hC,
    Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  simp only [Equiv.symm_apply_apply, star_trivial, Matrix.conjTranspose_apply]
  ring

/-- Real Gram-matrix characterization of `HasFactorNorm 1 F`: `F` admits a unit factorization iff
`F` is the `(inl, inr)` block of a real symmetric PSD matrix `G` on `X ⊕ Y` with diagonal `≤ 1`. -/
private theorem hasFactorNorm_one_iff_exists_posSemidef {X Y : Type*} [Finite X] [Finite Y]
    (F : Matrix X Y ℝ) :
    HasFactorNorm 1 F ↔
      ∃ G : Matrix (X ⊕ Y) (X ⊕ Y) ℝ, G.PosSemidef ∧ (∀ i, G i i ≤ 1) ∧
        ∀ x y, G (Sum.inl x) (Sum.inr y) = F x y := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  constructor
  · rintro ⟨_, d, u, v, hu, hv, hF_eq⟩
    let w : X ⊕ Y → EuclideanSpace ℝ (Fin d) := Sum.elim u v
    let G : Matrix (X ⊕ Y) (X ⊕ Y) ℝ := Matrix.of fun i j => ⟪w i, w j⟫
    refine ⟨G, ?_, ?_, fun x y => (hF_eq x y).symm⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.ext fun i j => ?_, fun z => ?_⟩
      · simp only [G, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, real_inner_comm]
      · have hrew : star z ⬝ᵥ (G *ᵥ z) =
            ∑ k : Fin d, (∑ i : X ⊕ Y, z i * (w i).ofLp k) ^ 2 := by
          sum_ring [dotProduct, Matrix.mulVec, G, Matrix.of_apply, star_trivial,
            EuclideanSpace.inner_eq_star_dotProduct]
        rw [hrew]
        exact sum_nonneg fun _ _ => sq_nonneg _
    · intro i
      simp only [G, Matrix.of_apply, real_inner_self_eq_norm_sq]
      cases i with
      | inl x => simpa [w] using pow_le_pow_left₀ (norm_nonneg _) (hu x) 2
      | inr y => simpa [w] using pow_le_pow_left₀ (norm_nonneg _) (hv y) 2
  · rintro ⟨G, hG, hdiag, hblock⟩
    obtain ⟨w, hinner⟩ := exists_gram_of_posSemidef hG
    have hnorm (i : X ⊕ Y) : ‖w i‖ ≤ 1 :=
      norm_le_one_of_inner_le_one (le_of_eq_of_le (hinner i i) (hdiag i))
    exact ⟨zero_le_one, Fintype.card (X ⊕ Y), fun x => w (Sum.inl x), fun y => w (Sum.inr y),
      fun x => hnorm (Sum.inl x), fun y => hnorm (Sum.inr y),
      fun x y => ((hinner _ _).trans (hblock x y)).symm⟩

/-- Equivalence between `EuclideanSpace ℝ (ι × κ)` and `Matrix ι κ ℝ`. -/
private def toMat {ι κ : Type*} (v : EuclideanSpace ℝ (ι × κ)) : Matrix ι κ ℝ :=
  Matrix.of fun i j => v.ofLp (i, j)

private def fromMat {ι κ : Type*} (M : Matrix ι κ ℝ) : EuclideanSpace ℝ (ι × κ) :=
  WithLp.toLp 2 fun p => M p.1 p.2

private theorem toMat_fromMat {ι κ : Type*} (M : Matrix ι κ ℝ) :
    toMat (fromMat M) = M :=
  Matrix.ext fun _ _ => rfl

private theorem fromMat_toMat {ι κ : Type*} (v : EuclideanSpace ℝ (ι × κ)) :
    fromMat (toMat v) = v :=
  PiLp.ext fun _ => rfl

private theorem inner_fromMat {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) :
    ⟪fromMat A, fromMat B⟫ = ∑ i : ι, ∑ j : κ, A i j * B i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [fromMat, star_trivial]
  ring

private theorem isClosed_posSemidef_set {N : Type*} [Finite N] :
    IsClosed {v : EuclideanSpace ℝ (N × N) | (toMat v).PosSemidef} := by
  have := Fintype.ofFinite N
  have heq :
      {v : EuclideanSpace ℝ (N × N) | (toMat v).PosSemidef} =
        (⋂ i : N, ⋂ j : N, {v : EuclideanSpace ℝ (N × N) | v.ofLp (i, j) = v.ofLp (j, i)}) ∩
        (⋂ z : N → ℝ, {v : EuclideanSpace ℝ (N × N) |
          0 ≤ ∑ i : N, ∑ j : N, z i * v.ofLp (i, j) * z j}) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hsym, hq⟩
      refine ⟨fun i j => by
        simpa [toMat, Matrix.conjTranspose_apply] using congrFun (congrFun hsym j) i,
        fun z => ?_⟩
      have hz := hq z
      simp only [dotProduct, Matrix.mulVec, toMat, Matrix.of_apply, star_trivial, mul_sum] at hz
      exact hz.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
    · rintro ⟨hsym, hq⟩
      refine ⟨Matrix.ext fun i j => by simpa [toMat, Matrix.conjTranspose_apply] using hsym j i,
        fun z => ?_⟩
      have hz := hq z
      simp only [dotProduct, Matrix.mulVec, toMat, Matrix.of_apply, star_trivial, mul_sum]
      exact hz.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  rw [heq]
  have hcoord (p : N × N) : Continuous (fun v : EuclideanSpace ℝ (N × N) => v.ofLp p) :=
    (EuclideanSpace.proj p).continuous
  refine IsClosed.inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hcoord (i, j)) (hcoord (j, i)))
    (isClosed_iInter fun z => isClosed_le continuous_const (by fun_prop))

/-- The trace-bounded nonnegative diagonal simplex in `EuclideanSpace ℝ (N × N)` is convex and
compact. -/
private theorem convex_and_isCompact_diagSimplex {N : Type*} [Fintype N] [DecidableEq N]
    {t : ℝ} (ht : 0 ≤ t) :
    let DSimp : Set (EuclideanSpace ℝ (N × N)) :=
      {v | ∃ d : N → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i : N, d i ≤ 2 * t) ∧
        v = fromMat (Matrix.diagonal d)}
    Convex ℝ DSimp ∧ IsCompact DSimp := by
  intro DSimp
  refine ⟨?_, ?_⟩
  · rintro _ ⟨d₁, hd₁0, hd₁s, rfl⟩ _ ⟨d₂, hd₂0, hd₂s, rfl⟩ a b ha hb _
    refine ⟨fun i => a * d₁ i + b * d₂ i,
      fun i => add_nonneg (mul_nonneg ha (hd₁0 i)) (mul_nonneg hb (hd₂0 i)), ?_, ?_⟩
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      nlinarith
    · ext ⟨i, j⟩
      change a * Matrix.diagonal d₁ i j + b * Matrix.diagonal d₂ i j =
        Matrix.diagonal (fun k => a * d₁ k + b * d₂ k) i j
      simp only [Matrix.diagonal_apply]
      split_ifs <;> ring
  · let S : Set (N → ℝ) := {d : N → ℝ | (∀ i, 0 ≤ d i) ∧ ∑ i : N, d i ≤ 2 * t}
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {d : N → ℝ | ∀ i, 0 ≤ d i} := by
        simpa [Set.ofPred_forall] using
          isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {d : N → ℝ | ∑ i : N, d i ≤ 2 * t} :=
        isClosed_le (by fun_prop) continuous_const
      exact h1.inter h2
    have hS_bdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : N → ℝ)]
      refine ⟨2 * t, fun d hd => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hd.1 i)]
      exact (single_le_sum (fun j _ => hd.1 j) (mem_univ i)).trans hd.2
    let φ : (N → ℝ) → EuclideanSpace ℝ (N × N) := fun d => fromMat (Matrix.diagonal d)
    have hφ_cont : Continuous φ :=
      (PiLp.continuous_toLp 2 (fun _ : N × N => ℝ)).comp <|
        continuous_pi fun ⟨i, j⟩ => by
          by_cases hij : i = j
          · subst hij
            simpa [Matrix.diagonal_apply] using continuous_apply i
          · simpa [Matrix.diagonal_apply, hij] using continuous_const
    have himg : DSimp = φ '' S := by
      ext v
      simp only [DSimp, S, φ, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨d, h1, h2, hv⟩ => ⟨d, ⟨h1, h2⟩, hv.symm⟩,
        fun ⟨d, ⟨h1, h2⟩, hv⟩ => ⟨d, h1, h2, hv.symm⟩⟩
    rw [himg]
    exact (Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd).image hφ_cont

/-- If a symmetric matrix `H` has `-(∑ i j, H i j * M i j) < s` for every PSD matrix `M` and
`0 < s`, then `H` is positive semidefinite. -/
private theorem posSemidef_of_neg_inner_lt {N : Type*} [Fintype N] {H : Matrix N N ℝ} {s : ℝ}
    (hs : 0 < s) (hH_sym : H.IsSymm)
    (hbound : ∀ M : Matrix N N ℝ, M.PosSemidef → -(∑ i : N, ∑ j : N, H i j * M i j) < s) :
    H.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH_sym, fun z => ?_⟩
  by_contra hneg
  push Not at hneg
  let Mz : Matrix N N ℝ := Matrix.of fun i j => z i * z j
  have hMz_psd : Mz.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.ext fun i j => by
      simp only [Mz, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      ring, fun u => ?_⟩
    have hrew : star u ⬝ᵥ (Mz *ᵥ u) = (∑ i : N, u i * z i) ^ 2 := by
      sum_ring [dotProduct, Matrix.mulVec, Mz, Matrix.of_apply, star_trivial]
    rw [hrew]
    exact sq_nonneg _
  have hval : ∑ i : N, ∑ j : N, H i j * Mz i j = star z ⬝ᵥ (H *ᵥ z) := by
    sum_ring [dotProduct, Matrix.mulVec, Mz, Matrix.of_apply, star_trivial]
  have hq_neg : ∑ i : N, ∑ j : N, H i j * Mz i j < 0 := hval ▸ hneg
  let r : ℝ := s / (-(∑ i : N, ∑ j : N, H i j * Mz i j))
  have hlt := hbound (r • Mz) (hMz_psd.smul (div_pos hs (by linarith)).le)
  rw [sum_mul_smul] at hlt
  have hcalc : -(r * ∑ i : N, ∑ j : N, H i j * Mz i j) = s := by
    dsimp only [r]
    rw [div_neg, neg_mul, neg_neg, div_mul_cancel₀ _ hq_neg.ne]
  linarith

/-- Symmetrizing the Riesz dual of a continuous linear functional `L` on `N × N` matrices preserves
its action on all symmetric matrices. -/
private theorem symmetrize_dual_apply {N : Type*} [Fintype N]
    (L : StrongDual ℝ (EuclideanSpace ℝ (N × N))) (S : Matrix N N ℝ) (hS : S.IsSymm) :
    let H₀ := toMat ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (N × N))).symm L)
    let H := (1 / 2 : ℝ) • (H₀ + H₀ᵀ)
    L (fromMat S) = ∑ i : N, ∑ j : N, H i j * S i j := by
  intro H₀ H
  have h1 : L (fromMat S) = ∑ i : N, ∑ j : N, H₀ i j * S i j := by
    rw [← InnerProductSpace.toDual_symm_apply,
      ← fromMat_toMat ((InnerProductSpace.toDual ℝ _).symm L), inner_fromMat]
  have h2 : ∑ i : N, ∑ j : N, H₀ j i * S i j = ∑ i : N, ∑ j : N, H₀ i j * S i j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hij := congrFun (congrFun hS j) i
    simp only [Matrix.transpose_apply] at hij
    rw [hij]
  have h3 : ∑ i : N, ∑ j : N, H i j * S i j =
      (1 / 2 : ℝ) * (∑ i : N, ∑ j : N, H₀ i j * S i j + ∑ i : N, ∑ j : N, H₀ j i * S i j) := by
    sum_ring [H, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]
  linarith

/-- Inner product of a symmetric block matrix `H` with `fromBlocks 0 W Wᵀ 0`. -/
private theorem sum_symm_mul_fromBlocks_offDiag {X Y : Type*} [Fintype X] [Fintype Y]
    {H : Matrix (X ⊕ Y) (X ⊕ Y) ℝ} (hH : H.IsSymm) (W : Matrix X Y ℝ) :
    ∑ i : X ⊕ Y, ∑ j : X ⊕ Y, H i j * Matrix.fromBlocks 0 W Wᵀ 0 i j =
      2 * ∑ x : X, ∑ y : Y, W x y * H (Sum.inl x) (Sum.inr y) := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ x : X, ∑ j : X ⊕ Y, H (Sum.inl x) j * Matrix.fromBlocks 0 W Wᵀ 0 (Sum.inl x) j =
      ∑ x : X, ∑ y : Y, W x y * H (Sum.inl x) (Sum.inr y) := by
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      mul_zero, sum_const_zero, zero_add]
    exact sum_congr rfl fun y _ => mul_comm _ _
  have h2 : ∑ y : Y, ∑ j : X ⊕ Y, H (Sum.inr y) j * Matrix.fromBlocks 0 W Wᵀ 0 (Sum.inr y) j =
      ∑ x : X, ∑ y : Y, W x y * H (Sum.inl x) (Sum.inr y) := by
    have hswap : ∑ y : Y, ∑ j : X ⊕ Y, H (Sum.inr y) j * Matrix.fromBlocks 0 W Wᵀ 0 (Sum.inr y) j =
        ∑ y : Y, ∑ x : X, W x y * H (Sum.inl x) (Sum.inr y) := by
      refine sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        mul_zero, sum_const_zero, add_zero, Matrix.transpose_apply]
      refine sum_congr rfl fun x _ => ?_
      have hsym := congrFun (congrFun hH (Sum.inl x)) (Sum.inr y)
      simp only [Matrix.transpose_apply] at hsym
      rw [hsym, mul_comm]
    rw [hswap, sum_comm]
  linarith

private theorem fromBlocks_diag_sub_offDiag_eq {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (W : Matrix X Y ℝ) (d : X ⊕ Y → ℝ) :
    Matrix.fromBlocks (Matrix.diagonal (fun x => d (Sum.inl x))) (-W) (-Wᵀ)
        (Matrix.diagonal (fun y => d (Sum.inr y))) =
      Matrix.diagonal d - Matrix.fromBlocks 0 W Wᵀ 0 := by
  ext (x | y) (x' | y')
  · by_cases h : x = x'
    · simp [h]
    · have hne : (Sum.inl x : X ⊕ Y) ≠ Sum.inl x' := fun heq => h (Sum.inl.inj heq)
      simp [h, hne]
  · simp
  · simp
  · by_cases h : y = y'
    · simp [h]
    · have hne : (Sum.inr y : X ⊕ Y) ≠ Sum.inr y' := fun heq => h (Sum.inr.inj heq)
      simp [h, hne]

private theorem eq_zero_of_gamma2Dual_eq_zero {X Y : Type*} [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} (hW : gamma2Dual W = 0) : W = 0 := by
  classical
  ext x₀ y₀
  let F : Matrix X Y ℝ := Matrix.of fun x y =>
    (if x = x₀ then (1 : ℝ) else 0) * (if y = y₀ then (1 : ℝ) else 0)
  have hF : HasFactorNorm 1 F := ⟨zero_le_one, 1,
    fun x => WithLp.toLp 2 fun _ => if x = x₀ then 1 else 0,
    fun y => WithLp.toLp 2 fun _ => if y = y₀ then 1 else 0,
    fun x => by by_cases hx : x = x₀ <;> simp [hx, PiLp.norm_eq_of_L2],
    fun y => by by_cases hy : y = y₀ <;> simp [hy, PiLp.norm_eq_of_L2],
    fun x y => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      by_cases hx : x = x₀ <;> by_cases hy : y = y₀ <;> simp [F, dotProduct, hx, hy]⟩
  simpa [F, mul_ite, mul_one, mul_zero, hW] using abs_sum_mul_le_gamma2Dual W hF

/-- **Strong SDP duality for `gamma2Dual`** ([LeeShraibmanSpalek2008]):
for every `W : Matrix X Y ℝ` and every `t ≥ gamma2Dual W`, there exist nonnegative row/column
weights `p : X → ℝ`, `q : Y → ℝ` with `(∑ p + ∑ q) / 2 ≤ t` such that
`fromBlocks (diagonal p) (-W) (-Wᵀ) (diagonal q)` is positive semidefinite. -/
theorem exists_posSemidef_of_gamma2Dual_le {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (W : Matrix X Y ℝ) {t : ℝ} (ht : gamma2Dual W ≤ t) :
    ∃ (p : X → ℝ) (q : Y → ℝ), (∀ x, 0 ≤ p x) ∧ (∀ y, 0 ≤ q y) ∧
      (∑ x : X, p x) + (∑ y : Y, q y) ≤ 2 * t ∧
      (Matrix.fromBlocks (Matrix.diagonal p) (-W) (-Wᵀ) (Matrix.diagonal q)).PosSemidef := by
  classical
  by_cases ht0 : t = 0
  · subst ht0
    have hWeq := eq_zero_of_gamma2Dual_eq_zero (le_antisymm ht (gamma2Dual_nonneg W))
    refine ⟨0, 0, fun _ => le_rfl, fun _ => le_rfl, by simp, ?_⟩
    have hz : Matrix.fromBlocks (Matrix.diagonal (0 : X → ℝ)) (-W) (-Wᵀ)
        (Matrix.diagonal (0 : Y → ℝ)) = 0 := by
      rw [hWeq]
      ext (a | a) (b | b) <;> simp
    rw [hz]
    exact Matrix.PosSemidef.zero
  have ht_pos : 0 < t := lt_of_le_of_ne ((gamma2Dual_nonneg W).trans ht) (Ne.symm ht0)
  let N := X ⊕ Y
  let E := EuclideanSpace ℝ (N × N)
  let BW : Matrix N N ℝ := Matrix.fromBlocks 0 W Wᵀ 0
  let PSD : Set E := {v : E | (toMat v).PosSemidef}
  let DSimp : Set E := {v : E | ∃ d : N → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i : N, d i ≤ 2 * t) ∧
    v = fromMat (Matrix.diagonal d)}
  let C : Set E := DSimp + (-PSD)
  have hmem : fromMat BW ∈ C := by
    by_contra hnot
    have hPSD_conv : Convex ℝ PSD := fun x hx y hy a b ha hb _ => by
      change (toMat (a • x + b • y)).PosSemidef
      have hrew : toMat (a • x + b • y) = a • toMat x + b • toMat y := Matrix.ext fun _ _ => rfl
      rw [hrew]
      exact (hx.smul ha).add (hy.smul hb)
    obtain ⟨hDSimp_conv, hDSimp_compact⟩ := convex_and_isCompact_diagSimplex (N := N) ht_pos.le
    obtain ⟨L, s, hLC, hs_lt⟩ := geometric_hahn_banach_closed_point
      (hDSimp_conv.add hPSD_conv.neg)
      ((isClosed_posSemidef_set.neg).add_left_of_isCompact hDSimp_compact) hnot
    let H₀ : Matrix N N ℝ := toMat ((InnerProductSpace.toDual ℝ E).symm L)
    let H : Matrix N N ℝ := (1 / 2 : ℝ) • (H₀ + H₀ᵀ)
    have hH_sym : H.IsSymm := Matrix.ext fun i j => by
      simp only [H, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]
      ring
    have h0D : (0 : E) ∈ DSimp :=
      ⟨0, fun _ => le_rfl, by simp [ht_pos.le], PiLp.ext fun _ => by simp [fromMat]⟩
    have h0P : (0 : E) ∈ PSD := by
      change (toMat (0 : E)).PosSemidef
      rw [show toMat (0 : E) = 0 from Matrix.ext fun _ _ => rfl]
      exact Matrix.PosSemidef.zero
    have hs_pos : 0 < s := by
      have h0L := hLC 0 ⟨0, h0D, 0, by simpa using h0P, by simp⟩
      rwa [map_zero] at h0L
    have hH_psd : H.PosSemidef := posSemidef_of_neg_inner_lt hs_pos hH_sym fun M hM => by
      have hmemP : fromMat M ∈ PSD := by
        change (toMat (fromMat M)).PosSemidef
        rwa [toMat_fromMat]
      have hlt := hLC (-fromMat M) ⟨0, h0D, -fromMat M, by simpa using hmemP, by simp⟩
      rwa [map_neg, symmetrize_dual_apply L M hM.1] at hlt
    have hH_diag (i : N) : 2 * t * H i i < s := by
      let d : N → ℝ := fun j => if j = i then 2 * t else 0
      have hdD : fromMat (Matrix.diagonal d) ∈ DSimp :=
        ⟨d, fun j => by by_cases h : j = i <;> simp [d, h, ht_pos.le], by simp [d], rfl⟩
      have hlt := hLC (fromMat (Matrix.diagonal d))
        ⟨fromMat (Matrix.diagonal d), hdD, 0, by simpa using h0P, add_zero _⟩
      rw [symmetrize_dual_apply L (Matrix.diagonal d) (Matrix.isSymm_diagonal d)] at hlt
      have hval : ∑ a : N, ∑ b : N, H a b * Matrix.diagonal d a b = 2 * t * H i i := by
        simp [Matrix.diagonal_apply, d, mul_comm]
      linarith
    let G : Matrix N N ℝ := (2 * t / s) • H
    let F : Matrix X Y ℝ := Matrix.of fun x y => G (Sum.inl x) (Sum.inr y)
    have hF : HasFactorNorm 1 F :=
      (hasFactorNorm_one_iff_exists_posSemidef F).mpr ⟨G,
        hH_psd.smul (div_pos (by linarith) hs_pos).le,
        fun i => by
          simp only [G, Matrix.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, div_le_one hs_pos]
          exact (hH_diag i).le,
        fun _ _ => rfl⟩
    have hBW_sym : BW.IsSymm := Matrix.ext fun i j => by
      cases i <;> cases j <;> simp [BW]
    have hWF : ∑ x : X, ∑ y : Y, W x y * F x y = (t / s) * L (fromMat BW) := by
      rw [symmetrize_dual_apply L BW hBW_sym, sum_symm_mul_fromBlocks_offDiag hH_sym W,
        show ∑ x : X, ∑ y : Y, W x y * F x y =
          (2 * t / s) * ∑ x : X, ∑ y : Y, W x y * H (Sum.inl x) (Sum.inr y) from by
            sum_ring [F, G, Matrix.of_apply, Matrix.smul_apply]]
      ring
    have hgt : t < ∑ x : X, ∑ y : Y, W x y * F x y := by
      rw [hWF]
      have hmul := mul_lt_mul_of_pos_left hs_lt (div_pos ht_pos hs_pos)
      rwa [div_mul_cancel₀ _ hs_pos.ne'] at hmul
    linarith [(le_abs_self _).trans (abs_sum_mul_le_gamma2Dual W hF)]
  rcases hmem with ⟨_, ⟨d, hd0, hds, rfl⟩, vM, hvM, hsum_eq⟩
  refine ⟨fun x => d (Sum.inl x), fun y => d (Sum.inr y),
    fun x => hd0 (Sum.inl x), fun y => hd0 (Sum.inr y), ?_, ?_⟩
  · rw [← Fintype.sum_sum_type]
    exact hds
  · have hM_eq : Matrix.fromBlocks (Matrix.diagonal (fun x => d (Sum.inl x))) (-W) (-Wᵀ)
        (Matrix.diagonal (fun y => d (Sum.inr y))) = toMat (-vM) := by
      have hdiff : -vM = fromMat (Matrix.diagonal d - BW) := by
        rw [eq_sub_of_add_eq' hsum_eq, neg_sub]
        exact PiLp.ext fun _ => rfl
      rw [hdiff, toMat_fromMat]
      exact fromBlocks_diag_sub_offDiag_eq W d
    rw [hM_eq]
    simpa [PSD] using hvM

/-- The unit ball of `γ₂` (`{v | HasFactorNorm 1 (toMat v)}`) is compact in `EuclideanSpace`. -/
private theorem isCompact_hasFactorNorm_one {X Y : Type*} [Finite X] [Finite Y] :
    IsCompact {v : EuclideanSpace ℝ (X × Y) | HasFactorNorm 1 (toMat v)} := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let N := X ⊕ Y
  let GSet : Set (EuclideanSpace ℝ (N × N)) :=
    {v | (toMat v).PosSemidef ∧ ∀ i : N, v.ofLp (i, i) ≤ 1}
  have hG_closed : IsClosed GSet := by
    have hG_eq : GSet = {v : EuclideanSpace ℝ (N × N) | (toMat v).PosSemidef} ∩
        ⋂ i : N, {v : EuclideanSpace ℝ (N × N) | v.ofLp (i, i) ≤ (1 : ℝ)} := by
      ext v
      simp [GSet]
    rw [hG_eq]
    exact isClosed_posSemidef_set.inter
      (isClosed_iInter fun i : N =>
        isClosed_le (EuclideanSpace.proj (i, i)).continuous continuous_const)
  have hG_bdd : Bornology.IsBounded GSet := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (N × N))]
    refine ⟨Real.sqrt (Fintype.card (N × N) : ℝ), fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨w, hinner⟩ := exists_gram_of_posSemidef hv.1
    have hnorm (i : N) : ‖w i‖ ≤ 1 :=
      norm_le_one_of_inner_le_one (le_of_eq_of_le (hinner i i) (hv.2 i))
    have hentry (i j : N) : |v.ofLp (i, j)| ≤ 1 := by
      have hEq : v.ofLp (i, j) = ⟪w i, w j⟫ := (hinner i j).symm
      rw [hEq]
      exact (abs_real_inner_le_norm (w i) (w j)).trans
        ((mul_le_mul (hnorm i) (hnorm j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (Fintype.card (N × N) : ℝ)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ p : N × N, v.ofLp p ^ 2
          ≤ ∑ _p : N × N, (1 : ℝ) := sum_le_sum fun ⟨i, j⟩ _ => by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
        _ = (Fintype.card (N × N) : ℝ) := by simp
    nlinarith [norm_nonneg v, Real.sqrt_nonneg (Fintype.card (N × N) : ℝ)]
  let proj : EuclideanSpace ℝ (N × N) → EuclideanSpace ℝ (X × Y) := fun v =>
    WithLp.toLp 2 fun p : X × Y => v.ofLp (Sum.inl p.1, Sum.inr p.2)
  have hproj_cont : Continuous proj :=
    (PiLp.continuous_toLp 2 (fun _ : X × Y => ℝ)).comp
      (continuous_pi fun p => (EuclideanSpace.proj (Sum.inl p.1, Sum.inr p.2)).continuous)
  have himg : {v : EuclideanSpace ℝ (X × Y) | HasFactorNorm 1 (toMat v)} = proj '' GSet := by
    ext v
    simp only [GSet, proj, Set.mem_ofPred_eq, Set.mem_image,
      hasFactorNorm_one_iff_exists_posSemidef]
    constructor
    · rintro ⟨G, hG, hdiag, hblock⟩
      exact ⟨fromMat G, ⟨toMat_fromMat G ▸ hG, hdiag⟩,
        PiLp.ext fun ⟨x, y⟩ => hblock x y⟩
    · rintro ⟨w, ⟨hw_psd, hw_diag⟩, rfl⟩
      exact ⟨toMat w, hw_psd, hw_diag, fun _ _ => rfl⟩
  rw [himg]
  exact (Metric.isCompact_of_isClosed_isBounded hG_closed hG_bdd).image hproj_cont

private theorem exists_gamma2Dual_le_one_lt_abs_sum_pos {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Matrix X Y ℝ) {t : ℝ} (ht0 : 0 < t) (ht : t < gamma2Norm A) :
    ∃ W : Matrix X Y ℝ, gamma2Dual W ≤ 1 ∧ t < |∑ x : X, ∑ y : Y, A x y * W x y| := by
  classical
  let E := EuclideanSpace ℝ (X × Y)
  let K : Set E := {v : E | HasFactorNorm 1 (toMat v)}
  have hK_conv : Convex ℝ K := fun v₁ hv₁ v₂ hv₂ a b ha hb hab => by
    change HasFactorNorm 1 (toMat (a • v₁ + b • v₂))
    rw [show toMat (a • v₁ + b • v₂) = a • toMat v₁ + b • toMat v₂ from Matrix.ext fun _ _ => rfl]
    have hadd := (hv₁.smul a).add (hv₂.smul b)
    rwa [abs_of_nonneg ha, abs_of_nonneg hb, mul_one, mul_one, hab] at hadd
  have hnot : fromMat (t⁻¹ • A) ∉ K := by
    intro hmem
    change HasFactorNorm 1 (toMat (fromMat (t⁻¹ • A))) at hmem
    rw [toMat_fromMat] at hmem
    have htA : HasFactorNorm t A := by
      have h := hmem.smul t
      rwa [smul_inv_smul₀ ht0.ne', abs_of_pos ht0, mul_one] at h
    exact not_le_of_gt ht (gamma2Norm_le htA)
  obtain ⟨L, s, hLK, hs_lt⟩ :=
    geometric_hahn_banach_closed_point hK_conv isCompact_hasFactorNorm_one.isClosed hnot
  let W₀ : Matrix X Y ℝ := toMat ((InnerProductSpace.toDual ℝ E).symm L)
  have hL_eq (M : Matrix X Y ℝ) : L (fromMat M) = ∑ x : X, ∑ y : Y, W₀ x y * M x y := by
    rw [← InnerProductSpace.toDual_symm_apply,
      ← fromMat_toMat ((InnerProductSpace.toDual ℝ E).symm L), inner_fromMat]
  have hs_pos : 0 < s := by
    have h0K : (0 : E) ∈ K := by
      change HasFactorNorm 1 (toMat (0 : E))
      rw [show toMat (0 : E) = 0 from Matrix.ext fun _ _ => rfl]
      exact HasFactorNorm.zero.mono zero_le_one
    have h0L := hLK 0 h0K
    rwa [map_zero] at h0L
  have hdual_le : gamma2Dual W₀ ≤ s := by
    refine gamma2Dual_le fun F hF => ?_
    have hmem (M : Matrix X Y ℝ) (hM : HasFactorNorm 1 M) :
        ∑ x : X, ∑ y : Y, W₀ x y * M x y < s := by
      rw [← hL_eq M]
      refine hLK (fromMat M) ?_
      change HasFactorNorm 1 (toMat (fromMat M))
      rwa [toMat_fromMat]
    have h1 := hmem F hF
    have h2 := hmem (-F) hF.neg
    rw [show ∑ x : X, ∑ y : Y, W₀ x y * (-F) x y = -(∑ x : X, ∑ y : Y, W₀ x y * F x y) from by
      sum_ring [Matrix.neg_apply]] at h2
    exact abs_le.mpr ⟨by linarith, h1.le⟩
  refine ⟨s⁻¹ • W₀, ?_, ?_⟩
  · rw [gamma2Dual_smul, abs_inv, abs_of_pos hs_pos, inv_mul_eq_div, div_le_one hs_pos]
    exact hdual_le
  · have hA_eq : ∑ x : X, ∑ y : Y, A x y * (s⁻¹ • W₀) x y =
        (t / s) * L (fromMat (t⁻¹ • A)) := by
      rw [sum_mul_smul, hL_eq (t⁻¹ • A), sum_mul_smul, sum_mul_comm A W₀]
      field_simp [ht0.ne', hs_pos.ne']
    have hgt : t < ∑ x : X, ∑ y : Y, A x y * (s⁻¹ • W₀) x y := by
      rw [hA_eq]
      have hmul := mul_lt_mul_of_pos_left hs_lt (div_pos ht0 hs_pos)
      rwa [div_mul_cancel₀ _ hs_pos.ne'] at hmul
    exact hgt.trans_le (le_abs_self _)

/-- **Bipolar duality for `gamma2Norm`**: for every `A : Matrix X Y ℝ` and `t < gamma2Norm A`,
there exists a dual matrix `W` with `gamma2Dual W ≤ 1` and `t < |∑ x, ∑ y, A x y * W x y|`. -/
theorem exists_gamma2Dual_le_one_lt_abs_sum {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Matrix X Y ℝ) {t : ℝ} (ht : t < gamma2Norm A) :
    ∃ W : Matrix X Y ℝ, gamma2Dual W ≤ 1 ∧ t < |∑ x : X, ∑ y : Y, A x y * W x y| := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · refine ⟨0, (gamma2Dual_le_sum_abs 0).trans (by simp), ?_⟩
    simpa using ht0
  · exact (exists_gamma2Dual_le_one_lt_abs_sum_pos A (half_pos ht) (half_lt_self ht)).imp
      fun W hW => ⟨hW.1, (half_pos ht).trans hW.2⟩
  · exact exists_gamma2Dual_le_one_lt_abs_sum_pos A ht0 ht

end Cslib.Communication
