/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/Ellipsoid.lean`)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Ellipsoids and the central-cut update

For a positive definite `A : Matrix ι ι ℝ` and `c : ι → ℝ`, the ellipsoid
`Matrix.ellipsoid A c = {x | (x - c) ⬝ᵥ A⁻¹ *ᵥ (x - c) ≤ 1}` has volume `√(det A)` times the
volume of the Euclidean unit ball. A *central cut* through the center `c` in direction `a ≠ 0`
keeps the half `{x | a ⬝ᵥ x ≤ a ⬝ᵥ c}`. With `n = card ι` and `b = A a / √(aᵀ A a)`, the
central-cut update

`c' = c - b / (n + 1)`,  `A' = n² / (n² - 1) · (A - 2 / (n + 1) · b bᵀ)`

(for `n ≥ 2`; for `n = 1` it is bisection, `A' = A / 4`) gives an ellipsoid `E(A', c')` that
contains the half-ellipsoid and whose volume is smaller by the factor
`(n² / (n² - 1)) ^ ((n - 1) / 2) · n / (n + 1) < exp (-1 / (2 (n + 1)))`. This is the geometric
step of Khachiyan's ellipsoid method; the iteration with a separation oracle is
`Cslib.Algorithms.Ellipsoid`.

`centralCutShape` guards `n = 1` explicitly as `A / 4` (`centralCutShape_of_card_eq_one`) and uses
the textbook formula `n² / (n² - 1) · (A - 2 / (n + 1) · b bᵀ)` for `n ≠ 1`
(`centralCutShape_of_two_le_card`), avoiding division by `n² - 1 = 0` at `n = 1`.

The proofs are direct: the inverse of `A'` is
`(n² - 1) / n² · A⁻¹ + 2 (n + 1) / n² · a aᵀ / (aᵀ A a)` (`inv_centralCutShape`), containment
reduces to Cauchy–Schwarz for `A⁻¹`, the determinant follows from the matrix determinant lemma,
and the volume formula uses `CFC.sqrt A` and Mathlib's `addHaar_preimage_linearMap` and
`EuclideanSpace.volume_closedBall`.

## Main definitions

* `Matrix.ellipsoid`: the ellipsoid `{x | (x - c) ⬝ᵥ A⁻¹ *ᵥ (x - c) ≤ 1}`.
* `Matrix.centralCutDir`, `Matrix.centralCutCenter`, `Matrix.centralCutShape`: the central-cut
  update.

## Main results

* `Matrix.convex_ellipsoid`: ellipsoids with positive definite shape are convex.
* `Matrix.volume_ellipsoid`: `vol E(A, c) = √(det A) · vol E(1, 0)`, and
  `Matrix.volume_ellipsoid_one_zero` identifies `E(1, 0)` with the Euclidean unit ball.
* `Matrix.PosDef.centralCutShape`: the updated shape is positive definite.
* `Matrix.ellipsoid_inter_halfspace_subset`: `E(A, c) ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ E(A', c')`.
* `Matrix.det_centralCutShape`, `Matrix.det_centralCutShape_of_card_eq_one`:
  `det A' = (n² / (n² - 1)) ^ (n - 1) · (n / (n + 1))² · det A` for `n ≥ 2` and `det A / 4` for
  `n = 1`.
* `Matrix.volume_ellipsoid_centralCut_lt`: `vol E(A', c') < exp (-1 / (2 (n + 1))) · vol E(A, c)`.

## References

* [BertsimasTsitsiklis1997], Section 8.2, Theorem 8.1
* [GrotschelLovaszSchrijver1988], Section 3.1
* [Khachiyan1979]
-/

public section

open MeasureTheory

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ellipsoid `{x | (x - c) ⬝ᵥ A⁻¹ *ᵥ (x - c) ≤ 1}` with shape matrix `A` and center `c`. It is
the usual ellipsoid when `A` is positive definite [GrotschelLovaszSchrijver1988, Section 3.1]. -/
def ellipsoid (A : Matrix ι ι ℝ) (c : ι → ℝ) : Set (ι → ℝ) :=
  {x | (x - c) ⬝ᵥ (A⁻¹ *ᵥ (x - c)) ≤ 1}

theorem mem_ellipsoid {A : Matrix ι ι ℝ} {c x : ι → ℝ} :
    x ∈ ellipsoid A c ↔ (x - c) ⬝ᵥ (A⁻¹ *ᵥ (x - c)) ≤ 1 := Iff.rfl

theorem center_mem_ellipsoid (A : Matrix ι ι ℝ) (c : ι → ℝ) : c ∈ ellipsoid A c := by
  simp [mem_ellipsoid]

/-- The unit ellipsoid `E(1, 0)` is the preimage of the closed unit ball of `EuclideanSpace ℝ ι`. -/
theorem ellipsoid_one_zero :
    ellipsoid (1 : Matrix ι ι ℝ) 0 =
      WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ ι) 1 := by
  ext x
  simp only [mem_ellipsoid, sub_zero, inv_one, one_mulVec, Set.mem_preimage,
    mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Real.sqrt_le_one,
    dotProduct, ← sq]

open scoped MatrixOrder in
private lemma ellipsoid_eq_preimage {A : Matrix ι ι ℝ} (hA : A.PosDef) (c : ι → ℝ) :
    ellipsoid A c =
      (fun x => -c + x) ⁻¹' ((CFC.sqrt A)⁻¹.mulVecLin ⁻¹' ellipsoid (1 : Matrix ι ι ℝ) 0) := by
  have hST : (CFC.sqrt A)ᵀ = CFC.sqrt A :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.isSymm.eq
  ext x
  simp only [mem_ellipsoid, Set.mem_preimage, sub_zero, inv_one, one_mulVec, mulVecLin_apply,
    neg_add_eq_sub]
  rw [dotProduct_mulVec ((CFC.sqrt A)⁻¹ *ᵥ (x - c)), ← mulVec_transpose, transpose_nonsing_inv,
    hST, mulVec_mulVec, ← Matrix.mul_inv_rev,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, dotProduct_comm]

open scoped MatrixOrder in
/-- An ellipsoid with positive definite shape is convex. -/
theorem convex_ellipsoid {A : Matrix ι ι ℝ} (hA : A.PosDef) (c : ι → ℝ) :
    Convex ℝ (ellipsoid A c) := by
  rw [ellipsoid_eq_preimage hA c, ellipsoid_one_zero]
  have hball : Convex ℝ (WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ ι) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ ι) 1).linear_preimage
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap
  exact (hball.linear_preimage (CFC.sqrt A)⁻¹.mulVecLin).translate_preimage_right (-c)

/-- The ellipsoid with shape `r² • 1` is the closed Euclidean ball of radius `r`. -/
theorem ellipsoid_sq_smul_one {r : ℝ} (hr : r ≠ 0) (z : ι → ℝ) :
    ellipsoid ((r ^ 2) • (1 : Matrix ι ι ℝ)) z = {x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2} := by
  have hinv : ((r ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (r ^ 2)⁻¹ • 1 :=
    inv_eq_left_inv (by simp [hr])
  ext x
  simp only [mem_ellipsoid, hinv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    inv_mul_le_iff₀ (sq_pos_of_ne_zero hr), mul_one, Set.mem_ofPred_eq]

omit [Fintype ι] in
theorem PosDef.sq_smul_one {r : ℝ} (hr : r ≠ 0) : ((r ^ 2) • (1 : Matrix ι ι ℝ)).PosDef :=
  PosDef.one.smul (by positivity)

section Volume

/-- The volume of the unit ellipsoid is that of the Euclidean unit ball, so it is
`π ^ (n / 2) / Γ (n / 2 + 1)` by `EuclideanSpace.volume_closedBall`. -/
theorem volume_ellipsoid_one_zero :
    volume (ellipsoid (1 : Matrix ι ι ℝ) 0) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1) := by
  rw [ellipsoid_one_zero, (PiLp.volume_preserving_toLp ι).measure_preimage
    measurableSet_closedBall.nullMeasurableSet]

theorem volume_ellipsoid_one_zero_pos : 0 < volume (ellipsoid (1 : Matrix ι ι ℝ) 0) :=
  (volume_ellipsoid_one_zero (ι := ι)).symm ▸ Metric.measure_closedBall_pos _ _ one_pos

theorem volume_ellipsoid_one_zero_lt_top : volume (ellipsoid (1 : Matrix ι ι ℝ) 0) < ⊤ :=
  (volume_ellipsoid_one_zero (ι := ι)).symm ▸ measure_closedBall_lt_top

open scoped MatrixOrder in
/-- **Volume of an ellipsoid**: `vol E(A, c) = √(det A) · vol E(1, 0)` for positive definite `A`
[GrotschelLovaszSchrijver1988, Section 3.1]. -/
theorem volume_ellipsoid {A : Matrix ι ι ℝ} (hA : A.PosDef) (c : ι → ℝ) :
    volume (ellipsoid A c) = ENNReal.ofReal √A.det * volume (ellipsoid (1 : Matrix ι ι ℝ) 0) := by
  rw [ellipsoid_eq_preimage hA c, measure_preimage_add]
  have hdet : (CFC.sqrt A)⁻¹.mulVecLin.det = (√A.det)⁻¹ := by
    rw [Matrix.det_mulVecLin, det_nonsing_inv, Ring.inverse_eq_inv',
      show (CFC.sqrt A).det = √A.det by simpa using hA.posSemidef.det_sqrt]
  rw [Measure.addHaar_preimage_linearMap volume
    (hdet ▸ inv_ne_zero (Real.sqrt_pos.mpr hA.det_pos).ne'),
    hdet, inv_inv, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem volume_ellipsoid_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) (c : ι → ℝ) :
    0 < volume (ellipsoid A c) := by
  rw [volume_ellipsoid hA]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hA.det_pos)).ne'
    volume_ellipsoid_one_zero_pos.ne'

theorem volume_ellipsoid_lt_top {A : Matrix ι ι ℝ} (hA : A.PosDef) (c : ι → ℝ) :
    volume (ellipsoid A c) < ⊤ := by
  rw [volume_ellipsoid hA]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_ellipsoid_one_zero_lt_top

/-- The ball `E(r² • 1, z)` of radius `r > 0` has volume `rⁿ · vol E(1, 0)`. -/
theorem volume_ellipsoid_sq_smul_one {r : ℝ} (hr : 0 < r) (z : ι → ℝ) :
    volume (ellipsoid ((r ^ 2) • (1 : Matrix ι ι ℝ)) z) =
      ENNReal.ofReal (r ^ Fintype.card ι) * volume (ellipsoid (1 : Matrix ι ι ℝ) 0) := by
  rw [volume_ellipsoid (PosDef.sq_smul_one hr.ne'), det_smul, det_one, mul_one, ← pow_mul,
    mul_comm 2, pow_mul, Real.sqrt_sq (by positivity)]

end Volume

/-- The direction `b = A a / √(aᵀ A a)` of a central cut with normal `a`: the new center moves from
`c` by `-b / (n + 1)`. -/
@[expose] noncomputable def centralCutDir (A : Matrix ι ι ℝ) (a : ι → ℝ) : ι → ℝ :=
  (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ • (A *ᵥ a)

/-- The center `c - b / (n + 1)` of the ellipsoid after a central cut of `E(A, c)` with normal
`a`, keeping `{x | a ⬝ᵥ x ≤ a ⬝ᵥ c}`. Here `n = card ι` and `b = centralCutDir A a`. -/
@[expose] noncomputable def centralCutCenter (A : Matrix ι ι ℝ) (c a : ι → ℝ) : ι → ℝ :=
  c - ((Fintype.card ι : ℝ) + 1)⁻¹ • centralCutDir A a

/-- The shape of the ellipsoid after a central cut with normal `a`, where `n = card ι` and
`b = centralCutDir A a`: `A / 4` for `n = 1` (`centralCutShape_of_card_eq_one`), and
`n² / (n² - 1) · (A - 2 / (n + 1) · b bᵀ)` for `n ≥ 2` (`centralCutShape_of_two_le_card`). -/
noncomputable def centralCutShape (A : Matrix ι ι ℝ) (a : ι → ℝ) : Matrix ι ι ℝ :=
  if Fintype.card ι = 1 then
    (1 / 4 : ℝ) • A
  else
    ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1)) •
      (A - (2 / ((Fintype.card ι : ℝ) + 1)) •
        vecMulVec (centralCutDir A a) (centralCutDir A a))

omit [DecidableEq ι] in
/-- In dimension one the central cut is bisection: the new shape is `A / 4`. -/
theorem centralCutShape_of_card_eq_one (A : Matrix ι ι ℝ) (a : ι → ℝ)
    (h : Fintype.card ι = 1) :
    centralCutShape A a = (1 / 4 : ℝ) • A := by
  simp [centralCutShape, h]

omit [DecidableEq ι] in
/-- For `n ≥ 2`, `centralCutShape` is the update of [GrotschelLovaszSchrijver1988, Section 3.1]
and [BertsimasTsitsiklis1997, Theorem 8.1]. -/
theorem centralCutShape_of_two_le_card (A : Matrix ι ι ℝ) (a : ι → ℝ)
    (h : 2 ≤ Fintype.card ι) :
    centralCutShape A a = ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1)) •
      (A - (2 / ((Fintype.card ι : ℝ) + 1)) •
        vecMulVec (centralCutDir A a) (centralCutDir A a)) := by
  have hne : Fintype.card ι ≠ 1 := by omega
  simp [centralCutShape, hne]

section Cut

variable {A : Matrix ι ι ℝ} {a : ι → ℝ}

omit [DecidableEq ι] in
private lemma card_pos_of_ne_zero (ha : a ≠ 0) : 0 < Fintype.card ι :=
  Fintype.card_pos_iff.2 (not_isEmpty_iff.1 fun _ => ha (Subsingleton.elim _ _))

/-- The dual vector `a / √(aᵀ A a)`, with `A *ᵥ cutDual A a = centralCutDir A a`. -/
private noncomputable def cutDual (A : Matrix ι ι ℝ) (a : ι → ℝ) : ι → ℝ :=
  (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ • a

omit [DecidableEq ι] in
private lemma mulVec_cutDual : A *ᵥ cutDual A a = centralCutDir A a := by
  simp [cutDual, centralCutDir, mulVec_smul]

private lemma inv_mulVec_centralCutDir (hA : A.PosDef) :
    A⁻¹ *ᵥ centralCutDir A a = cutDual A a := by
  rw [← mulVec_cutDual, mulVec_mulVec,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]

omit [DecidableEq ι] in
private lemma centralCutDir_dotProduct_cutDual (hA : A.PosDef) (ha : a ≠ 0) :
    centralCutDir A a ⬝ᵥ cutDual A a = 1 := by
  have hs : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
  simp only [cutDual, centralCutDir, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (A *ᵥ a) a, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs.le,
    inv_mul_cancel₀ hs.ne']

/-- The inverse of `centralCutShape A a`. -/
private noncomputable def cutInv (A : Matrix ι ι ℝ) (a : ι → ℝ) : Matrix ι ι ℝ :=
  (((Fintype.card ι : ℝ) ^ 2 - 1) / (Fintype.card ι : ℝ) ^ 2) • A⁻¹ +
    (2 * ((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ) ^ 2) •
      vecMulVec (cutDual A a) (cutDual A a)

private lemma centralCutShape_mul_cutInv (hA : A.PosDef) (ha : a ≠ 0) :
    centralCutShape A a * cutInv A a = 1 := by
  have hba := centralCutDir_dotProduct_cutDual hA ha
  have hAW : A * vecMulVec (cutDual A a) (cutDual A a) =
      vecMulVec (centralCutDir A a) (cutDual A a) := by
    rw [mul_vecMulVec, mulVec_cutDual]
  rcases Nat.eq_or_lt_of_le (card_pos_of_ne_zero ha) with h1 | h2
  · rw [centralCutShape_of_card_eq_one A a h1.symm, cutInv, ← h1]
    obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp h1.symm
    have hvec : vecMulVec (centralCutDir A a) (cutDual A a) = 1 := by
      ext i j
      rw [Subsingleton.elim i default, Subsingleton.elim j default]
      simpa [vecMulVec_apply, dotProduct] using hba
    simp only [Nat.cast_one, one_pow, sub_self, zero_div, zero_smul, zero_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hAW, hvec]
    norm_num
  · have hAA : A * A⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit)
    have hBA : vecMulVec (centralCutDir A a) (centralCutDir A a) * A⁻¹ =
        vecMulVec (centralCutDir A a) (cutDual A a) := by
      rw [vecMulVec_mul, ← mulVec_transpose, hA.inv.isHermitian.isSymm.eq,
        inv_mulVec_centralCutDir hA]
    have hBW : vecMulVec (centralCutDir A a) (centralCutDir A a) *
        vecMulVec (cutDual A a) (cutDual A a) = vecMulVec (centralCutDir A a) (cutDual A a) := by
      rw [vecMulVec_mul_vecMulVec, hba, one_smul]
    set n : ℝ := (Fintype.card ι : ℝ) with hn_def
    have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.2 h2
    have hnn : n ^ 2 - 1 ≠ 0 := by nlinarith
    ext i j
    simp only [centralCutShape_of_two_le_card A a h2, cutInv, ← hn_def, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, hAA, hBA, hAW, hBW, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- The inverse of the updated shape is `(n² - 1) / n² · A⁻¹ + 2 (n + 1) / n² · a aᵀ / (aᵀ A a)`. -/
theorem inv_centralCutShape (hA : A.PosDef) (ha : a ≠ 0) :
    (centralCutShape A a)⁻¹ =
      (((Fintype.card ι : ℝ) ^ 2 - 1) / (Fintype.card ι : ℝ) ^ 2) • A⁻¹ +
        (2 * ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) ^ 2 * (a ⬝ᵥ (A *ᵥ a)))) •
          vecMulVec a a := by
  have hs : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
  have hW : vecMulVec (cutDual A a) (cutDual A a) = (a ⬝ᵥ (A *ᵥ a))⁻¹ • vecMulVec a a := by
    rw [cutDual, smul_vecMulVec, vecMulVec_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt hs.le]
  rw [inv_eq_right_inv (centralCutShape_mul_cutInv hA ha), cutInv, hW, smul_smul]
  congr 2
  field_simp

omit [DecidableEq ι] in
/-- The updated shape matrix is positive definite, so the update can be iterated. -/
theorem PosDef.centralCutShape (hA : A.PosDef) (ha : a ≠ 0) : (centralCutShape A a).PosDef := by
  classical
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 (card_pos_of_ne_zero ha)
  have hpsd : (cutInv A a).PosSemidef :=
    PosSemidef.add (hA.inv.posSemidef.smul
      (div_nonneg (sub_nonneg.2 (one_le_pow₀ hn1)) (sq_nonneg _)))
      (PosSemidef.smul (by simpa using posSemidef_vecMulVec_self_star (cutDual A a))
        (by positivity))
  have hunit : IsUnit (cutInv A a) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse (centralCutShape_mul_cutInv hA ha))
  have := (hpsd.posDef_iff_isUnit.mpr hunit).inv
  rwa [inv_eq_left_inv (centralCutShape_mul_cutInv hA ha)] at this

/-- **Half-ellipsoid containment**: the updated ellipsoid contains the half of `E(A, c)` on the side
`a ⬝ᵥ x ≤ a ⬝ᵥ c` of the hyperplane through the center [GrotschelLovaszSchrijver1988, Section 3.1],
[BertsimasTsitsiklis1997, Theorem 8.1(a)] (with the opposite sign convention for `a`). -/
theorem ellipsoid_inter_halfspace_subset (hA : A.PosDef) (ha : a ≠ 0) (c : ι → ℝ) :
    ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆
      ellipsoid (centralCutShape A a) (centralCutCenter A c a) := by
  rintro x ⟨hxE, hxH⟩
  simp only [mem_ellipsoid, Set.mem_ofPred_eq] at hxE hxH ⊢
  rw [inv_eq_right_inv (centralCutShape_mul_cutInv hA ha)]
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_pos_of_ne_zero ha
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set y := x - c with hy
  set b := centralCutDir A a with hb
  set a' := cutDual A a with ha'
  rw [show x - centralCutCenter A c a = y + (n + 1)⁻¹ • b by
    simp only [centralCutCenter, hy, hb, ← hn_def]
    abel]
  have hba : b ⬝ᵥ a' = 1 := centralCutDir_dotProduct_cutDual hA ha
  have hab : a' ⬝ᵥ b = 1 := dotProduct_comm b a' ▸ hba
  have hAb : A⁻¹ *ᵥ b = a' := inv_mulVec_centralCutDir hA
  set q := y ⬝ᵥ (A⁻¹ *ᵥ y) with hq
  set t := a' ⬝ᵥ y with ht
  have hyb : y ⬝ᵥ a' = t := dotProduct_comm _ _
  have ht0 : t ≤ 0 := by
    rw [ht, ha', cutDual, smul_dotProduct, hy, dotProduct_sub, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hxH)
  -- Cauchy–Schwarz for `A⁻¹`: `(yᵀ A⁻¹ b)² ≤ (yᵀ A⁻¹ y)(bᵀ A⁻¹ b) = q`.
  have htq : t ^ 2 ≤ q := by
    simpa only [star_trivial, hAb, hyb, hba, mul_one, ← sq] using
      hA.inv.star_dotProduct_mulVec_mul_le y b
  have hbAy : b ⬝ᵥ (A⁻¹ *ᵥ y) = t := by
    rw [hA.inv.isHermitian.isSymm.dotProduct_mulVec_comm, hAb, hyb]
  simp only [cutInv, ← hn_def, ← ha', add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    mulVec_add, mulVec_smul, hAb, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct,
    hba, hab, hyb, ← ht, ← hq, hbAy, smul_eq_mul]
  have ht1 : -1 ≤ t := by nlinarith
  have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n ^ 2 - 1 by nlinarith) (sub_nonpos.2 hxE)
  have h2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n + 1 by linarith)
    (mul_nonpos_of_nonpos_of_nonneg ht0 (show 0 ≤ t + 1 by linarith))
  field_simp
  nlinarith

/-- In dimension one, the determinant of the updated shape is `det A / 4`. -/
theorem det_centralCutShape_of_card_eq_one (A : Matrix ι ι ℝ) (a : ι → ℝ)
    (h : Fintype.card ι = 1) :
    (centralCutShape A a).det = (1 / 4 : ℝ) * A.det := by
  rw [centralCutShape_of_card_eq_one A a h, det_smul, h, pow_one]

/-- The determinant of the updated shape for `n ≥ 2`:
`det A' = (n² / (n² - 1)) ^ (n - 1) · (n / (n + 1))² · det A`. -/
theorem det_centralCutShape (hA : A.PosDef) (ha : a ≠ 0) (h : 2 ≤ Fintype.card ι) :
    (centralCutShape A a).det =
      ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1)) ^ (Fintype.card ι - 1) *
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) ^ 2 * A.det := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.2 h
  have hnn : n ^ 2 - 1 ≠ 0 := by nlinarith
  have h1 : A - (2 / (n + 1)) • vecMulVec (centralCutDir A a) (centralCutDir A a) =
      (1 + vecMulVec (-(2 / (n + 1)) • centralCutDir A a) (cutDual A a)) * A := by
    rw [Matrix.add_mul, Matrix.one_mul, vecMulVec_mul, ← mulVec_transpose,
      hA.isHermitian.isSymm.eq, mulVec_cutDual, smul_vecMulVec, neg_smul, sub_eq_add_neg]
  -- the matrix determinant lemma, with `bᵀ A⁻¹ b = 1`
  rw [centralCutShape_of_two_le_card A a h, ← hn_def, h1, det_smul, det_mul, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, dotProduct_comm,
    centralCutDir_dotProduct_cutDual hA ha, smul_eq_mul, mul_one]
  nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card ι)]
  rw [pow_succ]
  field_simp
  ring

private lemma cut_ratio_lt {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) ^ (k - 1) * ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 <
      Real.exp (-1 / ((k : ℝ) + 1)) := by
  set n : ℝ := (k : ℝ)
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.2 hk
  have hnn : 0 < n ^ 2 - 1 := by nlinarith
  have h1 : n ^ 2 / (n ^ 2 - 1) ≤ Real.exp (1 / (n ^ 2 - 1)) := by
    rw [show n ^ 2 / (n ^ 2 - 1) = 1 / (n ^ 2 - 1) + 1 by
      field_simp
      ring]
    exact Real.add_one_le_exp _
  have h2 : n / (n + 1) < Real.exp (-1 / (n + 1)) := by
    rw [show n / (n + 1) = -1 / (n + 1) + 1 by
      field_simp
      ring]
    exact Real.add_one_lt_exp (div_neg_of_neg_of_pos (by norm_num) (by positivity)).ne
  calc (n ^ 2 / (n ^ 2 - 1)) ^ (k - 1) * (n / (n + 1)) ^ 2
      < Real.exp (1 / (n ^ 2 - 1)) ^ (k - 1) * Real.exp (-1 / (n + 1)) ^ 2 :=
        mul_lt_mul' (pow_le_pow_left₀ (by positivity) h1 _)
          (pow_lt_pow_left₀ h2 (by positivity) two_ne_zero) (by positivity) (by positivity)
    _ = Real.exp (-1 / (n + 1)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
          Nat.cast_sub (by omega), Nat.cast_one]
        congr 1
        push_cast
        field_simp
        ring

/-- **Volume ratio** of a central cut: `vol E(A', c') < exp (-1 / (2 (n + 1))) · vol E(A, c)`
[BertsimasTsitsiklis1997, Theorem 8.1(b)], [GrotschelLovaszSchrijver1988, Section 3.1]. Bertsimas
and Tsitsiklis state it for `n ≥ 2`; it is proved here for every `n ≥ 1`, the case `n = 1`
(bisection, ratio `1 / 2 < exp (-1 / 4)`) being handled via `det_centralCutShape_of_card_eq_one`
and `n ≥ 2` via `det_centralCutShape` using `1 + x ≤ exp x`. -/
theorem volume_ellipsoid_centralCut_lt (hA : A.PosDef) (ha : a ≠ 0) (c : ι → ℝ) :
    volume (ellipsoid (centralCutShape A a) (centralCutCenter A c a)) <
      ENNReal.ofReal (Real.exp (-1 / (2 * ((Fintype.card ι : ℝ) + 1)))) *
        volume (ellipsoid A c) := by
  rw [volume_ellipsoid (hA.centralCutShape ha), volume_ellipsoid hA, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.mul_lt_mul_left volume_ellipsoid_one_zero_pos.ne'
    volume_ellipsoid_one_zero_lt_top.ne ?_
  have hdet := hA.det_pos
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  rcases Nat.eq_or_lt_of_le (card_pos_of_ne_zero ha) with h1 | h2
  · rw [det_centralCutShape_of_card_eq_one A a h1.symm, Real.sqrt_mul (by norm_num), ← h1]
    refine mul_lt_mul_of_pos_right ?_ (Real.sqrt_pos.mpr hdet)
    have hhalf : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hexp : (-1 / 4 : ℝ) + 1 < Real.exp (-1 / 4) := Real.add_one_lt_exp (by norm_num)
    rw [hhalf]
    norm_num at hexp ⊢
    linarith
  · have hnn : 0 < (Fintype.card ι : ℝ) ^ 2 - 1 := by
      have : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.2 h2
      nlinarith
    rw [det_centralCutShape hA ha h2, Real.sqrt_mul (by positivity)]
    refine mul_lt_mul_of_pos_right ?_ (Real.sqrt_pos.mpr hdet)
    rw [Real.sqrt_lt' (Real.exp_pos _), ← Real.exp_natCast_mul]
    convert cut_ratio_lt h2 using 2
    push_cast
    field_simp

end Cut

end Matrix
