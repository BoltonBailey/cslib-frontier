/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.FlagCompletion
public import CslibFrontier.Foundations.Geometry.CAT0.Completion
import CslibFrontier.Foundations.Geometry.CAT0.Centering

/-!
# The flag completion is a CAT(0) cone, and centered site flags

The metric completion of the space of finite flags is a complete CAT(0) space
(`Cslib.SubspaceExpr.FlagCompletion.instCompleteCAT0Space`): the grid combination
`½ F + ½ G` of two flags satisfies the CN inequality, and the inequality passes to the
completion. With the zero flag as tip and the dilations of levels, it is a Euclidean cone
(`Cslib.SubspaceExpr.FlagCompletion.cone`) whose pairing at the tip is the pairing of flags
(`Cslib.SubspaceExpr.FlagCompletion.pairing_base`) [OpenAI2026HamiltonianPermanent,
Proposition 9.3].

**Centering of the site flags** [OpenAI2026HamiltonianPermanent, Section 10.2,
Equation (10.2)]. Let `y ↦ F(y)` map a complete CAT(0) space `Y` into the flag completion,
scaling every distance by `c` and sending the point `o` to the zero flag. If `o` is a
barycenter of `y_1, …, y_N`, then `∑ᵢ ⟨Q, F(y_i)⟩ ≤ 0` for every `Q`
(`Cslib.SubspaceExpr.FlagCompletion.sum_pair_nonpos`). The image is midpoint
convex. The sum of squared distances is minimized at the zero flag within the image, hence
also in the completion. Comparing with dilations of `Q` gives the inequality.
The site flag application in #8623 uses the standard deviation of a standard logistic
variable as the scale factor.

## Main definitions

* `FlagSpace.dilate` scales a finite flag. `FlagCompletion.cone` gives the completed cone.

## Main results

* `FlagSpace.exists_mid` supplies the midpoint inequality.
* `FlagCompletion.pairing_base` extends the pairing identity to the completion.
* `FlagCompletion.sum_pair_nonpos` transports the barycenter inequality to site flags.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Proposition 9.3 and
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Set Finset UniformSpace Cslib.CAT0

namespace Cslib.SubspaceExpr

variable {K J : Type*} [Field K] {D : DimCalculus K J}

namespace FlagSpace

theorem dist_sq (x y : FlagSpace K J D) : dist x y ^ 2 = x.toFlag.sqDist y.toFlag D := by
  rw [dist_def, Real.sq_sqrt (Flag.sqDist_nonneg _ _)]

variable (D) in
/-- The dilation of a flag by `max τ 0`. -/
@[expose] noncomputable def dilate (τ : ℝ) (x : FlagSpace K J D) : FlagSpace K J D :=
  ⟨x.toFlag.dilate (le_max_right τ 0)⟩

theorem dist_dilate {τ : ℝ} (hτ : 0 ≤ τ) (x y : FlagSpace K J D) :
    dist (dilate D τ x) (dilate D τ y) = τ * dist x y := by
  simp only [dist_def, dilate]
  rw [Flag.sqDist_dilate, max_eq_left hτ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ]

theorem pairing_zero (x z : FlagSpace K J D) :
    pairing (zero D) x z = x.toFlag.pairing z.toFlag D := by
  simp only [pairing, dist_sq, zero, Flag.sqDist_comm Flag.zeroFlag, Flag.sqDist_zeroFlag]
  rw [Flag.sqDist]
  ring

theorem dist_dilate_sq {τ : ℝ} (hτ : 0 ≤ τ) (x z : FlagSpace K J D) :
    dist x (dilate D τ z) ^ 2 =
      dist (zero D) x ^ 2 - 2 * τ * pairing (zero D) x z + τ ^ 2 * dist (zero D) z ^ 2 := by
  rw [pairing_zero]
  simp only [dist_sq, dilate, zero, Flag.sqDist_comm Flag.zeroFlag, Flag.sqDist_zeroFlag]
  rw [Flag.sqDist, Flag.pairing_dilate_left, Flag.pairing_dilate_right,
    Flag.pairing_dilate_right, max_eq_left hτ]
  ring

/-- **Grid midpoints satisfy the CN inequality.** -/
theorem exists_mid (x v : FlagSpace K J D) : ∃ m : FlagSpace K J D, ∀ z : FlagSpace K J D,
    dist z m ^ 2 ≤
      (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z v ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x v ^ 2 :=
  ⟨⟨Flag.comb x.toFlag v.toFlag (sub_nonneg.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)⟩, fun z => by
    simpa only [dist_sq] using
      Flag.sqDist_comb_le_cn x.toFlag v.toFlag z.toFlag (by norm_num) (by norm_num)⟩

end FlagSpace

namespace FlagCompletion

/-- **The flag completion is a complete CAT(0) space.** -/
instance instCompleteCAT0Space : CompleteCAT0Space (FlagCompletion D) :=
  CompleteCAT0Space.completion FlagSpace.exists_mid

variable (D) in
/-- **The flag completion is a Euclidean cone**, with the zero flag as tip and the dilation of
levels. -/
@[expose] noncomputable def cone : EuclideanCone (FlagCompletion D) :=
  EuclideanCone.completion ⟨FlagSpace.zero D, FlagSpace.dilate D,
    fun _ hτ => FlagSpace.dist_dilate_sq hτ⟩

@[simp] theorem cone_tip : (cone D).tip = base D := rfl

/-- **The pairing at the tip is the pairing of flags.** -/
theorem pairing_base (x y : FlagCompletion D) : pairing (base D) x y = pair D x y := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    refine isClosed_eq ?_ (continuous_pair (D := D))
    simp only [pairing]
    fun_prop
  | ih a b =>
    simp only [pair_coe, ← FlagSpace.pairing_zero, base, pairing, Completion.dist_eq]

/-- **Centering of the site flags** [OpenAI2026HamiltonianPermanent, Equation (10.2)]. Let `f`
scale distances of a complete CAT(0) space by `c` and send `o` to the zero flag. If `o` is a
barycenter of `y_1, …, y_N`, then `∑ᵢ ⟨Q, f(y_i)⟩ ≤ 0` for every `Q`. -/
theorem sum_pair_nonpos {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] {ι : Type*}
    [Fintype ι] (f : Y → FlagCompletion D) {c : ℝ}
    (hf : ∀ y z, dist (f y) (f z) = c * dist y z) {o : Y} (ho : f o = base D) (y : ι → Y)
    (hbar : IsBarycenter (fun _ => 1) y o) (Q : FlagCompletion D) :
    ∑ i, pair D Q (f (y i)) ≤ 0 := by
  have hconv : MidConvex (range f) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨mid a b, eq_mid_of_dist
      (by simp only [hf, dist_mid_left, mul_div_assoc])
      (by simp only [hf, dist_mid_right, mul_div_assoc])⟩
  have hmin : ∀ q ∈ range f, ∑ i, dist (base D) (f (y i)) ^ 2 ≤ ∑ i, dist q (f (y i)) ^ 2 := by
    rintro _ ⟨w, rfl⟩
    simp only [← ho, hf, mul_pow, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
    have h := hbar w
    simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (dist w o))]
  simpa only [cone_tip, pairing_base] using
    (cone D).centered_of_forall_le (fun i => f (y i))
      (forall_sum_dist_sq_le_of_midConvex hconv _ (fun i => ⟨y i, rfl⟩) hmin) Q

end FlagCompletion

end Cslib.SubspaceExpr
