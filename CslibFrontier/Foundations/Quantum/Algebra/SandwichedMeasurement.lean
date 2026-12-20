/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Algebra.Measurement
import CslibFrontier.Foundations.Quantum.Algebra.Consistency

/-!
# Sandwiched measurement effects

Sandwich each fine effect by the coarse effect indexed by its image. These
sandwiches form a submeasurement. For projective coarse effects they describe
measuring the coarse outcome first and retaining a matching fine outcome.
The remaining weight is a failure outcome.

## Main results

* `Cslib.Quantum.Measurement.sandwichBy` constructs the measurement with failure.
* `Cslib.Quantum.Measurement.abs_sum_weighted_sandwich_sub_le` compares two normalized families
  of sandwiches with the same positive middle operators.
-/

public section

namespace Cslib.Quantum

open Finset
open scoped BigOperators Real

variable {A α β : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Fintype α] [Fintype β]

namespace Measurement

private theorem sum_sandwich_le_one (M : Measurement α A) (T : Measurement β A) (f : β → α) :
    (∑ b, M.effect (f b) * T.effect b * M.effect (f b)) ≤ 1 := by
  classical
  rw [← sum_fiberwise univ f (fun b => M.effect (f b) * T.effect b * M.effect (f b)),
    ← M.sum_effect]
  refine sum_le_sum fun a _ => ?_
  have hfib : (∑ b with f b = a, M.effect (f b) * T.effect b * M.effect (f b)) =
      M.effect a * (T.map f).effect a * M.effect a := by
    rw [map_effect, mul_sum, sum_mul]
    exact sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
  rw [hfib]
  have hconj := (M.nonneg a).isSelfAdjoint.conjugate_le_conjugate ((T.map f).effect_le_one a)
  rw [mul_one] at hconj
  exact hconj.trans (M.effect_mul_self_le a)

/-- Retain a fine outcome when its image agrees with the result of the coarse
measurement. The sandwich uses the coarse effect on both sides. For a projective
coarse measurement this is the corresponding sequential measurement with failure. -/
def sandwichBy (T : Measurement β A) (M : Measurement α A) (f : β → α) :
    Measurement (Option β) A where
  effect x := x.elim (1 - ∑ b, M.effect (f b) * T.effect b * M.effect (f b))
    (fun b => M.effect (f b) * T.effect b * M.effect (f b))
  nonneg b := by
    cases b with
    | none => exact sub_nonneg.mpr (sum_sandwich_le_one M T f)
    | some b =>
        simpa only [Option.elim_some, (M.nonneg (f b)).isSelfAdjoint.star_eq] using
          star_left_conjugate_nonneg (T.nonneg b) (M.effect (f b))
  sum_effect := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _

@[simp]
theorem sandwichBy_effect_some (T : Measurement β A) (M : Measurement α A) (f : β → α) (b : β) :
    (T.sandwichBy M f).effect (some b) = M.effect (f b) * T.effect b * M.effect (f b) := by rfl

end Measurement

namespace AlgState

/-- A weighted sum grouped by a common outcome map is bounded by the unweighted
squared state norm. The total weight of each fiber is a measurement effect. -/
theorem sum_weighted_conj_le_sum_norm_sq (φ : AlgState A) (T : Measurement β A)
    (f : β → α) (D : α → A) :
    (∑ b, (φ (star (D (f b)) * T.effect b * D (f b))).re) ≤ ∑ a, φ.norm (D a) ^ 2 := by
  classical
  rw [← sum_fiberwise univ f (fun b => (φ (star (D (f b)) * T.effect b * D (f b))).re)]
  refine sum_le_sum fun a _ => ?_
  rw [AlgState.norm_sq, show (∑ b with f b = a, (φ (star (D (f b)) * T.effect b * D (f b))).re) =
      (φ (star (D a) * (T.map f).effect a * D a)).re by
    rw [Measurement.map_effect, mul_sum, sum_mul, map_sum, Complex.re_sum]
    exact sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]]
  simpa only [mul_one] using φ.re_apply_mono
    (star_left_conjugate_le_conjugate ((T.map f).effect_le_one a) (D a))

/-- Positive weights dominated by measurement effects bound a weighted linear
score by the weighted squared state norm of its argument. -/
theorem abs_sum_weighted_mul_le (φ : AlgState A) (T : Measurement β A) (W D : β → A)
    (hW : ∀ b, 0 ≤ W b) (hle : ∀ b, W b ≤ T.effect b) :
    |∑ b, (φ (W b * D b)).re| ≤
      √(∑ b, (φ (star (D b) * T.effect b * D b)).re) := by
  choose K hK using fun b => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hW b)
  have hn : (∑ b, φ.norm (K b) ^ 2) ≤ 1 := by
    simp only [AlgState.norm_sq, ← hK, ← Complex.re_sum, ← map_sum]
    exact φ.re_apply_le_one ((sum_le_sum fun b _ => hle b).trans_eq T.sum_effect)
  have hd : (∑ b, φ.norm (K b * D b) ^ 2) ≤
      ∑ b, (φ (star (D b) * T.effect b * D b)).re :=
    sum_le_sum fun b _ => by
      rw [AlgState.norm_sq, star_mul, mul_assoc, ← mul_assoc (star (K b)), ← hK b, ← mul_assoc]
      exact φ.re_apply_mono (star_left_conjugate_le_conjugate (hle b) (D b))
  simpa only [← mul_assoc, ← hK] using
    (φ.abs_sum_re_star_mul_le_of_normalized K (fun b => K b * D b) hn).trans
      (Real.sqrt_le_sqrt hd)

end AlgState

namespace Measurement

/-- Compare two families of selected effects using the same, possibly outcome-dependent
positive contraction in the middle of each sandwich. This contraction can be dropped
from the state-distance bound. -/
theorem abs_sum_weighted_sandwich_sub_le (φ : AlgState A)
    (T : Measurement β A) (M N : Measurement α A) (f g : β → α)
    (C : β → A) (hC : ∀ b, C b ∈ Set.Icc (0 : A) 1)
    (hCT : ∀ b, Commute (C b) (T.effect b)) :
    let X (b : β) := M.effect (f b)
    let Y (b : β) := N.effect (g b)
    |(∑ b, (φ (X b * (C b * T.effect b) * X b)).re) -
      ∑ b, (φ (Y b * (C b * T.effect b) * Y b)).re| ≤
      2 * √(∑ b, (φ (star (X b - Y b) * T.effect b * (X b - Y b))).re) := by
  intro X Y
  let W b := C b * T.effect b
  have hWT b : W b ≤ T.effect b := by
    simpa only [sub_mul, one_mul, sub_nonneg] using
      (Commute.one_left (T.effect b) |>.sub_left (hCT b)).mul_nonneg
        (sub_nonneg.mpr (hC b).2) (T.nonneg b)
  choose K hK using fun b =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ((hCT b).mul_nonneg (hC b).1 (T.nonneg b))
  have he (b : β) (x : A) : φ.norm (K b * x) ^ 2 = (φ (star x * W b * x)).re := by
    rw [AlgState.norm_sq, show W b = star (K b) * K b from hK b, star_mul]
    simp only [mul_assoc]
  have hle (D : β → A) : (∑ b, φ.norm (K b * D b) ^ 2) ≤
      ∑ b, (φ (star (D b) * T.effect b * D b)).re :=
    sum_le_sum fun b _ => (he b (D b)).trans_le <|
      φ.re_apply_mono (star_left_conjugate_le_conjugate (hWT b) (D b))
  have hbound (P : Measurement α A) (h : β → α) : (∑ b, φ.norm (K b * P.effect (h b)) ^ 2) ≤ 1 :=
    (hle _).trans (by
      simpa only [(P.nonneg _).isSelfAdjoint.star_eq, ← Complex.re_sum, ← map_sum] using
        φ.re_apply_le_one (sum_sandwich_le_one P T h))
  have hdiff : (∑ b, (φ (X b * W b * X b)).re) - ∑ b, (φ (Y b * W b * Y b)).re =
      (∑ b, (φ (star (K b * (X b - Y b)) * (K b * X b))).re) +
        ∑ b, (φ (star (K b * Y b) * (K b * (X b - Y b)))).re := by
    simp only [← sum_sub_distrib, ← sum_add_distrib, ← Complex.sub_re, ← Complex.add_re,
      ← map_sub, ← map_add]
    refine sum_congr rfl fun b _ => congrArg (Complex.re ∘ φ) ?_
    simp only [X, Y, W, hK b, mul_sub, star_sub, sub_mul, star_mul,
      (M.nonneg _).isSelfAdjoint.star_eq, (N.nonneg _).isSelfAdjoint.star_eq, mul_assoc]
    abel
  change |(∑ b, (φ (X b * W b * X b)).re) - ∑ b, (φ (Y b * W b * Y b)).re| ≤ _
  rw [hdiff]
  linarith [abs_add_le (∑ b, (φ (star (K b * (X b - Y b)) * (K b * X b))).re)
      (∑ b, (φ (star (K b * Y b) * (K b * (X b - Y b)))).re),
    φ.abs_sum_re_star_mul_le_of_normalized_right (fun b => K b * (X b - Y b))
      (fun b => K b * X b) (hbound M f),
    φ.abs_sum_re_star_mul_le_of_normalized (fun b => K b * Y b)
      (fun b => K b * (X b - Y b)) (hbound N g),
    Real.sqrt_le_sqrt (hle fun b => X b - Y b)]

end Measurement

end Cslib.Quantum
