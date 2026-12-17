/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyCorrectionMean
public import CslibFrontier.Computability.LogSpaceDerandomization.ConditionalProductMean
public import CslibFrontier.Computability.LogSpaceDerandomization.EstimatorSchedule
public import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.MeanTail
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.RelativeMean
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.AbsoluteError
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.Minkowski
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The errors of a line of a raw row

The raw row of a task at rate `rate a` is a sum of lines. A line is a table of scale `k`, supported
on the terminal mask of rate `rate (max a k)` and multiplied by `lineScale P a k`. Here the error of
its conditional mean and the size of its differences are bounded by root distances of its tables,
for a retention environment. Both cases of the scale, coarse and fine, are combined.

## Main definitions

* `lineScale`: the factor of a line.
* `Pays`: an error bound, at every budget, that the scale and the budget of a line can pay.

## Main results

* `rowNormPow_line_mean_le`: the error of the mean.
* `rowNormPow_line_sub_le`: the size of a difference.
* `Pays.mean_le`, `Pays.sub_le`: the same for the schedule of the budgets.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation NormalizedMoments
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime]

/-- The factor of a line of exponent `k` in a row of exponent `a`. -/
@[expose] noncomputable def lineScale (P a k : ℕ) : ℝ :=
  rate k / rate a * (gridMass P a / gridMass P (max a k))

/-- The logarithm of the ratio of the rates. -/
@[expose] def lineOffset (a k : ℕ) : ℤ := 4 * ((a : ℤ) - k)

theorem gridMass_pos (k : ℕ) : 0 < gridMass P k := by
  have hP : 0 < P := (Fact.out : P.Prime).pos
  have := side_pos P k hP
  unfold gridMass
  positivity

theorem rate_div_eq (a k : ℕ) : rate k / rate a = (2 : ℝ) ^ ((lineOffset a k : ℤ) : ℝ) := by
  have := rate_pos k
  have := rate_pos a
  real_log [lineOffset, Real.logb, logb_rate k, logb_rate a]

theorem lineScale_nonneg (a k : ℕ) : 0 ≤ lineScale P a k := by
  have := gridMass_pos (P := P) a
  have := gridMass_pos (P := P) (max a k)
  have := rate_pos a
  have := rate_pos k
  unfold lineScale
  positivity

/-- The scale of a line is bounded by its offset, for all exponents. -/
theorem lineScale_le_pow (a k : ℕ) :
    lineScale P a k ≤ (2 : ℝ) ^ (lineOffset a k).natAbs := by
  rcases le_total k a with h | h
  · have hd := (gridMass_pos (P := P) a).ne'
    have hoff : (lineOffset a k).natAbs = 4 * (a - k) := by unfold lineOffset; omega
    rw [lineScale, max_eq_left h, div_self hd, mul_one, hoff, pow_mul]
    have hr : rate k / rate a = ((2 : ℝ) ^ 4) ^ (a - k) := by
      rw [rate_div_eq, show (lineOffset a k : ℤ) = ((4 * (a - k) : ℕ) : ℤ) by
        unfold lineOffset; omega]
      rw [show ((((4 * (a - k) : ℕ) : ℤ)) : ℝ) = ((4 * (a - k) : ℕ) : ℝ) by norm_cast,
        Real.rpow_natCast, pow_mul]
    rw [hr]
  · have hr : rate k / rate a * ((2 : ℝ) ^ (k - a)) ^ 4 = 1 := by
      rw [rate_div_eq, show (lineOffset a k : ℤ) = -((4 * (k - a) : ℕ) : ℤ) by
        unfold lineOffset; omega]
      rw [show ((-(((4 * (k - a) : ℕ) : ℤ)) : ℤ) : ℝ) = -((4 * (k - a) : ℕ) : ℝ) by norm_cast,
        Real.rpow_neg (by norm_num), Real.rpow_natCast, ← pow_mul, mul_comm (k - a) 4]
      exact inv_mul_cancel₀ (by positivity)
    rw [lineScale, max_eq_right h]
    have h0 : 0 ≤ rate k / rate a := (div_pos (rate_pos k) (rate_pos a)).le
    calc rate k / rate a * (gridMass P a / gridMass P k)
        ≤ rate k / rate a * ((2 : ℝ) ^ (k - a)) ^ 4 :=
          mul_le_mul_of_nonneg_left (gridMass_div_le h) h0
      _ = 1 := hr
      _ ≤ _ := one_le_pow₀ (by norm_num)

theorem gridMass_le (H : Horizon P) {k : ℕ} (hk : k ≤ H.maxExponent) :
    gridMass P k ≤ 16 * rate k := side_div_pow_four_le H hk

theorem rate_le_gridMass (k : ℕ) : rate k ≤ gridMass P k := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  unfold rate gridMass
  refine pow_le_pow_left₀ (by positivity) ?_ 4
  rw [le_div_iff₀ hP, side_eq_ceil, mul_comm]
  exact Nat.le_ceil _

/-- The factor of a line, in both cases of the scale. -/
theorem lineScale_le (H : Horizon P) {a k : ℕ} (ha : a ≤ H.maxExponent) :
    lineScale P a k ≤ 16 * (2 : ℝ) ^ (max ((lineOffset a k : ℤ) : ℝ) 0) := by
  rcases le_total k a with h | h
  · have hd := (gridMass_pos (P := P) a).ne'
    rw [lineScale, max_eq_left h, div_self hd, mul_one, rate_div_eq, max_eq_left (by
      simp only [lineOffset]; cast_linarith)]
    have : (0 : ℝ) < 2 ^ ((lineOffset a k : ℤ) : ℝ) := by positivity
    linarith
  · rw [lineScale, max_eq_right h, max_eq_right (by
      simp only [lineOffset]; cast_linarith), Real.rpow_zero, mul_one]
    have h₁ := gridMass_le H ha
    have h₂ := rate_le_gridMass (P := P) k
    have ha0 := rate_pos a
    have hk0 := rate_pos k
    have hm := gridMass_pos (P := P) k
    have hm' := (gridMass_pos (P := P) a).le
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    calc rate k * gridMass P a ≤ gridMass P k * (16 * rate a) := by gcongr
      _ = _ := by ring

/-- The constant of a line, for tables bounded by `C` whose account is at most `K₀` times the
entry. -/
@[expose] noncomputable def lineConst (K₀ C : ℝ) : ℝ :=
  2 * (3 * K₀ + 3) ^ 3 * 4 ^ 4 * (2 ^ 3 * 4 ^ 4) + 16 * (4 * C ^ ((3 : ℝ) / 4)) ^ 4

theorem lineConst_nonneg {K₀ C : ℝ} (hK₀ : 0 ≤ K₀) : 0 ≤ lineConst K₀ C := by
  unfold lineConst; positivity

open Classical in
/-- **The error of the mean of a line.** The tables `H`, `H'` are bounded by `C` and vanish off the
terminal mask of exponent `max a k`. -/
theorem rowNormPow_line_mean_le (Hz : Horizon P) {s t : Fin J} (hst : s ≠ t) {Ls a k : ℕ}
    (ha : a ≤ Hz.maxExponent) {D : ZMod P} (ss st : List (ZMod P)) {N u : ℝ} (hN : 0 < N)
    (hu : 0 < u) {K₀ C : ℝ} (hK₀ : 0 ≤ K₀) {G : ZMod P → ZMod P → ℝ} (hG : ∀ x y, 0 ≤ G x y)
    {H H' : Environment P J → ZMod P → ZMod P → ℝ} (hH : ∀ σ x y, H σ x y ∈ Set.Icc 0 C)
    (hH' : ∀ σ x y, H' σ x y ∈ Set.Icc 0 C)
    (hH0 : ∀ σ x y, ¬retainedMask t (side P (max a k)) D st σ y → H σ x y = 0)
    (hH0' : ∀ σ x y, ¬retainedMask t (side P (max a k)) D st σ y → H' σ x y = 0)
    (hdom : ∀ x y, lineScale P a k * conditionalTableMean (retainedMask s Ls D ss)
      (retainedMask t (side P a) D st) H x y ≤ K₀ * G x y) :
    rowNormPow 4 N u (retainedMask s Ls D ss) (retainedMask t (side P a) D st)
      (fun _ x y => min 1 (|lineScale P a k * conditionalTableMean (retainedMask s Ls D ss)
          (retainedMask t (side P a) D st) H' x y -
        lineScale P a k * conditionalTableMean (retainedMask s Ls D ss)
          (retainedMask t (side P a) D st) H x y| / (1 + G x y))) ≤
      lineConst K₀ C * binNormCost 4 ((lineOffset a k : ℤ) : ℝ) ^ 4 *
        rootDistPow 4 N u (retainedMask s Ls D ss) (retainedMask t (side P (max a k)) D st)
          H H' := by
  have hC : 0 ≤ C := (hH (Classical.arbitrary _) 0 0).1.trans (hH (Classical.arbitrary _) 0 0).2
  have hNu : 0 ≤ N * u := by positivity
  have hD0 := rowNormPow_nonneg (s := 4) (X := retainedMask s Ls D ss)
    (Y := retainedMask t (side P (max a k)) D st) hNu
    (fun σ x y => H σ x y ^ (((4 : ℕ) : ℝ)⁻¹ : ℝ) - H' σ x y ^ (((4 : ℕ) : ℝ)⁻¹ : ℝ))
  rw [binNormCost_four_pow, ← rate_div_eq]
  have hab : ∀ p q : ℝ, |p - q| = |q - p| := abs_sub_comm
  simp_rw [hab (lineScale P a k * conditionalTableMean (retainedMask s Ls D ss)
    (retainedMask t (side P a) D st) H' _ _)]
  rcases le_or_gt k a with h | h
  · have hoff : (0 : ℝ) ≤ ((lineOffset a k : ℤ) : ℝ) := by simp only [lineOffset]; cast_linarith
    rw [ite_eq_left hoff]
    rw [max_eq_left h] at hD0 hH0 hH0' ⊢
    have hscale : lineScale P a k = rate k / rate a := by
      rw [lineScale, max_eq_left h, div_self (gridMass_pos (P := P) a).ne', mul_one]
    rw [hscale] at hdom ⊢
    have hc : 0 ≤ rate k / rate a := div_nonneg (rate_pos k).le (rate_pos a).le
    refine (rowNormPow_relative_coarse_le (s := 4) (by decide) hN hu hc hK₀ hG
      (fun σ x y => (hH σ x y).1) (fun σ x y => (hH' σ x y).1) hdom).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hc) hD0
    unfold lineConst
    push_cast
    norm_num
    positivity
  · have hoff : ¬(0 : ℝ) ≤ ((lineOffset a k : ℤ) : ℝ) := by simp only [lineOffset]; cast_linarith
    rw [ite_eq_right hoff]
    rw [max_eq_right h.le] at hD0 hH0 hH0' ⊢
    let e := (terminalSplit (P := P) t).symm
    have hes (σ) : (e σ) s = σ.1 ⟨s, hst⟩ := by
      simp [e, terminalSplit, Equiv.piSplitAt, hst]
    have het (σ) : (e σ) t = σ.2 := by
      simp [e, terminalSplit, Equiv.piSplitAt]
    have hfine := rowNormPow_relative_fine_le (s := 4) (N := N) (u := u)
      (fun (γ : Spectators P J t) x =>
        frameRetains P 4 Ls (γ ⟨s, hst⟩) (CopyPadding.identifier D ss x))
      (fun (A : FrameChannel P 4 1) y =>
        frameRetains P 4 (side P a) A (CopyPadding.identifier D st y))
      (fun (A : FrameChannel P 4 1) y =>
        frameRetains P 4 (side P k) A (CopyPadding.identifier D st y))
      (by decide) hNu (a := rate a) (b := rate k) (πa := gridMass P a)
      (πb := gridMass P k) (Ca := 16) (cb := 1) (C := C) (rate_pos a) (rate_pos k)
      (gridMass_pos a) (gridMass_pos k) (by norm_num) one_pos (gridMass_le Hz ha)
      (by rw [one_mul]; exact rate_le_gridMass k) ?_ ?_ ?_ hG
      (H := fun σ => H (e σ)) (H' := fun σ => H' (e σ)) (fun σ => hH (e σ)) (fun σ => hH' (e σ))
      ?_ ?_
    · have h₁ := rowNormPow_comp_equiv (s := 4) (N := N) (u := u) (X := retainedMask s Ls D ss)
        (Y := retainedMask t (side P a) D st) e
        (fun _ x y => min 1 (|lineScale P a k * conditionalTableMean (retainedMask s Ls D ss)
          (retainedMask t (side P a) D st) H x y -
          lineScale P a k * conditionalTableMean (retainedMask s Ls D ss)
            (retainedMask t (side P a) D st) H' x y| / (1 + G x y)))
      have h₂ := rowNormPow_comp_equiv (s := 4) (N := N) (u := u) (X := retainedMask s Ls D ss)
        (Y := retainedMask t (side P k) D st) e
        (fun σ x y => H σ x y ^ (((4 : ℕ) : ℝ)⁻¹ : ℝ) - H' σ x y ^ (((4 : ℕ) : ℝ)⁻¹ : ℝ))
      have hX (σ) : retainedMask s Ls D ss (e σ) = fun x => frameRetains P 4 Ls (σ.1 ⟨s, hst⟩)
          (CopyPadding.identifier D ss x) := by funext x; rw [retainedMask, hes]
      have hY (b : ℕ) (σ) : retainedMask t (side P b) D st (e σ) = fun y =>
          frameRetains P 4 (side P b) σ.2 (CopyPadding.identifier D st y) := by
        funext y; rw [retainedMask, het]
      have hm (F : Environment P J → ZMod P → ZMod P → ℝ) (x y : ZMod P) :=
        conditionalTableMean_comp_equiv (X := retainedMask s Ls D ss)
          (Y := retainedMask t (side P a) D st) e F x y
      simp only [hX, hY] at h₁ h₂ hm
      rw [← h₁, rootDistPow, ← h₂]
      simp only [rootDistPow, hm] at hfine
      rw [lineScale, max_eq_right h.le]
      refine hfine.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_) ?_)
      · unfold lineConst
        norm_num
        positivity
      · have := rate_pos k; have := rate_pos a; positivity
      · exact rowNormPow_nonneg hNu _
    · exact fun y => by unfold gridMass; convert dens_frame (side_le P a) _
    · exact fun y => by unfold gridMass; convert dens_frame (side_le P k) _
    · intro A y hy
      refine mem_retentionBox.2 fun i => (mem_retentionBox.1 hy i).trans_le
        (side_anti h.le)
    · intro σ x y hy
      exact hH0 _ x y (by rw [retainedMask, het]; exact hy)
    · intro σ x y hy
      exact hH0' _ x y (by rw [retainedMask, het]; exact hy)

/-- The size of a difference, from the distances of both tables to one truth. -/
theorem rowNormPow_sub_le_of_rootDistPow {Ω V : Type*} [Fintype Ω] [Fintype V] {N u : ℝ}
    {X Y : Ω → V → Prop} [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)]
    (hNu : 0 ≤ N * u) {C E E' : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hE' : 0 ≤ E')
    {H H' H'' : Ω → V → V → ℝ} (hH : ∀ σ x y, H σ x y ∈ Set.Icc 0 C)
    (hH' : ∀ σ x y, H' σ x y ∈ Set.Icc 0 C) (hH'' : ∀ σ x y, H'' σ x y ∈ Set.Icc 0 C)
    (hd' : rootDistPow 4 N u X Y H H' ≤ E ^ 4) (hd'' : rootDistPow 4 N u X Y H H'' ≤ E' ^ 4) :
    rowNormPow 4 N u X Y (fun σ x y => H'' σ x y - H' σ x y) ≤
      (4 * C ^ ((3 : ℝ) / 4) * (E + E')) ^ 4 := by
  have hstep {F : Ω → V → V → ℝ} {e : ℝ} (hF : ∀ σ x y, F σ x y ∈ Set.Icc 0 C)
      (hd : rootDistPow 4 N u X Y H F ≤ e ^ 4) :
      rowNormPow 4 N u X Y (fun σ x y => H σ x y - F σ x y) ≤ (4 * C ^ ((3 : ℝ) / 4) * e) ^ 4 := by
    have h := rowNormPow_sub_le_rootDistPow (s := 4) (N := N) (u := u) (X := X) (Y := Y) (C := C)
      (by decide) hNu (fun σ x y _ _ => hH σ x y) (fun σ x y _ _ => hF σ x y)
    have hc4 : ((4 : ℕ) : ℝ) * C ^ ((((4 : ℕ) : ℝ) - 1) / ((4 : ℕ) : ℝ)) =
        4 * C ^ ((3 : ℝ) / 4) := by norm_num
    rw [hc4] at h
    rw [mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hsum := rowNormPow_sub_le_pow_add (X := X) (Y := Y) (by decide) hNu _ _ (by positivity)
    (by positivity) (hstep hH' hd') (hstep hH'' hd'')
  refine (le_of_eq ?_).trans (hsum.trans_eq (by ring))
  congr 1
  funext σ x y
  ring

open Classical in
/-- **The size of a difference of a line**, from the distances of both tables to one truth. -/
theorem rowNormPow_line_sub_le (Hz : Horizon P) {s t : Fin J} {Ls a k : ℕ}
    (ha : a ≤ Hz.maxExponent) {D : ZMod P} (ss st : List (ZMod P)) {N u : ℝ} (hN : 0 < N)
    (hu : 0 < u) {C E E' : ℝ} (hE : 0 ≤ E) (hE' : 0 ≤ E')
    {H H' H'' : Environment P J → ZMod P → ZMod P → ℝ} (hH : ∀ σ x y, H σ x y ∈ Set.Icc 0 C)
    (hH' : ∀ σ x y, H' σ x y ∈ Set.Icc 0 C) (hH'' : ∀ σ x y, H'' σ x y ∈ Set.Icc 0 C)
    (hH0' : ∀ σ x y, ¬retainedMask t (side P (max a k)) D st σ y → H' σ x y = 0)
    (hH0'' : ∀ σ x y, ¬retainedMask t (side P (max a k)) D st σ y → H'' σ x y = 0)
    (hd' : rootDistPow 4 N u (retainedMask s Ls D ss) (retainedMask t (side P (max a k)) D st)
      H H' ≤ E ^ 4)
    (hd'' : rootDistPow 4 N u (retainedMask s Ls D ss) (retainedMask t (side P (max a k)) D st)
      H H'' ≤ E' ^ 4) :
    rowNormPow 4 N u (retainedMask s Ls D ss) (retainedMask t (side P a) D st)
      (fun σ x y => lineScale P a k * H'' σ x y - lineScale P a k * H' σ x y) ≤
      (16 * (2 : ℝ) ^ (max ((lineOffset a k : ℤ) : ℝ) 0) * (4 * C ^ ((3 : ℝ) / 4)) *
        (E + E')) ^ 4 := by
  have hC : 0 ≤ C := (hH (Classical.arbitrary _) 0 0).1.trans (hH (Classical.arbitrary _) 0 0).2
  have hNu : 0 ≤ N * u := by positivity
  have hc := lineScale_nonneg (P := P) a k
  -- both tables vanish off the narrower mask
  have hmask := rowNormPow_usage_mask (N := N) (u := u) (X := retainedMask s Ls D ss)
    (Y := retainedMask t (side P a) D st) (U := retainedMask t (side P (max a k)) D st)
    (fun σ y hy => retainedMask_mono (le_max_left a k) hy)
    (fun σ x y => lineScale P a k * H'' σ x y - lineScale P a k * H' σ x y)
  rw [show (fun σ x y => if retainedMask t (side P (max a k)) D st σ y then
      lineScale P a k * H'' σ x y - lineScale P a k * H' σ x y else 0) =
      fun σ x y => lineScale P a k * H'' σ x y - lineScale P a k * H' σ x y by
    funext σ x y
    split_ifs with hy
    · rfl
    · rw [hH0' σ x y hy, hH0'' σ x y hy, sub_self]] at hmask
  rw [hmask]
  have hsub := rowNormPow_sub_le_of_rootDistPow hNu hC hE hE' hH hH' hH'' hd' hd''
  have hlin : rowNormPow 4 N u (retainedMask s Ls D ss) (retainedMask t (side P (max a k)) D st)
      (fun σ x y => lineScale P a k * H'' σ x y - lineScale P a k * H' σ x y) ≤
      lineScale P a k ^ 4 * rowNormPow 4 N u (retainedMask s Ls D ss)
        (retainedMask t (side P (max a k)) D st) (fun σ x y => H'' σ x y - H' σ x y) :=
    rowNormPow_le_mul hNu fun σ x y _ _ => by
      rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_pow]
  refine hlin.trans ((mul_le_mul_of_nonneg_left hsub (by positivity)).trans ?_)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 4
  have := lineScale_le Hz (k := k) ha
  calc _ ≤ 16 * (2 : ℝ) ^ (max ((lineOffset a k : ℤ) : ℝ) 0) *
        (4 * C ^ ((3 : ℝ) / 4) * (E + E')) := by gcongr
    _ = _ := by ring

/-! ### Payment by the budget -/

/-- The budgets at which a line of scale `h` is read. -/
@[expose] def Admits (M : ℕ) (h : ℤ) (m : ℕ) : Prop := m = 0 ∨ m + scaleCutoff 2 h ≤ M

theorem admits_lastBudget (M d : ℕ) (h : ℤ) : Admits M h (lastBudget M d 2 h) := by
  rcases Nat.eq_zero_or_pos (lastBudget M d 2 h) with h0 | h0
  · exact .inl h0
  · exact .inr ((le_lastBudget_iff h0).1 le_rfl).2

theorem Admits.le {M : ℕ} {h : ℤ} {m : ℕ} (hm : Admits M h m) : m ≤ M := by
  rcases hm with rfl | hm <;> omega

theorem Admits.lt {M : ℕ} {h : ℤ} {m : ℕ} (hm : Admits M h m) (hM : 0 < M) : m < M := by
  rcases hm with rfl | hm
  · exact hM
  · simp only [scaleCutoff] at hm; omega

/-- The error `E m` at budget `m`, with the cost of the scale `h`, is paid by the scale and by the
budget that is left. -/
@[expose] def Pays (M : ℕ) (h : ℤ) (δ : ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ m, Admits M h m → binNormCost 4 (h : ℝ) * E m ≤
    δ * (2 : ℝ) ^ (((M : ℝ) - m) / 16 - |(h : ℝ)| / 4)

theorem Pays.mono {M : ℕ} {h : ℤ} {δ δ' : ℝ} {E : ℕ → ℝ} (hE : Pays M h δ E) (hδ : δ ≤ δ') :
    Pays M h δ' E :=
  fun m hm => (hE m hm).trans (mul_le_mul_of_nonneg_right hδ (by positivity))

theorem Pays.add {M : ℕ} {h : ℤ} {δ δ' : ℝ} {E E' : ℕ → ℝ} (hE : Pays M h δ E)
    (hE' : Pays M h δ' E') : Pays M h (δ + δ') fun m => E m + E' m := fun m hm => by
  rw [mul_add, add_mul]
  exact add_le_add (hE m hm) (hE' m hm)

theorem Pays.mul {M : ℕ} {h : ℤ} {δ c : ℝ} {E : ℕ → ℝ} (hE : Pays M h δ E) (hc : 0 ≤ c) :
    Pays M h (c * δ) fun m => c * E m := fun m hm => by
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hE m hm) hc

/-- Uniform payments for finitely many errors pay their sum. -/
theorem Pays.sum {ι : Type*} {M : ℕ} {h : ℤ} {δ : ℝ} {E : ι → ℕ → ℝ} (S : Finset ι)
    (hE : ∀ i ∈ S, Pays M h δ (E i)) : Pays M h (S.card * δ) fun m => ∑ i ∈ S, E i m := by
  intro m hm
  dsimp only
  rw [mul_sum]
  calc _ ≤ ∑ _i ∈ S, δ * (2 : ℝ) ^ (((M : ℝ) - m) / 16 - |(h : ℝ)| / 4) :=
        sum_le_sum fun i hi => hE i hi m hm
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

/-- The last budget of a line pays the error of its mean. -/
theorem Pays.mean_le {M : ℕ} {h : ℤ} {δ : ℝ} {E : ℕ → ℝ} (hE : Pays M h δ E) (hδ : 0 ≤ δ) (d : ℕ) :
    binNormCost 4 (h : ℝ) * E (lastBudget M d 2 h) ≤
      2 * δ * (3 / 2) ^ d * scaleMajorant h := by
  refine (hE _ (admits_lastBudget M d h)).trans ?_
  have hloss : (M : ℝ) - lastBudget M d 2 h ≤ d + 2 * (1 + (h.natAbs : ℝ)) := by
    have h₁ := budget_loss_le M d 2 h
    have h₂ : M ≤ lastBudget M d 2 h + (d + 2 * (1 + h.natAbs)) := by
      simp only [scaleCutoff] at h₁
      omega
    cast_linarith
  have habs : |(h : ℝ)| = h.natAbs := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have hn : (0 : ℝ) ≤ h.natAbs := Nat.cast_nonneg _
  have hexp : ((M : ℝ) - lastBudget M d 2 h) / 16 - |(h : ℝ)| / 4 ≤
      1 + (d : ℝ) / 2 + -(h.natAbs : ℝ) / 8 := by
    rw [habs]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  rcases hδ.eq_or_lt with rfl | hδp
  · simp
  · real_log [scaleMajorant, hexp, show (2 : ℝ) ≤ (3 / 2) ^ 2 by norm_num,
      Nat.cast_nonneg (α := ℝ) d]

/-- The differences of a line, at the budgets that its scale admits, grow by at most `2` per unit of
slack. -/
theorem Pays.sub_le {M : ℕ} {h : ℤ} {δ : ℝ} {E : ℕ → ℝ} (hE : Pays M h δ E) (hδ : 0 ≤ δ) {m : ℕ}
    (hm : m + 1 + scaleCutoff 2 h ≤ M) :
    (2 : ℝ) ^ (max (h : ℝ) 0) * (E m + E (m + 1)) ≤ 4 * δ * 2 ^ (M - (m + 1)) := by
  have hz : (2 * (1 + h.natAbs) : ℝ) ≤ (M - (m + 1) : ℕ) := by
    have : 2 * (1 + h.natAbs) ≤ M - (m + 1) := by simp only [scaleCutoff] at hm; omega
    exact_mod_cast this
  set z : ℕ := M - (m + 1) with hzdef
  have hM : (M : ℝ) = z + m + 1 := by
    have : M = z + m + 1 := by omega
    exact_mod_cast this
  have habs : |(h : ℝ)| = h.natAbs := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have hn : (0 : ℝ) ≤ h.natAbs := Nat.cast_nonneg _
  have hone (j : ℕ) (hj : Admits M h j) (hjz : (M : ℝ) - j ≤ z + 1) :
      (2 : ℝ) ^ (max (h : ℝ) 0) * E j ≤ 2 * δ * 2 ^ z := by
    have hp := hE j hj
    have hb := binNormCost_pos 4 (h : ℝ)
    have hcost : (2 : ℝ) ^ (max (h : ℝ) 0) =
        (2 : ℝ) ^ (3 * |(h : ℝ)| / 4) * binNormCost 4 (h : ℝ) := by
      rw [binNormCost, ← Real.rpow_add (by norm_num)]
      congr 1
      split_ifs with h0
      · rw [max_eq_left h0, abs_of_nonneg h0]; ring
      · rw [max_eq_right (not_le.1 h0).le, abs_of_neg (not_le.1 h0)]; ring
    rw [hcost, mul_assoc]
    calc _ ≤ (2 : ℝ) ^ (3 * |(h : ℝ)| / 4) *
          (δ * (2 : ℝ) ^ (((M : ℝ) - j) / 16 - |(h : ℝ)| / 4)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = δ * (2 : ℝ) ^ (((M : ℝ) - j) / 16 + |(h : ℝ)| / 2) := by
          rw [mul_left_comm, ← Real.rpow_add (by norm_num)]
          congr 2
          ring
      _ ≤ δ * (2 : ℝ) ^ (1 + (z : ℝ)) := by
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hδ
          rw [habs]
          linarith
      _ = _ := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]; ring
  have h₁ := hone m (.inr (by omega)) (by rw [hM]; linarith)
  have h₂ := hone (m + 1) (.inr hm) (by rw [hM]; cast_linarith)
  linarith

@[simp] theorem binNormCost_zero (s : ℝ) : binNormCost s 0 = 1 := by simp [binNormCost]

@[simp] theorem scaleMajorant_zero : scaleMajorant 0 = 1 := by simp [scaleMajorant]

/-- Zero-offset specialization of `Pays.mean_le`. -/
theorem Pays.mean_le_zero {M : ℕ} {δ : ℝ} {E : ℕ → ℝ} (hE : Pays M 0 δ E) (hδ : 0 ≤ δ) (d : ℕ) :
    E (lastBudget M d 2 0) ≤ 2 * δ * (3 / 2) ^ d := by
  simpa using hE.mean_le hδ d

/-- Zero-offset specialization of `Pays.sub_le`. -/
theorem Pays.sub_le_zero {M : ℕ} {δ : ℝ} {E : ℕ → ℝ} (hE : Pays M 0 δ E) (hδ : 0 ≤ δ) {m : ℕ}
    (hm : m + 1 + scaleCutoff 2 0 ≤ M) :
    E m + E (m + 1) ≤ 4 * δ * 2 ^ (M - (m + 1)) := by
  simpa using hE.sub_le hδ hm

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
