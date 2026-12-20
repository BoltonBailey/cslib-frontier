/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.OptimalStopping.Basic
public import CslibFrontier.Probability.OptimalStopping.Mixtures
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.MeasureTheory.Integral.UnitInterval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Full-information secretary problem: model, thresholds, DP optimality, and closed form

Core definitions and finite-horizon theory for the full-information secretary problem
([GilbertMosteller1966]):

* **Model (`iidUniform`, `Wins`, `winProb`, `MeasurableRule`)**: `n` independent `Uniform[0, 1)`
  observations and measurable stopping rules.
* **Optimal thresholds (`gmSum`, `gmThreshold`, `gmThresholdRule`)**: `gmThreshold 0 = 0`, and for
  `r ≥ 1`, `gmThreshold r ∈ [1 / 2, 1)` is the unique root of `∑_{j=1}^r (t^{-j} - 1) / j = 1`
  (`gmSum_gmThreshold`, `gmThreshold_strictMono`).
* **Backward-induction optimality (`gmValue`, `winProb_le_gmValue`, `winProb_gmThresholdRule`,
  `winProb_le_winProb_gmThresholdRule`)**: every measurable rule wins with probability at most
  `gmValue n 0`, attained by `gmThresholdRule n`.
* **Exact closed form (`gmValue_zero_eq_sum`)** and small-`n` values (`gmValue_one_zero`,
  `gmValue_two_zero`, `gmValue_three_zero`).

## References

* [J. P. Gilbert and F. Mosteller, *Recognizing the maximum of a sequence*][GilbertMosteller1966]
-/

public section

namespace Cslib.Probability.OptimalStopping.FullInfoSecretary

open MeasureTheory Filter Topology
open Cslib.ForMathlib.MeasureTheory (ofReal_intervalIntegral_eq_lintegral)
open scoped ENNReal

/-! ### Model: i.i.d. `Uniform[0, 1)` observations and measurable stopping rules -/

/-- The i.i.d. `Uniform[0, 1)` product probability measure on `Fin n → ℝ`. -/
@[expose] noncomputable def iidUniform (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => unitUniform

instance isProbabilityMeasure_iidUniform (n : ℕ) : IsProbabilityMeasure (iidUniform n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => unitUniform))

/-- The stopping rule `stop` wins on the sequence `x : Fin n → ℝ` if it stops at some index
`i : Fin n` attaining the overall maximum of `x`. -/
@[expose] def Wins {n : ℕ} (stop : List ℝ → Bool) (x : Fin n → ℝ) : Prop :=
  ∃ i : Fin n, stopIndex stop [] (List.ofFn x) = some i.val ∧ ∀ j : Fin n, x j ≤ x i

/-- The probability that `stop` selects the maximum of `n` i.i.d. `Uniform[0, 1)` draws. -/
@[expose] noncomputable def winProb (stop : List ℝ → Bool) (n : ℕ) : ℝ :=
  (iidUniform n {x | Wins stop x}).toReal

/-- A deterministic stopping rule `stop : List ℝ → Bool` is measurable up to horizon `n` if each
round's decision is a measurable function of the prefix observed so far. -/
@[expose] def MeasurableRule (stop : List ℝ → Bool) (n : ℕ) : Prop :=
  ∀ k : Fin n, Measurable fun v : Fin (k.val + 1) → ℝ => stop (List.ofFn v).reverse

/-! ### Gilbert–Mosteller thresholds -/

/-- The Gilbert–Mosteller threshold sum `S_r(x) = ∑_{j=1}^r (x^{-j} - 1) / j`. -/
@[expose] noncomputable def gmSum (r : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 r, ((x ^ j)⁻¹ - 1) / (j : ℝ)

private theorem gmSum_succ (r : ℕ) (x : ℝ) :
    gmSum (r + 1) x = gmSum r x + ((x ^ (r + 1))⁻¹ - 1) / ((r + 1 : ℕ) : ℝ) := by
  simpa [gmSum] using Finset.sum_Icc_succ_top (Nat.succ_pos r) fun j => ((x ^ j)⁻¹ - 1) / (j : ℝ)

private theorem gmSum_one_at (x : ℝ) : gmSum 1 x = x⁻¹ - 1 := by
  simp [gmSum]

private theorem gmSum_at_one (r : ℕ) : gmSum r 1 = 0 := by
  simp [gmSum]

private theorem gmSum_continuousOn (r : ℕ) : ContinuousOn (gmSum r) (Set.Ioi 0) :=
  continuousOn_finsetSum _ fun j _ =>
    (((continuousOn_pow j).inv₀ fun _ hx => pow_ne_zero j (ne_of_gt hx)).sub
      continuousOn_const).div_const _

/-- For `r ≥ 1`, `gmSum r` is strictly antitone on `(0, ∞)`. -/
theorem gmSum_strictAntiOn {r : ℕ} (hr : 1 ≤ r) : StrictAntiOn (gmSum r) (Set.Ioi 0) := by
  intro a ha b hb hab
  refine Finset.sum_lt_sum (fun j hj => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩, ?_⟩
  · have hinv : (b ^ j)⁻¹ ≤ (a ^ j)⁻¹ :=
      inv_anti₀ (pow_pos ha j) (pow_le_pow_left₀ ha.le hab.le j)
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg j)
  · simp only [pow_one, Nat.cast_one, div_one]
    linarith [inv_strictAnti₀ ha hab]

private theorem one_le_gmSum_half {r : ℕ} (hr : 1 ≤ r) : 1 ≤ gmSum r (1 / 2) := by
  have hnn : ∀ j ∈ Finset.Icc 1 r, 0 ≤ (((1 / 2 : ℝ) ^ j)⁻¹ - 1) / (j : ℝ) := fun j _ =>
    div_nonneg (sub_nonneg.mpr ((one_le_inv₀ (by positivity)).mpr
      (pow_le_one₀ (by norm_num) (by norm_num)))) (Nat.cast_nonneg j)
  calc (1 : ℝ) = (((1 / 2 : ℝ) ^ 1)⁻¹ - 1) / ((1 : ℕ) : ℝ) := by norm_num
    _ ≤ gmSum r (1 / 2) := Finset.single_le_sum hnn (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)

private theorem exists_gmThreshold {r : ℕ} (hr : 1 ≤ r) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 1, gmSum r t = 1 :=
  intermediate_value_Icc' (by norm_num)
    ((gmSum_continuousOn r).mono fun _ hx => lt_of_lt_of_le (by norm_num) hx.1)
    ⟨by rw [gmSum_at_one]; norm_num, one_le_gmSum_half hr⟩

/-- The Gilbert–Mosteller optimal acceptance threshold when `r` candidates remain after the current
one: `gmThreshold 0 = 0`, and for `r ≥ 1`, `gmThreshold r ∈ [1 / 2, 1)` is the unique root of
`gmSum r t = 1`. -/
noncomputable def gmThreshold (r : ℕ) : ℝ :=
  if h : 1 ≤ r then (exists_gmThreshold h).choose else 0

theorem gmThreshold_zero : gmThreshold 0 = 0 := by
  simp [gmThreshold]

theorem gmSum_gmThreshold {r : ℕ} (hr : 1 ≤ r) : gmSum r (gmThreshold r) = 1 := by
  simp only [gmThreshold, hr, ↓reduceDIte]
  exact (exists_gmThreshold hr).choose_spec.2

theorem gmThreshold_mem_Ico {r : ℕ} (hr : 1 ≤ r) : gmThreshold r ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  simp only [gmThreshold, hr, ↓reduceDIte]
  obtain ⟨hmem, heq⟩ := (exists_gmThreshold hr).choose_spec
  refine ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h1 => ?_⟩
  rw [h1, gmSum_at_one] at heq
  norm_num at heq

theorem gmThreshold_nonneg (r : ℕ) : 0 ≤ gmThreshold r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [gmThreshold_zero]
  · linarith [(gmThreshold_mem_Ico hr).1]

theorem gmThreshold_lt_one (r : ℕ) : gmThreshold r < 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [gmThreshold_zero]
  · exact (gmThreshold_mem_Ico hr).2

/-- Every positive-horizon threshold `gmThreshold r` (`r ≥ 1`) is strictly positive. -/
theorem gmThreshold_pos {r : ℕ} (hr : 1 ≤ r) : 0 < gmThreshold r :=
  lt_of_lt_of_le (by norm_num) (gmThreshold_mem_Ico hr).1

theorem gmThreshold_eq_of_gmSum {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : 0 < t)
    (hsum : gmSum r t = 1) : gmThreshold r = t :=
  (gmSum_strictAntiOn hr).injOn (gmThreshold_pos hr) ht (by rw [gmSum_gmThreshold hr, hsum])

theorem gmThreshold_one : gmThreshold 1 = 1 / 2 :=
  gmThreshold_eq_of_gmSum (le_refl 1) (by norm_num) (by rw [gmSum_one_at]; norm_num)

theorem gmThreshold_two : gmThreshold 2 = (1 + Real.sqrt 6) / 5 := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < (1 + Real.sqrt 6) / 5 := by positivity
  refine gmThreshold_eq_of_gmSum (by omega) hpos ?_
  rw [gmSum_succ, gmSum_one_at]
  norm_num only
  field_simp [hpos.ne']
  nlinarith [hsq6]

theorem gmThreshold_strictMono : StrictMono gmThreshold := by
  refine strictMono_nat_of_lt_succ fun r => ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [gmThreshold_zero, gmThreshold_one]
    norm_num
  · have htr := gmThreshold_mem_Ico hr
    have hpos_r := gmThreshold_pos hr
    have h1_lt_inv : 1 < (gmThreshold r ^ (r + 1))⁻¹ :=
      (one_lt_inv₀ (pow_pos hpos_r _)).mpr (pow_lt_one₀ hpos_r.le htr.2 (Nat.succ_ne_zero r))
    rw [← (gmSum_strictAntiOn (Nat.succ_pos r)).lt_iff_gt (gmThreshold_pos (Nat.succ_pos r)) hpos_r,
      gmSum_gmThreshold (Nat.succ_pos r), gmSum_succ, gmSum_gmThreshold hr]
    linarith [div_pos (sub_pos.mpr h1_lt_inv) (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ))]

/-! ### Backward-induction value function and polynomial representation -/

/-- The polynomial `P_r(x) = ∑_{j=1}^r (x^{r-j} - x^r) / j = x^r · gmSum r x`, which coincides
with `gmValue r x` on `[gmThreshold (r - 1), 1]`. -/
private noncomputable def gmPoly (r : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 r, (1 / (j : ℝ)) * (x ^ (r - j) - x ^ r)

private theorem gmPoly_succ (r : ℕ) (x : ℝ) :
    gmPoly (r + 1) x = x * gmPoly r x + (1 - x ^ (r + 1)) / ((r + 1 : ℕ) : ℝ) := by
  unfold gmPoly
  rw [Finset.sum_Icc_succ_top (Nat.succ_pos r), Nat.sub_self, pow_zero]
  have hpow (j : ℕ) (hj : j ∈ Finset.Icc 1 r) : x ^ (r + 1 - j) = x ^ (r - j) * x := by
    rw [show r + 1 - j = (r - j) + 1 by have := (Finset.mem_Icc.mp hj).2; omega, pow_succ]
  rw [Finset.sum_congr rfl fun j hj => by rw [hpow j hj]]
  sum_ring [pow_succ]

private theorem gmPoly_eq_pow_mul_gmSum (r : ℕ) {x : ℝ} (hx : x ≠ 0) :
    gmPoly r x = x ^ r * gmSum r x := by
  unfold gmPoly gmSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hpow : x ^ r = x ^ (r - j) * x ^ j := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).2]
  have hne : x ^ j ≠ 0 := pow_ne_zero j hx
  conv_rhs => rw [hpow]
  field_simp [hne]
  rw [hpow]
  ring

/-- The backward-induction optimal win probability `V_r(m)` when `r` observations remain and the
running maximum of past observations is `m ∈ [0, 1]`. -/
@[expose] noncomputable def gmValue : ℕ → ℝ → ℝ
  | 0, _ => 0
  | r + 1, m => m * gmValue r m + ∫ y in m..1, max (y ^ r) (gmValue r y)

/-- The Gilbert–Mosteller optimal stopping rule for `n` candidates: stop at arrival `i` (after
seeing `past` of length `i < n`) iff the current candidate `x` is a running maximum (`∀ y ∈ past,
y ≤ x`) and exceeds the threshold `gmThreshold (n - 1 - i)`. -/
@[expose] noncomputable def gmThresholdRule (n : ℕ) : List ℝ → Bool
  | [] => false
  | x :: past =>
      decide (past.length < n ∧ (∀ y ∈ past, y ≤ x) ∧ gmThreshold (n - 1 - past.length) ≤ x)

theorem gmValue_one (r : ℕ) : gmValue r 1 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [gmValue, ih]

theorem gmValue_nonneg (r : ℕ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ gmValue r m := by
  induction r generalizing m with
  | zero => exact le_rfl
  | succ r ih =>
    exact add_nonneg (mul_nonneg hm.1 (ih hm)) <|
      intervalIntegral.integral_nonneg hm.2 fun y hy =>
        (ih ⟨hm.1.trans hy.1, hy.2⟩).trans (le_max_right _ _)

private theorem gmValue_succ_eq_gmPoly_of {r : ℕ}
    (hpoly_r : ∀ m, gmThreshold r ≤ m → m ≤ 1 → gmValue r m = gmPoly r m)
    (hiff_r : ∀ m ∈ Set.Icc (0 : ℝ) 1, gmValue r m ≤ m ^ r ↔ gmThreshold r ≤ m)
    {m : ℝ} (htm : gmThreshold r ≤ m) (hm1 : m ≤ 1) :
    gmValue (r + 1) m = gmPoly (r + 1) m := by
  have hm0 : 0 ≤ m := (gmThreshold_nonneg r).trans htm
  simp only [gmValue, hpoly_r m htm hm1, gmPoly_succ]
  congr 1
  have hcongr : ∫ y in m..1, max (y ^ r) (gmValue r y) = ∫ y in m..1, y ^ r :=
    intervalIntegral.integral_congr fun y hy => by
      rw [Set.uIcc_of_le hm1] at hy
      exact max_eq_left ((hiff_r y ⟨hm0.trans hy.1, hy.2⟩).mpr (htm.trans hy.1))
  rw [hcongr, integral_pow, one_pow]
  push_cast
  rfl

/-- Analytic and threshold invariants maintained inductively by `gmValue r`. -/
private structure GMValueSpec (r : ℕ) : Prop where
  continuousOn : ContinuousOn (gmValue r) (Set.Icc 0 1)
  antitoneOn : AntitoneOn (gmValue r) (Set.Icc 0 1)
  eq_gmPoly : ∀ m, gmThreshold r ≤ m → m ≤ 1 → gmValue r m = gmPoly r m
  le_pow_iff : ∀ m ∈ Set.Icc (0 : ℝ) 1, gmValue r m ≤ m ^ r ↔ gmThreshold r ≤ m

private theorem gmValue_props (r : ℕ) : GMValueSpec r := by
  induction r with
  | zero =>
    exact ⟨continuousOn_const, antitoneOn_const, fun _ _ _ => by simp [gmValue, gmPoly],
      fun m hm => by simp [gmValue, gmThreshold_zero, hm.1]⟩
  | succ r ih =>
    have hmax_cont : ContinuousOn (fun y : ℝ => max (y ^ r) (gmValue r y)) (Set.Icc 0 1) :=
      (continuousOn_pow r).sup ih.continuousOn
    have hmax_int : ∀ a b, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
        IntervalIntegrable (fun y : ℝ => max (y ^ r) (gmValue r y)) volume a b := fun _ _ ha hb =>
      (hmax_cont.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
    have hmax_intOn : IntegrableOn (fun y : ℝ => max (y ^ r) (gmValue r y)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact hmax_cont.integrableOn_Icc
    have hcont : ContinuousOn (gmValue (r + 1)) (Set.Icc 0 1) :=
      (continuousOn_id.mul ih.continuousOn).add <| by
        simpa only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
          intervalIntegral.continuousOn_primitive_interval_left hmax_intOn
    have hanti : AntitoneOn (gmValue (r + 1)) (Set.Icc 0 1) := by
      intro m₁ hm₁ m₂ hm₂ hle
      simp only [gmValue]
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hmax_int m₁ m₂ hm₁ hm₂) (hmax_int m₂ 1 hm₂ ⟨zero_le_one, le_rfl⟩)).symm
      have hlb : (m₂ - m₁) * gmValue r m₂ ≤ ∫ y in m₁..m₂, max (y ^ r) (gmValue r y) := by
        simpa using intervalIntegral.integral_mono_on hle intervalIntegrable_const
          (hmax_int m₁ m₂ hm₁ hm₂) fun y hy =>
            (ih.antitoneOn ⟨hm₁.1.trans hy.1, hy.2.trans hm₂.2⟩ hm₂ hy.2).trans (le_max_right _ _)
      nlinarith [ih.antitoneOn hm₁ hm₂ hle, hm₁.1]
    have hpoly_from_tr : ∀ m, gmThreshold r ≤ m → m ≤ 1 → gmValue (r + 1) m = gmPoly (r + 1) m :=
      fun _ htm hm1 => gmValue_succ_eq_gmPoly_of ih.eq_gmPoly ih.le_pow_iff htm hm1
    have hpoly : ∀ m, gmThreshold (r + 1) ≤ m → m ≤ 1 → gmValue (r + 1) m = gmPoly (r + 1) m :=
      fun m hm hm1 =>
        hpoly_from_tr m ((gmThreshold_strictMono (Nat.lt_succ_self r)).le.trans hm) hm1
    refine ⟨hcont, hanti, hpoly, fun m hm => ?_⟩
    have htr1_pos := gmThreshold_pos (Nat.succ_pos r)
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      rcases eq_or_lt_of_le hm.1 with rfl | hmpos
      · have hlb : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ gmValue (r + 1) 0 := by
          simp only [gmValue, zero_mul, zero_add]
          have hpow : ∫ y in (0 : ℝ)..1, y ^ r = 1 / ((r + 1 : ℕ) : ℝ) := by
            rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero r), sub_zero]
            push_cast
            rfl
          rw [← hpow]
          exact intervalIntegral.integral_mono_on zero_le_one
            ((continuous_pow r).intervalIntegrable 0 1)
            (hmax_int 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
            fun y _ => le_max_left _ _
        have hpos : (0 : ℝ) < 1 / ((r + 1 : ℕ) : ℝ) := by positivity
        simp only [zero_pow (Nat.succ_ne_zero r)] at hle
        linarith
      · set u := max m (gmThreshold r)
        have hu_pos : 0 < u := lt_of_lt_of_le hmpos (le_max_left _ _)
        have hu_lt : u < gmThreshold (r + 1) :=
          max_lt hlt (gmThreshold_strictMono (Nat.lt_succ_self r))
        have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hu_pos.le, (hu_lt.trans (gmThreshold_lt_one _)).le⟩
        have hsum_gt : 1 < gmSum (r + 1) u := by
          rw [← gmSum_gmThreshold (Nat.succ_pos r)]
          exact gmSum_strictAntiOn (Nat.succ_pos r) hu_pos htr1_pos hu_lt
        have hV_u : u ^ (r + 1) < gmValue (r + 1) u := by
          rw [hpoly_from_tr u (le_max_right _ _) hu_Icc.2,
            gmPoly_eq_pow_mul_gmSum (r + 1) hu_pos.ne']
          nlinarith [pow_pos hu_pos (r + 1)]
        have hpow_le := pow_le_pow_left₀ hm.1 (le_max_left m (gmThreshold r)) (r + 1)
        have hV_le := hanti hm hu_Icc (le_max_left m (gmThreshold r))
        linarith
    · intro hge
      have hmpos : 0 < m := lt_of_lt_of_le htr1_pos hge
      rw [hpoly m hge hm.2, gmPoly_eq_pow_mul_gmSum (r + 1) hmpos.ne']
      have hsum_le : gmSum (r + 1) m ≤ 1 := by
        rw [← gmSum_gmThreshold (Nat.succ_pos r)]
        exact (gmSum_strictAntiOn (Nat.succ_pos r)).antitoneOn htr1_pos hmpos hge
      nlinarith [pow_nonneg hm.1 (r + 1)]

private theorem gmValue_continuousOn (r : ℕ) : ContinuousOn (gmValue r) (Set.Icc 0 1) :=
  (gmValue_props r).continuousOn

private theorem gmValue_eq_gmPoly (r : ℕ) {m : ℝ} (htm : gmThreshold r ≤ m) (hm1 : m ≤ 1) :
    gmValue r m = gmPoly r m :=
  (gmValue_props r).eq_gmPoly m htm hm1

private theorem gmValue_succ_eq_gmPoly (r : ℕ) {m : ℝ} (htm : gmThreshold r ≤ m) (hm1 : m ≤ 1) :
    gmValue (r + 1) m = gmPoly (r + 1) m :=
  gmValue_succ_eq_gmPoly_of (fun _ => gmValue_eq_gmPoly r) (gmValue_props r).le_pow_iff htm hm1

theorem gmValue_le_pow_iff (r : ℕ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    gmValue r m ≤ m ^ r ↔ gmThreshold r ≤ m :=
  (gmValue_props r).le_pow_iff m hm

/-! ### Backward-induction optimality of `gmThresholdRule` -/

/-- Auxiliary win event from a fixed past history `past` (most recent first) and `r` remaining
observations `x : Fin r → ℝ`. -/
private def WinsFrom (stop : List ℝ → Bool) (past : List ℝ) {r : ℕ} (x : Fin r → ℝ) : Prop :=
  ∃ i : Fin r, stopIndex stop past (List.ofFn x) = some i.val ∧
    (∀ y ∈ past, y ≤ x i) ∧ ∀ j : Fin r, x j ≤ x i

private theorem winsFrom_nil_iff {n : ℕ} (stop : List ℝ → Bool) (x : Fin n → ℝ) :
    WinsFrom stop [] x ↔ Wins stop x := by
  simp [WinsFrom, Wins]

/-- Measurability of `stop` on the remaining `r` steps starting from a fixed past history `past`. -/
private def MeasurableRuleFrom (stop : List ℝ → Bool) (past : List ℝ) (r : ℕ) : Prop :=
  ∀ k : Fin r, Measurable fun v : Fin (k.val + 1) → ℝ => stop ((List.ofFn v).reverse ++ past)

private theorem measurableRuleFrom_nil {stop : List ℝ → Bool} {n : ℕ}
    (h : MeasurableRule stop n) : MeasurableRuleFrom stop [] n := by
  intro k
  simpa using h k

private theorem measurableRuleFrom_cons {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    (h : MeasurableRuleFrom stop past (r + 1)) (y : ℝ) :
    MeasurableRuleFrom stop (y :: past) r := by
  intro k
  have hmap : Measurable (fun v : Fin (k.val + 1) → ℝ => Fin.cons (α := fun _ => ℝ) y v) :=
    measurable_pi_iff.mpr fun i => i.cases measurable_const measurable_pi_apply
  have heq : (fun v : Fin (k.val + 1) → ℝ => stop ((List.ofFn v).reverse ++ (y :: past))) =
      (fun v => stop ((List.ofFn v).reverse ++ past)) ∘
        (fun v : Fin (k.val + 1) → ℝ => Fin.cons (α := fun _ => ℝ) y v) := by
    funext v
    simp [Function.comp_apply, List.ofFn_succ, List.reverse_cons]
  rw [heq]
  exact (h ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).comp hmap

private theorem measurableRuleFrom_of_measurableRule {stop : List ℝ → Bool} {n : ℕ}
    (h : MeasurableRule stop n) :
    ∀ (past : List ℝ) (r : ℕ), past.length + r = n → MeasurableRuleFrom stop past r
  | [], r, hlen => by
      have hr : r = n := by simpa using hlen
      subst hr
      exact measurableRuleFrom_nil h
  | y :: past, r, hlen =>
      measurableRuleFrom_cons
        (measurableRuleFrom_of_measurableRule h past (r + 1) (by simp at hlen; omega)) y

private theorem measurable_stop_step {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    (h : MeasurableRuleFrom stop past r) (k : Fin r) :
    Measurable fun x : Fin r → ℝ =>
      stop (((List.ofFn x).take (k.val + 1)).reverse ++ past) := by
  have heq : (fun x : Fin r → ℝ => stop (((List.ofFn x).take (k.val + 1)).reverse ++ past)) =
      (fun v : Fin (k.val + 1) → ℝ => stop ((List.ofFn v).reverse ++ past)) ∘
        Fin.take (k.val + 1) (Nat.succ_le_of_lt k.isLt) := by
    funext x
    simp only [Function.comp_apply, Fin.ofFn_take_eq_take_ofFn (Nat.succ_le_of_lt k.isLt)]
  rw [heq]
  exact (h k).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

private theorem measurableSet_winsFrom {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    (h : MeasurableRuleFrom stop past r) :
    MeasurableSet {x : Fin r → ℝ | WinsFrom stop past x} := by
  have hset : {x : Fin r → ℝ | WinsFrom stop past x} =
      ⋃ i : Fin r,
        ((⋂ j : {j : Fin r // j.val < i.val},
            {x : Fin r → ℝ |
              stop (((List.ofFn x).take (j.val.val + 1)).reverse ++ past) = false}) ∩
         {x : Fin r → ℝ | stop (((List.ofFn x).take (i.val + 1)).reverse ++ past) = true} ∩
         (⋂ y : {y : ℝ // y ∈ past}, {x : Fin r → ℝ | y.val ≤ x i}) ∩
         (⋂ j : Fin r, {x : Fin r → ℝ | x j ≤ x i})) := by
    ext x
    simp only [Set.mem_ofPred_eq, WinsFrom, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Subtype.forall]
    refine exists_congr fun i => ?_
    rw [stopIndex_eq_some_iff stop i.val past (List.ofFn x) (by simp)]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨⟨fun j hj => h1 j.val hj, h2⟩, h3⟩, h4⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨fun j hj => h1 ⟨j, lt_trans hj i.isLt⟩ hj, h2⟩, h3, h4⟩⟩
  rw [hset]
  refine MeasurableSet.iUnion fun i => ?_
  refine (((MeasurableSet.iInter fun j => ?_).inter ?_).inter
    (MeasurableSet.iInter fun _ => ?_)).inter (MeasurableSet.iInter fun j => ?_)
  · exact (measurable_stop_step h j.val) (measurableSet_singleton false)
  · exact (measurable_stop_step h i) (measurableSet_singleton true)
  · exact measurableSet_le measurable_const (measurable_pi_apply i)
  · exact measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

/-- The winning event `{x | Wins stop x}` is measurable for any measurable stopping rule `stop`. -/
theorem measurableSet_wins {stop : List ℝ → Bool} {n : ℕ} (h : MeasurableRule stop n) :
    MeasurableSet {x : Fin n → ℝ | Wins stop x} := by
  simpa only [winsFrom_nil_iff] using measurableSet_winsFrom (measurableRuleFrom_nil h)

theorem measurableRule_gmThresholdRule (n : ℕ) : MeasurableRule (gmThresholdRule n) n := by
  intro k
  have hrew : (fun v : Fin (k.val + 1) → ℝ => gmThresholdRule n (List.ofFn v).reverse) =
      fun v => decide ((∀ j : Fin k.val, v j.castSucc ≤ v (Fin.last k.val)) ∧
        gmThreshold (n - 1 - k.val) ≤ v (Fin.last k.val)) := by
    funext v
    have hrev : (List.ofFn v).reverse =
        v (Fin.last k.val) :: (List.ofFn (fun j : Fin k.val => v j.castSucc)).reverse := by
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
      rfl
    rw [hrev, gmThresholdRule]
    simp only [List.length_reverse, List.length_ofFn, k.isLt, true_and, List.mem_reverse,
      List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  rw [hrew]
  refine measurable_to_bool ?_
  have hset : {v : Fin (k.val + 1) → ℝ |
      (∀ j : Fin k.val, v j.castSucc ≤ v (Fin.last k.val)) ∧
        gmThreshold (n - 1 - k.val) ≤ v (Fin.last k.val)} =
      (⋂ j : Fin k.val, {v | v j.castSucc ≤ v (Fin.last k.val)}) ∩
        {v | gmThreshold (n - 1 - k.val) ≤ v (Fin.last k.val)} := by
    ext v
    simp
  simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq, hset] using
    (MeasurableSet.iInter fun j =>
      measurableSet_le (measurable_pi_apply j.castSucc)
        (measurable_pi_apply (Fin.last k.val))).inter
      (measurableSet_le measurable_const (measurable_pi_apply (Fin.last k.val)))

private theorem iidUniform_all_le (r : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    iidUniform r {x : Fin r → ℝ | ∀ j : Fin r, x j ≤ y} = ENNReal.ofReal (y ^ r) := by
  have hset : {x : Fin r → ℝ | ∀ j : Fin r, x j ≤ y} = Set.univ.pi fun _ : Fin r => Set.Iic y := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic]
  have h1 : unitUniform (Set.Iic y) = ENNReal.ofReal y := by
    rw [unitUniform, Measure.restrict_congr_set Ico_ae_eq_Icc,
      Measure.restrict_apply measurableSet_Iic,
      show Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 y from by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hy.2⟩⟩,
      Real.volume_Icc, sub_zero]
  rw [hset, iidUniform, Measure.pi_pi]
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hy.1]

private theorem list_max_mem_Icc (past : List ℝ) (hpast : ∀ y ∈ past, y ∈ Set.Icc (0 : ℝ) 1) :
    past.foldl max 0 ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ x : ℝ, 0 ≤ x → ((∀ y ∈ past, y ≤ x) ↔ past.foldl max 0 ≤ x) :=
  ⟨⟨List.le_foldl_max_self past 0, List.foldl_max_le zero_le_one fun y hy => (hpast y hy).2⟩,
    fun _ hx => ⟨List.foldl_max_le hx, fun h _ hy => (List.mem_le_foldl_max hy).trans h⟩⟩

private theorem lintegral_unitUniform_gmStep (r : ℕ) {m : ℝ} (hmIcc : m ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ y, ENNReal.ofReal (if y < m then gmValue r m else max (y ^ r) (gmValue r y))
        ∂unitUniform =
      ENNReal.ofReal (gmValue (r + 1) m) := by
  rw [unitUniform, ← lintegral_add_compl _ (measurableSet_Iio (a := m)),
    Measure.restrict_restrict measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio.compl]
  have hL_inter : Set.Iio m ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 m := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, lt_of_lt_of_le h2 hmIcc.2⟩⟩
  have hR_inter : (Set.Iio m)ᶜ ∩ Set.Ico (0 : ℝ) 1 = Set.Ico m 1 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iio, not_lt, Set.mem_Ico]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hmIcc.1.trans h1, h2⟩⟩
  rw [hL_inter, hR_inter]
  have hL : ∫⁻ y in Set.Ico (0 : ℝ) m,
        ENNReal.ofReal (if y < m then gmValue r m else max (y ^ r) (gmValue r y)) =
      ENNReal.ofReal (m * gmValue r m) := by
    rw [setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (gmValue r m)) measurableSet_Ico
        fun y hy => by simp only [hy.2, ↓reduceIte],
      setLIntegral_const, Real.volume_Ico, sub_zero,
      ← ENNReal.ofReal_mul (gmValue_nonneg r hmIcc), mul_comm]
  have hR : ∫⁻ y in Set.Ico m 1,
        ENNReal.ofReal (if y < m then gmValue r m else max (y ^ r) (gmValue r y)) =
      ENNReal.ofReal (∫ y in m..1, max (y ^ r) (gmValue r y)) := by
    rw [setLIntegral_congr_fun (g := fun y => ENNReal.ofReal (max (y ^ r) (gmValue r y)))
        measurableSet_Ico fun y hy => by simp only [not_lt.mpr hy.1, ↓reduceIte],
      setLIntegral_congr Ioo_ae_eq_Ico.symm]
    refine (ofReal_intervalIntegral_eq_lintegral hmIcc.2 ?_ fun y hy =>
      (gmValue_nonneg r ⟨hmIcc.1.trans hy.1.le, hy.2⟩).trans (le_max_right _ _)).symm
    exact (((continuousOn_pow r).sup (gmValue_continuousOn r)).mono
      (Set.uIcc_subset_Icc hmIcc ⟨zero_le_one, le_rfl⟩)).intervalIntegrable
  rw [hL, hR, ← ENNReal.ofReal_add (mul_nonneg hmIcc.1 (gmValue_nonneg r hmIcc))
    (intervalIntegral.integral_nonneg hmIcc.2 fun y hy =>
      (gmValue_nonneg r ⟨hmIcc.1.trans hy.1, hy.2⟩).trans (le_max_right _ _))]
  rfl

private theorem list_max_cons (past : List ℝ) (y : ℝ) :
    (y :: past).foldl max 0 = max (past.foldl max 0) y := by
  rw [List.foldl_cons, max_comm 0 y, List.foldl_assoc, max_comm]

private theorem winsFrom_cons_of_stop_true {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    {y : ℝ} (hst : stop (y :: past) = true) (hy : ∀ z ∈ past, z ≤ y) :
    {tail : Fin r → ℝ | WinsFrom stop past (Fin.cons y tail)} =
      {tail : Fin r → ℝ | ∀ j : Fin r, tail j ≤ y} := by
  ext tail
  simp only [Set.mem_ofPred_eq, WinsFrom]
  have hstop0 : stopIndex stop past (List.ofFn (Fin.cons y tail)) = some 0 := by
    simp only [List.ofFn_succ, Fin.cons_zero, stopIndex, hst, ↓reduceIte]
  refine ⟨fun ⟨i, hi, _, hall⟩ => ?_, fun hall => ⟨0, hstop0, hy,
    fun j => j.cases le_rfl fun j => by simpa using hall j⟩⟩
  rw [hstop0] at hi
  obtain rfl : i = 0 := Fin.ext (Option.some.inj hi).symm
  exact fun j => by simpa using hall j.succ

private theorem winsFrom_cons_of_stop_false {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    {y : ℝ} (hst : stop (y :: past) = false) :
    {tail : Fin r → ℝ | WinsFrom stop past (Fin.cons y tail)} =
      {tail : Fin r → ℝ | WinsFrom stop (y :: past) tail} := by
  ext tail
  simp only [Set.mem_ofPred_eq, WinsFrom]
  constructor
  · rintro ⟨i, hsi, hpast_le, htail_le⟩
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, stopIndex, hst,
      Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hsi
    obtain ⟨k, hk, hki⟩ := hsi
    obtain ⟨j, rfl⟩ :=
      Fin.exists_succ_eq.mpr (show i ≠ 0 from fun h0 => by rw [h0] at hki; simp at hki)
    obtain rfl : k = j.val := Nat.succ.inj hki
    refine ⟨j, hk, fun z hz => ?_, fun l => by simpa using htail_le l.succ⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · simpa using htail_le 0
    · simpa using hpast_le z hz'
  · rintro ⟨j, hsj, hpast_le, htail_le⟩
    refine ⟨j.succ, by simp [List.ofFn_succ, stopIndex, hst, hsj],
      fun z hz => hpast_le z (List.mem_cons_of_mem y hz),
      fun l => l.cases (by simpa using hpast_le y List.mem_cons_self) (by simpa using htail_le ·)⟩

/-- Split off coordinate `k` from `iidUniform (n + 1)` as `unitUniform.prod (iidUniform n)`. -/
theorem iidUniform_succ_eq_prod {n : ℕ} (k : Fin (n + 1)) (S : Set (Fin (n + 1) → ℝ)) :
    iidUniform (n + 1) S =
      (unitUniform.prod (iidUniform n))
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm ⁻¹' S) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
  have h1 : iidUniform (n + 1) S = Measure.map e (iidUniform (n + 1)) (e.symm ⁻¹' S) := by
    rw [e.map_apply]
    congr 1
    ext x
    simp
  rw [h1, iidUniform, (measurePreserving_piFinSuccAbove (fun _ => unitUniform) k).map_eq]
  rfl

-- Disintegrate the win event by revealing the next observation.
private theorem iidUniform_succ_winsFrom {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    (hmeas : MeasurableRuleFrom stop past (r + 1)) :
    iidUniform (r + 1) {x | WinsFrom stop past x} =
      ∫⁻ y, iidUniform r {tail | WinsFrom stop past (Fin.cons y tail)} ∂unitUniform := by
  rw [iidUniform_succ_eq_prod 0, Measure.prod_apply
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).symm.measurable
      (measurableSet_winsFrom hmeas))]
  refine lintegral_congr fun y => congrArg (iidUniform r) <| by
    ext tail
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_zero']

private theorem iidUniform_winsFrom_le (stop : List ℝ → Bool) :
    ∀ (r : ℕ) (past : List ℝ), (∀ y ∈ past, y ∈ Set.Icc (0 : ℝ) 1) →
      MeasurableRuleFrom stop past r →
      iidUniform r {x : Fin r → ℝ | WinsFrom stop past x} ≤
        ENNReal.ofReal (gmValue r (past.foldl max 0))
  | 0, past, _, _ => by
      simp [show {x : Fin 0 → ℝ | WinsFrom stop past x} = ∅ from by ext x; simp [WinsFrom],
        gmValue]
  | r + 1, past, hpast, hmeas => by
      set m := past.foldl max 0
      obtain ⟨hmIcc, hm_iff⟩ := list_max_mem_Icc past hpast
      rw [iidUniform_succ_winsFrom hmeas]
      refine (lintegral_mono_ae ?_).trans_eq (lintegral_unitUniform_gmStep r hmIcc)
      rw [unitUniform]
      filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
      have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.le⟩
      cases hst : stop (y :: past)
      · rw [winsFrom_cons_of_stop_false hst]
        have hpast' : ∀ z ∈ y :: past, z ∈ Set.Icc (0 : ℝ) 1 := fun z hz =>
          (List.mem_cons.mp hz).elim (· ▸ hyIcc) (hpast z)
        refine (iidUniform_winsFrom_le stop r (y :: past) hpast'
          (measurableRuleFrom_cons hmeas y)).trans ?_
        rw [list_max_cons]
        split_ifs with hlt
        · rw [max_eq_left hlt.le]
        · rw [max_eq_right (not_lt.mp hlt)]
          exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      · by_cases hmy : m ≤ y
        · rw [winsFrom_cons_of_stop_true hst ((hm_iff y hy.1).mpr hmy), iidUniform_all_le r hyIcc]
          simp only [not_lt.mpr hmy, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
        · have hempty : {tail : Fin r → ℝ | WinsFrom stop past (Fin.cons y tail)} = ∅ := by
            ext tail
            simp only [Set.mem_ofPred_eq, WinsFrom, Set.mem_empty_iff_false, iff_false,
              not_exists, not_and]
            intro i hi hpast_le _
            simp only [List.ofFn_succ, Fin.cons_zero, stopIndex, hst, ↓reduceIte] at hi
            obtain rfl : i = 0 := Fin.ext (Option.some.inj hi).symm
            exact hmy ((hm_iff y hy.1).mp (by simpa using hpast_le))
          simp [hempty]

/-- `ℝ≥0∞`-valued optimality bound for any measurable stopping rule. -/
theorem iidUniform_wins_le {stop : List ℝ → Bool} {n : ℕ} (hmeas : MeasurableRule stop n) :
    iidUniform n {x | Wins stop x} ≤ ENNReal.ofReal (gmValue n 0) := by
  simpa only [winsFrom_nil_iff, List.foldl_nil] using
    iidUniform_winsFrom_le stop n [] (by simp) (measurableRuleFrom_nil hmeas)

private theorem iidUniform_winsFrom_gmThresholdRule (n : ℕ) :
    ∀ (r : ℕ) (past : List ℝ), past.length + r = n →
      (∀ y ∈ past, y ∈ Set.Icc (0 : ℝ) 1) →
      iidUniform r {x : Fin r → ℝ | WinsFrom (gmThresholdRule n) past x} =
        ENNReal.ofReal (gmValue r (past.foldl max 0))
  | 0, past, _, _ => by
      simp [show {x : Fin 0 → ℝ | WinsFrom (gmThresholdRule n) past x} = ∅ from by
        ext x; simp [WinsFrom], gmValue]
  | r + 1, past, hlen, hpast => by
      set m := past.foldl max 0
      obtain ⟨hmIcc, hm_iff⟩ := list_max_mem_Icc past hpast
      rw [iidUniform_succ_winsFrom (measurableRuleFrom_of_measurableRule
        (measurableRule_gmThresholdRule n) past (r + 1) hlen)]
      refine (lintegral_congr_ae ?_).trans (lintegral_unitUniform_gmStep r hmIcc)
      rw [unitUniform]
      filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
      have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.le⟩
      have hrule_iff : gmThresholdRule n (y :: past) = true ↔ m ≤ y ∧ gmThreshold r ≤ y := by
        simp only [gmThresholdRule, decide_eq_true_eq, show past.length < n by omega, true_and,
          show n - 1 - past.length = r by omega, hm_iff y hy.1]
        rfl
      have hpast' : ∀ z ∈ y :: past, z ∈ Set.Icc (0 : ℝ) 1 := fun z hz =>
        (List.mem_cons.mp hz).elim (· ▸ hyIcc) (hpast z)
      by_cases hstop : m ≤ y ∧ gmThreshold r ≤ y
      · rw [winsFrom_cons_of_stop_true (hrule_iff.mpr hstop) ((hm_iff y hy.1).mpr hstop.1),
          iidUniform_all_le r hyIcc, max_eq_left ((gmValue_le_pow_iff r hyIcc).mpr hstop.2)]
        simp only [not_lt.mpr hstop.1, ↓reduceIte]
      · have hst : gmThresholdRule n (y :: past) = false :=
          Bool.eq_false_iff.mpr fun ht => hstop (hrule_iff.mp ht)
        rw [winsFrom_cons_of_stop_false hst, iidUniform_winsFrom_gmThresholdRule n r (y :: past)
          (by simp; omega) hpast', list_max_cons]
        by_cases hlt : y < m
        · simp only [m, hlt, ↓reduceIte, max_eq_left hlt.le]
        · have hmy : m ≤ y := not_lt.mp hlt
          have hge_pow : y ^ r ≤ gmValue r y :=
            le_of_not_ge fun hle => hstop ⟨hmy, (gmValue_le_pow_iff r hyIcc).mp hle⟩
          simp only [m, hlt, ↓reduceIte, max_eq_right hmy, max_eq_right hge_pow]

/-- Every measurable stopping rule wins with probability at most `gmValue n 0`. -/
theorem winProb_le_gmValue {stop : List ℝ → Bool} {n : ℕ} (hmeas : MeasurableRule stop n) :
    winProb stop n ≤ gmValue n 0 := by
  have hle := iidUniform_wins_le hmeas
  have hnn : 0 ≤ gmValue n 0 := gmValue_nonneg n ⟨le_rfl, zero_le_one⟩
  unfold winProb
  ennreal_to_real at hle
  exact hle

/-- **Exact win probability of the Gilbert–Mosteller threshold rule.** -/
theorem winProb_gmThresholdRule (n : ℕ) : winProb (gmThresholdRule n) n = gmValue n 0 := by
  have heq : iidUniform n {x | Wins (gmThresholdRule n) x} = ENNReal.ofReal (gmValue n 0) := by
    simpa [winsFrom_nil_iff] using iidUniform_winsFrom_gmThresholdRule n n [] (by simp) (by simp)
  have hnn : 0 ≤ gmValue n 0 := gmValue_nonneg n ⟨le_rfl, zero_le_one⟩
  unfold winProb
  ennreal_to_real at heq
  exact heq

/-- **Optimality of the Gilbert–Mosteller threshold rule** ([GilbertMosteller1966]): no measurable
stopping rule beats `gmThresholdRule n` on `n` i.i.d. `Uniform[0, 1)` draws. -/
theorem winProb_le_winProb_gmThresholdRule {stop : List ℝ → Bool} {n : ℕ}
    (hmeas : MeasurableRule stop n) :
    winProb stop n ≤ winProb (gmThresholdRule n) n := by
  rw [winProb_gmThresholdRule]
  exact winProb_le_gmValue hmeas

/-! ### Closed-form formula for `gmValue n 0` and exact small-`n` values -/

private noncomputable def gmPolyDeriv (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k,
    (1 / (j : ℝ)) * (((k - j : ℕ) : ℝ) * x ^ (k - j - 1) - (k : ℝ) * x ^ (k - 1))

private theorem hasDerivAt_gmPoly (k : ℕ) (x : ℝ) :
    HasDerivAt (gmPoly k) (gmPolyDeriv k x) x :=
  HasDerivAt.fun_sum fun j _ =>
    ((hasDerivAt_pow (k - j) x).sub (hasDerivAt_pow k x)).const_mul (1 / (j : ℝ))

private noncomputable def gmAnti (n k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k,
    (1 / (j : ℝ)) *
      (((k - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) * x ^ (n - j) - (k : ℝ) / (n : ℝ) * x ^ n)

private theorem hasDerivAt_gmAnti {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : ℝ) :
    HasDerivAt (gmAnti n k) (x ^ (n - k) * gmPolyDeriv k x) x := by
  unfold gmAnti gmPolyDeriv
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun j hj => ?_
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  have hn_ne : (n : ℝ) ≠ 0 := by cast_linarith
  have h1 : HasDerivAt (fun y : ℝ => ((k - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) * y ^ (n - j))
      (x ^ (n - k) * (((k - j : ℕ) : ℝ) * x ^ (k - j - 1))) x := by
    refine ((hasDerivAt_pow (n - j) x).const_mul _).congr_deriv ?_
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp
    · have hnj : ((n - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - j ≠ 0 by omega)
      rw [show n - j - 1 = (n - k) + (k - j - 1) by omega, pow_add]
      field_simp [hnj]
  have h2 : HasDerivAt (fun y : ℝ => (k : ℝ) / (n : ℝ) * y ^ n)
      (x ^ (n - k) * ((k : ℝ) * x ^ (k - 1))) x := by
    refine ((hasDerivAt_pow n x).const_mul _).congr_deriv ?_
    rw [show n - 1 = (n - k) + (k - 1) by omega, pow_add]
    field_simp [hn_ne]
  exact ((h1.sub h2).const_mul (1 / (j : ℝ))).congr_deriv (by ring)

private theorem hasDerivAt_gmValue_on_piece :
    ∀ (r k : ℕ), 1 ≤ k → k ≤ r →
      ∀ x ∈ Set.Ioo (gmThreshold (k - 1)) (if k < r then gmThreshold k else 1),
        HasDerivAt (gmValue r) (x ^ (r - k) * gmPolyDeriv k x) x
  | 0, _, hk1, hkr, _, _ => by omega
  | r + 1, k, hk1, hkr, x, hx => by
      rcases eq_or_lt_of_le hkr with rfl | hlt
      · simp only [lt_self_iff_false, ↓reduceIte, Nat.add_sub_cancel] at hx
        have heq : gmValue (r + 1) =ᶠ[𝓝 x] gmPoly (r + 1) := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
          exact gmValue_succ_eq_gmPoly r hy.1.le hy.2.le
        simpa using (hasDerivAt_gmPoly (r + 1) x).congr_of_eventuallyEq heq
      · have hkr' : k ≤ r := Nat.le_of_lt_succ hlt
        simp only [hlt, ↓reduceIte] at hx
        have hx_lt_tr : x < gmThreshold r :=
          hx.2.trans_le (gmThreshold_strictMono.monotone hkr')
        have hx_pos : 0 < x := (gmThreshold_nonneg (k - 1)).trans_lt hx.1
        have hx_lt1 : x < 1 := hx_lt_tr.trans (gmThreshold_lt_one r)
        have hih := hasDerivAt_gmValue_on_piece r k hk1 hkr' x
          ⟨hx.1, by split_ifs <;> [exact hx.2; exact hx_lt1]⟩
        have hmax_cont : ContinuousOn (fun y : ℝ => max (y ^ r) (gmValue r y)) (Set.Icc 0 1) :=
          (continuousOn_pow r).sup (gmValue_continuousOn r)
        have hd_int := intervalIntegral.integral_hasDerivAt_left
          ((hmax_cont.mono (Set.uIcc_subset_Icc ⟨hx_pos.le, hx_lt1.le⟩
            ⟨zero_le_one, le_rfl⟩)).intervalIntegrable)
          ((hmax_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x
            ⟨hx_pos, hx_lt1⟩)
          (hmax_cont.continuousAt (Icc_mem_nhds hx_pos hx_lt1))
        have hmax_eq : max (x ^ r) (gmValue r x) = gmValue r x :=
          max_eq_right (le_of_not_ge fun hle => not_le.mpr hx_lt_tr
            ((gmValue_le_pow_iff r ⟨hx_pos.le, hx_lt1.le⟩).mp hle))
        refine (((hasDerivAt_id' x).mul hih).add hd_int).congr_deriv ?_
        rw [hmax_eq, show r + 1 - k = (r - k) + 1 by omega, pow_succ]
        ring

/-- **Exact closed-form formula for the optimal full-information win probability**:
`gmValue n 0 = 1 / n + (1 / n) * ∑_{k=1}^{n-1} ∑_{j=1}^k (gmThreshold k)^{n - j} / (n - j)`
for every `n ≥ 1`. -/
theorem gmValue_zero_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    gmValue n 0 =
      1 / (n : ℝ) +
        (1 / (n : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) := by
  let a : ℕ → ℝ := fun k => if k < n then gmThreshold k else 1
  have ha0 : a 0 = 0 := by simp [a, show 0 < n by omega, gmThreshold_zero]
  have han : a n = 1 := by simp [a]
  have ha_Icc (k : ℕ) : a k ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [a]
    split_ifs
    · exact ⟨gmThreshold_nonneg k, (gmThreshold_lt_one k).le⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hpiece (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      gmValue n (a k) - gmValue n (a (k - 1)) = gmAnti n k (a k) - gmAnti n k (a (k - 1)) := by
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have ha_prev : a (k - 1) = gmThreshold (k - 1) := by simp [a, show k - 1 < n by omega]
    have hle : a (k - 1) ≤ a k := by
      rw [ha_prev]
      simp only [a]
      split_ifs
      · exact (gmThreshold_strictMono (by omega)).le
      · exact (gmThreshold_lt_one _).le
    have hint : IntervalIntegrable (fun x : ℝ => x ^ (n - k) * gmPolyDeriv k x)
        volume (a (k - 1)) (a k) :=
      (by unfold gmPolyDeriv; fun_prop : Continuous _).intervalIntegrable _ _
    have hV := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      ((gmValue_continuousOn n).mono fun x hx =>
        ⟨(ha_Icc (k - 1)).1.trans hx.1, hx.2.trans (ha_Icc k).2⟩)
      (fun x hx => hasDerivAt_gmValue_on_piece n k hk1 hkn x (by rwa [← ha_prev])) hint
    have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (fun x _ => (hasDerivAt_gmAnti hk1 hkn x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_gmAnti hk1 hkn x) hint
    linarith
  have htel : gmValue n 0 = -∑ k ∈ Finset.Icc 1 n, (gmAnti n k (a k) - gmAnti n k (a (k - 1))) := by
    have hsum : ∑ k ∈ Finset.Icc 1 n, (gmValue n (a k) - gmValue n (a (k - 1))) = -gmValue n 0 := by
      simp only [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel, add_comm 1]
      simpa [ha0, han, gmValue_one] using Finset.sum_range_sub (fun j => gmValue n (a j)) n
    rw [Finset.sum_congr rfl hpiece] at hsum
    linarith
  have hrearrange :
      -∑ k ∈ Finset.Icc 1 n, (gmAnti n k (a k) - gmAnti n k (a (k - 1))) =
        gmAnti n 1 (a 0) - gmAnti n n (a n) +
          ∑ k ∈ Finset.Icc 1 (n - 1), (gmAnti n (k + 1) (a k) - gmAnti n k (a k)) := by
    simp only [Finset.sum_sub_distrib, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, add_comm 1]
    rw [← Nat.sub_add_cancel hn, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_add_cancel hn, zero_add]
    sum_ring
  have hF0 : gmAnti n 1 (a 0) = 0 := by
    rw [ha0]
    simp [gmAnti, zero_pow (show n ≠ 0 by omega)]
  have hFn : -gmAnti n n (a n) = 1 / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := by cast_linarith
    rw [han, gmAnti]
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      show n - 1 + 1 = n by omega]
    rw [Finset.sum_eq_zero fun j hj => by
      have hnj : ((n - j : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (show n - j ≠ 0 by have := (Finset.mem_Icc.mp hj).2; omega)
      simp [div_self hnj, div_self hn_ne], zero_add]
    simp [div_self hn_ne]
  have hjump (k : ℕ) (hk : k ∈ Finset.Icc 1 (n - 1)) :
      gmAnti n (k + 1) (a k) - gmAnti n k (a k) =
        (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) := by
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [show a k = gmThreshold k by simp [a, show k < n by omega]]
    set t := gmThreshold k
    have hn_ne : (n : ℝ) ≠ 0 := by cast_linarith
    unfold gmAnti
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), add_sub_right_comm, ← Finset.sum_sub_distrib]
    have hlast : (1 / ((k + 1 : ℕ) : ℝ)) *
        (((k + 1 - (k + 1) : ℕ) : ℝ) / ((n - (k + 1) : ℕ) : ℝ) * t ^ (n - (k + 1)) -
          ((k + 1 : ℕ) : ℝ) / (n : ℝ) * t ^ n) = -(t ^ n / (n : ℝ)) := by
      simp only [Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, zero_sub]
      field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity, hn_ne]
    have htk_eq : t ^ n / (n : ℝ) =
        ∑ j ∈ Finset.Icc 1 k,
          (t ^ (n - j) / ((j : ℝ) * (n : ℝ)) - t ^ n / ((j : ℝ) * (n : ℝ))) := by
      have hmul : t ^ n / (n : ℝ) = (t ^ (n - k) / (n : ℝ)) * gmPoly k t := by
        rw [gmPoly_eq_pow_mul_gmSum k (gmThreshold_pos hk1).ne', gmSum_gmThreshold hk1, mul_one,
          div_mul_eq_mul_div, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hmul, gmPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk := (Finset.mem_Icc.mp hj).2
      have h1 : t ^ (n - k) * t ^ (k - j) = t ^ (n - j) := by
        rw [← pow_add, show n - k + (k - j) = n - j by omega]
      have h2 : t ^ (n - k) * t ^ k = t ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc (t ^ (n - k) / (n : ℝ)) * ((1 / (j : ℝ)) * (t ^ (k - j) - t ^ k))
          = (t ^ (n - k) * t ^ (k - j) - t ^ (n - k) * t ^ k) / ((j : ℝ) * (n : ℝ)) := by ring
        _ = _ := by rw [h1, h2, sub_div]
    rw [hlast, htk_eq, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have hj_ne : (j : ℝ) ≠ 0 := by cast_linarith
    have hjn : j < n := by omega
    have hnj_ne : (n : ℝ) - (j : ℝ) ≠ 0 := by cast_linarith
    rw [show k + 1 - j = (k - j) + 1 by omega, Nat.cast_sub hjn.le]
    push_cast
    field_simp [hj_ne, hnj_ne, hn_ne]
    ring
  rw [htel, hrearrange, hF0, zero_sub, hFn, Finset.sum_congr rfl hjump, ← Finset.mul_sum]

/-- Exact value for `n = 1`: `winProb (gmThresholdRule 1) 1 = 1`. -/
theorem gmValue_one_zero : gmValue 1 0 = 1 := by
  rw [gmValue_zero_eq_sum (le_refl 1)]
  simp

/-- Exact value for `n = 2`: `winProb (gmThresholdRule 2) 2 = 3 / 4`. -/
theorem gmValue_two_zero : gmValue 2 0 = 3 / 4 := by
  rw [gmValue_zero_eq_sum (by omega)]
  simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, div_one,
    gmThreshold_one]
  norm_num

/-- Exact value for `n = 3`: `winProb (gmThresholdRule 3) 3 = (293 + 48 * √6) / 600`. -/
theorem gmValue_three_zero : gmValue 3 0 = (293 + 48 * Real.sqrt 6) / 600 := by
  rw [gmValue_zero_eq_sum (by omega)]
  have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc11 : Finset.Icc 1 1 = {1} := by decide
  rw [show (3 - 1 : ℕ) = 2 by rfl, hIcc12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    hIcc11, Finset.sum_singleton, hIcc12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [gmThreshold_one, gmThreshold_two]
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  norm_num
  nlinarith [hsq6]

end Cslib.Probability.OptimalStopping.FullInfoSecretary
