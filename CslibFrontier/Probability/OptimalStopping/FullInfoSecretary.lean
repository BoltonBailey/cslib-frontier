/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.OptimalStopping.Basic
public import CslibFrontier.Probability.OptimalStopping.Mixtures
public import CslibFrontier.Probability.OptimalStopping.Secretary
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# The full-information secretary problem

In the full-information secretary problem (Gilbert and Mosteller, 1966), `n` candidates have
independent `Uniform[0, 1)` qualities `X_0, …, X_{n-1}` observed sequentially. Upon observing
`X_i`, the decision maker irrevocably decides whether to hire candidate `i` (winning iff `X_i` is
the overall maximum) or reject and continue.

This module formalizes the exact Gilbert–Mosteller solution:

1. **Exact optimal thresholds `gmThreshold r`** (`r` remaining candidates after the current one):
   `gmThreshold 0 = 0`, and for `r ≥ 1`, `gmThreshold r ∈ [1/2, 1)` is the unique root of
   `∑_{j=1}^r (t^{-j} - 1) / j = 1` (`gmSum_gmThreshold`, `gmThreshold_strictMono`).
   In arrival time, the decision thresholds `gmThreshold (n - 1) > ⋯ > gmThreshold 0 = 0` are
   strictly decreasing, and `gmThresholdRule n` stops at the first record exceeding the current
   threshold.
2. **Backward-induction optimality**: defining the value function `gmValue` by
   `gmValue 0 m = 0` and
   `gmValue (r + 1) m = m * gmValue r m + ∫ y in m..1, max (y^r) (gmValue r y)`,
   every measurable stopping rule satisfies `winProb stop n ≤ gmValue n 0` (`winProb_le_gmValue`),
   and `gmThresholdRule n` attains equality (`winProb_gmThresholdRule`,
   `winProb_le_winProb_gmThresholdRule`).
3. **Closed-form formula and exact small-`n` values**:
   `gmValue n 0 = 1 / n + (1 / n) * ∑_{k=1}^{n-1} ∑_{j=1}^k (gmThreshold k)^{n - j} / (n - j)`
   (`gmValue_zero_eq_sum`), yielding `winProb (gmThresholdRule 1) 1 = 1`,
   `winProb (gmThresholdRule 2) 2 = 3 / 4`, and
   `winProb (gmThresholdRule 3) 3 = (293 + 48 * √6) / 600`.
4. **Monotonicity, Gilbert–Mosteller limit, and strict separation from no-information**:
   A minimum-deletion coupling proves `gmValue (n + 1) 0 ≤ gmValue n 0` for all `n ≥ 1`
   (`gmValue_zero_succ_le`). As `n → ∞`, `gmValue n 0` converges to the Gilbert–Mosteller constant
   `gilbertMostellerConst ≈ 0.580164…` (`tendsto_gmValue_zero`,
   `gilbertMostellerConst_le_gmValue_zero`), which is rigorously bracketed in
   `(58 / 100, 581 / 1000)` (`gilbertMostellerConst_gt_58_div_100`,
   `gilbertMostellerConst_lt_581_div_1000`). Consequently, for every `n ≥ 1`,
   `58 / 100 < winProb (gmThresholdRule n) n`, and for every `n ≥ 2` and every rank-based
   (no-information) rule `rule`, `Secretary.successProb rule n < winProb (gmThresholdRule n) n`
   (`secretary_successProb_lt_fullInfo`).

## Main definitions

* `Cslib.Probability.OptimalStopping.FullInfoSecretary.iidUniform`, `.Wins`, `.winProb`,
  `.MeasurableRule`: the i.i.d. `Uniform[0, 1)` model and measurable stopping rules.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmThreshold`, `.gmValue`,
  `.gmThresholdRule`: Gilbert–Mosteller optimal thresholds, backward-induction value, and rule.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmC`, `.gilbertMostellerConst`: the
  asymptotic threshold constant `c ≈ 0.804352…` and limiting win probability `≈ 0.580164…`.

## Main results

* `Cslib.Probability.OptimalStopping.FullInfoSecretary.winProb_gmThresholdRule`,
  `.winProb_le_winProb_gmThresholdRule`: exact optimality of the Gilbert–Mosteller threshold rule.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmValue_zero_eq_sum`: closed-form formula
  for the optimal win probability in terms of `gmThreshold`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmValue_zero_succ_le`,
  `.tendsto_gmValue_zero`, `.gilbertMostellerConst_le_gmValue_zero`: monotonicity and convergence to
  `gilbertMostellerConst`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gilbertMostellerConst_gt_58_div_100`,
  `.gilbertMostellerConst_lt_581_div_1000`, `.secretary_successProb_lt_fullInfo`: quantitative
  bounds and strict separation from the no-information secretary problem.

## References

* [J. P. Gilbert and F. Mosteller, *Recognizing the maximum of a sequence*][GilbertMosteller1966]
-/

public section

namespace Cslib.Probability.OptimalStopping.FullInfoSecretary

open MeasureTheory Filter Topology
open scoped ENNReal

/-! ### Model: i.i.d. `Uniform[0, 1)` observations and measurable stopping rules -/

/-- The i.i.d. `Uniform[0, 1)` product probability measure on `Fin n → ℝ`. -/
@[expose] noncomputable def iidUniform (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => unitUniform

instance isProbabilityMeasure_iidUniform (n : ℕ) : IsProbabilityMeasure (iidUniform n) := by
  unfold iidUniform
  infer_instance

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
  simp only [gmSum]
  rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) from by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]
  ring

private theorem gmSum_one_at (x : ℝ) : gmSum 1 x = x⁻¹ - 1 := by
  simp [gmSum]

private theorem gmSum_at_one (r : ℕ) : gmSum r 1 = 0 := by
  simp [gmSum]

private theorem gmSum_continuousOn (r : ℕ) : ContinuousOn (gmSum r) (Set.Ioi 0) := by
  unfold gmSum
  refine continuousOn_finsetSum _ fun j _ => ContinuousOn.div_const ?_ _
  refine ContinuousOn.sub ?_ continuousOn_const
  exact (continuousOn_pow j).inv₀ fun x hx => pow_ne_zero j (ne_of_gt hx)

private theorem gmSum_strictAntiOn {r : ℕ} (hr : 1 ≤ r) : StrictAntiOn (gmSum r) (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold gmSum
  refine Finset.sum_lt_sum (fun j hj => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩, ?_⟩
  · have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hpow : a ^ j ≤ b ^ j := pow_le_pow_left₀ (le_of_lt ha) (le_of_lt hab) j
    have hinv : (b ^ j)⁻¹ ≤ (a ^ j)⁻¹ := inv_anti₀ (pow_pos ha j) hpow
    exact div_le_div_of_nonneg_right (by linarith) hjpos.le
  · simp only [pow_one, Nat.cast_one, div_one]
    have hinv : b⁻¹ < a⁻¹ := inv_strictAnti₀ ha hab
    linarith

private theorem one_le_gmSum_half {r : ℕ} (hr : 1 ≤ r) : 1 ≤ gmSum r (1 / 2) := by
  unfold gmSum
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr⟩
  have hnn : ∀ j ∈ Finset.Icc 1 r, 0 ≤ (((1 / 2 : ℝ) ^ j)⁻¹ - 1) / (j : ℝ) := by
    intro j hj
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hle : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpos : 0 < (1 / 2 : ℝ) ^ j := by positivity
    have h1le : 1 ≤ ((1 / 2 : ℝ) ^ j)⁻¹ := (one_le_inv₀ hpos).mpr hle
    exact div_nonneg (by linarith) hjpos.le
  calc (1 : ℝ) = (((1 / 2 : ℝ) ^ 1)⁻¹ - 1) / ((1 : ℕ) : ℝ) := by norm_num
    _ ≤ ∑ j ∈ Finset.Icc 1 r, (((1 / 2 : ℝ) ^ j)⁻¹ - 1) / (j : ℝ) :=
      Finset.single_le_sum hnn h1

private theorem exists_gmThreshold {r : ℕ} (hr : 1 ≤ r) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 1, gmSum r t = 1 := by
  have hcont : ContinuousOn (gmSum r) (Set.Icc (1 / 2) 1) :=
    (gmSum_continuousOn r).mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1
  have hmem : (1 : ℝ) ∈ Set.Icc (gmSum r 1) (gmSum r (1 / 2)) := by
    rw [gmSum_at_one]
    exact ⟨by norm_num, one_le_gmSum_half hr⟩
  exact intermediate_value_Icc' (by norm_num) hcont hmem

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

theorem gmThreshold_eq_of_gmSum {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : 0 < t)
    (hsum : gmSum r t = 1) : gmThreshold r = t := by
  have hpos : 0 < gmThreshold r := lt_of_lt_of_le (by norm_num) (gmThreshold_mem_Ico hr).1
  exact (gmSum_strictAntiOn hr).injOn hpos ht (by rw [gmSum_gmThreshold hr, hsum])

theorem gmThreshold_one : gmThreshold 1 = 1 / 2 :=
  gmThreshold_eq_of_gmSum (le_refl 1) (by norm_num) (by rw [gmSum_one_at]; norm_num)

theorem gmThreshold_two : gmThreshold 2 = (1 + Real.sqrt 6) / 5 := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < (1 + Real.sqrt 6) / 5 := by positivity
  refine gmThreshold_eq_of_gmSum (by omega) hpos ?_
  rw [gmSum_succ, gmSum_one_at]
  have hne : (1 + Real.sqrt 6) / 5 ≠ 0 := hpos.ne'
  norm_num only
  field_simp [hne]
  nlinarith [hsq6]

theorem gmThreshold_strictMono : StrictMono gmThreshold := by
  refine strictMono_nat_of_lt_succ fun r => ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [gmThreshold_zero, gmThreshold_one]; norm_num
  · have htr := gmThreshold_mem_Ico hr
    have htr1 := gmThreshold_mem_Ico (Nat.le_succ_of_le hr)
    have hpos_r : 0 < gmThreshold r := by linarith [htr.1]
    have hpos_r1 : 0 < gmThreshold (r + 1) := by linarith [htr1.1]
    have hlt_pow : gmThreshold r ^ (r + 1) < 1 := pow_lt_one₀ hpos_r.le htr.2 (Nat.succ_ne_zero r)
    have h1_lt_inv : 1 < (gmThreshold r ^ (r + 1))⁻¹ :=
      (one_lt_inv₀ (pow_pos hpos_r (r + 1))).mpr hlt_pow
    have hgt : gmSum (r + 1) (gmThreshold (r + 1)) < gmSum (r + 1) (gmThreshold r) := by
      rw [gmSum_gmThreshold (Nat.le_succ_of_le hr), gmSum_succ, gmSum_gmThreshold hr]
      have hterm : 0 < ((gmThreshold r ^ (r + 1))⁻¹ - 1) / ((r + 1 : ℕ) : ℝ) :=
        div_pos (by linarith) (by positivity)
      linarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hgt; exact lt_irrefl _ hgt
    · exact not_lt.mpr (gmSum_strictAntiOn (Nat.le_succ_of_le hr) hpos_r1 hpos_r hlt).le hgt

/-! ### Backward-induction value function and polynomial representation -/

/-- The polynomial `P_r(x) = ∑_{j=1}^r (x^{r-j} - x^r) / j = x^r · gmSum r x`, which coincides
with `gmValue r x` on `[gmThreshold (r - 1), 1]`. -/
private noncomputable def gmPoly (r : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 r, (1 / (j : ℝ)) * (x ^ (r - j) - x ^ r)

private theorem gmPoly_succ (r : ℕ) (x : ℝ) :
    gmPoly (r + 1) x = x * gmPoly r x + (1 - x ^ (r + 1)) / ((r + 1 : ℕ) : ℝ) := by
  unfold gmPoly
  rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) from by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp), Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.Icc 1 r, (1 / (j : ℝ)) * (x ^ (r + 1 - j) - x ^ (r + 1)) =
      ∑ j ∈ Finset.Icc 1 r, x * ((1 / (j : ℝ)) * (x ^ (r - j) - x ^ r)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ r := (Finset.mem_Icc.mp hj).2
    have hexp : r + 1 - j = (r - j) + 1 := by omega
    rw [hexp, pow_succ, pow_succ]
    ring
  rw [hsum, Nat.sub_self, pow_zero]
  ring

private theorem gmPoly_eq_pow_mul_gmSum (r : ℕ) {x : ℝ} (hx : x ≠ 0) :
    gmPoly r x = x ^ r * gmSum r x := by
  unfold gmPoly gmSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ r := (Finset.mem_Icc.mp hj).2
  have hpow : x ^ r = x ^ (r - j) * x ^ j := by rw [← pow_add, Nat.sub_add_cancel hjle]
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

private theorem gmValue_succ_eq_gmPoly_of {r : ℕ}
    (hpoly_r : ∀ m, gmThreshold r ≤ m → m ≤ 1 → gmValue r m = gmPoly r m)
    (hiff_r : ∀ m ∈ Set.Icc (0 : ℝ) 1, gmValue r m ≤ m ^ r ↔ gmThreshold r ≤ m)
    {m : ℝ} (htm : gmThreshold r ≤ m) (hm1 : m ≤ 1) :
    gmValue (r + 1) m = gmPoly (r + 1) m := by
  have hm0 : 0 ≤ m := (gmThreshold_nonneg r).trans htm
  simp only [gmValue]
  rw [hpoly_r m htm hm1, gmPoly_succ]
  congr 1
  have hcongr : ∫ y in m..1, max (y ^ r) (gmValue r y) = ∫ y in m..1, y ^ r := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hm1] at hy
    exact max_eq_left ((hiff_r y ⟨hm0.trans hy.1, hy.2⟩).mpr (htm.trans hy.1))
  rw [hcongr, integral_pow, one_pow]
  push_cast; rfl

private theorem gmValue_props (r : ℕ) :
    ContinuousOn (gmValue r) (Set.Icc 0 1) ∧
    AntitoneOn (gmValue r) (Set.Icc 0 1) ∧
    (∀ m ∈ Set.Icc (0 : ℝ) 1, 0 ≤ gmValue r m) ∧
    gmValue r 1 = 0 ∧
    (∀ m, gmThreshold r ≤ m → m ≤ 1 → gmValue r m = gmPoly r m) ∧
    (∀ m ∈ Set.Icc (0 : ℝ) 1, gmValue r m ≤ m ^ r ↔ gmThreshold r ≤ m) := by
  induction r with
  | zero =>
    refine ⟨continuousOn_const, antitoneOn_const, fun _ _ => le_rfl, rfl, ?_, ?_⟩
    · intro m _ _; simp [gmValue, gmPoly]
    · intro m hm
      simp [gmValue, gmThreshold_zero, hm.1]
  | succ r ih =>
    rcases ih with ⟨hcont_r, hanti_r, hnn_r, hone_r, hpoly_r, hiff_r⟩
    have hmax_cont : ContinuousOn (fun y : ℝ => max (y ^ r) (gmValue r y)) (Set.Icc 0 1) :=
      ContinuousOn.sup (continuousOn_pow r) hcont_r
    have hmax_intOn : IntegrableOn (fun y : ℝ => max (y ^ r) (gmValue r y)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact hmax_cont.integrableOn_Icc
    have hmax_int : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
        IntervalIntegrable (fun y : ℝ => max (y ^ r) (gmValue r y)) volume a b := fun a b ha hb =>
      (hmax_cont.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
    have hcont : ContinuousOn (gmValue (r + 1)) (Set.Icc 0 1) := by
      have hint_cont : ContinuousOn (fun m : ℝ => ∫ y in m..1, max (y ^ r) (gmValue r y))
          (Set.Icc 0 1) := by
        simpa only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
          intervalIntegral.continuousOn_primitive_interval_left hmax_intOn
      exact (continuousOn_id.mul hcont_r).add hint_cont
    have hanti : AntitoneOn (gmValue (r + 1)) (Set.Icc 0 1) := by
      intro m₁ hm₁ m₂ hm₂ hle
      simp only [gmValue]
      have hsplit : ∫ y in m₁..1, max (y ^ r) (gmValue r y) =
          (∫ y in m₁..m₂, max (y ^ r) (gmValue r y)) + ∫ y in m₂..1, max (y ^ r) (gmValue r y) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hmax_int m₁ m₂ hm₁ hm₂) (hmax_int m₂ 1 hm₂ ⟨zero_le_one, le_rfl⟩)).symm
      have hlb : (m₂ - m₁) * gmValue r m₂ ≤ ∫ y in m₁..m₂, max (y ^ r) (gmValue r y) := by
        calc (m₂ - m₁) * gmValue r m₂
            = ∫ _ in m₁..m₂, gmValue r m₂ := by simp
          _ ≤ ∫ y in m₁..m₂, max (y ^ r) (gmValue r y) := by
              refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
                (hmax_int m₁ m₂ hm₁ hm₂) fun y hy => ?_
              have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hm₁.1.trans hy.1, hy.2.trans hm₂.2⟩
              exact (hanti_r hyIcc hm₂ hy.2).trans (le_max_right _ _)
      have hdiff_r : 0 ≤ gmValue r m₁ - gmValue r m₂ := sub_nonneg.mpr (hanti_r hm₁ hm₂ hle)
      have hmul : 0 ≤ m₁ * (gmValue r m₁ - gmValue r m₂) := mul_nonneg hm₁.1 hdiff_r
      linarith
    have hnn : ∀ m ∈ Set.Icc (0 : ℝ) 1, 0 ≤ gmValue (r + 1) m := by
      intro m hm
      simp only [gmValue]
      refine add_nonneg (mul_nonneg hm.1 (hnn_r m hm)) ?_
      refine intervalIntegral.integral_nonneg hm.2 fun y hy => ?_
      exact (hnn_r y ⟨hm.1.trans hy.1, hy.2⟩).trans (le_max_right _ _)
    have hone : gmValue (r + 1) 1 = 0 := by
      simp [gmValue, hone_r]
    have hpoly_from_tr : ∀ m, gmThreshold r ≤ m → m ≤ 1 → gmValue (r + 1) m = gmPoly (r + 1) m :=
      fun _ htm hm1 => gmValue_succ_eq_gmPoly_of hpoly_r hiff_r htm hm1
    have hpoly : ∀ m, gmThreshold (r + 1) ≤ m → m ≤ 1 → gmValue (r + 1) m = gmPoly (r + 1) m :=
      fun m hm hm1 =>
        hpoly_from_tr m ((gmThreshold_strictMono (Nat.lt_succ_self r)).le.trans hm) hm1
    have hiff : ∀ m ∈ Set.Icc (0 : ℝ) 1, gmValue (r + 1) m ≤ m ^ (r + 1) ↔
        gmThreshold (r + 1) ≤ m := by
      intro m hm
      have htr1 := gmThreshold_mem_Ico (Nat.succ_pos r)
      have htr1_pos : 0 < gmThreshold (r + 1) := by linarith [htr1.1]
      constructor
      · intro hle
        by_contra hlt
        push Not at hlt
        have hgt : m ^ (r + 1) < gmValue (r + 1) m := by
          by_cases hmr : gmThreshold r ≤ m
          · by_cases hm0 : m = 0
            · subst hm0
              have hr0 : r = 0 := by
                by_contra hne
                have := (gmThreshold_mem_Ico (Nat.pos_of_ne_zero hne)).1
                linarith
              subst hr0
              simp only [gmValue, zero_mul, zero_add, pow_zero, pow_one,
                intervalIntegral.integral_const, sub_zero, smul_eq_mul]
              norm_num
            · have hmpos : 0 < m := lt_of_le_of_ne hm.1 (Ne.symm hm0)
              rw [hpoly_from_tr m hmr hm.2, gmPoly_eq_pow_mul_gmSum (r + 1) hm0]
              have hsum_gt : 1 < gmSum (r + 1) m := by
                rw [← gmSum_gmThreshold (Nat.succ_pos r)]
                exact gmSum_strictAntiOn (Nat.succ_pos r) hmpos htr1_pos hlt
              have hpow_pos : 0 < m ^ (r + 1) := pow_pos hmpos (r + 1)
              nlinarith
          · push Not at hmr
            have htr_pos : 0 < gmThreshold r := lt_of_le_of_lt hm.1 hmr
            have htr_Icc : gmThreshold r ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨gmThreshold_nonneg r, (gmThreshold_lt_one r).le⟩
            have hsum_gt : 1 < gmSum (r + 1) (gmThreshold r) := by
              rw [← gmSum_gmThreshold (Nat.succ_pos r)]
              exact gmSum_strictAntiOn (Nat.succ_pos r) htr_pos htr1_pos
                (gmThreshold_strictMono (Nat.lt_succ_self r))
            have hV_tr : gmThreshold r ^ (r + 1) < gmValue (r + 1) (gmThreshold r) := by
              rw [hpoly_from_tr (gmThreshold r) le_rfl (gmThreshold_lt_one r).le,
                gmPoly_eq_pow_mul_gmSum (r + 1) htr_pos.ne']
              have hpow_pos : 0 < gmThreshold r ^ (r + 1) := pow_pos htr_pos (r + 1)
              nlinarith
            have hpow_le : m ^ (r + 1) ≤ gmThreshold r ^ (r + 1) :=
              pow_le_pow_left₀ hm.1 hmr.le (r + 1)
            have hV_le : gmValue (r + 1) (gmThreshold r) ≤ gmValue (r + 1) m :=
              hanti hm htr_Icc hmr.le
            linarith
        exact not_lt.mpr hle hgt
      · intro hge
        have hmpos : 0 < m := lt_of_lt_of_le htr1_pos hge
        rw [hpoly m hge hm.2, gmPoly_eq_pow_mul_gmSum (r + 1) hmpos.ne']
        have hsum_le : gmSum (r + 1) m ≤ 1 := by
          rw [← gmSum_gmThreshold (Nat.succ_pos r)]
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact le_rfl
          · exact (gmSum_strictAntiOn (Nat.succ_pos r) htr1_pos hmpos hlt).le
        have hpow_nn : 0 ≤ m ^ (r + 1) := pow_nonneg hm.1 (r + 1)
        nlinarith
    exact ⟨hcont, hanti, hnn, hone, hpoly, hiff⟩

private theorem gmValue_continuousOn (r : ℕ) : ContinuousOn (gmValue r) (Set.Icc 0 1) :=
  (gmValue_props r).1

private theorem gmValue_antitoneOn (r : ℕ) : AntitoneOn (gmValue r) (Set.Icc 0 1) :=
  (gmValue_props r).2.1

theorem gmValue_nonneg (r : ℕ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ gmValue r m :=
  (gmValue_props r).2.2.1 m hm

theorem gmValue_one (r : ℕ) : gmValue r 1 = 0 :=
  (gmValue_props r).2.2.2.1

private theorem gmValue_eq_gmPoly (r : ℕ) {m : ℝ} (htm : gmThreshold r ≤ m) (hm1 : m ≤ 1) :
    gmValue r m = gmPoly r m :=
  (gmValue_props r).2.2.2.2.1 m htm hm1

private theorem gmValue_succ_eq_gmPoly (r : ℕ) {m : ℝ} (htm : gmThreshold r ≤ m) (hm1 : m ≤ 1) :
    gmValue (r + 1) m = gmPoly (r + 1) m :=
  gmValue_succ_eq_gmPoly_of (fun _ => gmValue_eq_gmPoly r) (gmValue_props r).2.2.2.2.2 htm hm1

theorem gmValue_le_pow_iff (r : ℕ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    gmValue r m ≤ m ^ r ↔ gmThreshold r ≤ m :=
  (gmValue_props r).2.2.2.2.2 m hm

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

private theorem measurable_decide_of_measurableSet {α : Type*} [MeasurableSpace α]
    {P : α → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x}) :
    Measurable fun x => decide (P x) := by
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have : (fun x => decide (P x)) ⁻¹' s = Set.univ := by
      ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      cases decide (P x) <;> assumption
    rw [this]; exact MeasurableSet.univ
  · have : (fun x => decide (P x)) ⁻¹' s = {x | P x} := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      by_cases h : P x <;> simp [h, ht, hf]
    rw [this]; exact hP
  · have : (fun x => decide (P x)) ⁻¹' s = {x | P x}ᶜ := by
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
      by_cases h : P x <;> simp [h, ht, hf]
    rw [this]; exact hP.compl
  · have : (fun x => decide (P x)) ⁻¹' s = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      cases decide (P x) <;> assumption
    rw [this]; exact MeasurableSet.empty

private theorem measurableRuleFrom_cons {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    (h : MeasurableRuleFrom stop past (r + 1)) (y : ℝ) :
    MeasurableRuleFrom stop (y :: past) r := by
  intro k
  have hk := h ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  have hmap : Measurable (fun v : Fin (k.val + 1) → ℝ => Fin.cons (α := fun _ => ℝ) y v) := by
    refine measurable_pi_iff.mpr fun i => ?_
    induction i using Fin.cases with
    | zero => exact measurable_const
    | succ j => exact measurable_pi_apply j
  have heq : (fun v : Fin (k.val + 1) → ℝ => stop ((List.ofFn v).reverse ++ (y :: past))) =
      (fun v => stop ((List.ofFn v).reverse ++ past)) ∘
        (fun v : Fin (k.val + 1) → ℝ => Fin.cons (α := fun _ => ℝ) y v) := by
    funext v
    simp [Function.comp_apply, List.ofFn_succ, List.reverse_cons]
  rw [heq]
  exact hk.comp hmap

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

private theorem stopIndex_eq_some_iff {α : Type*} (stop : List α → Bool) :
    ∀ (m : ℕ) (p xs : List α), m < xs.length →
      (stopIndex stop p xs = some m ↔
        (∀ j < m, stop ((xs.take (j + 1)).reverse ++ p) = false) ∧
        stop ((xs.take (m + 1)).reverse ++ p) = true)
  | 0, p, [], h => by simp at h
  | 0, p, a :: tl, _ => by
      simp only [stopIndex, List.take_succ_cons, List.take_zero, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append]
      cases hst : stop (a :: p)
      · simp [Option.map_eq_some_iff]
      · simp
  | m + 1, p, [], h => by simp at h
  | m + 1, p, a :: tl, h => by
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at h
      simp only [stopIndex]
      cases hst : stop (a :: p)
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
          Nat.add_right_cancel_iff, exists_eq_right, stopIndex_eq_some_iff stop m (a :: p) tl h]
        constructor
        · rintro ⟨hall, htrue⟩
          refine ⟨fun j hj => ?_, ?_⟩
          · cases j with
            | zero => simpa using hst
            | succ j =>
              simpa [List.take_succ_cons, List.reverse_cons] using
                hall j (Nat.lt_of_succ_lt_succ hj)
          · simpa [List.take_succ_cons, List.reverse_cons] using htrue
        · rintro ⟨hall, htrue⟩
          refine ⟨fun j hj => ?_, ?_⟩
          · simpa [List.take_succ_cons, List.reverse_cons] using hall (j + 1) (Nat.succ_lt_succ hj)
          · simpa [List.take_succ_cons, List.reverse_cons] using htrue
      · simp only [↓reduceIte, Option.some.injEq, Nat.zero_ne_add_one, false_iff, not_and]
        intro hall
        have h0 := hall 0 (Nat.succ_pos m)
        simp [hst] at h0

private theorem measurable_stop_step {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    (h : MeasurableRuleFrom stop past r) (k : Fin r) :
    Measurable fun x : Fin r → ℝ =>
      stop (((List.ofFn x).take (k.val + 1)).reverse ++ past) := by
  have hk := h k
  have hproj : Measurable (fun (x : Fin r → ℝ) (i : Fin (k.val + 1)) =>
      x ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have heq : (fun x : Fin r → ℝ => stop (((List.ofFn x).take (k.val + 1)).reverse ++ past)) =
      (fun v : Fin (k.val + 1) → ℝ => stop ((List.ofFn v).reverse ++ past)) ∘
        (fun (x : Fin r → ℝ) (i : Fin (k.val + 1)) =>
          x ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩) := by
    funext x
    simp only [Function.comp_apply]
    have htake : (List.ofFn x).take (k.val + 1) =
        List.ofFn fun i : Fin (k.val + 1) => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ := by
      refine List.ext_getElem (by simp [Nat.succ_le_of_lt k.isLt]) fun j hj1 hj2 => ?_
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    rw [htake]
  rw [heq]
  exact hk.comp hproj

private theorem measurableSet_winsFrom {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    (h : MeasurableRuleFrom stop past r) :
    MeasurableSet {x : Fin r → ℝ | WinsFrom stop past x} := by
  have hstop_eq (i : Fin r) (x : Fin r → ℝ) :
      stopIndex stop past (List.ofFn x) = some i.val ↔
        (∀ j : Fin r, j.val < i.val →
          stop (((List.ofFn x).take (j.val + 1)).reverse ++ past) = false) ∧
        stop (((List.ofFn x).take (i.val + 1)).reverse ++ past) = true := by
    rw [stopIndex_eq_some_iff stop i.val past (List.ofFn x) (by simp)]
    constructor
    · rintro ⟨hall, htrue⟩
      exact ⟨fun j hj => hall j.val hj, htrue⟩
    · rintro ⟨hall, htrue⟩
      exact ⟨fun j hj => hall ⟨j, lt_trans hj i.isLt⟩ hj, htrue⟩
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
    rw [hstop_eq i x]
    tauto
  rw [hset]
  refine MeasurableSet.iUnion fun i => ?_
  refine (((MeasurableSet.iInter fun j => ?_).inter ?_).inter
    (MeasurableSet.iInter fun y => ?_)).inter (MeasurableSet.iInter fun j => ?_)
  · exact (measurable_stop_step h j.val) (measurableSet_singleton false)
  · exact (measurable_stop_step h i) (measurableSet_singleton true)
  · exact measurableSet_le measurable_const (measurable_pi_apply i)
  · exact measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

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
  refine measurable_decide_of_measurableSet ?_
  have hset : {v : Fin (k.val + 1) → ℝ |
      (∀ j : Fin k.val, v j.castSucc ≤ v (Fin.last k.val)) ∧
        gmThreshold (n - 1 - k.val) ≤ v (Fin.last k.val)} =
      (⋂ j : Fin k.val, {v | v j.castSucc ≤ v (Fin.last k.val)}) ∩
        {v | gmThreshold (n - 1 - k.val) ≤ v (Fin.last k.val)} := by
    ext v; simp
  rw [hset]
  exact (MeasurableSet.iInter fun j =>
    measurableSet_le (measurable_pi_apply j.castSucc) (measurable_pi_apply (Fin.last k.val))).inter
    (measurableSet_le measurable_const (measurable_pi_apply (Fin.last k.val)))

private theorem iidUniform_all_le (r : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    iidUniform r {x : Fin r → ℝ | ∀ j : Fin r, x j ≤ y} = ENNReal.ofReal (y ^ r) := by
  have hset : {x : Fin r → ℝ | ∀ j : Fin r, x j ≤ y} = Set.univ.pi fun _ : Fin r => Set.Iic y := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic]
  rw [hset, iidUniform, Measure.pi_pi]
  have h1 : unitUniform (Set.Iic y) = ENNReal.ofReal y := by
    rw [unitUniform, Measure.restrict_apply measurableSet_Iic]
    by_cases hy1 : y < 1
    · have heq : Set.Iic y ∩ Set.Ico (0 : ℝ) 1 = Set.Icc 0 y := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ico, Set.mem_Icc]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_le_of_lt h2 hy1⟩
      rw [heq, Real.volume_Icc, sub_zero]
    · have hy_eq : y = 1 := le_antisymm hy.2 (not_lt.mp hy1)
      subst hy_eq
      have heq : Set.Iic (1 : ℝ) ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 1 := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ico]
        exact ⟨fun h => h.2, fun h => ⟨h.2.le, h⟩⟩
      rw [heq, Real.volume_Ico, sub_zero]
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hy.1]

private theorem lintegral_unitUniform_ofReal_eq_intervalIntegral {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1)) (hnn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y) :
    ∫⁻ y, ENNReal.ofReal (f y) ∂unitUniform = ENNReal.ofReal (∫ y in (0 : ℝ)..1, f y) := by
  rw [unitUniform, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hIco : ∫⁻ y in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (f y) =
      ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (f y) :=
    setLIntegral_congr Ico_ae_eq_Ioc
  rw [hIco]
  have hint : IntegrableOn f (Set.Ioc (0 : ℝ) 1) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hnn y ⟨hy.1.le, hy.2⟩
  exact (ofReal_integral_eq_lintegral_ofReal hint hae).symm

private theorem list_max_mem_Icc (past : List ℝ) (hpast : ∀ y ∈ past, y ∈ Set.Icc (0 : ℝ) 1) :
    past.foldl max 0 ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ x : ℝ, 0 ≤ x → ((∀ y ∈ past, y ≤ x) ↔ past.foldl max 0 ≤ x) := by
  have haux : ∀ (l : List ℝ) (a : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → (∀ y ∈ l, y ∈ Set.Icc (0 : ℝ) 1) →
      l.foldl max a ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ x : ℝ, (a ≤ x ∧ ∀ y ∈ l, y ≤ x) ↔ l.foldl max a ≤ x := by
    intro l
    induction l with
    | nil =>
      intro a ha _
      exact ⟨ha, fun x => by simp⟩
    | cons y tl ih =>
      intro a ha hl
      have hy : y ∈ Set.Icc (0 : ℝ) 1 := hl y List.mem_cons_self
      have hmax : max a y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_of_le_left ha.1, max_le ha.2 hy.2⟩
      obtain ⟨hmem, hiff⟩ := ih (max a y) hmax fun z hz => hl z (List.mem_cons_of_mem y hz)
      refine ⟨hmem, fun x => ?_⟩
      simp only [List.foldl_cons, ← hiff x, max_le_iff, List.mem_cons, forall_eq_or_imp]
      tauto
  obtain ⟨hmem, hiff⟩ := haux past 0 ⟨le_rfl, zero_le_one⟩ hpast
  refine ⟨hmem, fun x hx => ?_⟩
  have := hiff x
  tauto

private theorem lintegral_unitUniform_gmStep (r : ℕ) {m : ℝ} (hmIcc : m ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ y, ENNReal.ofReal (if y < m then gmValue r m else max (y ^ r) (gmValue r y))
        ∂unitUniform =
      ENNReal.ofReal (gmValue (r + 1) m) := by
  rw [unitUniform, ← lintegral_add_compl _ (measurableSet_Iio (a := m))]
  have hL : ∫⁻ y in Set.Iio m, ENNReal.ofReal
        (if y < m then gmValue r m else max (y ^ r) (gmValue r y))
        ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) =
      ENNReal.ofReal (m * gmValue r m) := by
    rw [Measure.restrict_restrict measurableSet_Iio]
    have hinter : Set.Iio m ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 m := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩,
        fun ⟨h1, h2⟩ => ⟨h2, h1, lt_of_lt_of_le h2 hmIcc.2⟩⟩
    rw [hinter]
    have hcongr : ∫⁻ y in Set.Ico (0 : ℝ) m,
          ENNReal.ofReal (if y < m then gmValue r m else max (y ^ r) (gmValue r y)) =
        ∫⁻ _ in Set.Ico (0 : ℝ) m, ENNReal.ofReal (gmValue r m) := by
      refine setLIntegral_congr_fun measurableSet_Ico fun y hy => ?_
      simp only [hy.2, ↓reduceIte]
    rw [hcongr, setLIntegral_const, Real.volume_Ico, sub_zero,
      ← ENNReal.ofReal_mul (gmValue_nonneg r hmIcc), mul_comm]
  have hR : ∫⁻ y in (Set.Iio m)ᶜ, ENNReal.ofReal
        (if y < m then gmValue r m else max (y ^ r) (gmValue r y))
        ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) =
      ENNReal.ofReal (∫ y in m..1, max (y ^ r) (gmValue r y)) := by
    rw [Measure.restrict_restrict measurableSet_Iio.compl]
    have hinter : (Set.Iio m)ᶜ ∩ Set.Ico (0 : ℝ) 1 = Set.Ico m 1 := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iio, not_lt, Set.mem_Ico]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hmIcc.1.trans h1, h2⟩⟩
    rw [hinter]
    have hcongr : ∫⁻ y in Set.Ico m 1,
          ENNReal.ofReal (if y < m then gmValue r m else max (y ^ r) (gmValue r y)) =
        ∫⁻ y in Set.Ico m 1, ENNReal.ofReal (max (y ^ r) (gmValue r y)) := by
      refine setLIntegral_congr_fun measurableSet_Ico fun y hy => ?_
      simp only [not_lt.mpr hy.1, ↓reduceIte]
    rw [hcongr, setLIntegral_congr Ico_ae_eq_Ioc, intervalIntegral.integral_of_le hmIcc.2]
    have hmax_cont : ContinuousOn (fun y : ℝ => max (y ^ r) (gmValue r y)) (Set.Icc m 1) :=
      (ContinuousOn.sup (continuousOn_pow r) (gmValue_continuousOn r)).mono fun y hy =>
        ⟨hmIcc.1.trans hy.1, hy.2⟩
    have hint : IntegrableOn (fun y : ℝ => max (y ^ r) (gmValue r y)) (Set.Ioc m 1) :=
      hmax_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc m 1)]
        fun y : ℝ => max (y ^ r) (gmValue r y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact (gmValue_nonneg r ⟨hmIcc.1.trans hy.1.le, hy.2⟩).trans (le_max_right _ _)
    exact (ofReal_integral_eq_lintegral_ofReal hint hae_nn).symm
  rw [hL, hR, ← ENNReal.ofReal_add (mul_nonneg hmIcc.1 (gmValue_nonneg r hmIcc))
    (intervalIntegral.integral_nonneg hmIcc.2 fun y hy =>
      (gmValue_nonneg r ⟨hmIcc.1.trans hy.1, hy.2⟩).trans (le_max_right _ _))]
  rfl

private theorem list_max_cons {past : List ℝ} (hpast : ∀ z ∈ past, z ∈ Set.Icc (0 : ℝ) 1)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (y :: past).foldl max 0 = max (past.foldl max 0) y := by
  have hpast' : ∀ z ∈ y :: past, z ∈ Set.Icc (0 : ℝ) 1 := fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hy
    · exact hpast z hz'
  have h1 := list_max_mem_Icc (y :: past) hpast'
  have h2 := list_max_mem_Icc past hpast
  refine le_antisymm ?_ ?_
  · rw [← h1.2 (max (past.foldl max 0) y) (le_max_of_le_left h2.1.1)]
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact le_max_right _ _
    · exact ((h2.2 _ h2.1.1).mpr le_rfl z hz').trans (le_max_left _ _)
  · refine max_le ?_ ?_
    · rw [← h2.2 _ h1.1.1]
      intro z hz
      exact (h1.2 _ h1.1.1).mpr le_rfl z (List.mem_cons_of_mem y hz)
    · exact (h1.2 _ h1.1.1).mpr le_rfl y List.mem_cons_self

private theorem winsFrom_cons_of_stop_true {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    {y : ℝ} (hst : stop (y :: past) = true) (hy : ∀ z ∈ past, z ≤ y) :
    {tail : Fin r → ℝ | WinsFrom stop past (Fin.cons y tail)} =
      {tail : Fin r → ℝ | ∀ j : Fin r, tail j ≤ y} := by
  ext tail
  simp only [Set.mem_ofPred_eq, WinsFrom]
  have hstop0 : stopIndex stop past (List.ofFn (Fin.cons y tail)) = some 0 := by
    simp only [List.ofFn_succ, Fin.cons_zero, stopIndex, hst, ↓reduceIte]
  constructor
  · rintro ⟨i, hi, _, hall⟩
    rw [hstop0] at hi
    have hi0 : i = 0 := Fin.ext (Option.some.inj hi).symm
    subst hi0
    exact fun j => by simpa using hall j.succ
  · intro hall
    refine ⟨0, hstop0, hy, fun j => ?_⟩
    induction j using Fin.cases with
    | zero => exact le_rfl
    | succ j => simpa using hall j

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
    have hi_ne : i ≠ 0 := fun h0 => by rw [h0] at hki; simp at hki
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi_ne
    have hjk : k = j.val := by
      simp only [Fin.val_succ, Nat.add_right_cancel_iff] at hki
      exact hki
    refine ⟨j, by simpa [hjk] using hk, ?_, fun l => by simpa using htail_le l.succ⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · simpa using htail_le 0
    · simpa using hpast_le z hz'
  · rintro ⟨j, hsj, hpast_le, htail_le⟩
    refine ⟨j.succ, ?_, fun z hz => hpast_le z (List.mem_cons_of_mem y hz), fun l => ?_⟩
    · simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, stopIndex, hst,
        Bool.false_eq_true, ↓reduceIte, hsj, Option.map_some, Fin.val_succ]
    · induction l using Fin.cases with
      | zero => simpa using hpast_le y List.mem_cons_self
      | succ l => simpa using htail_le l

private theorem iidUniform_winsFrom_le (stop : List ℝ → Bool) :
    ∀ (r : ℕ) (past : List ℝ), (∀ y ∈ past, y ∈ Set.Icc (0 : ℝ) 1) →
      MeasurableRuleFrom stop past r →
      iidUniform r {x : Fin r → ℝ | WinsFrom stop past x} ≤
        ENNReal.ofReal (gmValue r (past.foldl max 0))
  | 0, past, _, _ => by
      have hempty : {x : Fin 0 → ℝ | WinsFrom stop past x} = ∅ := by
        ext x; simp [WinsFrom]
      simp [hempty, gmValue]
  | r + 1, past, hpast, hmeas => by
      set m := past.foldl max 0
      obtain ⟨hmIcc, hm_iff⟩ := list_max_mem_Icc past hpast
      have hW_meas : MeasurableSet {x : Fin (r + 1) → ℝ | WinsFrom stop past x} :=
        measurableSet_winsFrom hmeas
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => unitUniform) 0
      have hmap : iidUniform (r + 1) {x | WinsFrom stop past x} =
          (unitUniform.prod (iidUniform r)) (e.symm ⁻¹' {x | WinsFrom stop past x}) := by
        have h1 : (iidUniform (r + 1)) {x | WinsFrom stop past x} =
            (Measure.map e (iidUniform (r + 1))) (e.symm ⁻¹' {x | WinsFrom stop past x}) := by
          rw [e.map_apply]
          congr 1; ext x; simp
        rw [h1, iidUniform, hmp.map_eq]; rfl
      rw [hmap, Measure.prod_apply (e.symm.measurable hW_meas)]
      have hpiece : ∀ y ∈ Set.Ico (0 : ℝ) 1,
          iidUniform r (Prod.mk y ⁻¹' (e.symm ⁻¹' {x | WinsFrom stop past x})) ≤
            ENNReal.ofReal (if y < m then gmValue r m else max (y ^ r) (gmValue r y)) := by
        intro y hy
        have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.le⟩
        have hcons_eq (tail : Fin r → ℝ) :
            e.symm (y, tail) = Fin.cons y tail := by
          ext i
          induction i using Fin.cases with
          | zero => simp [e]
          | succ j => simp [e]
        have hpre : Prod.mk y ⁻¹' (e.symm ⁻¹' {x | WinsFrom stop past x}) =
            {tail : Fin r → ℝ | WinsFrom stop past (Fin.cons y tail)} := by
          ext tail; simp [hcons_eq]
        rw [hpre]
        cases hst : stop (y :: past)
        · rw [winsFrom_cons_of_stop_false hst]
          have hpast' : ∀ z ∈ y :: past, z ∈ Set.Icc (0 : ℝ) 1 := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hyIcc
            · exact hpast z hz'
          have hih := iidUniform_winsFrom_le stop r (y :: past) hpast'
            (measurableRuleFrom_cons hmeas y)
          refine hih.trans ?_
          rw [list_max_cons hpast hyIcc]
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
              have hstop0 : stopIndex stop past (List.ofFn (Fin.cons y tail)) = some 0 := by
                simp only [List.ofFn_succ, Fin.cons_zero, stopIndex, hst, ↓reduceIte]
              rw [hstop0] at hi
              have hi0 : i = 0 := Fin.ext (Option.some.inj hi).symm
              subst hi0
              exact hmy ((hm_iff y hy.1).mp (by simpa using hpast_le))
            simp [hempty]
      have hae : (fun y => iidUniform r (Prod.mk y ⁻¹' (e.symm ⁻¹' {x | WinsFrom stop past x})))
          ≤ᵐ[unitUniform] fun y =>
            ENNReal.ofReal (if y < m then gmValue r m else max (y ^ r) (gmValue r y)) := by
        rw [unitUniform]
        filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
        exact hpiece y hy
      exact (lintegral_mono_ae hae).trans_eq (lintegral_unitUniform_gmStep r hmIcc)

private theorem iidUniform_winsFrom_gmThresholdRule (n : ℕ) :
    ∀ (r : ℕ) (past : List ℝ), past.length + r = n →
      (∀ y ∈ past, y ∈ Set.Icc (0 : ℝ) 1) →
      iidUniform r {x : Fin r → ℝ | WinsFrom (gmThresholdRule n) past x} =
        ENNReal.ofReal (gmValue r (past.foldl max 0))
  | 0, past, _, _ => by
      have hempty : {x : Fin 0 → ℝ | WinsFrom (gmThresholdRule n) past x} = ∅ := by
        ext x; simp [WinsFrom]
      simp [hempty, gmValue]
  | r + 1, past, hlen, hpast => by
      set m := past.foldl max 0
      obtain ⟨hmIcc, hm_iff⟩ := list_max_mem_Icc past hpast
      have hmeas : MeasurableRuleFrom (gmThresholdRule n) past (r + 1) :=
        measurableRuleFrom_of_measurableRule (measurableRule_gmThresholdRule n) past (r + 1) hlen
      have hW_meas : MeasurableSet {x : Fin (r + 1) → ℝ | WinsFrom (gmThresholdRule n) past x} :=
        measurableSet_winsFrom hmeas
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => unitUniform) 0
      have hmap : iidUniform (r + 1) {x | WinsFrom (gmThresholdRule n) past x} =
          (unitUniform.prod (iidUniform r))
            (e.symm ⁻¹' {x | WinsFrom (gmThresholdRule n) past x}) := by
        have h1 : (iidUniform (r + 1)) {x | WinsFrom (gmThresholdRule n) past x} =
            (Measure.map e (iidUniform (r + 1)))
              (e.symm ⁻¹' {x | WinsFrom (gmThresholdRule n) past x}) := by
          rw [e.map_apply]; congr 1; ext x; simp
        rw [h1, iidUniform, hmp.map_eq]; rfl
      rw [hmap, Measure.prod_apply (e.symm.measurable hW_meas)]
      have hpiece : ∀ y ∈ Set.Ico (0 : ℝ) 1,
          iidUniform r (Prod.mk y ⁻¹' (e.symm ⁻¹' {x | WinsFrom (gmThresholdRule n) past x})) =
            ENNReal.ofReal (if y < m then gmValue r m else max (y ^ r) (gmValue r y)) := by
        intro y hy
        have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.le⟩
        have hcons_eq (tail : Fin r → ℝ) : e.symm (y, tail) = Fin.cons y tail := by
          ext i
          induction i using Fin.cases with
          | zero => simp [e]
          | succ j => simp [e]
        have hpre : Prod.mk y ⁻¹' (e.symm ⁻¹' {x | WinsFrom (gmThresholdRule n) past x}) =
            {tail : Fin r → ℝ | WinsFrom (gmThresholdRule n) past (Fin.cons y tail)} := by
          ext tail; simp [hcons_eq]
        rw [hpre]
        have hsub_idx : n - 1 - past.length = r := by omega
        have hrule_iff : gmThresholdRule n (y :: past) = true ↔
            m ≤ y ∧ gmThreshold r ≤ y := by
          simp only [gmThresholdRule, decide_eq_true_eq, show past.length < n by omega, true_and,
            hsub_idx, hm_iff y hy.1]
          rfl
        have hpast' : ∀ z ∈ y :: past, z ∈ Set.Icc (0 : ℝ) 1 := fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hyIcc
          · exact hpast z hz'
        by_cases hstop : m ≤ y ∧ gmThreshold r ≤ y
        · have hst : gmThresholdRule n (y :: past) = true := hrule_iff.mpr hstop
          rw [winsFrom_cons_of_stop_true hst ((hm_iff y hy.1).mpr hstop.1),
            iidUniform_all_le r hyIcc,
            max_eq_left ((gmValue_le_pow_iff r hyIcc).mpr hstop.2)]
          simp only [not_lt.mpr hstop.1, ↓reduceIte]
        · have hst : gmThresholdRule n (y :: past) = false :=
            Bool.eq_false_iff.mpr fun ht => hstop (hrule_iff.mp ht)
          rw [winsFrom_cons_of_stop_false hst, iidUniform_winsFrom_gmThresholdRule n r (y :: past)
            (by simp; omega) hpast', list_max_cons hpast hyIcc,
            show past.foldl max 0 = m from rfl]
          by_cases hlt : y < m
          · simp only [hlt, ↓reduceIte, max_eq_left hlt.le]
          · have hmy : m ≤ y := not_lt.mp hlt
            have hlt_tr : ¬ gmThreshold r ≤ y := fun htr => hstop ⟨hmy, htr⟩
            have hge_pow : y ^ r ≤ gmValue r y :=
              le_of_not_ge fun hle => hlt_tr ((gmValue_le_pow_iff r hyIcc).mp hle)
            simp only [hlt, ↓reduceIte, max_eq_right hmy, max_eq_right hge_pow]
      have hae : (fun y => iidUniform r
            (Prod.mk y ⁻¹' (e.symm ⁻¹' {x | WinsFrom (gmThresholdRule n) past x})))
          =ᵐ[unitUniform] fun y =>
            ENNReal.ofReal (if y < m then gmValue r m else max (y ^ r) (gmValue r y)) := by
        rw [unitUniform]
        filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
        exact hpiece y hy
      rw [lintegral_congr_ae hae]
      exact lintegral_unitUniform_gmStep r hmIcc

/-- Every measurable stopping rule wins with probability at most `gmValue n 0`. -/
theorem winProb_le_gmValue {stop : List ℝ → Bool} {n : ℕ} (hmeas : MeasurableRule stop n) :
    winProb stop n ≤ gmValue n 0 := by
  unfold winProb
  have hle := iidUniform_winsFrom_le stop n [] (by simp) (measurableRuleFrom_nil hmeas)
  have hset : {x : Fin n → ℝ | Wins stop x} = {x : Fin n → ℝ | WinsFrom stop [] x} := by
    ext x; exact (winsFrom_nil_iff stop x).symm
  rw [hset]
  have hnn : 0 ≤ gmValue n 0 := gmValue_nonneg n ⟨le_rfl, zero_le_one⟩
  calc (iidUniform n {x | WinsFrom stop [] x}).toReal
      ≤ (ENNReal.ofReal (gmValue n 0)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (by simpa using hle)
    _ = gmValue n 0 := ENNReal.toReal_ofReal hnn

/-- **Exact win probability of the Gilbert–Mosteller threshold rule.** -/
theorem winProb_gmThresholdRule (n : ℕ) : winProb (gmThresholdRule n) n = gmValue n 0 := by
  unfold winProb
  have heq := iidUniform_winsFrom_gmThresholdRule n n [] (by simp) (by simp)
  have hset : {x : Fin n → ℝ | Wins (gmThresholdRule n) x} =
      {x : Fin n → ℝ | WinsFrom (gmThresholdRule n) [] x} := by
    ext x; exact (winsFrom_nil_iff _ x).symm
  rw [hset]
  simpa [ENNReal.toReal_ofReal (gmValue_nonneg n ⟨le_rfl, zero_le_one⟩)] using
    congrArg ENNReal.toReal heq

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
    HasDerivAt (gmPoly k) (gmPolyDeriv k x) x := by
  unfold gmPoly gmPolyDeriv
  refine HasDerivAt.fun_sum fun j _ => ?_
  exact ((hasDerivAt_pow (k - j) x).sub (hasDerivAt_pow k x)).const_mul (1 / (j : ℝ))

private noncomputable def gmAnti (n k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k,
    (1 / (j : ℝ)) *
      (((k - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) * x ^ (n - j) - (k : ℝ) / (n : ℝ) * x ^ n)

private theorem hasDerivAt_gmAnti {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : ℝ) :
    HasDerivAt (gmAnti n k) (x ^ (n - k) * gmPolyDeriv k x) x := by
  unfold gmAnti gmPolyDeriv
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hkn)
  have h1 : HasDerivAt (fun y : ℝ => ((k - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) * y ^ (n - j))
      (x ^ (n - k) * (((k - j : ℕ) : ℝ) * x ^ (k - j - 1))) x := by
    have hd := (hasDerivAt_pow (n - j) x).const_mul (((k - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ))
    refine hd.congr_deriv ?_
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp
    · have hnj : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - j by omega)
      have hexp : n - j - 1 = (n - k) + (k - j - 1) := by omega
      rw [hexp, pow_add]
      field_simp [hnj.ne']
  have h2 : HasDerivAt (fun y : ℝ => (k : ℝ) / (n : ℝ) * y ^ n)
      (x ^ (n - k) * ((k : ℝ) * x ^ (k - 1))) x := by
    have hd := (hasDerivAt_pow n x).const_mul ((k : ℝ) / (n : ℝ))
    refine hd.congr_deriv ?_
    have hexp : n - 1 = (n - k) + (k - 1) := by omega
    rw [hexp, pow_add]
    field_simp [hn_pos.ne']
  have hsub := (h1.sub h2).const_mul (1 / (j : ℝ))
  refine hsub.congr_deriv ?_
  ring

private theorem hasDerivAt_gmValue_on_piece :
    ∀ (r k : ℕ), 1 ≤ k → k ≤ r →
      ∀ x ∈ Set.Ioo (gmThreshold (k - 1)) (if k < r then gmThreshold k else 1),
        HasDerivAt (gmValue r) (x ^ (r - k) * gmPolyDeriv k x) x
  | 0, _, hk1, hkr, _, _ => by omega
  | r + 1, k, hk1, hkr, x, hx => by
      rcases eq_or_lt_of_le hkr with rfl | hlt
      · simp only [lt_self_iff_false, ↓reduceIte, Nat.add_sub_cancel] at hx
        have hopen : Set.Ioo (gmThreshold r) 1 ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
        have heq : gmValue (r + 1) =ᶠ[𝓝 x] gmPoly (r + 1) := by
          filter_upwards [hopen] with y hy
          exact gmValue_succ_eq_gmPoly r hy.1.le hy.2.le
        have hd := (hasDerivAt_gmPoly (r + 1) x).congr_of_eventuallyEq heq
        simpa using hd
      · have hkr' : k ≤ r := Nat.le_of_lt_succ hlt
        simp only [hlt, ↓reduceIte] at hx
        have hx_lt_tr : x < gmThreshold r := by
          rcases eq_or_lt_of_le hkr' with rfl | hkr_lt
          · exact hx.2
          · exact lt_trans hx.2 (gmThreshold_strictMono hkr_lt)
        have hx_pos : 0 < x := lt_of_le_of_lt (gmThreshold_nonneg (k - 1)) hx.1
        have hx_lt1 : x < 1 := lt_trans hx_lt_tr (gmThreshold_lt_one r)
        have hx_in_prev : x ∈ Set.Ioo (gmThreshold (k - 1)) (if k < r then gmThreshold k else 1) :=
          ⟨hx.1, by split_ifs <;> [exact hx.2; exact hx_lt1]⟩
        have hih := hasDerivAt_gmValue_on_piece r k hk1 hkr' x hx_in_prev
        have hmax_cont : ContinuousOn (fun y : ℝ => max (y ^ r) (gmValue r y)) (Set.Icc 0 1) :=
          ContinuousOn.sup (continuousOn_pow r) (gmValue_continuousOn r)
        have hint : IntervalIntegrable (fun y : ℝ => max (y ^ r) (gmValue r y)) volume x 1 :=
          (hmax_cont.mono (Set.uIcc_subset_Icc ⟨hx_pos.le, hx_lt1.le⟩
            ⟨zero_le_one, le_rfl⟩)).intervalIntegrable
        have hcont_at : ContinuousAt (fun y : ℝ => max (y ^ r) (gmValue r y)) x :=
          hmax_cont.continuousAt (Icc_mem_nhds hx_pos hx_lt1)
        have hmeas_at : StronglyMeasurableAtFilter
            (fun y : ℝ => max (y ^ r) (gmValue r y)) (𝓝 x) :=
          (hmax_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x
            ⟨hx_pos, hx_lt1⟩
        have hd_int : HasDerivAt (fun u : ℝ => ∫ y in u..1, max (y ^ r) (gmValue r y))
            (-max (x ^ r) (gmValue r x)) x :=
          intervalIntegral.integral_hasDerivAt_left hint hmeas_at hcont_at
        have hd_prod : HasDerivAt (fun u : ℝ => u * gmValue r u)
            (1 * gmValue r x + x * (x ^ (r - k) * gmPolyDeriv k x)) x :=
          (hasDerivAt_id x).mul hih
        have hmax_eq : max (x ^ r) (gmValue r x) = gmValue r x := by
          have hge : x ^ r ≤ gmValue r x :=
            le_of_not_ge fun hle => not_le.mpr hx_lt_tr
              ((gmValue_le_pow_iff r ⟨hx_pos.le, hx_lt1.le⟩).mp hle)
          exact max_eq_right hge
        have hd_sum := hd_prod.add hd_int
        refine hd_sum.congr_deriv ?_
        rw [hmax_eq]
        have hexp : r + 1 - k = (r - k) + 1 := by omega
        rw [hexp, pow_succ]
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
  have hn0_lt : 0 < n := hn
  have ha0 : a 0 = 0 := by simp [a, hn0_lt, gmThreshold_zero]
  have han : a n = 1 := by simp [a]
  have ha_le (k : ℕ) (hk : k < n) : a k ≤ a (k + 1) := by
    simp only [a, hk, ↓reduceIte]
    split_ifs with h1
    · exact (gmThreshold_strictMono (Nat.lt_succ_self k)).le
    · exact (gmThreshold_lt_one k).le
  have ha_Icc (k : ℕ) : a k ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [a]
    split_ifs
    · exact ⟨gmThreshold_nonneg k, (gmThreshold_lt_one k).le⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hpiece (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      gmValue n (a k) - gmValue n (a (k - 1)) = gmAnti n k (a k) - gmAnti n k (a (k - 1)) := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hkm1 : k - 1 < n := by omega
    have hle : a (k - 1) ≤ a k := by
      simpa only [Nat.sub_add_cancel hk1] using ha_le (k - 1) hkm1
    have ha_prev : a (k - 1) = gmThreshold (k - 1) := by simp [a, hkm1]
    have ha_cur : a k = if k < n then gmThreshold k else 1 := rfl
    have hcontV : ContinuousOn (gmValue n) (Set.Icc (a (k - 1)) (a k)) :=
      (gmValue_continuousOn n).mono fun x hx =>
        ⟨(ha_Icc (k - 1)).1.trans hx.1, hx.2.trans (ha_Icc k).2⟩
    have hcontA : ContinuousOn (gmAnti n k) (Set.Icc (a (k - 1)) (a k)) :=
      fun x _ => (hasDerivAt_gmAnti hk1 hkn x).continuousAt.continuousWithinAt
    have hderiv_cont : Continuous fun x : ℝ => x ^ (n - k) * gmPolyDeriv k x := by
      unfold gmPolyDeriv
      exact (continuous_pow _).mul (continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_const.mul (continuous_pow _)).sub
          (continuous_const.mul (continuous_pow _))))
    have hint : IntervalIntegrable (fun x : ℝ => x ^ (n - k) * gmPolyDeriv k x)
        volume (a (k - 1)) (a k) := hderiv_cont.intervalIntegrable _ _
    have hV := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcontV
      (fun x hx => hasDerivAt_gmValue_on_piece n k hk1 hkn x (by rwa [← ha_prev, ← ha_cur])) hint
    have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcontA
      (fun x _ => hasDerivAt_gmAnti hk1 hkn x) hint
    linarith
  have htel : gmValue n 0 = -∑ k ∈ Finset.Icc 1 n, (gmAnti n k (a k) - gmAnti n k (a (k - 1))) := by
    have hsum : ∑ k ∈ Finset.Icc 1 n, (gmValue n (a k) - gmValue n (a (k - 1))) =
        gmValue n (a n) - gmValue n (a 0) := by
      rw [show Finset.Icc 1 n = (Finset.range n).image (· + 1) from by
        ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
        · intro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega]
      rw [Finset.sum_image (by intro x _ y _ h; dsimp at h; omega)]
      simpa using Finset.sum_range_sub (fun j => gmValue n (a j)) n
    have hsum_eq : ∑ k ∈ Finset.Icc 1 n, (gmValue n (a k) - gmValue n (a (k - 1))) =
        ∑ k ∈ Finset.Icc 1 n, (gmAnti n k (a k) - gmAnti n k (a (k - 1))) :=
      Finset.sum_congr rfl hpiece
    rw [ha0, han, gmValue_one] at hsum
    linarith
  have hrearrange :
      -∑ k ∈ Finset.Icc 1 n, (gmAnti n k (a k) - gmAnti n k (a (k - 1))) =
        gmAnti n 1 (a 0) - gmAnti n n (a n) +
          ∑ k ∈ Finset.Icc 1 (n - 1), (gmAnti n (k + 1) (a k) - gmAnti n k (a k)) := by
    have hsplit_left : ∑ k ∈ Finset.Icc 1 n, gmAnti n k (a k) =
        gmAnti n n (a n) + ∑ k ∈ Finset.Icc 1 (n - 1), gmAnti n k (a k) := by
      rw [show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) from by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp; omega)]
    have hsplit_right : ∑ k ∈ Finset.Icc 1 n, gmAnti n k (a (k - 1)) =
        gmAnti n 1 (a 0) + ∑ k ∈ Finset.Icc 1 (n - 1), gmAnti n (k + 1) (a k) := by
      rw [show Finset.Icc 1 n = insert 1 ((Finset.Icc 1 (n - 1)).image (· + 1)) from by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]; constructor
        · intro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · left; rfl
          · right; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨m, ⟨h1, h2⟩, rfl⟩) <;> omega]
      rw [Finset.sum_insert (by simp), Finset.sum_image (by intro x _ y _ h; dsimp at h; omega)]
      simp
    rw [Finset.sum_sub_distrib, hsplit_left, hsplit_right, Finset.sum_sub_distrib]
    ring
  have hF0 : gmAnti n 1 (a 0) = 0 := by
    rw [ha0]; unfold gmAnti
    have hn0 : n ≠ 0 := by omega
    simp [zero_pow hn0]
  have hFn : -gmAnti n n (a n) = 1 / (n : ℝ) := by
    rw [han]; unfold gmAnti
    rw [show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp; omega)]
    have hrest : ∑ j ∈ Finset.Icc 1 (n - 1),
        (1 / (j : ℝ)) * (((n - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) * (1 : ℝ) ^ (n - j) -
          (n : ℝ) / (n : ℝ) * (1 : ℝ) ^ n) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ n - 1 := (Finset.mem_Icc.mp hj).2
      have hnj : ((n - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - j ≠ 0 by omega)
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp [div_self hnj, div_self hn_ne]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [hrest, add_zero]
    simp [div_self hn_ne]
  have hjump (k : ℕ) (hk : k ∈ Finset.Icc 1 (n - 1)) :
      gmAnti n (k + 1) (a k) - gmAnti n k (a k) =
        (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    have hkn_lt : k < n := by omega
    have hak : a k = gmThreshold k := by simp [a, hkn_lt]
    rw [hak]
    set t := gmThreshold k
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (gmThreshold_mem_Ico hk1).1
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    unfold gmAnti
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), add_sub_assoc, ← Finset.sum_sub_distrib]
    have hlast : (1 / ((k + 1 : ℕ) : ℝ)) *
        (((k + 1 - (k + 1) : ℕ) : ℝ) / ((n - (k + 1) : ℕ) : ℝ) * t ^ (n - (k + 1)) -
          ((k + 1 : ℕ) : ℝ) / (n : ℝ) * t ^ n) = -t ^ n / (n : ℝ) := by
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, zero_sub]
      field_simp [hk1_ne, hn_ne]
    have hdiff_sum :
        ∑ j ∈ Finset.Icc 1 k,
          ((1 / (j : ℝ)) * (((k + 1 - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) * t ^ (n - j) -
              ((k + 1 : ℕ) : ℝ) / (n : ℝ) * t ^ n) -
            (1 / (j : ℝ)) * (((k - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) * t ^ (n - j) -
              (k : ℝ) / (n : ℝ) * t ^ n)) =
        ∑ j ∈ Finset.Icc 1 k,
          (t ^ (n - j) / ((j : ℝ) * ((n - j : ℕ) : ℝ)) - t ^ n / ((j : ℝ) * (n : ℝ))) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      have hsub_cast : ((k + 1 - j : ℕ) : ℝ) = ((k - j : ℕ) : ℝ) + 1 := by
        rw [show k + 1 - j = (k - j) + 1 by omega]; push_cast; ring
      rw [hsub_cast]; push_cast; ring
    rw [hlast, hdiff_sum, Finset.sum_sub_distrib]
    -- Use gmSum k t = 1: t^n / n * (1 + ∑ 1/j) = ∑ t^(n-j) / (j * n)
    have htk_eq : t ^ n / (n : ℝ) + ∑ j ∈ Finset.Icc 1 k, t ^ n / ((j : ℝ) * (n : ℝ)) =
        ∑ j ∈ Finset.Icc 1 k, t ^ (n - j) / ((j : ℝ) * (n : ℝ)) := by
      have hs := gmSum_gmThreshold hk1
      have hmul : (t ^ n / (n : ℝ)) * gmSum k t = t ^ n / (n : ℝ) := by rw [hs, mul_one]
      have hre : (t ^ n / (n : ℝ)) * gmSum k t =
          ∑ j ∈ Finset.Icc 1 k,
            (t ^ (n - j) / ((j : ℝ) * (n : ℝ)) - t ^ n / ((j : ℝ) * (n : ℝ))) := by
        unfold gmSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        have hpow : t ^ n = t ^ (n - j) * t ^ j := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hj_ne : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by
          have := (Finset.mem_Icc.mp hj).1; omega)
        have ht_pow : t ^ j ≠ 0 := pow_ne_zero j ht_pos.ne'
        calc (t ^ n / (n : ℝ)) * (((t ^ j)⁻¹ - 1) / (j : ℝ))
            = (t ^ n * (t ^ j)⁻¹ - t ^ n) / ((j : ℝ) * (n : ℝ)) := by ring
          _ = (t ^ (n - j) - t ^ n) / ((j : ℝ) * (n : ℝ)) := by
              have hcancel : t ^ n * (t ^ j)⁻¹ = t ^ (n - j) := by
                rw [hpow, mul_assoc, mul_inv_cancel₀ ht_pow, mul_one]
              rw [hcancel]
          _ = t ^ (n - j) / ((j : ℝ) * (n : ℝ)) - t ^ n / ((j : ℝ) * (n : ℝ)) := by ring
      rw [hre, Finset.sum_sub_distrib] at hmul
      linarith
    have hcomb :
        -t ^ n / (n : ℝ) +
          ((∑ j ∈ Finset.Icc 1 k, t ^ (n - j) / ((j : ℝ) * ((n - j : ℕ) : ℝ))) -
            ∑ j ∈ Finset.Icc 1 k, t ^ n / ((j : ℝ) * (n : ℝ))) =
        ∑ j ∈ Finset.Icc 1 k,
          (t ^ (n - j) / ((j : ℝ) * ((n - j : ℕ) : ℝ)) - t ^ (n - j) / ((j : ℝ) * (n : ℝ))) := by
      rw [Finset.sum_sub_distrib, ← htk_eq]; ring
    rw [hcomb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hj_ne : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    have hnj_ne : ((n - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - j ≠ 0 by omega)
    have hnj_cast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hnj_cast] at hnj_ne ⊢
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

/-! ### Monotonicity via minimum-deletion coupling -/

private theorem volume_restrict_Ico_eq_map {m : ℝ} (hm : m < 1) :
    volume.restrict (Set.Ico m 1) =
      ENNReal.ofReal (1 - m) • Measure.map (fun t : ℝ => m + (1 - m) * t) unitUniform := by
  have hpos : 0 < 1 - m := by linarith
  have haff : Measurable (fun t : ℝ => m + (1 - m) * t) := by fun_prop
  ext s hs
  rw [Measure.restrict_apply hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply haff hs, unitUniform, Measure.restrict_apply (haff hs)]
  have hpre : ((fun t : ℝ => m + (1 - m) * t) ⁻¹' s) ∩ Set.Ico 0 1 =
      ((1 - m) * ·) ⁻¹' ((m + ·) ⁻¹' (s ∩ Set.Ico m 1)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨ht, h0, h1⟩
      exact ⟨ht, by nlinarith, by nlinarith⟩
    · rintro ⟨ht, h0, h1⟩
      exact ⟨ht, by nlinarith, by nlinarith⟩
  rw [hpre, Real.volume_preimage_mul_left hpos.ne', measure_preimage_add,
    abs_of_pos (inv_pos.mpr hpos), ENNReal.ofReal_inv_of_pos hpos, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]

private theorem pi_restrict_Ico_eq_map (n : ℕ) {m : ℝ} (hm : m < 1) (S : Set (Fin n → ℝ))
    (hS : MeasurableSet S) :
    Measure.pi (fun _ : Fin n => volume.restrict (Set.Ico m 1)) S =
      ENNReal.ofReal (1 - m) ^ n *
        iidUniform n ((fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹' S) := by
  have haff1 : Measurable (fun t : ℝ => m + (1 - m) * t) := by fun_prop
  have hmeas_aff : Measurable (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) :=
    measurable_pi_iff.mpr fun j => haff1.comp (measurable_pi_apply j)
  have hpi : Measure.pi (fun _ : Fin n => volume.restrict (Set.Ico m 1)) =
      ENNReal.ofReal (1 - m) ^ n •
        Measure.map (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) (iidUniform n) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply hmeas_aff (MeasurableSet.univ_pi hs)]
    have hpre : (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun j : Fin n => (fun t : ℝ => m + (1 - m) * t) ⁻¹' (s j) := by
      ext y; simp
    rw [hpre, iidUniform, Measure.pi_pi]
    have h1 (j : Fin n) : volume.restrict (Set.Ico m 1) (s j) =
        ENNReal.ofReal (1 - m) * unitUniform ((fun t : ℝ => m + (1 - m) * t) ⁻¹' (s j)) := by
      rw [volume_restrict_Ico_eq_map hm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.map_apply haff1 (hs j)]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpi, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.map_apply hmeas_aff hS]

/-- Deterministic `n`-item rule obtained by injecting a fixed value `m` at position `k : Fin (n+1)`
and rescaling all observed values via `u ↦ m + (1 - m) * u`. -/
private def injectRule {n : ℕ} (stop : List ℝ → Bool) (k : Fin (n + 1)) (m : ℝ) : List ℝ → Bool :=
  fun h =>
    let h' := h.map fun u => m + (1 - m) * u
    if h.length ≤ k.val then
      stop h'
    else
      let d := h.length - k.val
      !(stop (m :: h'.drop d)) && stop (h'.take d ++ m :: h'.drop d)

private theorem measurableRule_injectRule {n : ℕ} {stop : List ℝ → Bool}
    (hmeas : MeasurableRule stop (n + 1)) (k : Fin (n + 1)) (m : ℝ) :
    MeasurableRule (injectRule stop k m) n := by
  intro j
  have haff1 : Measurable (fun t : ℝ => m + (1 - m) * t) := by fun_prop
  by_cases hjk : j.val + 1 ≤ k.val
  · have hrew : (fun v : Fin (j.val + 1) → ℝ => injectRule stop k m (List.ofFn v).reverse) =
        (fun u : Fin (j.val + 1) → ℝ => stop (List.ofFn u).reverse) ∘
          (fun v i => m + (1 - m) * v i) := by
      funext v
      simp only [injectRule, Function.comp_apply, List.length_reverse, List.length_ofFn, hjk,
        ↓reduceIte, List.map_reverse, List.map_ofFn]
      rfl
    rw [hrew]
    exact (hmeas ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).comp
      (measurable_pi_iff.mpr fun i => haff1.comp (measurable_pi_apply i))
  · push Not at hjk
    have hk_le_j : k.val ≤ j.val := Nat.le_of_lt_succ hjk
    have hmap1 : Measurable (fun (v : Fin (j.val + 1) → ℝ) (i : Fin (k.val + 1)) =>
        if h : i.val < k.val then m + (1 - m) * v ⟨i.val, by omega⟩ else m) :=
      measurable_pi_iff.mpr fun i => by
        split_ifs
        · exact haff1.comp (measurable_pi_apply _)
        · exact measurable_const
    have hmap2 : Measurable (fun (v : Fin (j.val + 1) → ℝ) (i : Fin (j.val + 2)) =>
        if h1 : i.val < k.val then m + (1 - m) * v ⟨i.val, by omega⟩
        else if h2 : i.val = k.val then m
        else m + (1 - m) * v ⟨i.val - 1, by omega⟩) :=
      measurable_pi_iff.mpr fun i => by
        split_ifs
        · exact haff1.comp (measurable_pi_apply _)
        · exact measurable_const
        · exact haff1.comp (measurable_pi_apply _)
    have hf1 : Measurable fun v : Fin (j.val + 1) → ℝ =>
        stop (m :: ((List.ofFn v).reverse.map fun u => m + (1 - m) * u).drop
          (j.val + 1 - k.val)) := by
      have heq : (fun v : Fin (j.val + 1) → ℝ =>
            stop (m :: ((List.ofFn v).reverse.map fun u => m + (1 - m) * u).drop
              (j.val + 1 - k.val))) =
          (fun u : Fin (k.val + 1) → ℝ => stop (List.ofFn u).reverse) ∘
            (fun (v : Fin (j.val + 1) → ℝ) (i : Fin (k.val + 1)) =>
              if h : i.val < k.val then m + (1 - m) * v ⟨i.val, by omega⟩ else m) := by
        funext v
        simp only [Function.comp_apply]
        congr 1
        refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
        simp only [List.length_cons, List.length_drop, List.length_map, List.length_reverse,
          List.length_ofFn] at h1
        simp only [List.length_reverse, List.length_ofFn] at h2
        rw [List.getElem_reverse]
        simp only [List.getElem_ofFn, List.length_ofFn]
        cases idx with
        | zero => simp
        | succ idx =>
          have hlt : k.val - 1 - idx < k.val := by omega
          have hsub : k.val + 1 - 1 - (idx + 1) = k.val - 1 - idx := by omega
          simp only [hsub, hlt, ↓reduceDIte, List.getElem_cons_succ, List.getElem_drop,
            List.getElem_map, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
          refine congrArg (fun a => m + (1 - m) * v a) (Fin.ext ?_)
          dsimp only; omega
      rw [heq]
      exact (hmeas k).comp hmap1
    have hf2 : Measurable fun v : Fin (j.val + 1) → ℝ =>
        stop ((((List.ofFn v).reverse.map fun u => m + (1 - m) * u).take (j.val + 1 - k.val)) ++
          m :: (((List.ofFn v).reverse.map fun u => m + (1 - m) * u).drop
            (j.val + 1 - k.val))) := by
      have heq : (fun v : Fin (j.val + 1) → ℝ =>
            stop ((((List.ofFn v).reverse.map fun u => m + (1 - m) * u).take (j.val + 1 - k.val)) ++
              m :: (((List.ofFn v).reverse.map fun u => m + (1 - m) * u).drop
                (j.val + 1 - k.val)))) =
          (fun u : Fin (j.val + 2) → ℝ => stop (List.ofFn u).reverse) ∘
            (fun (v : Fin (j.val + 1) → ℝ) (i : Fin (j.val + 2)) =>
              if h1 : i.val < k.val then m + (1 - m) * v ⟨i.val, by omega⟩
              else if h2 : i.val = k.val then m
              else m + (1 - m) * v ⟨i.val - 1, by omega⟩) := by
        funext v
        simp only [Function.comp_apply]
        congr 1
        refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
        simp only [List.length_reverse, List.length_ofFn] at h2
        rw [List.getElem_reverse]
        simp only [List.getElem_ofFn, List.length_ofFn]
        by_cases hlt : idx < j.val + 1 - k.val
        · have hgt : ¬ (j.val + 2 - 1 - idx < k.val) := by omega
          have hne : j.val + 2 - 1 - idx ≠ k.val := by omega
          simp only [hgt, hne, ↓reduceDIte]
          rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_map,
            List.getElem_reverse, List.getElem_ofFn]
          refine congrArg (fun a => m + (1 - m) * v a) (Fin.ext ?_)
          simp only [List.length_ofFn]; omega
        · rw [List.getElem_append_right (by simp; omega)]
          have hlen_t : (List.take (j.val + 1 - k.val)
              (List.map (fun u => m + (1 - m) * u) (List.ofFn v).reverse)).length =
              j.val + 1 - k.val := by
            simp only [List.length_take, List.length_map, List.length_reverse, List.length_ofFn,
              min_eq_left (Nat.sub_le _ _)]
          by_cases heq_idx : idx = j.val + 1 - k.val
          · have heq' : j.val + 2 - 1 - idx = k.val := by omega
            simp only [heq', lt_irrefl, ↓reduceDIte]
            simp only [hlen_t, heq_idx, Nat.sub_self, List.getElem_cons_zero]
          · have hlt' : j.val + 2 - 1 - idx < k.val := by omega
            have hidx : idx - (List.take (j.val + 1 - k.val)
                (List.map (fun u => m + (1 - m) * u) (List.ofFn v).reverse)).length =
                (idx - (j.val + 1 - k.val) - 1) + 1 := by omega
            simp only [hlt', ↓reduceDIte, hidx, List.getElem_cons_succ, List.getElem_drop,
              List.getElem_map, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
            refine congrArg (fun a => m + (1 - m) * v a) (Fin.ext ?_)
            dsimp only; omega
      rw [heq]
      exact (hmeas ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).comp hmap2
    have hrew : (fun v : Fin (j.val + 1) → ℝ => injectRule stop k m (List.ofFn v).reverse) =
        (fun p : Bool × Bool => !p.1 && p.2) ∘ fun v =>
          (stop (m :: ((List.ofFn v).reverse.map fun u => m + (1 - m) * u).drop
              (j.val + 1 - k.val)),
           stop ((((List.ofFn v).reverse.map fun u => m + (1 - m) * u).take (j.val + 1 - k.val)) ++
            m :: (((List.ofFn v).reverse.map fun u => m + (1 - m) * u).drop
              (j.val + 1 - k.val)))) := by
      funext v
      simp only [Function.comp_apply, injectRule, List.length_reverse, List.length_ofFn,
        not_le.mpr hjk, ↓reduceIte]
    rw [hrew]
    exact (Measurable.of_discrete (f := fun p : Bool × Bool => !p.1 && p.2)).comp (hf1.prodMk hf2)

private theorem wins_injectRule_of_wins {n : ℕ} (hn : 1 ≤ n) (stop : List ℝ → Bool)
    (k : Fin (n + 1)) {m : ℝ} (hm : m < 1) {y : Fin n → ℝ} (hy_pos : ∀ j : Fin n, 0 < y j)
    (hw : Wins stop (Fin.insertNth k m fun j => m + (1 - m) * y j)) :
    Wins (injectRule stop k m) y := by
  set z : Fin n → ℝ := fun j => m + (1 - m) * y j
  set x : Fin (n + 1) → ℝ := Fin.insertNth k m z
  have hz_gt (j : Fin n) : m < z j := by
    have : 0 < (1 - m) * y j := mul_pos (by linarith) (hy_pos j)
    linarith
  obtain ⟨p, hstop_p, hmax_p⟩ := hw
  have hp_ne : p ≠ k := by
    intro hpk
    rw [hpk] at hmax_p
    have hj0 : Fin n := ⟨0, hn⟩
    have hle := hmax_p (k.succAbove hj0)
    simp only [x, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hle
    exact not_lt.mpr hle (hz_gt hj0)
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp_ne
  have hsi := (stopIndex_eq_some_iff stop (k.succAbove i).val [] (List.ofFn x)
    (by simp [(k.succAbove i).isLt])).mp hstop_p
  simp only [List.append_nil] at hsi
  have hhist_lt (j : ℕ) (hjk : j < k.val) (hjn : j < n) :
      (((List.ofFn y).take (j + 1)).reverse.map fun u => m + (1 - m) * u) =
        ((List.ofFn x).take (j + 1)).reverse := by
    refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
    simp only [List.length_map, List.length_reverse, List.length_take, List.length_ofFn] at h1
    rw [List.getElem_map, List.getElem_reverse, List.getElem_reverse, List.getElem_take,
      List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    have hlen_y : (List.take (j + 1) (List.ofFn y)).length = j + 1 := by simp; omega
    have hlen_x : (List.take (j + 1) (List.ofFn x)).length = j + 1 := by simp; omega
    have hlt_k : j - idx < k.val := by omega
    have hmk : (⟨(List.take (j + 1) (List.ofFn x)).length - 1 - idx, by omega⟩ : Fin (n + 1)) =
        k.succAbove ⟨(List.take (j + 1) (List.ofFn y)).length - 1 - idx, by omega⟩ := by
      ext
      simp only [hlen_x, hlen_y, Nat.add_sub_cancel, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
        hlt_k, ↓reduceIte]
    rw [hmk]
    exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) k m z _).symm
  have hhist_k (j : ℕ) (hkj : k.val ≤ j) (hjn : j < n) :
      m :: ((((List.ofFn y).take (j + 1)).reverse.map fun u => m + (1 - m) * u).drop
          (j + 1 - k.val)) =
        ((List.ofFn x).take (k.val + 1)).reverse := by
    refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
    simp only [List.length_cons, List.length_drop, List.length_map, List.length_reverse,
      List.length_take, List.length_ofFn] at h1
    rw [List.getElem_reverse, List.getElem_take, List.getElem_ofFn]
    have hlen_x : (List.take (k.val + 1) (List.ofFn x)).length = k.val + 1 := by
      simp only [List.length_take, List.length_ofFn, min_eq_left (Nat.succ_le_of_lt k.isLt)]
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero]
      have hmk : (⟨(List.take (k.val + 1) (List.ofFn x)).length - 1 - 0, by omega⟩ : Fin (n + 1)) =
          k := by ext; simp only [hlen_x]; omega
      rw [hmk]
      exact (Fin.insertNth_apply_same (α := fun _ => ℝ) k m z).symm
    | succ idx =>
      simp only [List.getElem_cons_succ, List.getElem_drop, List.getElem_map, List.getElem_reverse,
        List.getElem_take, List.getElem_ofFn]
      have hlen_y : (List.take (j + 1) (List.ofFn y)).length = j + 1 := by simp; omega
      have hlt_k : k.val - 1 - idx < k.val := by omega
      have hmk : (⟨(List.take (k.val + 1) (List.ofFn x)).length - 1 - (idx + 1), by omega⟩ :
          Fin (n + 1)) =
          k.succAbove ⟨(List.take (j + 1) (List.ofFn y)).length - 1 - (j + 1 - k.val + idx),
            by omega⟩ := by
        ext
        have hsub : j + 1 - 1 - (j + 1 - k.val + idx) = k.val - 1 - idx := by omega
        simp only [hlen_x, hlen_y, hsub, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hlt_k,
          ↓reduceIte]
        omega
      rw [hmk]
      exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) k m z _).symm
  have hhist_ge (j : ℕ) (hkj : k.val ≤ j) (hjn : j < n) :
      ((((List.ofFn y).take (j + 1)).reverse.map fun u => m + (1 - m) * u).take (j + 1 - k.val)) ++
          m :: ((((List.ofFn y).take (j + 1)).reverse.map fun u => m + (1 - m) * u).drop
            (j + 1 - k.val)) =
        ((List.ofFn x).take (j + 2)).reverse := by
    refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
    simp only [List.length_reverse, List.length_take, List.length_ofFn] at h2
    have hlen_y : (List.take (j + 1) (List.ofFn y)).length = j + 1 := by simp; omega
    have hlen_x : (List.take (j + 2) (List.ofFn x)).length = j + 2 := by simp; omega
    have hlen_t : (List.take (j + 1 - k.val)
        (List.map (fun u => m + (1 - m) * u) ((List.ofFn y).take (j + 1)).reverse)).length =
        j + 1 - k.val := by simp; omega
    rw [List.getElem_reverse, List.getElem_take, List.getElem_ofFn]
    by_cases hlt : idx < j + 1 - k.val
    · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_map,
        List.getElem_reverse, List.getElem_take, List.getElem_ofFn]
      have hnotlt : ¬ (j - idx < k.val) := by omega
      have hmk : (⟨(List.take (j + 2) (List.ofFn x)).length - 1 - idx, by omega⟩ : Fin (n + 1)) =
          k.succAbove ⟨(List.take (j + 1) (List.ofFn y)).length - 1 - idx, by omega⟩ := by
        ext
        simp only [hlen_x, hlen_y, Nat.add_sub_cancel, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
          Fin.val_succ, hnotlt, ↓reduceIte]
        omega
      rw [hmk]
      exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) k m z _).symm
    · rw [List.getElem_append_right (by omega)]
      by_cases heq : idx = j + 1 - k.val
      · have hzero : idx - (List.take (j + 1 - k.val)
            (List.map (fun u => m + (1 - m) * u) ((List.ofFn y).take (j + 1)).reverse)).length =
            0 := by omega
        simp only [hzero, List.getElem_cons_zero]
        have hmk : (⟨(List.take (j + 2) (List.ofFn x)).length - 1 - idx, by omega⟩ :
            Fin (n + 1)) = k := by ext; simp only [hlen_x]; omega
        rw [hmk]
        exact (Fin.insertNth_apply_same (α := fun _ => ℝ) k m z).symm
      · have hpos : idx - (List.take (j + 1 - k.val)
            (List.map (fun u => m + (1 - m) * u) ((List.ofFn y).take (j + 1)).reverse)).length =
            (idx - (j + 1 - k.val) - 1) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ, List.getElem_drop, List.getElem_map,
          List.getElem_reverse, List.getElem_take, List.getElem_ofFn]
        have hidx_lt : idx < j + 2 := by omega
        have hlt' : j - (j + 1 - k.val + (idx - (j + 1 - k.val) - 1)) < k.val := by omega
        have hmk : (⟨(List.take (j + 2) (List.ofFn x)).length - 1 - idx, by omega⟩ :
            Fin (n + 1)) =
            k.succAbove ⟨(List.take (j + 1) (List.ofFn y)).length - 1 -
              (j + 1 - k.val + (idx - (j + 1 - k.val) - 1)), by omega⟩ := by
          ext
          simp only [hlen_x, hlen_y, Nat.add_sub_cancel, Fin.succAbove, Fin.lt_def,
            Fin.val_castSucc, hlt', ↓reduceIte]
          omega
        rw [hmk]
        exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) k m z _).symm
  have hval_eval (j : ℕ) (hjn : j < n) (hj_le : j ≤ i.val) :
      injectRule stop k m ((List.ofFn y).take (j + 1)).reverse =
        stop ((List.ofFn x).take ((k.succAbove ⟨j, hjn⟩).val + 1)).reverse := by
    have hlen : (((List.ofFn y).take (j + 1)).reverse).length = j + 1 := by simp; omega
    simp only [injectRule, hlen]
    by_cases hjk : j < k.val
    · have hle : j + 1 ≤ k.val := hjk
      have hsucc_val : (k.succAbove ⟨j, hjn⟩).val = j := by
        simp [Fin.succAbove, Fin.lt_def, hjk]
      simp only [hle, ↓reduceIte, hsucc_val, hhist_lt j hjk hjn]
    · push Not at hjk
      have hnotle : ¬ (j + 1 ≤ k.val) := by omega
      have hsucc_val : (k.succAbove ⟨j, hjn⟩).val = j + 1 := by
        simp [Fin.succAbove, Fin.lt_def, not_lt.mpr hjk]
      have hk_lt_p : k.val < (k.succAbove i).val := by
        have hki_notlt : ¬ (i.val < k.val) := by omega
        have hv : (k.succAbove i).val = i.val + 1 := by
          simp [Fin.succAbove, Fin.lt_def, hki_notlt]
        omega
      have hk_false : stop ((List.ofFn x).take (k.val + 1)).reverse = false := hsi.1 k.val hk_lt_p
      simp only [hnotle, ↓reduceIte, hsucc_val]
      rw [hhist_ge j hjk hjn, hhist_k j hjk hjn, hk_false]
      rfl
  refine ⟨i, ?_, fun j => ?_⟩
  · rw [stopIndex_eq_some_iff (injectRule stop k m) i.val [] (List.ofFn y) (by simp)]
    simp only [List.append_nil]
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hval_eval j (lt_trans hj i.isLt) hj.le]
      have hlt : (k.succAbove ⟨j, lt_trans hj i.isLt⟩).val < (k.succAbove i).val :=
        Fin.strictMono_succAbove k hj
      exact hsi.1 _ hlt
    · rw [hval_eval i.val i.isLt le_rfl]
      exact hsi.2
  · have hle := hmax_p (k.succAbove j)
    simp only [x, Fin.insertNth_apply_succAbove, z] at hle
    nlinarith

/-- **Monotonicity of optimal full-information win probability** via minimum-deletion coupling:
for every `n ≥ 1`, `gmValue (n + 1) 0 ≤ gmValue n 0`. -/
theorem gmValue_zero_succ_le {n : ℕ} (hn : 1 ≤ n) : gmValue (n + 1) 0 ≤ gmValue n 0 := by
  rw [← winProb_gmThresholdRule (n + 1)]
  set stop := gmThresholdRule (n + 1)
  have hmeas : MeasurableRule stop (n + 1) := measurableRule_gmThresholdRule (n + 1)
  set W : Set (Fin (n + 1) → ℝ) := {x | Wins stop x}
  -- Pairwise ties have measure 0 under iidUniform.
  have htie_zero (i j : Fin (n + 1)) (hij : i ≠ j) :
      iidUniform (n + 1) {x : Fin (n + 1) → ℝ | x i = x j} = 0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unitUniform) i
    have hSm : MeasurableSet {x : Fin (n + 1) → ℝ | x i = x j} :=
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
    have hmap : iidUniform (n + 1) {x | x i = x j} =
        (unitUniform.prod (iidUniform n)) (e.symm ⁻¹' {x | x i = x j}) := by
      have h1 : iidUniform (n + 1) {x | x i = x j} =
          (Measure.map e (iidUniform (n + 1))) (e.symm ⁻¹' {x | x i = x j}) := by
        rw [e.map_apply]; congr 1; ext x; simp
      rw [h1, iidUniform, hmp.map_eq]; rfl
    rw [hmap, Measure.prod_apply_symm (e.symm.measurable hSm)]
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have hslice (y : Fin n → ℝ) :
        unitUniform ((fun t => (t, y)) ⁻¹' (e.symm ⁻¹' {x | x i = x (i.succAbove j')})) = 0 := by
      have hpre : (fun t => (t, y)) ⁻¹' (e.symm ⁻¹' {x | x i = x (i.succAbove j')}) =
          {y j'} := by
        ext t
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, e,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [hpre, unitUniform, Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null Set.inter_subset_left (Real.volume_singleton)
    trans (∫⁻ _ : Fin n → ℝ, (0 : ℝ≥0∞) ∂iidUniform n)
    · exact lintegral_congr fun y => hslice y
    · simp
  -- Cover [0, 1)^{n+1} (a.e.) by the (n + 1) regions where coordinate k is the strict minimum.
  let E : Fin (n + 1) → Set (Fin (n + 1) → ℝ) := fun k =>
    {x | (∀ j, x j ∈ Set.Ico (0 : ℝ) 1) ∧ ∀ j, j ≠ k → x k < x j}
  have hcover : iidUniform (n + 1) W ≤ ∑ k : Fin (n + 1), iidUniform (n + 1) (W ∩ E k) := by
    have hcube :
        iidUniform (n + 1) (Set.univ.pi fun _ : Fin (n + 1) => Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => measurableSet_Ico),
        iidUniform, Measure.pi_pi]
      simp [unitUniform, Real.volume_Ico]
    have hties : iidUniform (n + 1) (⋃ i : Fin (n + 1), ⋃ j : {j : Fin (n + 1) // i ≠ j},
        {x : Fin (n + 1) → ℝ | x i = x j.val}) = 0 := by
      refine measure_iUnion_null fun i => measure_iUnion_null fun j => htie_zero i j.val j.property
    have hsub : W ⊆ (⋃ k : Fin (n + 1), W ∩ E k) ∪
        ((Set.univ.pi fun _ : Fin (n + 1) => Set.Ico (0 : ℝ) 1)ᶜ ∪
         ⋃ i : Fin (n + 1), ⋃ j : {j : Fin (n + 1) // i ≠ j},
           {x : Fin (n + 1) → ℝ | x i = x j.val}) := by
      intro x hxW
      by_cases hcube_x : x ∈ Set.univ.pi fun _ : Fin (n + 1) => Set.Ico (0 : ℝ) 1
      · by_cases htie_x : ∃ i j : Fin (n + 1), i ≠ j ∧ x i = x j
        · right; right
          obtain ⟨i, j, hij, heq⟩ := htie_x
          exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨j, hij⟩, heq⟩⟩
        · push Not at htie_x
          left
          obtain ⟨k, -, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
          refine Set.mem_iUnion.mpr ⟨k, hxW, fun j => hcube_x j (Set.mem_univ j), fun j hjk => ?_⟩
          exact lt_of_le_of_ne (hmin j (Finset.mem_univ j)) (htie_x k j hjk.symm)
      · right; left; exact hcube_x
    calc iidUniform (n + 1) W
        ≤ iidUniform (n + 1) (⋃ k : Fin (n + 1), W ∩ E k) +
            (iidUniform (n + 1) (Set.univ.pi fun _ : Fin (n + 1) => Set.Ico (0 : ℝ) 1)ᶜ +
              iidUniform (n + 1) (⋃ i : Fin (n + 1), ⋃ j : {j : Fin (n + 1) // i ≠ j},
                {x : Fin (n + 1) → ℝ | x i = x j.val})) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add_right (measure_union_le _ _) _))
      _ = iidUniform (n + 1) (⋃ k : Fin (n + 1), W ∩ E k) := by
          rw [hcube, hties, add_zero, add_zero]
      _ ≤ ∑ k : Fin (n + 1), iidUniform (n + 1) (W ∩ E k) := measure_iUnion_fintype_le _ _
  -- Bound each piece k via minimum deletion and rescaling.
  have hpiece (k : Fin (n + 1)) :
      iidUniform (n + 1) (W ∩ E k) ≤
        ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) * ENNReal.ofReal (gmValue n 0) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unitUniform) k
    have hWm : MeasurableSet W := by
      have : W = {x | WinsFrom stop [] x} := by ext x; exact (winsFrom_nil_iff stop x).symm
      rw [this]; exact measurableSet_winsFrom (measurableRuleFrom_nil hmeas)
    have hEm : MeasurableSet (E k) := by
      have hEk : E k = (⋂ j : Fin (n + 1), (fun x : Fin (n + 1) → ℝ => x j) ⁻¹' Set.Ico 0 1) ∩
          ⋂ j : {j : Fin (n + 1) // j ≠ k}, {x : Fin (n + 1) → ℝ | x k < x j.val} := by
        ext x; simp [E, Subtype.forall]
      rw [hEk]
      exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ico).inter
        (MeasurableSet.iInter fun j =>
          measurableSet_lt (measurable_pi_apply k) (measurable_pi_apply j.val))
    have hmap : iidUniform (n + 1) (W ∩ E k) =
        (unitUniform.prod (iidUniform n)) (e.symm ⁻¹' (W ∩ E k)) := by
      have h1 : iidUniform (n + 1) (W ∩ E k) =
          (Measure.map e (iidUniform (n + 1))) (e.symm ⁻¹' (W ∩ E k)) := by
        rw [e.map_apply]; congr 1; ext x; simp
      rw [h1, iidUniform, hmp.map_eq]; rfl
    rw [hmap, Measure.prod_apply (e.symm.measurable (hWm.inter hEm))]
    have hslice : (fun m : ℝ => iidUniform n (Prod.mk m ⁻¹' (e.symm ⁻¹' (W ∩ E k))))
        ≤ᵐ[unitUniform] fun m => ENNReal.ofReal (1 - m) ^ n * ENNReal.ofReal (gmValue n 0) := by
      rw [unitUniform]
      filter_upwards [ae_restrict_mem measurableSet_Ico] with m hm
      have hpre_sub : Prod.mk m ⁻¹' (e.symm ⁻¹' (W ∩ E k)) ⊆
          {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)} ∩
            Set.univ.pi fun _ : Fin n => Set.Ico m 1 := by
        intro z ⟨hzW, hzE⟩
        refine ⟨by simpa [e, W] using hzW, fun j _ => ?_⟩
        have hlt := hzE.2 (k.succAbove j) (Fin.succAbove_ne k j)
        have hIco := hzE.1 (k.succAbove j)
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hlt hIco
        exact ⟨hlt.le, hIco.2⟩
      have hS_meas : MeasurableSet {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)} := by
        have hcomp : Measurable (fun z : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) k m z) := by
          have heq : (fun z : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) k m z) =
              fun z => e.symm (m, z) := by
            funext z
            simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
          rw [heq]
          exact e.symm.measurable.comp (measurable_const.prodMk measurable_id)
        exact hcomp hWm
      have hle_pi : iidUniform n (Prod.mk m ⁻¹' (e.symm ⁻¹' (W ∩ E k))) ≤
          Measure.pi (fun _ : Fin n => volume.restrict (Set.Ico m 1))
            {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)} := by
        refine (measure_mono hpre_sub).trans ?_
        have hpi_eq : Measure.pi (fun _ : Fin n => volume.restrict (Set.Ico m 1)) =
            (iidUniform n).restrict (Set.univ.pi fun _ : Fin n => Set.Ico m 1) := by
          refine Measure.pi_eq fun s hs => ?_
          rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
            iidUniform, Measure.pi_pi]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [unitUniform, Measure.restrict_apply ((hs j).inter measurableSet_Ico),
            Measure.restrict_apply (hs j)]
          congr 1; ext t; simp only [Set.mem_inter_iff, Set.mem_Ico]
          constructor
          · rintro ⟨⟨h1, h2, h3⟩, _, _⟩; exact ⟨h1, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, h3⟩, hm.1.trans h2, h3⟩
        rw [hpi_eq, Measure.restrict_apply hS_meas]
      refine hle_pi.trans ?_
      rw [pi_restrict_Ico_eq_map n hm.2 _ hS_meas]
      gcongr
      -- Relate preimage to Wins (injectRule stop k m) on {y | ∀ j, 0 < y j} (full measure).
      have hpos_full : iidUniform n {y : Fin n → ℝ | ∃ j : Fin n, y j ≤ 0} = 0 := by
        have hsub : {y : Fin n → ℝ | ∃ j : Fin n, y j ≤ 0} ⊆
            ⋃ j : Fin n, {y : Fin n → ℝ | y j ≤ 0} := fun y ⟨j, hj⟩ => Set.mem_iUnion.mpr ⟨j, hj⟩
        refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
        have hpi_j : {y : Fin n → ℝ | y j ≤ 0} =
            Set.univ.pi fun i : Fin n => if i = j then Set.Iic (0 : ℝ) else Set.univ := by
          ext y; simp
        rw [hpi_j, iidUniform, Measure.pi_pi]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp only [↓reduceIte, unitUniform, Measure.restrict_apply measurableSet_Iic]
        have hinter : Set.Iic (0 : ℝ) ∩ Set.Ico (0 : ℝ) 1 = {0} := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ico, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2, _⟩ => le_antisymm h1 h2,
            fun h => by subst h; exact ⟨le_rfl, le_rfl, zero_lt_one⟩⟩
        rw [hinter, Real.volume_singleton]
      have hsub_inj : ((fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹'
            {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)}) ⊆
          {y : Fin n → ℝ | Wins (injectRule stop k m) y} ∪
            {y : Fin n → ℝ | ∃ j : Fin n, y j ≤ 0} := by
        intro y hy
        by_cases hpos : ∀ j : Fin n, 0 < y j
        · left; exact wins_injectRule_of_wins hn stop k hm.2 hpos hy
        · right; push Not at hpos; exact hpos
      calc iidUniform n ((fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹'
              {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)})
          ≤ iidUniform n {y : Fin n → ℝ | Wins (injectRule stop k m) y} +
              iidUniform n {y : Fin n → ℝ | ∃ j : Fin n, y j ≤ 0} :=
            (measure_mono hsub_inj).trans (measure_union_le _ _)
        _ = iidUniform n {y : Fin n → ℝ | Wins (injectRule stop k m) y} := by
            rw [hpos_full, add_zero]
        _ ≤ ENNReal.ofReal (gmValue n 0) := by
            have hset : {y : Fin n → ℝ | Wins (injectRule stop k m) y} =
                {y : Fin n → ℝ | WinsFrom (injectRule stop k m) [] y} := by
              ext y; exact (winsFrom_nil_iff _ y).symm
            rw [hset]
            simpa using iidUniform_winsFrom_le (injectRule stop k m) n [] (by simp)
              (measurableRuleFrom_nil (measurableRule_injectRule hmeas k m))
    refine (lintegral_mono_ae hslice).trans_eq ?_
    rw [lintegral_mul_const _ (by measurability)]
    congr 1
    have hpow_eq : ∫⁻ m, ENNReal.ofReal (1 - m) ^ n ∂unitUniform =
        ∫⁻ m, ENNReal.ofReal ((1 - m) ^ n) ∂unitUniform := by
      refine lintegral_congr_ae ?_
      rw [unitUniform]
      filter_upwards [ae_restrict_mem measurableSet_Ico] with m hm
      rw [ENNReal.ofReal_pow (by linarith [hm.2])]
    rw [hpow_eq, lintegral_unitUniform_ofReal_eq_intervalIntegral
      (f := fun m : ℝ => (1 - m) ^ n)
      (by fun_prop : Continuous fun m : ℝ => (1 - m) ^ n).continuousOn
      (fun y hy => pow_nonneg (by linarith [hy.2]) n)]
    congr 1
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -((1 - t) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ)) ((1 - x) ^ n) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have h2 := ((h1.pow (n + 1)).fun_neg).div_const ((n + 1 : ℕ) : ℝ)
      refine h2.congr_deriv ?_
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.add_sub_cancel]
      field_simp [hn1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub continuous_id).pow n).intervalIntegrable 0 1)]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero n), neg_zero, zero_div, sub_zero, one_pow,
      zero_sub, neg_div, neg_neg]
  have htotal : iidUniform (n + 1) W ≤ ENNReal.ofReal (gmValue n 0) := by
    calc iidUniform (n + 1) W
        ≤ ∑ k : Fin (n + 1), iidUniform (n + 1) (W ∩ E k) := hcover
      _ ≤ ∑ _k : Fin (n + 1),
            ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) * ENNReal.ofReal (gmValue n 0) :=
          Finset.sum_le_sum fun k _ => hpiece k
      _ = ((n + 1 : ℕ) : ℝ≥0∞) *
            (ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) * ENNReal.ofReal (gmValue n 0)) := by
          simp
      _ = ENNReal.ofReal (gmValue n 0) := by
          rw [← mul_assoc, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity),
            mul_one_div_cancel (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0),
            ENNReal.ofReal_one, one_mul]
  unfold winProb
  calc (iidUniform (n + 1) W).toReal
      ≤ (ENNReal.ofReal (gmValue n 0)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
    _ = gmValue n 0 := ENNReal.toReal_ofReal (gmValue_nonneg n ⟨le_rfl, zero_le_one⟩)

/-- The optimal win probability `gmValue n 0` is antitone on `n ≥ 1`. -/
theorem gmValue_zero_antitoneOn : AntitoneOn (fun n : ℕ => gmValue n 0) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  induction hab with
  | refl => exact le_rfl
  | @step m hle ih =>
      exact (gmValue_zero_succ_le (le_trans ha1 hle)).trans (ih (le_trans ha1 hle))

/-! ### Asymptotic constant `gmC`, limit `gilbertMostellerConst`, and numeric bounds -/

/-- The singularity-free integrand `∫_{u=0}^1 c · e^{c x u} du`, which equals `(e^{c x} - 1) / x`
for `x ≠ 0` and `c` at `x = 0`. -/
private noncomputable def gmIntegrand (c x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, c * Real.exp (c * x * u)

private theorem gmIntegrand_eq_div {c x : ℝ} (hx : x ≠ 0) :
    gmIntegrand c x = (Real.exp (c * x) - 1) / x := by
  unfold gmIntegrand
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.exp (c * x * t) / x) (c * Real.exp (c * x * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => c * x * t) (c * x) u := by
      simpa using (hasDerivAt_id u).const_mul (c * x)
    have h2 := (h1.exp).div_const x
    refine h2.congr_deriv ?_
    field_simp [hx]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1)]
  simp [sub_div]

private theorem gmIntegrand_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 0 ≤ gmIntegrand c x :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => mul_nonneg hc (Real.exp_pos _).le

private theorem gmIntegrand_strictMono_x {c : ℝ} (hc : 0 < c) : StrictMono (gmIntegrand c) := by
  intro x₁ x₂ hx
  unfold gmIntegrand
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop))
    (fun u hu => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.le hc.le) hu.1.le))
      hc.le)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hc⟩

private theorem gmIntegrand_continuous (c : ℝ) : Continuous (gmIntegrand c) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hpos : 0 < |c| + 1 := by positivity
    let δ : ℝ := min 1 (ε / ((|c| + 1) ^ 2 * Real.exp (|c| + 1)))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Real.dist_eq, sub_zero] at hy
    have hy1 : |y| ≤ 1 := (hy.le).trans (min_le_left _ _)
    rw [Real.dist_eq]
    unfold gmIntegrand
    have hint_y : IntervalIntegrable (fun u : ℝ => c * Real.exp (c * y * u)) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ => c * Real.exp (c * y * u)).intervalIntegrable 0 1
    have hint_0 : IntervalIntegrable (fun u : ℝ => c * Real.exp (c * 0 * u)) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ => c * Real.exp (c * 0 * u)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hint_y hint_0]
    have hbd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        |c * Real.exp (c * y * u) - c * Real.exp (c * 0 * u)| ≤
          |c| ^ 2 * Real.exp (|c| + 1) * |y| := by
      intro u hu
      simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
      have hcyu : |c * y * u| ≤ |c| := by
        calc |c * y * u| = |c| * |y| * |u| := by rw [abs_mul, abs_mul]
          _ ≤ |c| * 1 * 1 := by
              gcongr
              rw [abs_of_nonneg hu.1]; exact hu.2
          _ = |c| := by ring
      have hexp_sub : |Real.exp (c * y * u) - 1| ≤ |c * y * u| * Real.exp |c * y * u| := by
        have hderiv : ∀ t ∈ Set.uIcc 0 (c * y * u), HasDerivAt Real.exp (Real.exp t) t :=
          fun t _ => Real.hasDerivAt_exp t
        have hint := Real.continuous_exp.intervalIntegrable (μ := volume) 0 (c * y * u)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        rw [Real.exp_zero] at hftc
        rw [← hftc]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp |c * y * u|)
          (a := 0) (b := c * y * u) (f := Real.exp) fun t ht => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
            refine Real.exp_le_exp.mpr ?_
            change t ∈ Set.Ioc (min 0 (c * y * u)) (max 0 (c * y * u)) at ht
            exact (le_abs_self t).trans (by
              rcases le_total 0 (c * y * u) with h0 | h0
              · simp only [min_eq_left h0, max_eq_right h0] at ht
                rw [abs_of_nonneg ht.1.le, abs_of_nonneg h0]; exact ht.2
              · simp only [min_eq_right h0, max_eq_left h0] at ht
                rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1])
        simpa [Real.norm_eq_abs, mul_comm] using hle
      rw [show c * Real.exp (c * y * u) - c = c * (Real.exp (c * y * u) - 1) by ring, abs_mul]
      calc |c| * |Real.exp (c * y * u) - 1|
          ≤ |c| * (|c * y * u| * Real.exp |c * y * u|) := by gcongr
        _ ≤ |c| * ((|c| * |y|) * Real.exp (|c| + 1)) := by
            have h1 : |c * y * u| ≤ |c| * |y| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hu.1]
              exact mul_le_of_le_one_right (by positivity) hu.2
            have h2 : Real.exp |c * y * u| ≤ Real.exp (|c| + 1) :=
              Real.exp_le_exp.mpr (by linarith)
            gcongr
        _ = |c| ^ 2 * Real.exp (|c| + 1) * |y| := by ring
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := |c| ^ 2 * Real.exp (|c| + 1) * |y|) (a := (0 : ℝ)) (b := 1)
      (f := fun u => c * Real.exp (c * y * u) - c * Real.exp (c * 0 * u)) fun u hu => by
        rw [Set.uIoc_of_le zero_le_one] at hu
        simpa [Real.norm_eq_abs] using hbd u ⟨hu.1.le, hu.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hint_bd
    have hlt_eps : |c| ^ 2 * Real.exp (|c| + 1) * |y| < ε := by
      have hsq : |c| ^ 2 < (|c| + 1) ^ 2 := by nlinarith [abs_nonneg c]
      have hy_lt : |y| < ε / ((|c| + 1) ^ 2 * Real.exp (|c| + 1)) :=
        lt_of_lt_of_le hy (min_le_right _ _)
      have hden : 0 < (|c| + 1) ^ 2 * Real.exp (|c| + 1) := by positivity
      calc |c| ^ 2 * Real.exp (|c| + 1) * |y|
          ≤ (|c| + 1) ^ 2 * Real.exp (|c| + 1) * |y| := by gcongr
        _ < (|c| + 1) ^ 2 * Real.exp (|c| + 1) * (ε / ((|c| + 1) ^ 2 * Real.exp (|c| + 1))) :=
            mul_lt_mul_of_pos_left hy_lt hden
        _ = ε := mul_div_cancel₀ ε hden.ne'
    exact lt_of_le_of_lt hint_bd hlt_eps
  · have hopen : ({0} : Set ℝ)ᶜ ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
    have heq : gmIntegrand c =ᶠ[𝓝 x] fun y => (Real.exp (c * y) - 1) / y := by
      filter_upwards [hopen] with y hy
      exact gmIntegrand_eq_div hy
    refine ContinuousAt.congr ?_ heq.symm
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).continuousAt).div continuousAt_id hx

/-- The Gilbert–Mosteller equation function `G(c) = ∫_0^1 (e^{c x} - 1) / x dx`. -/
@[expose] noncomputable def gmSeries (c : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, c * Real.exp (c * x * u)

private theorem gmSeries_eq (c : ℝ) : gmSeries c = ∫ x in (0 : ℝ)..1, gmIntegrand c x := rfl

private theorem gmSeries_strictMono : StrictMonoOn gmSeries (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  rw [gmSeries_eq, gmSeries_eq]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (gmIntegrand_continuous c₁).continuousOn (gmIntegrand_continuous c₂).continuousOn
    (fun x hx => intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun u : ℝ => c₁ * Real.exp (c₁ * x * u)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun u : ℝ => c₂ * Real.exp (c₂ * x * u)).intervalIntegrable 0 1)
      fun u hu => mul_le_mul hlt.le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlt.le hx.1.le) hu.1))
        (Real.exp_pos _).le hc₂)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        (by fun_prop : Continuous fun u : ℝ => c₁ * Real.exp (c₁ * (1 / 2) * u)).continuousOn
        (by fun_prop : Continuous fun u : ℝ => c₂ * Real.exp (c₂ * (1 / 2) * u)).continuousOn
        (fun u hu => mul_le_mul hlt.le (Real.exp_le_exp.mpr (by nlinarith [hu.1]))
          (Real.exp_pos _).le hc₂)
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
          mul_lt_mul' hlt.le (Real.exp_lt_exp.mpr (by nlinarith)) (Real.exp_pos _).le
            (lt_of_le_of_lt hc₁ hlt)⟩⟩

private theorem gmSeries_continuousOn : ContinuousOn gmSeries (Set.Icc 0 1) := by
  intro c hc
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let L : ℝ := 2 * Real.exp 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, by positivity, fun c' hc' hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rw [gmSeries_eq, gmSeries_eq]
  rw [← intervalIntegral.integral_sub ((gmIntegrand_continuous c').intervalIntegrable 0 1)
    ((gmIntegrand_continuous c).intervalIntegrable 0 1)]
  have hdiff (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      |gmIntegrand c' x - gmIntegrand c x| ≤ L * |c' - c| := by
    unfold gmIntegrand
    have hint1 : IntervalIntegrable (fun u : ℝ => c' * Real.exp (c' * x * u)) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ => c' * Real.exp (c' * x * u)).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun u : ℝ => c * Real.exp (c * x * u)) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ => c * Real.exp (c * x * u)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hpt (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        |c' * Real.exp (c' * x * u) - c * Real.exp (c * x * u)| ≤ L * |c' - c| := by
      have hderiv : ∀ t ∈ Set.uIcc c c',
          HasDerivAt (fun s : ℝ => s * Real.exp (s * x * u))
            ((1 + t * x * u) * Real.exp (t * x * u)) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => s * x * u) (1 * x * u) t :=
          ((hasDerivAt_id' t).mul_const x).mul_const u
        have h2 := (hasDerivAt_id' t).fun_mul h1.exp
        refine h2.congr_deriv ?_; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop :
            Continuous fun t : ℝ => (1 + t * x * u) * Real.exp (t * x * u)).intervalIntegrable
          c c')
      rw [← hftc]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := L)
        (a := c) (b := c')
        (f := fun t => (1 + t * x * u) * Real.exp (t * x * u)) fun t ht => by
          change t ∈ Set.Ioc (min c c') (max c c') at ht
          have ht0 : 0 ≤ t := le_trans (le_min hc.1 hc'.1) ht.1.le
          have ht1 : t ≤ 1 := le_trans ht.2 (max_le hc.2 hc'.2)
          have htxu0 : 0 ≤ t * x * u := mul_nonneg (mul_nonneg ht0 hx.1) hu.1
          have htxu1 : t * x * u ≤ 1 := by
            calc t * x * u ≤ 1 * 1 * 1 :=
                  mul_le_mul (mul_le_mul ht1 hx.2 hx.1 zero_le_one) hu.2 hu.1 (by norm_num)
              _ = 1 := by norm_num
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
          calc (1 + t * x * u) * Real.exp (t * x * u)
              ≤ 2 * Real.exp 1 := mul_le_mul (by linarith) (Real.exp_le_exp.mpr htxu1)
                (Real.exp_pos _).le (by norm_num)
            _ = L := rfl
      simpa [Real.norm_eq_abs, mul_comm] using hbd
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := L * |c' - c|)
      (a := (0 : ℝ)) (b := 1)
      (f := fun u => c' * Real.exp (c' * x * u) - c * Real.exp (c * x * u)) fun u hu => by
        rw [Set.uIoc_of_le zero_le_one] at hu
        simpa [Real.norm_eq_abs] using hpt u ⟨hu.1.le, hu.2⟩
    simpa [Real.norm_eq_abs] using hnorm
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := L * |c' - c|)
    (a := (0 : ℝ)) (b := 1) (f := fun x => gmIntegrand c' x - gmIntegrand c x) fun x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      simpa [Real.norm_eq_abs] using hdiff x ⟨hx.1.le, hx.2⟩
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hnorm
  calc |∫ x in (0 : ℝ)..1, (gmIntegrand c' x - gmIntegrand c x)|
      ≤ L * |c' - c| := hnorm
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

private theorem gmSeries_bounds {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.range N, c ^ (m + 1) / (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ))) ≤
      gmSeries c ∧
    gmSeries c ≤
      (∑ m ∈ Finset.range N, c ^ (m + 1) / (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ))) +
        c ^ (N + 1) * ((N + 1 : ℕ) : ℝ) /
          (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ 2) := by
  rw [gmSeries_eq]
  have hterm (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      (∑ m ∈ Finset.range N, c ^ (m + 1) * x ^ m / (((m + 1).factorial : ℝ))) ≤
        gmIntegrand c x ∧
      gmIntegrand c x ≤
        (∑ m ∈ Finset.range N, c ^ (m + 1) * x ^ m / (((m + 1).factorial : ℝ))) +
          c ^ (N + 1) * x ^ N * ((N + 1 : ℕ) : ℝ) /
            (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ)) := by
    have hlow_u (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        ∑ m ∈ Finset.range N, c * ((c * x * u) ^ m / (m.factorial : ℝ)) ≤
          c * Real.exp (c * x * u) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg (mul_nonneg (mul_nonneg hc0 hx.1) hu.1) N) hc0
    have hhi_u (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        c * Real.exp (c * x * u) ≤
          (∑ m ∈ Finset.range N, c * ((c * x * u) ^ m / (m.factorial : ℝ))) +
            c * ((c * x * u) ^ N * ((N + 1 : ℕ) : ℝ) / ((N.factorial : ℝ) * (N : ℝ))) := by
      rw [← Finset.mul_sum, ← mul_add]
      have hcxu0 : 0 ≤ c * x * u := mul_nonneg (mul_nonneg hc0 hx.1) hu.1
      have hcxu1 : c * x * u ≤ 1 := by
        calc c * x * u ≤ 1 * 1 * 1 :=
              mul_le_mul (mul_le_mul hc1 hx.2 hx.1 zero_le_one) hu.2 hu.1 (by norm_num)
          _ = 1 := by norm_num
      have hb := Real.exp_bound' hcxu0 hcxu1 hN
      push_cast at hb ⊢
      exact mul_le_mul_of_nonneg_left hb hc0
    have hint_poly : IntervalIntegrable
        (fun u : ℝ => ∑ m ∈ Finset.range N, c * ((c * x * u) ^ m / (m.factorial : ℝ)))
        volume 0 1 :=
      (continuous_finsetSum _ fun m _ =>
        by fun_prop).intervalIntegrable 0 1
    have hint_exp : IntervalIntegrable (fun u : ℝ => c * Real.exp (c * x * u)) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ => c * Real.exp (c * x * u)).intervalIntegrable 0 1
    have hsum_int :
        ∫ u in (0 : ℝ)..1, ∑ m ∈ Finset.range N, c * ((c * x * u) ^ m / (m.factorial : ℝ)) =
          ∑ m ∈ Finset.range N, c ^ (m + 1) * x ^ m / ((m + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_finsetSum fun m _ =>
        (by fun_prop : Continuous fun u : ℝ =>
          c * ((c * x * u) ^ m / (m.factorial : ℝ))).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hrew : (fun u : ℝ => c * ((c * x * u) ^ m / (m.factorial : ℝ))) =
          fun u => (c ^ (m + 1) * x ^ m / (m.factorial : ℝ)) * u ^ m := by
        funext u; rw [mul_pow, mul_pow, pow_succ]; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.factorial_succ, div_mul_div_comm, mul_one]
      push_cast; ring
    have herr_int :
        ∫ u in (0 : ℝ)..1,
            c * ((c * x * u) ^ N * ((N + 1 : ℕ) : ℝ) / ((N.factorial : ℝ) * (N : ℝ))) =
          c ^ (N + 1) * x ^ N * ((N + 1 : ℕ) : ℝ) /
            (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ)) := by
      have hrew : (fun u : ℝ =>
            c * ((c * x * u) ^ N * ((N + 1 : ℕ) : ℝ) / ((N.factorial : ℝ) * (N : ℝ)))) =
          fun u => (c ^ (N + 1) * x ^ N * ((N + 1 : ℕ) : ℝ) / ((N.factorial : ℝ) * (N : ℝ))) *
            u ^ N := by
        funext u; rw [mul_pow, mul_pow, pow_succ]; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero N), sub_zero, div_mul_div_comm, mul_one]
      push_cast; ring
    constructor
    · rw [← hsum_int]
      exact intervalIntegral.integral_mono_on zero_le_one hint_poly hint_exp hlow_u
    · have hint_err : IntervalIntegrable (fun u : ℝ =>
          c * ((c * x * u) ^ N * ((N + 1 : ℕ) : ℝ) / ((N.factorial : ℝ) * (N : ℝ)))) volume 0 1 :=
        (by fun_prop : Continuous fun u : ℝ =>
          c * ((c * x * u) ^ N * ((N + 1 : ℕ) : ℝ) /
            ((N.factorial : ℝ) * (N : ℝ)))).intervalIntegrable 0 1
      have hle := intervalIntegral.integral_mono_on zero_le_one hint_exp
        (hint_poly.add hint_err) hhi_u
      rw [intervalIntegral.integral_add hint_poly hint_err, hsum_int, herr_int] at hle
      exact hle
  have hint_lo : IntervalIntegrable (fun x : ℝ =>
      ∑ m ∈ Finset.range N, c ^ (m + 1) * x ^ m / ((m + 1).factorial : ℝ)) volume 0 1 :=
    (continuous_finsetSum _ fun m _ => by fun_prop).intervalIntegrable 0 1
  have hint_err : IntervalIntegrable (fun x : ℝ =>
      c ^ (N + 1) * x ^ N * ((N + 1 : ℕ) : ℝ) /
        (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ))) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ =>
      c ^ (N + 1) * x ^ N * ((N + 1 : ℕ) : ℝ) /
        (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ))).intervalIntegrable 0 1
  have hint_g : IntervalIntegrable (gmIntegrand c) volume 0 1 :=
    (gmIntegrand_continuous c).intervalIntegrable 0 1
  have hsum_x :
      ∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.range N, c ^ (m + 1) * x ^ m / ((m + 1).factorial : ℝ) =
        ∑ m ∈ Finset.range N, c ^ (m + 1) / (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    rw [intervalIntegral.integral_finsetSum fun m _ =>
      (by fun_prop : Continuous fun x : ℝ =>
        c ^ (m + 1) * x ^ m / ((m + 1).factorial : ℝ)).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hrew : (fun x : ℝ => c ^ (m + 1) * x ^ m / ((m + 1).factorial : ℝ)) =
        fun x => (c ^ (m + 1) / ((m + 1).factorial : ℝ)) * x ^ m := by funext x; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero m), sub_zero, div_mul_div_comm, mul_one]
    push_cast; ring
  have herr_x :
      ∫ x in (0 : ℝ)..1,
          c ^ (N + 1) * x ^ N * ((N + 1 : ℕ) : ℝ) /
            (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ)) =
        c ^ (N + 1) * ((N + 1 : ℕ) : ℝ) /
          (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ 2) := by
    have hrew : (fun x : ℝ =>
          c ^ (N + 1) * x ^ N * ((N + 1 : ℕ) : ℝ) /
            (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ))) =
        fun x => (c ^ (N + 1) * ((N + 1 : ℕ) : ℝ) /
            (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ))) * x ^ N := by funext x; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero N), sub_zero, div_mul_div_comm, mul_one]
    push_cast; ring
  constructor
  · rw [← hsum_x]
    exact intervalIntegral.integral_mono_on zero_le_one hint_lo hint_g fun x hx => (hterm x hx).1
  · have hle := intervalIntegral.integral_mono_on zero_le_one hint_g (hint_lo.add hint_err)
      fun x hx => (hterm x hx).2
    rw [intervalIntegral.integral_add hint_lo hint_err, hsum_x, herr_x] at hle
    exact hle

private theorem gmSeries_lo_lt_one : gmSeries (8043 / 10000) < 1 := by
  have hhi := (gmSeries_bounds (c := 8043 / 10000) (by norm_num) (by norm_num) 8 (by omega)).2
  refine lt_of_le_of_lt hhi ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

private theorem one_lt_gmSeries_hi : 1 < gmSeries (8044 / 10000) := by
  have hlo := (gmSeries_bounds (c := 8044 / 10000) (by norm_num) (by norm_num) 8 (by omega)).1
  refine lt_of_lt_of_le ?_ hlo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

private theorem exists_gmC : ∃ c ∈ Set.Icc (8043 / 10000 : ℝ) (8044 / 10000), gmSeries c = 1 := by
  have hcont := gmSeries_continuousOn.mono (fun x (hx : x ∈ Set.Icc (8043 / 10000 : ℝ)
      (8044 / 10000)) => (⟨by linarith [hx.1], by linarith [hx.2]⟩ : x ∈ Set.Icc (0 : ℝ) 1))
  exact intermediate_value_Icc (by norm_num) hcont ⟨gmSeries_lo_lt_one.le, one_lt_gmSeries_hi.le⟩

/-- The Gilbert–Mosteller threshold constant `c ≈ 0.804352…`, the unique positive root of
`∫_0^1 (e^{c x} - 1) / x dx = 1`. -/
noncomputable def gmC : ℝ := exists_gmC.choose

theorem gmSeries_gmC : gmSeries gmC = 1 := exists_gmC.choose_spec.2

theorem gmC_mem_Ioo : gmC ∈ Set.Ioo (8043 / 10000 : ℝ) (8044 / 10000) := by
  obtain ⟨hmem, _⟩ := exists_gmC.choose_spec
  refine ⟨lt_of_le_of_ne hmem.1 fun h => ?_, lt_of_le_of_ne hmem.2 fun h => ?_⟩
  · have hlo := gmSeries_lo_lt_one; rw [h, gmSeries_gmC] at hlo; exact lt_irrefl _ hlo
  · have hhi := one_lt_gmSeries_hi; rw [← h, gmSeries_gmC] at hhi; exact lt_irrefl _ hhi

private theorem gmC_pos : 0 < gmC := lt_trans (by norm_num) gmC_mem_Ioo.1

/-- The limiting win-probability integral `I(c) = ∫_0^1 ∫_0^1 exp(-c v / (1 - v t)) dt dv`. -/
@[expose] noncomputable def gmLimIntegral (c : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
    if v * t < 1 then Real.exp (-c * v / (1 - v * t)) else 0

/-- The Gilbert–Mosteller constant `c_GM ≈ 0.580164…`, the limiting optimal win probability in the
full-information secretary problem. -/
@[expose] noncomputable def gilbertMostellerConst : ℝ :=
  gmLimIntegral gmC

private theorem gmSum_exp_neg_div (d : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    gmSum k (Real.exp (-d / (k : ℝ))) =
      (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, gmIntegrand d ((j : ℝ) / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold gmSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have hdiv_ne : (j : ℝ) / (k : ℝ) ≠ 0 := (div_pos hjpos hkpos).ne'
  rw [gmIntegrand_eq_div hdiv_ne, ← Real.exp_natCast_mul, ← Real.exp_neg]
  have hexp_arg : -((j : ℝ) * (-d / (k : ℝ))) = d * ((j : ℝ) / (k : ℝ)) := by ring
  rw [hexp_arg]
  field_simp [hkpos.ne', hjpos.ne']

private theorem exp_neg_gmC_div_lt_gmThreshold {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-gmC / (k : ℝ)) < gmThreshold k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp_pos : 0 < Real.exp (-gmC / (k : ℝ)) := Real.exp_pos _
  have htr_pos : 0 < gmThreshold k := lt_of_lt_of_le (by norm_num) (gmThreshold_mem_Ico hk).1
  have hgt1 : 1 < gmSum k (Real.exp (-gmC / (k : ℝ))) := by
    rw [← gmSeries_gmC, gmSum_exp_neg_div gmC hk, gmSeries_eq]
    have hpart : ∫ x in (0 : ℝ)..1, gmIntegrand gmC x =
        ∑ j ∈ Finset.Icc 1 k,
          ∫ x in (((j - 1 : ℕ) : ℝ) / (k : ℝ))..((j : ℝ) / (k : ℝ)), gmIntegrand gmC x := by
      rw [show Finset.Icc 1 k = (Finset.range k).image (· + 1) from by
        ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
        · intro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega]
      rw [Finset.sum_image (by intro x _ y _ h; dsimp at h; omega)]
      have htel := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (a := fun i : ℕ => (i : ℝ) / (k : ℝ)) (f := gmIntegrand gmC) (n := k) fun i _ =>
          (gmIntegrand_continuous gmC).intervalIntegrable _ _
      simp only [Nat.cast_zero, zero_div, div_self hkpos.ne'] at htel
      rw [← htel]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hlt : ((j - 1 : ℕ) : ℝ) / (k : ℝ) < (j : ℝ) / (k : ℝ) := by
      gcongr; exact_mod_cast (show j - 1 < j by omega)
    have hlen : (j : ℝ) / (k : ℝ) - ((j - 1 : ℕ) : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
      rw [Nat.cast_sub hj1, Nat.cast_one]; ring
    calc ∫ x in (((j - 1 : ℕ) : ℝ) / (k : ℝ))..((j : ℝ) / (k : ℝ)), gmIntegrand gmC x
        < ∫ _ in (((j - 1 : ℕ) : ℝ) / (k : ℝ))..((j : ℝ) / (k : ℝ)),
            gmIntegrand gmC ((j : ℝ) / (k : ℝ)) := by
          refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt
            (gmIntegrand_continuous gmC).continuousOn continuousOn_const
            (fun x hx => (gmIntegrand_strictMono_x gmC_pos).monotone hx.2)
            ⟨(((j - 1 : ℕ) : ℝ) / (k : ℝ) + (j : ℝ) / (k : ℝ)) / 2,
              ⟨by linarith, by linarith⟩,
              gmIntegrand_strictMono_x gmC_pos (by linarith)⟩
      _ = 1 / (k : ℝ) * gmIntegrand gmC ((j : ℝ) / (k : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
  by_contra hle
  push Not at hle
  have hanti : gmSum k (Real.exp (-gmC / (k : ℝ))) ≤ gmSum k (gmThreshold k) := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact (gmSum_strictAntiOn hk htr_pos hexp_pos hlt).le
  rw [gmSum_gmThreshold hk] at hanti
  linarith

private theorem eventually_gmThreshold_lt_exp {c' : ℝ} (hc0 : 0 < c') (hc' : c' < gmC) :
    ∀ᶠ k : ℕ in atTop, gmThreshold k < Real.exp (-c' / (k : ℝ)) := by
  have hgap : 0 < 1 - gmSeries c' := by
    rw [← gmSeries_gmC]
    exact sub_pos.mpr (gmSeries_strictMono hc0.le gmC_pos.le hc')
  obtain ⟨K, hK⟩ := exists_nat_gt (gmIntegrand c' 1 / (1 - gmSeries c'))
  filter_upwards [eventually_ge_atTop (max K 1)] with k hk
  have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left K 1).trans hk
  have hexp_pos : 0 < Real.exp (-c' / (k : ℝ)) := Real.exp_pos _
  have htr_pos : 0 < gmThreshold k := lt_of_lt_of_le (by norm_num) (gmThreshold_mem_Ico hk1).1
  have hlt1 : gmSum k (Real.exp (-c' / (k : ℝ))) < 1 := by
    rw [gmSum_exp_neg_div c' hk1]
    rw [show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp; omega), mul_add, div_self hkpos.ne']
    have hbody : (1 / (k : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (k - 1), gmIntegrand c' ((j : ℝ) / (k : ℝ)) ≤
        gmSeries c' := by
      rw [gmSeries_eq, Finset.mul_sum]
      have hpart : ∫ x in (0 : ℝ)..1, gmIntegrand c' x =
          (∫ x in (0 : ℝ)..(1 / (k : ℝ)), gmIntegrand c' x) +
            ∑ j ∈ Finset.Icc 1 (k - 1),
              ∫ x in ((j : ℝ) / (k : ℝ))..(((j + 1 : ℕ) : ℝ) / (k : ℝ)), gmIntegrand c' x := by
        have htel := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
          (a := fun i : ℕ => (i : ℝ) / (k : ℝ)) (f := gmIntegrand c') (n := k) fun i _ =>
            (gmIntegrand_continuous c').intervalIntegrable _ _
        simp only [Nat.cast_zero, zero_div, div_self hkpos.ne'] at htel
        rw [← htel]
        have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp)]
        simp
      rw [hpart]
      have h0nn : 0 ≤ ∫ x in (0 : ℝ)..(1 / (k : ℝ)), gmIntegrand c' x :=
        intervalIntegral.integral_nonneg (by positivity) fun x _ => gmIntegrand_nonneg hc0.le x
      have hsum_le :
          ∑ j ∈ Finset.Icc 1 (k - 1), 1 / (k : ℝ) * gmIntegrand c' ((j : ℝ) / (k : ℝ)) ≤
            ∑ j ∈ Finset.Icc 1 (k - 1),
              ∫ x in ((j : ℝ) / (k : ℝ))..(((j + 1 : ℕ) : ℝ) / (k : ℝ)), gmIntegrand c' x := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hlen : ((j + 1 : ℕ) : ℝ) / (k : ℝ) - (j : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
          push_cast; ring
        have hle_end : (j : ℝ) / (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by
          gcongr; exact_mod_cast Nat.le_succ j
        calc 1 / (k : ℝ) * gmIntegrand c' ((j : ℝ) / (k : ℝ))
            = ∫ _ in ((j : ℝ) / (k : ℝ))..(((j + 1 : ℕ) : ℝ) / (k : ℝ)),
                gmIntegrand c' ((j : ℝ) / (k : ℝ)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
          _ ≤ ∫ x in ((j : ℝ) / (k : ℝ))..(((j + 1 : ℕ) : ℝ) / (k : ℝ)), gmIntegrand c' x :=
              intervalIntegral.integral_mono_on hle_end intervalIntegrable_const
                ((gmIntegrand_continuous c').intervalIntegrable _ _) fun x hx =>
                  (gmIntegrand_strictMono_x hc0).monotone hx.1
      linarith
    have htail : 1 / (k : ℝ) * gmIntegrand c' 1 < 1 - gmSeries c' := by
      have h1 : gmIntegrand c' 1 / (1 - gmSeries c') < (k : ℝ) := lt_of_lt_of_le hK hkK
      rw [div_lt_iff₀ hgap] at h1
      rw [one_div_mul_eq_div, div_lt_iff₀ hkpos]
      linarith
    linarith
  by_contra hle
  push Not at hle
  have hanti : gmSum k (gmThreshold k) ≤ gmSum k (Real.exp (-c' / (k : ℝ))) := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact (gmSum_strictAntiOn hk1 hexp_pos htr_pos hlt).le
  rw [gmSum_gmThreshold hk1] at hanti
  linarith

private noncomputable def gmKernel (d v t : ℝ) : ℝ :=
  if v * t < 1 then Real.exp (-d * v / (1 - v * t)) else 0

private noncomputable def gmInner (d v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, gmKernel d v t

private theorem gmKernel_nonneg (d v t : ℝ) : 0 ≤ gmKernel d v t := by
  unfold gmKernel
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem gmKernel_le_one {d : ℝ} (hd : 0 ≤ d) {v t : ℝ} (hv : 0 ≤ v) (_ht : 0 ≤ t) :
    gmKernel d v t ≤ 1 := by
  unfold gmKernel
  split_ifs with h
  · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
  · exact zero_le_one

private theorem gmKernel_anti_t {d : ℝ} (hd : 0 ≤ d) {v : ℝ} (hv : 0 ≤ v) :
    AntitoneOn (gmKernel d v) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  unfold gmKernel
  split_ifs with h1 h2
  · refine Real.exp_le_exp.mpr ?_
    have hd1 : 0 < 1 - v * t₁ := by linarith
    have hd2 : 0 < 1 - v * t₂ := by linarith
    have hden : 1 - v * t₂ ≤ 1 - v * t₁ := by nlinarith
    have hdv : 0 ≤ d * v := mul_nonneg hd hv
    rw [div_le_div_iff₀ hd2 hd1]
    nlinarith
  · exfalso; exact h2 (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hv) h1)
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem gmKernel_anti_v {d : ℝ} (hd : 0 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (fun v => gmKernel d v t) (Set.Icc 0 1) := by
  intro v₁ hv₁ v₂ hv₂ hle
  dsimp only
  unfold gmKernel
  split_ifs with h1 h2
  · refine Real.exp_le_exp.mpr ?_
    have hd1 : 0 < 1 - v₁ * t := by linarith
    have hd2 : 0 < 1 - v₂ * t := by linarith
    rw [div_le_div_iff₀ hd2 hd1]
    have hdiff : -d * v₁ * (1 - v₂ * t) - -d * v₂ * (1 - v₁ * t) = d * (v₂ - v₁) := by ring
    nlinarith
  · exfalso; exact h2 (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle ht) h1)
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem gmKernel_intervalIntegrable_t {d : ℝ} (hd : 0 ≤ d) {v : ℝ} (hv : 0 ≤ v) :
    IntervalIntegrable (gmKernel d v) volume 0 1 := by
  have h := gmKernel_anti_t hd hv
  rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h
  exact h.intervalIntegrable

private theorem gmInner_anti_v {d : ℝ} (hd : 0 ≤ d) : AntitoneOn (gmInner d) (Set.Icc 0 1) := by
  intro v₁ hv₁ v₂ hv₂ hle
  exact intervalIntegral.integral_mono_on zero_le_one
    (gmKernel_intervalIntegrable_t hd hv₂.1) (gmKernel_intervalIntegrable_t hd hv₁.1)
    fun t ht => gmKernel_anti_v hd ht.1 hv₁ hv₂ hle

private theorem gmInner_intervalIntegrable {d : ℝ} (hd : 0 ≤ d) :
    IntervalIntegrable (gmInner d) volume 0 1 := by
  have h := gmInner_anti_v hd
  rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h
  exact h.intervalIntegrable

private theorem gmInner_bounds {d : ℝ} (hd : 0 ≤ d) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ gmInner d v ∧ gmInner d v ≤ 1 := by
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun t _ => gmKernel_nonneg d v t
  · calc gmInner d v ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one (gmKernel_intervalIntegrable_t hd hv)
            intervalIntegrable_const fun t ht => gmKernel_le_one hd hv ht.1
      _ = 1 := by simp

/-- Monotone right-Riemann sum bracket on `[0, 1]` for an antitone function bounded in `[0, 1]`. -/
private theorem antitone_riemann_bounds {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Icc 0 1))
    (h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) (h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in (0 : ℝ)..1, f x) - 1 / (m : ℝ) ≤
      (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, f ((j : ℝ) / (m : ℝ)) ∧
    (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, f ((j : ℝ) / (m : ℝ)) ≤
      ∫ x in (0 : ℝ)..1, f x := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hint_sub (i : ℕ) (hi : i < m) :
      IntervalIntegrable f volume ((i : ℝ) / (m : ℝ)) (((i + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    have hle : (i : ℝ) / (m : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (m : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ i
    refine (hf.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hle]
    intro x hx
    exact ⟨le_trans (by positivity) hx.1,
      hx.2.trans ((div_le_one hmpos).mpr (by exact_mod_cast hi))⟩
  have hpart : ∫ x in (0 : ℝ)..1, f x =
      ∑ j ∈ Finset.Icc 1 m,
        ∫ x in (((j - 1 : ℕ) : ℝ) / (m : ℝ))..((j : ℝ) / (m : ℝ)), f x := by
    rw [show Finset.Icc 1 m = (Finset.range m).image (· + 1) from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
      · intro ⟨ha, hb⟩; exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega]
    rw [Finset.sum_image (by intro x _ y _ h; dsimp at h; omega)]
    have htel := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun i : ℕ => (i : ℝ) / (m : ℝ)) (f := f) (n := m) hint_sub
    simp only [Nat.cast_zero, zero_div, div_self hmpos.ne'] at htel
    rw [← htel]
    exact Finset.sum_congr rfl fun i _ => by simp
  constructor
  · have hleft : ∫ x in (0 : ℝ)..1, f x ≤
        (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, f (((j - 1 : ℕ) : ℝ) / (m : ℝ)) := by
      rw [hpart, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      have hle : ((j - 1 : ℕ) : ℝ) / (m : ℝ) ≤ (j : ℝ) / (m : ℝ) := by
        gcongr; exact_mod_cast Nat.sub_le j 1
      have hlen : (j : ℝ) / (m : ℝ) - ((j - 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
        rw [Nat.cast_sub hj1, Nat.cast_one]; ring
      calc ∫ x in (((j - 1 : ℕ) : ℝ) / (m : ℝ))..((j : ℝ) / (m : ℝ)), f x
          ≤ ∫ _ in (((j - 1 : ℕ) : ℝ) / (m : ℝ))..((j : ℝ) / (m : ℝ)),
              f (((j - 1 : ℕ) : ℝ) / (m : ℝ)) := by
            refine intervalIntegral.integral_mono_on hle
              (by simpa [Nat.sub_add_cancel hj1] using hint_sub (j - 1) (by omega))
              intervalIntegrable_const fun x hx => ?_
            exact hf ⟨by positivity, (div_le_one hmpos).mpr (by
                exact_mod_cast (show j - 1 ≤ m by omega))⟩
              ⟨le_trans (by positivity) hx.1,
                hx.2.trans ((div_le_one hmpos).mpr (by exact_mod_cast hjm))⟩ hx.1
        _ = 1 / (m : ℝ) * f (((j - 1 : ℕ) : ℝ) / (m : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    have hshift :
        (∑ j ∈ Finset.Icc 1 m, f (((j - 1 : ℕ) : ℝ) / (m : ℝ))) -
          (∑ j ∈ Finset.Icc 1 m, f ((j : ℝ) / (m : ℝ))) = f 0 - f 1 := by
      rw [← Finset.sum_sub_distrib,
        show Finset.Icc 1 m = (Finset.range m).image (· + 1) from by
          ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
          · intro ⟨ha, hb⟩; exact ⟨j - 1, by omega, by omega⟩
          · rintro ⟨i, hi, rfl⟩; omega,
        Finset.sum_image (by intro x _ y _ h; dsimp at h; omega)]
      have htel := Finset.sum_range_sub (fun i : ℕ => -f ((i : ℝ) / (m : ℝ))) m
      simp only [Nat.cast_zero, zero_div, div_self hmpos.ne'] at htel
      have hrew : ∑ x ∈ Finset.range m,
            (f (((x + 1 - 1 : ℕ) : ℝ) / (m : ℝ)) - f (((x + 1 : ℕ) : ℝ) / (m : ℝ))) =
          ∑ x ∈ Finset.range m, (-f (((x + 1 : ℕ) : ℝ) / (m : ℝ)) - -f ((x : ℝ) / (m : ℝ))) :=
        Finset.sum_congr rfl fun x _ => by simp; ring
      rw [hrew, htel]; ring
    have hdiff_le : f 0 - f 1 ≤ 1 := by
      linarith [h1 0 ⟨le_rfl, zero_le_one⟩, h0 1 ⟨zero_le_one, le_rfl⟩]
    have hmul_le : (1 / (m : ℝ)) * (f 0 - f 1) ≤ 1 / (m : ℝ) := by
      calc (1 / (m : ℝ)) * (f 0 - f 1) ≤ (1 / (m : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ = 1 / (m : ℝ) := mul_one _
    linarith [show (1 / (m : ℝ)) * (f 0 - f 1) =
        (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, f (((j - 1 : ℕ) : ℝ) / (m : ℝ)) -
        (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, f ((j : ℝ) / (m : ℝ)) by rw [← mul_sub, hshift]]
  · rw [hpart, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hle : ((j - 1 : ℕ) : ℝ) / (m : ℝ) ≤ (j : ℝ) / (m : ℝ) := by
      gcongr; exact_mod_cast Nat.sub_le j 1
    have hlen : (j : ℝ) / (m : ℝ) - ((j - 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
      rw [Nat.cast_sub hj1, Nat.cast_one]; ring
    calc 1 / (m : ℝ) * f ((j : ℝ) / (m : ℝ))
        = ∫ _ in (((j - 1 : ℕ) : ℝ) / (m : ℝ))..((j : ℝ) / (m : ℝ)), f ((j : ℝ) / (m : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      _ ≤ ∫ x in (((j - 1 : ℕ) : ℝ) / (m : ℝ))..((j : ℝ) / (m : ℝ)), f x := by
          refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
            (by simpa [Nat.sub_add_cancel hj1] using hint_sub (j - 1) (by omega)) fun x hx => ?_
          exact hf ⟨le_trans (by positivity) hx.1,
              hx.2.trans ((div_le_one hmpos).mpr (by exact_mod_cast hjm))⟩
            ⟨by positivity, (div_le_one hmpos).mpr (by exact_mod_cast hjm)⟩ hx.2

/-- The exponential double sum appearing when replacing `t_k` by `exp (-d / k)` in the exact
formula for `gmValue n 0`. -/
private noncomputable def gmExpSum (d : ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ k ∈ Finset.Icc 1 (n - 1),
      ∑ j ∈ Finset.Icc 1 k, Real.exp (-d * ((n - j : ℕ) : ℝ) / (k : ℝ)) / ((n - j : ℕ) : ℝ)

private theorem gmExpSum_bounds {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (hn : 2 ≤ n) :
    gmLimIntegral d - (3 + Real.log (n : ℝ)) / (n : ℝ) ≤ gmExpSum d n ∧
      gmExpSum d n ≤ gmLimIntegral d := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Swap the order of summation: m = n - j ∈ [1, n - 1], then k ∈ [n - m, n - 1].
  have hswap : gmExpSum d n =
      (1 / (n : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (n - 1),
          (1 / (m : ℝ)) *
            ∑ j ∈ Finset.Icc 1 m,
              gmKernel d ((m : ℝ) / (n : ℝ)) ((j : ℝ) / (m : ℝ)) := by
    unfold gmExpSum
    congr 1
    let S := (Finset.Icc 1 (n - 1)).sigma fun k => Finset.Icc 1 k
    let T := (Finset.Icc 1 (n - 1)).sigma fun m => Finset.Icc 1 m
    have h1 :
        ∑ k ∈ Finset.Icc 1 (n - 1),
          ∑ j ∈ Finset.Icc 1 k,
            Real.exp (-d * ((n - j : ℕ) : ℝ) / (k : ℝ)) / ((n - j : ℕ) : ℝ) =
        ∑ p ∈ S, Real.exp (-d * ((n - p.2 : ℕ) : ℝ) / (p.1 : ℝ)) / ((n - p.2 : ℕ) : ℝ) :=
      (Finset.sum_sigma (Finset.Icc 1 (n - 1)) (fun k => Finset.Icc 1 k)
        (fun p => Real.exp (-d * ((n - p.2 : ℕ) : ℝ) / (p.1 : ℝ)) / ((n - p.2 : ℕ) : ℝ))).symm
    have h2 :
        ∑ m ∈ Finset.Icc 1 (n - 1),
          (1 / (m : ℝ)) *
            ∑ j ∈ Finset.Icc 1 m,
              gmKernel d ((m : ℝ) / (n : ℝ)) ((j : ℝ) / (m : ℝ)) =
        ∑ q ∈ T,
          (1 / (q.1 : ℝ)) * gmKernel d ((q.1 : ℝ) / (n : ℝ)) ((q.2 : ℝ) / (q.1 : ℝ)) := by
      simp_rw [Finset.mul_sum]
      exact (Finset.sum_sigma (Finset.Icc 1 (n - 1)) (fun m => Finset.Icc 1 m)
        (fun q => (1 / (q.1 : ℝ)) * gmKernel d ((q.1 : ℝ) / (n : ℝ)) ((q.2 : ℝ) / (q.1 : ℝ)))).symm
    rw [h1, h2]
    -- Bijection (k, j) ↦ (n - j, n - k) from S to T.
    refine Finset.sum_bij (fun p _ => ⟨n - p.2, n - p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, j⟩ hp
      simp only [S, T, Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      omega
    · intro ⟨k₁, j₁⟩ h₁ ⟨k₂, j₂⟩ h₂ heq
      simp only [S, Finset.mem_sigma, Finset.mem_Icc] at h₁ h₂
      have hm : n - j₁ = n - j₂ := congrArg Sigma.fst heq
      have hk : n - k₁ = n - k₂ := by
        simp only [Sigma.ext_iff, heq_eq_eq] at heq
        exact heq.2
      have hjeq : j₁ = j₂ := by omega
      have hkeq : k₁ = k₂ := by omega
      subst hjeq; subst hkeq; rfl
    · intro ⟨m, r⟩ hq
      simp only [T, Finset.mem_sigma, Finset.mem_Icc] at hq
      exact ⟨⟨n - r, n - m⟩, by simp only [S, Finset.mem_sigma, Finset.mem_Icc]; omega,
        Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))⟩
    · intro ⟨k, j⟩ hp
      simp only [S, Finset.mem_sigma, Finset.mem_Icc] at hp
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hmpos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - j by omega)
      have hlt : ((n - j : ℕ) : ℝ) / (n : ℝ) * (((n - k : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) < 1 := by
        have h1 : ((n - j : ℕ) : ℝ) / (n : ℝ) * (((n - k : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) =
            ((n - k : ℕ) : ℝ) / (n : ℝ) := by field_simp [hmpos.ne']
        rw [h1, div_lt_one hnpos]
        exact_mod_cast (show n - k < n by omega)
      unfold gmKernel
      simp only [hlt, ↓reduceIte]
      have hden : 1 - ((n - j : ℕ) : ℝ) / (n : ℝ) * (((n - k : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) =
          (k : ℝ) / (n : ℝ) := by
        have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        rw [hnk]; field_simp [hmpos.ne', hnpos.ne']; ring
      rw [hden]
      have harg : -d * (((n - j : ℕ) : ℝ) / (n : ℝ)) / ((k : ℝ) / (n : ℝ)) =
          -d * ((n - j : ℕ) : ℝ) / (k : ℝ) := by field_simp [hnpos.ne', hkpos.ne']
      rw [harg]; ring
  rw [hswap]
  have hinner_bd (m : ℕ) (hm : m ∈ Finset.Icc 1 (n - 1)) :
      gmInner d ((m : ℝ) / (n : ℝ)) - 1 / (m : ℝ) ≤
        (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
          gmKernel d ((m : ℝ) / (n : ℝ)) ((j : ℝ) / (m : ℝ)) ∧
      (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
          gmKernel d ((m : ℝ) / (n : ℝ)) ((j : ℝ) / (m : ℝ)) ≤
        gmInner d ((m : ℝ) / (n : ℝ)) := by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hv : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
    exact antitone_riemann_bounds (gmKernel_anti_t hd hv)
      (fun t _ => gmKernel_nonneg d _ t)
      (fun t ht => gmKernel_le_one hd hv ht.1) hm1
  have houter := antitone_riemann_bounds (gmInner_anti_v hd)
    (fun v hv => (gmInner_bounds hd hv.1).1)
    (fun v hv => (gmInner_bounds hd hv.1).2) (show 1 ≤ n by omega)
  have hlim_eq : gmLimIntegral d = ∫ v in (0 : ℝ)..1, gmInner d v := rfl
  rw [hlim_eq]
  have hsplit_n : ∑ m ∈ Finset.Icc 1 n, gmInner d ((m : ℝ) / (n : ℝ)) =
      gmInner d 1 + ∑ m ∈ Finset.Icc 1 (n - 1), gmInner d ((m : ℝ) / (n : ℝ)) := by
    rw [show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp; omega), div_self hnpos.ne']
  have h1_nn : 0 ≤ gmInner d 1 := (gmInner_bounds hd zero_le_one).1
  have h1_le : gmInner d 1 ≤ 1 := (gmInner_bounds hd zero_le_one).2
  constructor
  · have hharm : ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (n : ℝ) := by
      rw [show Finset.Icc 1 (n - 1) = insert 1 (Finset.Ico 2 n) from by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega]
      rw [Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, div_one]
      have hlog_le : ∑ m ∈ Finset.Ico 2 n, (1 : ℝ) / (m : ℝ) ≤ Real.log (n : ℝ) := by
        have hstep : ∑ m ∈ Finset.Ico 2 n, (1 : ℝ) / (m : ℝ) ≤
            ∑ m ∈ Finset.Ico 2 n, (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
          have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hm_pos hm1_pos)
          rw [Real.log_div hm_pos.ne' hm1_pos.ne', inv_div] at hlog
          have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have heq : 1 - ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
            rw [hsub]; field_simp [hm_pos.ne']; ring
          linarith
        have htel : ∑ m ∈ Finset.Ico 2 n, (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) =
            Real.log ((n - 1 : ℕ) : ℝ) := by
          rw [show Finset.Ico 2 n = (Finset.range (n - 2)).image (· + 2) from by
            ext j; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]; constructor
            · intro ⟨h1, h2⟩; exact ⟨j - 2, by omega, by omega⟩
            · rintro ⟨i, hi, rfl⟩; omega]
          rw [Finset.sum_image (by intro x _ y _ h; dsimp at h; omega)]
          have hsum := Finset.sum_range_sub (fun i : ℕ => Real.log ((i + 1 : ℕ) : ℝ)) (n - 2)
          have hrew : ∑ x ∈ Finset.range (n - 2),
              (Real.log (((x + 2 : ℕ) : ℝ)) - Real.log (((x + 2 - 1 : ℕ) : ℝ))) =
            ∑ x ∈ Finset.range (n - 2),
              (Real.log (((x + 1 + 1 : ℕ) : ℝ)) - Real.log (((x + 1 : ℕ) : ℝ))) :=
            Finset.sum_congr rfl fun x _ => by
              simp only [show x + 2 - 1 = x + 1 by omega, show x + 2 = x + 1 + 1 by omega]
          rw [hrew, hsum]
          simp only [zero_add, Nat.cast_one, Real.log_one, sub_zero]
          congr 2; omega
        exact (hstep.trans (le_of_eq htel)).trans (Real.log_le_log
          (by exact_mod_cast (show 0 < n - 1 by omega)) (by exact_mod_cast Nat.sub_le n 1))
      linarith
    have hsum_lo :
        (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 (n - 1), gmInner d ((m : ℝ) / (n : ℝ)) -
          (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (m : ℝ) ≤
        (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 (n - 1),
          (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
            gmKernel d ((m : ℝ) / (n : ℝ)) ((j : ℝ) / (m : ℝ)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => (hinner_bd m hm).1)
        (by positivity)
    have h1 := houter.1
    rw [hsplit_n, mul_add] at h1
    have hmul_harm : (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (m : ℝ) ≤
        (1 + Real.log (n : ℝ)) / (n : ℝ) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hharm hnpos.le
    have hmul_g1 : 1 / (n : ℝ) * gmInner d 1 ≤ 1 / (n : ℝ) := by
      calc 1 / (n : ℝ) * gmInner d 1 ≤ 1 / (n : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = 1 / (n : ℝ) := mul_one _
    have hdiv_add : (3 + Real.log (n : ℝ)) / (n : ℝ) =
        1 / (n : ℝ) + 1 / (n : ℝ) + (1 + Real.log (n : ℝ)) / (n : ℝ) := by ring
    linarith
  · calc (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 (n - 1),
            (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
              gmKernel d ((m : ℝ) / (n : ℝ)) ((j : ℝ) / (m : ℝ))
        ≤ (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 (n - 1), gmInner d ((m : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => (hinner_bd m hm).2)
            (by positivity)
      _ ≤ (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 n, gmInner d ((m : ℝ) / (n : ℝ)) := by
          rw [hsplit_n, mul_add]
          have : 0 ≤ 1 / (n : ℝ) * gmInner d 1 := mul_nonneg (by positivity) h1_nn
          linarith
      _ ≤ ∫ v in (0 : ℝ)..1, gmInner d v := houter.2

private theorem tendsto_gmExpSum {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (gmExpSum d) atTop (nhds (gmLimIntegral d)) := by
  have hlog : Tendsto (fun n : ℕ => (3 + Real.log (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (3 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      have hsqrt := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
      exact (hsqrt.comp tendsto_natCast_atTop_atTop).congr fun n => by simp
    have h3 := h1.add h2
    simp only [add_zero] at h3
    exact h3.congr fun n => by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => gmLimIntegral d - (3 + Real.log (n : ℝ)) / (n : ℝ))
    (h := fun _ => gmLimIntegral d)
    (by simpa using tendsto_const_nhds.sub hlog) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (gmExpSum_bounds hd hn).1
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (gmExpSum_bounds hd hn).2

private theorem gmLimIntegral_sub_le {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hle : c₁ ≤ c₂)
    (hdiff : c₂ - c₁ ≤ 1) :
    0 ≤ gmLimIntegral c₁ - gmLimIntegral c₂ ∧
      gmLimIntegral c₁ - gmLimIntegral c₂ ≤ 2 * Real.sqrt (c₂ - c₁) := by
  have hmono_k (v t : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t) : gmKernel c₂ v t ≤ gmKernel c₁ v t := by
    unfold gmKernel
    split_ifs with h
    · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) (by linarith))
    · exact le_rfl
  have hmono_i (v : ℝ) (hv : 0 ≤ v) : gmInner c₂ v ≤ gmInner c₁ v :=
    intervalIntegral.integral_mono_on zero_le_one (gmKernel_intervalIntegrable_t (hc₁.trans hle) hv)
      (gmKernel_intervalIntegrable_t hc₁ hv) fun t ht => hmono_k v t hv ht.1
  constructor
  · exact sub_nonneg.mpr (intervalIntegral.integral_mono_on zero_le_one
      (gmInner_intervalIntegrable (hc₁.trans hle)) (gmInner_intervalIntegrable hc₁)
      fun v hv => hmono_i v hv.1)
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · set δ : ℝ := Real.sqrt (c₂ - c₁)
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
      have hδ_le1 : δ ≤ 1 := Real.sqrt_le_one.mpr hdiff
      have hδ_sq : δ ^ 2 = c₂ - c₁ := Real.sq_sqrt (sub_nonneg.mpr hle)
      have hsplit (c : ℝ) (hc : 0 ≤ c) :
          gmLimIntegral c = (∫ v in (0 : ℝ)..(1 - δ), gmInner c v) +
            ∫ v in (1 - δ)..1, gmInner c v := by
        have hint := gmInner_anti_v hc
        have h1 : IntervalIntegrable (gmInner c) volume 0 (1 - δ) :=
          (hint.mono (Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩
            ⟨by linarith, by linarith⟩)).intervalIntegrable
        have h2 : IntervalIntegrable (gmInner c) volume (1 - δ) 1 :=
          (hint.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
            ⟨zero_le_one, le_rfl⟩)).intervalIntegrable
        exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
      rw [hsplit c₁ hc₁, hsplit c₂ (hc₁.trans hle)]
      have htail : (∫ v in (1 - δ)..1, gmInner c₁ v) - (∫ v in (1 - δ)..1, gmInner c₂ v) ≤ δ := by
        have hupper : ∫ v in (1 - δ)..1, gmInner c₁ v ≤ δ := by
          calc ∫ v in (1 - δ)..1, gmInner c₁ v
              ≤ ∫ _ in (1 - δ)..1, (1 : ℝ) :=
                intervalIntegral.integral_mono_on (by linarith)
                  ((gmInner_anti_v hc₁).mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
                    ⟨zero_le_one, le_rfl⟩)).intervalIntegrable
                  intervalIntegrable_const fun v hv => (gmInner_bounds hc₁ (by linarith [hv.1])).2
            _ = δ := by simp
        have hlower : 0 ≤ ∫ v in (1 - δ)..1, gmInner c₂ v :=
          intervalIntegral.integral_nonneg (by linarith) fun v hv =>
            (gmInner_bounds (hc₁.trans hle) (by linarith [hv.1])).1
        linarith
      have hmain : (∫ v in (0 : ℝ)..(1 - δ), gmInner c₁ v) -
          (∫ v in (0 : ℝ)..(1 - δ), gmInner c₂ v) ≤ δ := by
        have hint1 : IntervalIntegrable (gmInner c₁) volume 0 (1 - δ) :=
          ((gmInner_anti_v hc₁).mono (Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩
            ⟨by linarith, by linarith⟩)).intervalIntegrable
        have hint2 : IntervalIntegrable (gmInner c₂) volume 0 (1 - δ) :=
          ((gmInner_anti_v (hc₁.trans hle)).mono (Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩
            ⟨by linarith, by linarith⟩)).intervalIntegrable
        rw [← intervalIntegral.integral_sub hint1 hint2]
        calc ∫ v in (0 : ℝ)..(1 - δ), (gmInner c₁ v - gmInner c₂ v)
            ≤ ∫ _ in (0 : ℝ)..(1 - δ), δ := by
              refine intervalIntegral.integral_mono_on (by linarith) (hint1.sub hint2)
                intervalIntegrable_const fun v hv => ?_
              unfold gmInner
              rw [← intervalIntegral.integral_sub (gmKernel_intervalIntegrable_t hc₁ hv.1)
                (gmKernel_intervalIntegrable_t (hc₁.trans hle) hv.1)]
              calc ∫ t in (0 : ℝ)..1, (gmKernel c₁ v t - gmKernel c₂ v t)
                  ≤ ∫ _ in (0 : ℝ)..1, δ := by
                    refine intervalIntegral.integral_mono_on zero_le_one
                      ((gmKernel_intervalIntegrable_t hc₁ hv.1).sub
                        (gmKernel_intervalIntegrable_t (hc₁.trans hle) hv.1))
                      intervalIntegrable_const fun t ht => ?_
                    have hvt : v * t ≤ 1 - δ := (mul_le_of_le_one_right hv.1 ht.2).trans hv.2
                    have hlt1 : v * t < 1 := by linarith
                    unfold gmKernel
                    simp only [hlt1, ↓reduceIte]
                    set u := v / (1 - v * t)
                    have hu_nn : 0 ≤ u := div_nonneg hv.1 (by linarith)
                    have hu_le : u ≤ 1 / δ := by
                      rw [div_le_div_iff₀ (by linarith) hδ_pos]
                      nlinarith [hv.2]
                    have hexp_diff : Real.exp (-c₁ * u) - Real.exp (-c₂ * u) ≤ (c₂ - c₁) * u := by
                      have h1 : Real.exp (-c₁ * u) ≤ 1 :=
                        Real.exp_le_one_iff.mpr (by nlinarith)
                      have h2 : 1 - (c₂ - c₁) * u ≤ Real.exp (-(c₂ - c₁) * u) := by
                        linarith [Real.add_one_le_exp (-(c₂ - c₁) * u)]
                      have hfac : Real.exp (-c₁ * u) - Real.exp (-c₂ * u) =
                          Real.exp (-c₁ * u) * (1 - Real.exp (-(c₂ - c₁) * u)) := by
                        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
                      rw [hfac]
                      have h3 : 1 - Real.exp (-(c₂ - c₁) * u) ≤ (c₂ - c₁) * u := by linarith
                      have h4 : 0 ≤ 1 - Real.exp (-(c₂ - c₁) * u) :=
                        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
                      nlinarith
                    have heq1 : -c₁ * v / (1 - v * t) = -c₁ * u := by ring
                    have heq2 : -c₂ * v / (1 - v * t) = -c₂ * u := by ring
                    rw [heq1, heq2]
                    calc Real.exp (-c₁ * u) - Real.exp (-c₂ * u)
                        ≤ (c₂ - c₁) * u := hexp_diff
                      _ ≤ (c₂ - c₁) * (1 / δ) := mul_le_mul_of_nonneg_left hu_le (by linarith)
                      _ = δ := by rw [← hδ_sq]; field_simp [hδ_pos.ne']
                _ = δ := by simp
          _ = (1 - δ) * δ := by simp
          _ ≤ δ := by nlinarith
      linarith

/-- **Gilbert–Mosteller asymptotic limit** ([GilbertMosteller1966]): as `n → ∞`, the optimal
full-information win probability `gmValue n 0` converges to `gilbertMostellerConst`. -/
theorem tendsto_gmValue_zero :
    Tendsto (fun n : ℕ => gmValue n 0) atTop (nhds gilbertMostellerConst) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Lower bound: gmValue n 0 ≥ gmExpSum gmC n for all n ≥ 1.
  have hlo : ∀ᶠ n : ℕ in atTop, gilbertMostellerConst - ε < gmValue n 0 := by
    have ht := (Metric.tendsto_atTop.mp (tendsto_gmExpSum gmC_pos.le)) ε hε
    obtain ⟨N, hN⟩ := ht
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hdist := hN n ((le_max_left N 1).trans hn)
    rw [Real.dist_eq, abs_lt] at hdist
    have hge : gmExpSum gmC n ≤ gmValue n 0 := by
      rw [gmValue_zero_eq_sum hn1]
      have h1pos : 0 ≤ 1 / (n : ℝ) := by positivity
      have hsum : gmExpSum gmC n ≤ (1 / (n : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) := by
        unfold gmExpSum
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
          Finset.sum_le_sum fun j _ => ?_) (by positivity)
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpow : Real.exp (-gmC * ((n - j : ℕ) : ℝ) / (k : ℝ)) ≤ gmThreshold k ^ (n - j) := by
          have heq : Real.exp (-gmC * ((n - j : ℕ) : ℝ) / (k : ℝ)) =
              (Real.exp (-gmC / (k : ℝ))) ^ (n - j) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
          rw [heq]
          exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_gmC_div_lt_gmThreshold hk1).le _
        exact div_le_div_of_nonneg_right hpow (by positivity)
      linarith
    unfold gilbertMostellerConst
    linarith [hdist.1]
  -- Upper bound: pick c' < gmC so gmLimIntegral c' < gmLimIntegral gmC + ε / 3.
  let δ : ℝ := min (gmC / 2) (min 1 ((ε / 6) ^ 2))
  have hδ_pos : 0 < δ := lt_min (by linarith [gmC_pos]) (lt_min zero_lt_one (by positivity))
  let c' : ℝ := gmC - δ
  have hc'_pos : 0 < c' := by
    have : δ ≤ gmC / 2 := min_le_left _ _
    linarith [gmC_pos]
  have hc'_lt : c' < gmC := by linarith
  have hdiff_le1 : gmC - c' ≤ 1 := by
    have : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hlim_close : gmLimIntegral c' ≤ gilbertMostellerConst + ε / 3 := by
    have hbd := (gmLimIntegral_sub_le hc'_pos.le hc'_lt.le hdiff_le1).2
    have hsqrt : Real.sqrt (gmC - c') ≤ ε / 6 := by
      have hsq : gmC - c' ≤ (ε / 6) ^ 2 := by
        have : δ ≤ (ε / 6) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      calc Real.sqrt (gmC - c') ≤ Real.sqrt ((ε / 6) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ε / 6 := Real.sqrt_sq (by positivity)
    unfold gilbertMostellerConst
    linarith
  have hhi : ∀ᶠ n : ℕ in atTop, gmValue n 0 < gilbertMostellerConst + ε := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_gmThreshold_lt_exp hc'_pos hc'_lt)
    obtain ⟨M, hM⟩ := exists_nat_gt ((1 + (K : ℝ) ^ 2) / (ε / 3))
    filter_upwards [eventually_ge_atTop (max (2 * K + 2) (M + K + 2))] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hK_lt_n : K < n := by omega
    have hsub_gt : (M : ℝ) < ((n - K : ℕ) : ℝ) := by exact_mod_cast (show M < n - K by omega)
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnk_pos : (0 : ℝ) < ((n - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - K by omega)
    rw [gmValue_zero_eq_sum hn1]
    have hsplit :
        ∑ k ∈ Finset.Icc 1 (n - 1),
          ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) =
        (∑ k ∈ (Finset.Icc 1 (n - 1)).filter (· < K),
          ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ)) +
        (∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k => ¬ k < K),
          ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit, mul_add]
    have hhead : (1 / (n : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (· < K),
            ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) ≤
        (K : ℝ) ^ 2 / ((n - K : ℕ) : ℝ) := by
      have hterm_le (k : ℕ) (hk : k ∈ (Finset.Icc 1 (n - 1)).filter (· < K)) :
          ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) ≤
            (K : ℝ) / ((n - K : ℕ) : ℝ) := by
        have hkK : k < K := (Finset.mem_filter.mp hk).2
        calc ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ)
            ≤ ∑ _j ∈ Finset.Icc 1 k, (1 : ℝ) / ((n - K : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
              have hpow1 : gmThreshold k ^ (n - j) ≤ 1 :=
                pow_le_one₀ (gmThreshold_nonneg k) (gmThreshold_lt_one k).le
              have hden : ((n - K : ℕ) : ℝ) ≤ ((n - j : ℕ) : ℝ) := by
                exact_mod_cast (show n - K ≤ n - j by omega)
              calc gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ)
                  ≤ 1 / ((n - j : ℕ) : ℝ) := div_le_div_of_nonneg_right hpow1 (by positivity)
                _ ≤ 1 / ((n - K : ℕ) : ℝ) := one_div_le_one_div_of_le hnk_pos hden
          _ = (k : ℝ) / ((n - K : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc]; simp [div_eq_mul_inv]
          _ ≤ (K : ℝ) / ((n - K : ℕ) : ℝ) := by gcongr
      have hcard : ((Finset.Icc 1 (n - 1)).filter (· < K)).card ≤ K := by
        calc ((Finset.Icc 1 (n - 1)).filter (· < K)).card
            ≤ (Finset.range K).card := Finset.card_le_card fun k hk =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          _ = K := Finset.card_range K
      calc (1 / (n : ℝ)) *
              ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (· < K),
                ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ)
          ≤ 1 * (((Finset.Icc 1 (n - 1)).filter (· < K)).card * ((K : ℝ) / ((n - K : ℕ) : ℝ))) := by
            refine mul_le_mul (by rw [div_le_one hnpos]; exact_mod_cast hn1) ?_
              (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ =>
                div_nonneg (pow_nonneg (gmThreshold_nonneg k) _) (by positivity)) zero_le_one
            calc ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (· < K),
                    ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ)
                ≤ ∑ _k ∈ (Finset.Icc 1 (n - 1)).filter (· < K), (K : ℝ) / ((n - K : ℕ) : ℝ) :=
                  Finset.sum_le_sum hterm_le
              _ = _ := by simp
        _ ≤ (K : ℝ) * ((K : ℝ) / ((n - K : ℕ) : ℝ)) := by
            rw [one_mul]; gcongr
        _ = (K : ℝ) ^ 2 / ((n - K : ℕ) : ℝ) := by ring
    have htail : (1 / (n : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k => ¬ k < K),
            ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) ≤
        gmLimIntegral c' := by
      calc (1 / (n : ℝ)) *
              ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k => ¬ k < K),
                ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ)
          ≤ (1 / (n : ℝ)) *
              ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k => ¬ k < K),
                ∑ j ∈ Finset.Icc 1 k,
                  Real.exp (-c' * ((n - j : ℕ) : ℝ) / (k : ℝ)) / ((n - j : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
              Finset.sum_le_sum fun j _ => ?_) (by positivity)
            have hkK : K ≤ k := not_lt.mp (Finset.mem_filter.mp hk).2
            have hpow : gmThreshold k ^ (n - j) ≤
                Real.exp (-c' * ((n - j : ℕ) : ℝ) / (k : ℝ)) := by
              have heq : Real.exp (-c' * ((n - j : ℕ) : ℝ) / (k : ℝ)) =
                  (Real.exp (-c' / (k : ℝ))) ^ (n - j) := by
                rw [← Real.exp_natCast_mul]; congr 1; ring
              rw [heq]
              exact pow_le_pow_left₀ (gmThreshold_nonneg k) (hK k hkK).le _
            exact div_le_div_of_nonneg_right hpow (by positivity)
        _ ≤ gmExpSum c' n := by
            unfold gmExpSum
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun k _ _ => Finset.sum_nonneg fun j _ =>
                div_nonneg (Real.exp_pos _).le (by positivity)) (by positivity)
        _ ≤ gmLimIntegral c' := (gmExpSum_bounds hc'_pos.le hn2).2
    have herr_small : 1 / (n : ℝ) + (K : ℝ) ^ 2 / ((n - K : ℕ) : ℝ) < ε / 3 := by
      have h1 : 1 / (n : ℝ) ≤ 1 / ((n - K : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hnk_pos (by exact_mod_cast Nat.sub_le n K)
      have h2 : (1 + (K : ℝ) ^ 2) / ((n - K : ℕ) : ℝ) < ε / 3 := by
        rw [div_lt_iff₀ hnk_pos]
        have hM' : (1 + (K : ℝ) ^ 2) / (ε / 3) < ((n - K : ℕ) : ℝ) := lt_trans hM hsub_gt
        rw [div_lt_iff₀ (by positivity)] at hM'
        linarith
      linarith [show 1 / ((n - K : ℕ) : ℝ) + (K : ℝ) ^ 2 / ((n - K : ℕ) : ℝ) =
        (1 + (K : ℝ) ^ 2) / ((n - K : ℕ) : ℝ) by ring]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlo.and hhi)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  obtain ⟨h1, h2⟩ := hN n hn
  exact ⟨by linarith, by linarith⟩

/-- For every `n ≥ 1`, the optimal full-information win probability is at least
`gilbertMostellerConst`. -/
theorem gilbertMostellerConst_le_gmValue_zero {n : ℕ} (hn : 1 ≤ n) :
    gilbertMostellerConst ≤ gmValue n 0 := by
  refine le_of_tendsto tendsto_gmValue_zero ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact gmValue_zero_antitoneOn hn (hn.trans hm) hm

/-! ### Finite-`M` reduction of `gmLimIntegral` and rigorous numeric bracket `(0.58, 0.581)` -/

/-- For every `c > 0` and `v ∈ (0, 1)`, the 1D substitution `w = v / (1 - v t)` transforms
`gmInner c v = ∫_0^1 exp(-c v / (1 - v t)) dt` into `∫_v^{v / (1 - v)} exp(-c w) / w² dw`. -/
private theorem gmInner_eq_integral_inv_sq {c v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    gmInner c v = ∫ w in v..(v / (1 - v)), Real.exp (-c * w) / w ^ 2 := by
  have h1mv : 0 < 1 - v := by linarith
  have hv_le : v ≤ v / (1 - v) := by
    rw [le_div_iff₀ h1mv]; nlinarith
  have hcongr : gmInner c v = ∫ t in (0 : ℝ)..1, Real.exp (-c * v / (1 - v * t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hlt : v * t < 1 := by nlinarith [ht.2]
    simp [gmKernel, hlt]
  rw [hcongr]
  let φ : ℝ → ℝ := fun w => 1 / v - 1 / w
  have hφ0 : φ v = 0 := by simp [φ]
  have hφ1 : φ (v / (1 - v)) = 1 := by
    simp only [φ]
    field_simp [hv0.ne', h1mv.ne']
    ring
  have hderiv : ∀ w ∈ Set.uIcc v (v / (1 - v)), HasDerivAt φ (1 / w ^ 2) w := by
    intro w hw
    rw [Set.uIcc_of_le hv_le] at hw
    have hw0 : w ≠ 0 := (lt_of_lt_of_le hv0 hw.1).ne'
    have h1 : HasDerivAt (fun u : ℝ => u⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw0
    have h2 : HasDerivAt (fun u : ℝ => 1 / v - u⁻¹) (0 - -(w ^ 2)⁻¹) w :=
      (hasDerivAt_const w (1 / v)).sub h1
    refine (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp [φ, one_div])).congr_deriv ?_
    ring
  have hcont_deriv : ContinuousOn (fun w : ℝ => 1 / w ^ 2) (Set.uIcc v (v / (1 - v))) := by
    rw [Set.uIcc_of_le hv_le]
    exact continuousOn_const.div (continuousOn_pow 2) fun w hw =>
      pow_ne_zero 2 (lt_of_lt_of_le hv0 hw.1).ne'
  have hcont_f : ContinuousOn (fun t : ℝ => Real.exp (-c * v / (1 - v * t)))
      (φ '' Set.uIcc v (v / (1 - v))) := by
    refine (Real.continuous_exp.comp_continuousOn ?_)
    refine continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_
    rintro t ⟨w, hw, rfl⟩
    rw [Set.uIcc_of_le hv_le] at hw
    have hw_pos : 0 < w := lt_of_lt_of_le hv0 hw.1
    have h1 : 1 - v * φ w = v / w := by simp only [φ]; field_simp [hv0.ne', hw_pos.ne']; ring
    rw [h1]
    exact (div_pos hv0 hw_pos).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := v) (b := v / (1 - v))
    (f := φ) (f' := fun w => 1 / w ^ 2)
    (g := fun t => Real.exp (-c * v / (1 - v * t))) hderiv hcont_deriv hcont_f
  rw [hφ0, hφ1] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun w hw => ?_
  rw [Set.uIcc_of_le hv_le] at hw
  have hw_pos : 0 < w := lt_of_lt_of_le hv0 hw.1
  have harg : -c * v / (1 - v * φ w) = -c * w := by
    simp only [φ]
    field_simp [hv0.ne', hw_pos.ne']
    ring
  dsimp only [Function.comp_apply]
  rw [harg]; ring

/-- Finite-cutoff `1D` approximation to `gmLimIntegral c`:
`gmFiniteIntegral c M = ∫_0^1 e^{-c w} / (1 + w) dw + ∫_1^M e^{-c w} / (w² (1 + w)) dw`. -/
private noncomputable def gmFiniteIntegral (c M : ℝ) : ℝ :=
  (∫ w in (0 : ℝ)..1, Real.exp (-c * w) / (1 + w)) +
    ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / (w ^ 2 * (1 + w))

/-- Finite-`M` Tonelli bracket on `(0, 1) × (0, M)`:
`gmFiniteIntegral c M ≤ gmLimIntegral c ≤ gmFiniteIntegral c M + e^{-c M} / (M (M + 1))`. -/
private theorem gmLimIntegral_finite_bracket {c M : ℝ} (hc : 0 < c) (hM : 1 < M) :
    gmFiniteIntegral c M ≤ gmLimIntegral c ∧
      gmLimIntegral c ≤ gmFiniteIntegral c M + Real.exp (-c * M) / (M * (M + 1)) := by
  have hM0 : 0 < M := lt_trans zero_lt_one hM
  let cut : ℝ := M / (M + 1)
  have hcut0 : 0 < cut := by positivity
  have hcut1 : cut < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  -- Express gmFiniteIntegral c M via Tonelli on Ioo 0 1 × Ioo 0 M.
  let F : ℝ × ℝ → ℝ≥0∞ := fun p =>
    if p.1 < p.2 ∧ p.2 < p.1 / (1 - p.1) then ENNReal.ofReal (Real.exp (-c * p.2) / p.2 ^ 2) else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd
          (measurable_fst.div (measurable_const.sub measurable_fst)))
    · exact ENNReal.measurable_ofReal.comp
        ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).div
          (measurable_snd.pow_const 2))
  have htonelli := lintegral_prod_symm F hF_meas.aemeasurable
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (ν := volume.restrict (Set.Ioo (0 : ℝ) M))
  -- Evaluate the w-outer integral (equals ENNReal.ofReal (gmFiniteIntegral c M)).
  have hW_side :
      ∫⁻ w in Set.Ioo (0 : ℝ) M, ∫⁻ v in Set.Ioo (0 : ℝ) 1, F (v, w) =
        ENNReal.ofReal (gmFiniteIntegral c M) := by
    have hinner (w : ℝ) (hw : w ∈ Set.Ioo (0 : ℝ) M) :
        ∫⁻ v in Set.Ioo (0 : ℝ) 1, F (v, w) =
          ENNReal.ofReal (if w ≤ 1 then Real.exp (-c * w) / (1 + w)
            else Real.exp (-c * w) / (w ^ 2 * (1 + w))) := by
      have hw0 : 0 < w := hw.1
      have hset_eq : {v : ℝ | v ∈ Set.Ioo (0 : ℝ) 1 ∧ v < w ∧ w < v / (1 - v)} =
          Set.Ioo (w / (1 + w)) (min w 1) := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_Ioo, lt_min_iff]
        constructor
        · rintro ⟨⟨hv0, hv1⟩, hvw, hwv⟩
          have h1mv : 0 < 1 - v := by linarith
          rw [lt_div_iff₀ h1mv] at hwv
          have hlb : w / (1 + w) < v := by
            rw [div_lt_iff₀ (by linarith)]; linarith
          exact ⟨hlb, hvw, hv1⟩
        · rintro ⟨hlb, hvw, hv1⟩
          have hv0 : 0 < v := lt_trans (div_pos hw0 (by linarith)) hlb
          have h1mv : 0 < 1 - v := by linarith
          rw [div_lt_iff₀ (by linarith)] at hlb
          refine ⟨⟨hv0, hv1⟩, hvw, ?_⟩
          rw [lt_div_iff₀ h1mv]; linarith
      have hind : ∫⁻ v in Set.Ioo (0 : ℝ) 1, F (v, w) =
          ∫⁻ v in Set.Ioo (w / (1 + w)) (min w 1),
            ENNReal.ofReal (Real.exp (-c * w) / w ^ 2) := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun v => ?_
        by_cases h1 : v ∈ Set.Ioo (0 : ℝ) 1 ∧ v < w ∧ w < v / (1 - v)
        · have h2 : v ∈ Set.Ioo (w / (1 + w)) (min w 1) := by rw [← hset_eq]; exact h1
          simp [Set.indicator, h1.1, h1.2, h2, F]
        · have h2 : v ∉ Set.Ioo (w / (1 + w)) (min w 1) := by rw [← hset_eq]; exact h1
          by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
          · have hnot : ¬ (v < w ∧ w < v / (1 - v)) := fun h => h1 ⟨hv, h⟩
            simp [Set.indicator, hv, h2, hnot, F]
          · simp [Set.indicator, hv, h2]
      rw [hind, setLIntegral_const, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      split_ifs with hw1
      · rw [min_eq_left hw1]
        field_simp [hw0.ne', (show 1 + w ≠ 0 by linarith)]; ring
      · rw [min_eq_right (le_of_not_ge hw1)]
        field_simp [hw0.ne', (show 1 + w ≠ 0 by linarith)]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
    have hsplit : Set.Ioo (0 : ℝ) M = Set.Ioc 0 1 ∪ Set.Ioo 1 M := by
      ext w; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hw1 : w ≤ 1
        · left; exact ⟨h1, hw1⟩
        · right; exact ⟨lt_of_not_ge hw1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, lt_of_le_of_lt h2 hM⟩
        · exact ⟨lt_trans zero_lt_one h1, h2⟩
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioo 1 M) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.1
    rw [hsplit, lintegral_union measurableSet_Ioo hdisj]
    have hpart1 : ∫⁻ w in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (if w ≤ 1 then Real.exp (-c * w) / (1 + w)
            else Real.exp (-c * w) / (w ^ 2 * (1 + w))) =
        ENNReal.ofReal (∫ w in (0 : ℝ)..1, Real.exp (-c * w) / (1 + w)) := by
      have hcongr : ∫⁻ w in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (if w ≤ 1 then Real.exp (-c * w) / (1 + w)
              else Real.exp (-c * w) / (w ^ 2 * (1 + w))) =
          ∫⁻ w in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-c * w) / (1 + w)) :=
        setLIntegral_congr_fun measurableSet_Ioc fun w hw => by simp only [hw.2, ↓reduceIte]
      rw [hcongr, intervalIntegral.integral_of_le zero_le_one]
      have hcont : ContinuousOn (fun w : ℝ => Real.exp (-c * w) / (1 + w)) (Set.Icc 0 1) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
          (continuousOn_const.add continuousOn_id) fun w hw => by linarith [hw.1]
      exact (ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
          exact div_nonneg (Real.exp_pos _).le (by linarith [hw.1]))).symm
    have hpart2 : ∫⁻ w in Set.Ioo (1 : ℝ) M,
          ENNReal.ofReal (if w ≤ 1 then Real.exp (-c * w) / (1 + w)
            else Real.exp (-c * w) / (w ^ 2 * (1 + w))) =
        ENNReal.ofReal (∫ w in (1 : ℝ)..M, Real.exp (-c * w) / (w ^ 2 * (1 + w))) := by
      have hcongr : ∫⁻ w in Set.Ioo (1 : ℝ) M,
            ENNReal.ofReal (if w ≤ 1 then Real.exp (-c * w) / (1 + w)
              else Real.exp (-c * w) / (w ^ 2 * (1 + w))) =
          ∫⁻ w in Set.Ioo (1 : ℝ) M, ENNReal.ofReal (Real.exp (-c * w) / (w ^ 2 * (1 + w))) :=
        setLIntegral_congr_fun measurableSet_Ioo fun w hw => by
          simp only [not_le.mpr hw.1, ↓reduceIte]
      rw [hcongr, setLIntegral_congr Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hM.le]
      have hcont : ContinuousOn (fun w : ℝ => Real.exp (-c * w) / (w ^ 2 * (1 + w)))
          (Set.Icc 1 M) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
          ((continuousOn_pow 2).mul (continuousOn_const.add continuousOn_id))
          fun w hw => mul_ne_zero (pow_ne_zero 2 (by linarith [hw.1])) (by linarith [hw.1])
      exact (ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
          exact div_nonneg (Real.exp_pos _).le
            (mul_nonneg (sq_nonneg w) (by linarith [hw.1])))).symm
    rw [hpart1, hpart2, ← ENNReal.ofReal_add
      (intervalIntegral.integral_nonneg zero_le_one fun w hw =>
        div_nonneg (Real.exp_pos _).le (by linarith [hw.1]))
      (intervalIntegral.integral_nonneg hM.le fun w hw =>
        div_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg w) (by linarith [hw.1])))]
    rfl
  -- Evaluate the v-outer integral: for v ∈ (0, 1), it equals ∫_v^{min(v/(1-v), M)} e^{-cw}/w² dw.
  have hV_inner (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
      ∫⁻ w in Set.Ioo (0 : ℝ) M, F (v, w) =
        ENNReal.ofReal (∫ w in v..(min (v / (1 - v)) M), Real.exp (-c * w) / w ^ 2) := by
    have hv0 : 0 < v := hv.1
    have hv1 : v < 1 := hv.2
    have h1mv : 0 < 1 - v := by linarith
    have hv_le_min : v ≤ min (v / (1 - v)) M :=
      le_min (by rw [le_div_iff₀ h1mv]; nlinarith) (hv1.le.trans hM.le)
    have hset_eq : {w : ℝ | w ∈ Set.Ioo (0 : ℝ) M ∧ v < w ∧ w < v / (1 - v)} =
        Set.Ioo v (min (v / (1 - v)) M) := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, lt_min_iff]
      exact ⟨fun ⟨⟨_, h2⟩, h3, h4⟩ => ⟨h3, h4, h2⟩,
        fun ⟨h1, h2, h3⟩ => ⟨⟨lt_trans hv0 h1, h3⟩, h1, h2⟩⟩
    have hind : ∫⁻ w in Set.Ioo (0 : ℝ) M, F (v, w) =
        ∫⁻ w in Set.Ioo v (min (v / (1 - v)) M), ENNReal.ofReal (Real.exp (-c * w) / w ^ 2) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun w => ?_
      by_cases h1 : w ∈ Set.Ioo (0 : ℝ) M ∧ v < w ∧ w < v / (1 - v)
      · have h2 : w ∈ Set.Ioo v (min (v / (1 - v)) M) := by rw [← hset_eq]; exact h1
        simp [Set.indicator, h1.1, h1.2, h2, F]
      · have h2 : w ∉ Set.Ioo v (min (v / (1 - v)) M) := by rw [← hset_eq]; exact h1
        by_cases hw : w ∈ Set.Ioo (0 : ℝ) M
        · have hnot : ¬ (v < w ∧ w < v / (1 - v)) := fun h => h1 ⟨hw, h⟩
          simp [Set.indicator, hw, h2, hnot, F]
        · simp [Set.indicator, hw, h2]
    rw [hind, setLIntegral_congr Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hv_le_min]
    have hcont : ContinuousOn (fun w : ℝ => Real.exp (-c * w) / w ^ 2)
        (Set.Icc v (min (v / (1 - v)) M)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
        (continuousOn_pow 2) fun w hw => pow_ne_zero 2 (lt_of_lt_of_le hv0 hw.1).ne'
    exact (ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        exact div_nonneg (Real.exp_pos _).le (sq_nonneg w))).symm
  -- Express gmLimIntegral c as a lintegral over Ioo 0 1.
  have hlim_lint : ENNReal.ofReal (gmLimIntegral c) =
      ∫⁻ v in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (gmInner c v) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    have hint : IntegrableOn (gmInner c) (Set.Ioc (0 : ℝ) 1) :=
      (gmInner_intervalIntegrable hc.le).1
    have hae : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] gmInner c := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact (gmInner_bounds hc.le hv.1.le).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint hae,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    rfl
  -- Compare inner integrals on Ioo 0 1: Fubini slice ≤ gmInner c v ≤ Fubini slice + tail.
  have hslice_le (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
      ∫ w in v..(min (v / (1 - v)) M), Real.exp (-c * w) / w ^ 2 ≤ gmInner c v ∧
      gmInner c v ≤
        (∫ w in v..(min (v / (1 - v)) M), Real.exp (-c * w) / w ^ 2) +
          if cut ≤ v then Real.exp (-c * M) / M else 0 := by
    have hv0 : 0 < v := hv.1
    have hv1 : v < 1 := hv.2
    have h1mv : 0 < 1 - v := by linarith
    rw [gmInner_eq_integral_inv_sq hv0 hv1]
    by_cases hcut : cut ≤ v
    · have hM_le : M ≤ v / (1 - v) := by
        rw [le_div_iff₀ h1mv]
        have : M ≤ v * (M + 1) := (div_le_iff₀ (by linarith)).mp hcut
        linarith
      rw [min_eq_right hM_le]
      simp only [hcut, ↓reduceIte]
      have hint1 : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / w ^ 2) volume v M :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
          (continuousOn_pow 2) fun w hw => by
            rw [Set.uIcc_of_le (hv1.le.trans hM.le)] at hw
            exact pow_ne_zero 2 (lt_of_lt_of_le hv0 hw.1).ne').intervalIntegrable
      have hint2 : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / w ^ 2)
          volume M (v / (1 - v)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
          (continuousOn_pow 2) fun w hw => by
            rw [Set.uIcc_of_le hM_le] at hw
            exact pow_ne_zero 2 (lt_of_lt_of_le hM0 hw.1).ne').intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have htail_nn : 0 ≤ ∫ w in M..(v / (1 - v)), Real.exp (-c * w) / w ^ 2 :=
        intervalIntegral.integral_nonneg hM_le fun w _ =>
          div_nonneg (Real.exp_pos _).le (sq_nonneg w)
      have htail_ub : ∫ w in M..(v / (1 - v)), Real.exp (-c * w) / w ^ 2 ≤
          Real.exp (-c * M) / M := by
        have hint_inv : IntervalIntegrable (fun w : ℝ => Real.exp (-c * M) / w ^ 2)
            volume M (v / (1 - v)) :=
          (continuousOn_const.div (continuousOn_pow 2) fun w hw => by
            rw [Set.uIcc_of_le hM_le] at hw
            exact pow_ne_zero 2 (lt_of_lt_of_le hM0 hw.1).ne').intervalIntegrable
        have hstep1 : ∫ w in M..(v / (1 - v)), Real.exp (-c * w) / w ^ 2 ≤
            ∫ w in M..(v / (1 - v)), Real.exp (-c * M) / w ^ 2 :=
          intervalIntegral.integral_mono_on hM_le hint2 hint_inv fun w hw =>
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hw.1])) (sq_nonneg w)
        have hderiv : ∀ w ∈ Set.uIcc M (v / (1 - v)),
            HasDerivAt (fun u : ℝ => -(Real.exp (-c * M) / u)) (Real.exp (-c * M) / w ^ 2) w := by
          intro w hw
          rw [Set.uIcc_of_le hM_le] at hw
          have hw0 : w ≠ 0 := (lt_of_lt_of_le hM0 hw.1).ne'
          have h1 := ((hasDerivAt_inv hw0).const_mul (Real.exp (-c * M))).neg
          refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun u => by
            simp [div_eq_mul_inv])).congr_deriv ?_
          field_simp [hw0]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv] at hstep1
        have hpos_end : 0 ≤ Real.exp (-c * M) / (v / (1 - v)) := by positivity
        linarith
      exact ⟨by linarith, by linarith⟩
    · have hlt : v / (1 - v) < M := by
        rw [div_lt_iff₀ h1mv]
        have : v * (M + 1) < M := (lt_div_iff₀ (by linarith)).mp (not_le.mp hcut)
        linarith
      rw [min_eq_left hlt.le]
      simp only [hcut, ↓reduceIte, add_zero]
      exact ⟨le_rfl, le_rfl⟩
  have hfin_nn : 0 ≤ gmFiniteIntegral c M :=
    add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun w hw =>
        div_nonneg (Real.exp_pos _).le (by linarith [hw.1]))
      (intervalIntegral.integral_nonneg hM.le fun w hw =>
        div_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg w) (by linarith [hw.1])))
  have hlim_nn : 0 ≤ gmLimIntegral c :=
    intervalIntegral.integral_nonneg zero_le_one fun v hv => (gmInner_bounds hc.le hv.1).1
  constructor
  · have hle_E : ENNReal.ofReal (gmFiniteIntegral c M) ≤ ENNReal.ofReal (gmLimIntegral c) := by
      rw [← hW_side, ← htonelli, lintegral_prod F hF_meas.aemeasurable, hlim_lint]
      refine setLIntegral_mono_ae' measurableSet_Ioo ?_
      filter_upwards with v hv
      rw [hV_inner v hv]
      exact ENNReal.ofReal_le_ofReal (hslice_le v hv).1
    exact (ENNReal.ofReal_le_ofReal_iff hlim_nn).mp hle_E
  · have hle_E : ENNReal.ofReal (gmLimIntegral c) ≤
        ENNReal.ofReal (gmFiniteIntegral c M + Real.exp (-c * M) / (M * (M + 1))) := by
      have hextra : ∫⁻ v in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (if cut ≤ v then Real.exp (-c * M) / M else 0) =
          ENNReal.ofReal (Real.exp (-c * M) / (M * (M + 1))) := by
        have hset : Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 cut ∪ Set.Ico cut 1 := by
          ext v; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
          constructor
          · intro ⟨h1, h2⟩
            by_cases h : cut ≤ v
            · right; exact ⟨h, h2⟩
            · left; exact ⟨h1, not_le.mp h⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, lt_trans h2 hcut1⟩
            · exact ⟨lt_of_lt_of_le hcut0 h1, h2⟩
        have hdisj : Disjoint (Set.Ioo (0 : ℝ) cut) (Set.Ico cut 1) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2.1 h1.2
        rw [hset, lintegral_union measurableSet_Ico hdisj]
        have h0 : ∫⁻ v in Set.Ioo (0 : ℝ) cut,
            ENNReal.ofReal (if cut ≤ v then Real.exp (-c * M) / M else 0) = 0 := by
          have hcongr : ∫⁻ v in Set.Ioo (0 : ℝ) cut,
                ENNReal.ofReal (if cut ≤ v then Real.exp (-c * M) / M else 0) =
              ∫⁻ _v in Set.Ioo (0 : ℝ) cut, (0 : ℝ≥0∞) :=
            setLIntegral_congr_fun measurableSet_Ioo fun v hv => by
              simp only [not_le.mpr hv.2, ↓reduceIte, ENNReal.ofReal_zero]
          rw [hcongr, lintegral_zero]
        have h1 : ∫⁻ v in Set.Ico cut 1,
            ENNReal.ofReal (if cut ≤ v then Real.exp (-c * M) / M else 0) =
          ENNReal.ofReal (Real.exp (-c * M) / (M * (M + 1))) := by
          have hcongr : ∫⁻ v in Set.Ico cut 1,
                ENNReal.ofReal (if cut ≤ v then Real.exp (-c * M) / M else 0) =
              ∫⁻ _v in Set.Ico cut 1, ENNReal.ofReal (Real.exp (-c * M) / M) :=
            setLIntegral_congr_fun measurableSet_Ico fun v hv => by simp only [hv.1, ↓reduceIte]
          rw [hcongr, setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsub : 1 - cut = 1 / (M + 1) := by
            simp only [cut]; field_simp [(show M + 1 ≠ 0 by linarith)]; ring
          rw [hsub, div_mul_div_comm, mul_one]
        rw [h0, zero_add, h1]
      rw [hlim_lint, ENNReal.ofReal_add hfin_nn (by positivity), ← hW_side, ← htonelli,
        lintegral_prod F hF_meas.aemeasurable, ← hextra, ← lintegral_add_left]
      · refine setLIntegral_mono_ae' measurableSet_Ioo ?_
        filter_upwards with v hv
        rw [hV_inner v hv]
        have hnn1 : 0 ≤ ∫ w in v..(min (v / (1 - v)) M), Real.exp (-c * w) / w ^ 2 := by
          have hv_le : v ≤ min (v / (1 - v)) M :=
            le_min (by rw [le_div_iff₀ (by linarith [hv.2])]; nlinarith [hv.1, hv.2])
              (hv.2.le.trans hM.le)
          exact intervalIntegral.integral_nonneg hv_le fun w _ =>
            div_nonneg (Real.exp_pos _).le (sq_nonneg w)
        have hnn2 : 0 ≤ if cut ≤ v then Real.exp (-c * M) / M else 0 := by
          split_ifs <;> positivity
        rw [← ENNReal.ofReal_add hnn1 hnn2]
        exact ENNReal.ofReal_le_ofReal (hslice_le v hv).2
      · exact (Measurable.lintegral_prod_right' hF_meas)
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hfin_nn (by positivity))).mp hle_E

/-- Exact partial-fractions + integration-by-parts identity rewriting `gmFiniteIntegral c M` in
terms of the finite exponential integral `∫_1^M e^{-c w} / w dw`. -/
private theorem gmFiniteIntegral_eq {c M : ℝ} (_hc : 0 < c) (hM : 1 < M) :
    gmFiniteIntegral c M =
      Real.exp (-c) - Real.exp (-c * M) / M +
        (Real.exp c - c - 1) * (∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w) +
        Real.exp c * (∫ w in M..(M + 1), Real.exp (-c * w) / w) := by
  have hM0 : 0 < M := lt_trans zero_lt_one hM
  have hint_E (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / w) volume a b :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      continuousOn_id fun w hw => by
        rw [Set.uIcc_of_le hab] at hw; exact (lt_of_lt_of_le ha hw.1).ne').intervalIntegrable
  -- Step 1: ∫_0^1 e^{-c w}/(1 + w) dw = e^c * ∫_1^2 e^{-c u}/u du.
  have hshift (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      ∫ w in a..b, Real.exp (-c * w) / (1 + w) =
        Real.exp c * ∫ u in (a + 1)..(b + 1), Real.exp (-c * u) / u := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun u : ℝ => Real.exp (-c * u) / u) (a := a) (b := b) (d := 1)
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [Set.uIcc_of_le hab] at hw
    have hw1 : 0 < w + 1 := by linarith [hw.1]
    rw [mul_div_assoc', ← Real.exp_add]
    congr 1
    · congr 1; ring
    · ring
  -- Step 2: ∫_1^M e^{-c w}/w² dw = e^{-c} - e^{-c M}/M - c * ∫_1^M e^{-c w}/w dw.
  have hibp : ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w ^ 2 =
      Real.exp (-c) - Real.exp (-c * M) / M -
        c * ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w := by
    have hderiv : ∀ w ∈ Set.uIcc (1 : ℝ) M,
        HasDerivAt (fun u : ℝ => -(Real.exp (-c * u) / u))
          (Real.exp (-c * w) / w ^ 2 + c * (Real.exp (-c * w) / w)) w := by
      intro w hw
      rw [Set.uIcc_of_le hM.le] at hw
      have hw0 : w ≠ 0 := (lt_of_lt_of_le zero_lt_one hw.1).ne'
      have h1 : HasDerivAt (fun u : ℝ => -c * u) (-c) w := by
        simpa using (hasDerivAt_id' w).const_mul (-c)
      have h2 := (h1.exp.fun_div (hasDerivAt_id' w) hw0).fun_neg
      refine h2.congr_deriv ?_
      field_simp [hw0]; ring
    have hint_sq : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / w ^ 2) volume 1 M :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
        (continuousOn_pow 2) fun w hw => by
          rw [Set.uIcc_of_le hM.le] at hw
          exact pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hw.1).ne').intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint_sq.add ((hint_E 1 M zero_lt_one hM.le).const_mul c))
    rw [intervalIntegral.integral_add hint_sq ((hint_E 1 M zero_lt_one hM.le).const_mul c),
      intervalIntegral.integral_const_mul, mul_one, div_one] at hftc
    linarith
  -- Step 3: partial fractions 1 / (w² (1 + w)) = 1 / w² - 1 / w + 1 / (1 + w).
  have hpf : ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / (w ^ 2 * (1 + w)) =
      (∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w ^ 2) -
        (∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w) +
        ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / (1 + w) := by
    have hint_sq : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / w ^ 2) volume 1 M :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
        (continuousOn_pow 2) fun w hw => by
          rw [Set.uIcc_of_le hM.le] at hw
          exact pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hw.1).ne').intervalIntegrable
    have hint_1w : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / (1 + w)) volume 1 M :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
        (continuousOn_const.add continuousOn_id) fun w hw => by
          rw [Set.uIcc_of_le hM.le] at hw
          dsimp only [Pi.add_apply, id_eq]
          exact ne_of_gt (by linarith [hw.1])).intervalIntegrable
    rw [← intervalIntegral.integral_sub hint_sq (hint_E 1 M zero_lt_one hM.le),
      ← intervalIntegral.integral_add (hint_sq.sub (hint_E 1 M zero_lt_one hM.le)) hint_1w]
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [Set.uIcc_of_le hM.le] at hw
    have hw0 : w ≠ 0 := (lt_of_lt_of_le zero_lt_one hw.1).ne'
    have hw1 : 1 + w ≠ 0 := by linarith [hw.1]
    field_simp [hw0, hw1]; ring
  unfold gmFiniteIntegral
  rw [hpf, hibp, hshift 0 1 le_rfl zero_le_one, hshift 1 M zero_le_one hM.le]
  norm_num only
  have hmerge1 : (∫ u in (1 : ℝ)..2, Real.exp (-c * u) / u) +
      (∫ u in (2 : ℝ)..(M + 1), Real.exp (-c * u) / u) =
      ∫ u in (1 : ℝ)..(M + 1), Real.exp (-c * u) / u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint_E 1 2 zero_lt_one (by norm_num)) (hint_E 2 (M + 1) (by norm_num) (by linarith))
  have hmerge2 : (∫ u in (1 : ℝ)..M, Real.exp (-c * u) / u) +
      (∫ u in M..(M + 1), Real.exp (-c * u) / u) =
      ∫ u in (1 : ℝ)..(M + 1), Real.exp (-c * u) / u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint_E 1 M zero_lt_one hM.le) (hint_E M (M + 1) hM0 (by linarith))
  have hmerge_mul :
      Real.exp c * ((∫ u in (1 : ℝ)..2, Real.exp (-c * u) / u) +
        ∫ u in (2 : ℝ)..(M + 1), Real.exp (-c * u) / u) =
      Real.exp c * ((∫ u in (1 : ℝ)..M, Real.exp (-c * u) / u) +
        ∫ u in M..(M + 1), Real.exp (-c * u) / u) :=
    congrArg (Real.exp c * ·) (hmerge1.trans hmerge2.symm)
  linarith [hmerge_mul]

/-- Cubic Taylor polynomial of `1 / w` around `m`, with remainder
`1 / w - invTaylor m w = (w - m)⁴ / (w · m⁴) ≥ 0` on `w > 0`. -/
private noncomputable def invTaylor (m w : ℝ) : ℝ :=
  1 / m - (w - m) / m ^ 2 + (w - m) ^ 2 / m ^ 3 - (w - m) ^ 3 / m ^ 4

/-- Exact antiderivative factor `Q(c, m, w)` satisfying
`d/dw (-e^{-c w} Q(c, m, w)) = e^{-c w} invTaylor m w`. -/
private noncomputable def invTaylorAnti (c m w : ℝ) : ℝ :=
  let u := w - m
  let p0 := 1 / m - u / m ^ 2 + u ^ 2 / m ^ 3 - u ^ 3 / m ^ 4
  let p1 := -1 / m ^ 2 + 2 * u / m ^ 3 - 3 * u ^ 2 / m ^ 4
  let p2 := 2 / m ^ 3 - 6 * u / m ^ 4
  let p3 := -6 / m ^ 4
  p0 / c + p1 / c ^ 2 + p2 / c ^ 3 + p3 / c ^ 4

/-- On any interval `[a, b]` with `0 < a ≤ b` and midpoint `m = (a + b) / 2`, the exponential
integral `∫_a^b e^{-c w} / w dw` is rigorously bracketed by evaluating `invTaylorAnti` at `a, b`
plus the `4`-th order remainder `((b - a)/2)⁴ / (a m⁴) · (e^{-c a} - e^{-c b}) / c`. -/
private theorem expInt_subinterval_bounds {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    let m := (a + b) / 2
    let main := invTaylorAnti c m a * Real.exp (-c * a) -
      invTaylorAnti c m b * Real.exp (-c * b)
    let err := ((b - a) / 2) ^ 4 / (a * m ^ 4) *
      ((Real.exp (-c * a) - Real.exp (-c * b)) / c)
    main ≤ ∫ w in a..b, Real.exp (-c * w) / w ∧
      ∫ w in a..b, Real.exp (-c * w) / w ≤ main + err := by
  intro m main err
  have hm : 0 < m := by simp only [m]; linarith
  have hderiv : ∀ w ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -(invTaylorAnti c m t * Real.exp (-c * t)))
        (Real.exp (-c * w) * invTaylor m w) w := by
    intro w _
    have hu : HasDerivAt (fun t : ℝ => t - m) 1 w := (hasDerivAt_id' w).sub_const m
    have hQ : HasDerivAt (invTaylorAnti c m)
        ((-1 / m ^ 2 + 2 * (w - m) / m ^ 3 - 3 * (w - m) ^ 2 / m ^ 4) / c +
          (2 / m ^ 3 - 6 * (w - m) / m ^ 4) / c ^ 2 +
          (-6 / m ^ 4) / c ^ 3) w := by
      unfold invTaylorAnti
      have hp0 : HasDerivAt (fun t : ℝ => 1 / m - (t - m) / m ^ 2 + (t - m) ^ 2 / m ^ 3 -
          (t - m) ^ 3 / m ^ 4)
          (-1 / m ^ 2 + 2 * (w - m) / m ^ 3 - 3 * (w - m) ^ 2 / m ^ 4) w := by
        have d1 := ((hasDerivAt_const w (1 / m)).sub (hu.div_const (m ^ 2))).add
          ((hu.pow 2).div_const (m ^ 3))
        have d2 := d1.sub ((hu.pow 3).div_const (m ^ 4))
        refine d2.congr_deriv ?_; ring
      have hp1 : HasDerivAt (fun t : ℝ => -1 / m ^ 2 + 2 * (t - m) / m ^ 3 -
          3 * (t - m) ^ 2 / m ^ 4) (2 / m ^ 3 - 6 * (w - m) / m ^ 4) w := by
        have d1 := ((hasDerivAt_const w (-1 / m ^ 2)).add
          ((hu.const_mul 2).div_const (m ^ 3))).sub
          (((hu.pow 2).const_mul 3).div_const (m ^ 4))
        refine d1.congr_deriv ?_; ring
      have hp2 : HasDerivAt (fun t : ℝ => 2 / m ^ 3 - 6 * (t - m) / m ^ 4) (-6 / m ^ 4) w := by
        have d1 := (hasDerivAt_const w (2 / m ^ 3)).sub ((hu.const_mul 6).div_const (m ^ 4))
        refine d1.congr_deriv ?_; ring
      have dQ := (((hp0.div_const c).add (hp1.div_const (c ^ 2))).add
        (hp2.div_const (c ^ 3))).add (hasDerivAt_const w ((-6 / m ^ 4) / c ^ 4))
      refine dQ.congr_deriv ?_; ring
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (-c * Real.exp (-c * w)) w := by
      have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) w := by
        simpa using (hasDerivAt_id w).const_mul (-c)
      simpa [mul_comm] using h1.exp
    have hprod := (hQ.mul hexp).neg
    refine hprod.congr_deriv ?_
    unfold invTaylorAnti invTaylor
    field_simp [hc.ne', hm.ne']
    ring
  have hint_P : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) * invTaylor m w) volume a b := by
    unfold invTaylor
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((((continuous_const.sub ((continuous_id.sub continuous_const).div_const _)).add
        (((continuous_id.sub continuous_const).pow 2).div_const _)).sub
        (((continuous_id.sub continuous_const).pow 3).div_const _)))).intervalIntegrable a b
  have hmain_eq : ∫ w in a..b, Real.exp (-c * w) * invTaylor m w = main := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_P]
    simp only [main]; ring
  have hint_E : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / w) volume a b :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      continuousOn_id fun w hw => by
        rw [Set.uIcc_of_le hab] at hw; exact (lt_of_lt_of_le ha hw.1).ne').intervalIntegrable
  have hint_exp : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  have hJ0 : ∫ w in a..b, Real.exp (-c * w) = (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
    have hd : ∀ w ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => -(Real.exp (-c * t) / c)) (Real.exp (-c * w)) w := by
      intro w _
      have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) w := by
        simpa using (hasDerivAt_id w).const_mul (-c)
      refine ((h1.exp.div_const c).neg).congr_deriv ?_
      field_simp [hc.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_exp]
    ring
  have hrem_id (w : ℝ) (hw : w ≠ 0) :
      1 / w - invTaylor m w = (w - m) ^ 4 / (w * m ^ 4) := by
    unfold invTaylor; field_simp [hw, hm.ne']; ring
  constructor
  · rw [← hmain_eq]
    refine intervalIntegral.integral_mono_on hab hint_P hint_E fun w hw => ?_
    have hwpos : 0 < w := lt_of_lt_of_le ha hw.1
    have hle : invTaylor m w ≤ 1 / w := by
      have : 0 ≤ (w - m) ^ 4 / (w * m ^ 4) := by positivity
      linarith [hrem_id w hwpos.ne']
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  · have hcoeff_nn : 0 ≤ ((b - a) / 2) ^ 4 / (a * m ^ 4) := by positivity
    have hRHS_eq : main + err =
        ∫ w in a..b, (Real.exp (-c * w) * invTaylor m w +
          ((b - a) / 2) ^ 4 / (a * m ^ 4) * Real.exp (-c * w)) := by
      rw [intervalIntegral.integral_add hint_P (hint_exp.const_mul _),
        intervalIntegral.integral_const_mul, hmain_eq, hJ0]
    rw [hRHS_eq]
    refine intervalIntegral.integral_mono_on hab hint_E (hint_P.add (hint_exp.const_mul _))
      fun w hw => ?_
    have hwpos : 0 < w := lt_of_lt_of_le ha hw.1
    have habs : |w - m| ≤ (b - a) / 2 := by
      rw [abs_le]; simp only [m]; constructor <;> linarith [hw.1, hw.2]
    have hpow4 : (w - m) ^ 4 ≤ ((b - a) / 2) ^ 4 := by
      have : (w - m) ^ 4 = |w - m| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [this]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 4
    have hrem_le : (w - m) ^ 4 / (w * m ^ 4) ≤ ((b - a) / 2) ^ 4 / (a * m ^ 4) := by
      calc (w - m) ^ 4 / (w * m ^ 4)
          ≤ ((b - a) / 2) ^ 4 / (w * m ^ 4) := div_le_div_of_nonneg_right hpow4 (by positivity)
        _ ≤ ((b - a) / 2) ^ 4 / (a * m ^ 4) := by
            gcongr; exact hw.1
    have hinv_le : 1 / w ≤ invTaylor m w + ((b - a) / 2) ^ 4 / (a * m ^ 4) := by
      linarith [hrem_id w hwpos.ne']
    have hmul := mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos (-c * w)).le
    linarith [show Real.exp (-c * w) / w = Real.exp (-c * w) * (1 / w) by ring]

private theorem mul_bracket_eval {q x lo hi : ℝ} (hx : lo ≤ x ∧ x ≤ hi) :
    (if 0 ≤ q then q * lo else q * hi) ≤ q * x ∧ q * x ≤ (if 0 ≤ q then q * hi else q * lo) := by
  constructor <;> split_ifs with h
  · exact mul_le_mul_of_nonneg_left hx.1 h
  · exact mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge h)
  · exact mul_le_mul_of_nonneg_left hx.2 h
  · exact mul_le_mul_of_nonpos_left hx.1 (le_of_not_ge h)

/-- Helper for bracketing `invTaylorAnti c m a * ea - invTaylorAnti c m b * eb` from rational
interval bounds on `ea, eb`. -/
private theorem subinterval_bracket_eval {qa qb ea ea_lo ea_hi eb eb_lo eb_hi : ℝ}
    (hea : ea_lo ≤ ea ∧ ea ≤ ea_hi) (heb : eb_lo ≤ eb ∧ eb ≤ eb_hi) :
    (if 0 ≤ qa then qa * ea_lo else qa * ea_hi) -
        (if 0 ≤ qb then qb * eb_hi else qb * eb_lo) ≤
      qa * ea - qb * eb ∧
    qa * ea - qb * eb ≤
      (if 0 ≤ qa then qa * ea_hi else qa * ea_lo) -
        (if 0 ≤ qb then qb * eb_lo else qb * eb_hi) := by
  have ha := mul_bracket_eval (q := qa) hea
  have hb := mul_bracket_eval (q := qb) heb
  exact ⟨by linarith, by linarith⟩

/-- Unified rational bracket for `gmLimIntegral c` at a concrete `c > 0` given rational bounds
`e_lo ≤ exp (c / 2) ≤ e_hi`. -/
private theorem gmLimIntegral_rat_bracket {c e_lo e_hi : ℝ} (hc : 0 < c) (he0 : 0 < e_lo)
    (he_lo : e_lo ≤ Real.exp (c / 2)) (he_hi : Real.exp (c / 2) ≤ e_hi)
    (hcoeff_pos : 0 ≤ e_lo ^ 2 - c - 1) :
    let r_lo := 1 / e_hi
    let r_hi := 1 / e_lo
    let segLo (a b : ℝ) (ka kb : ℕ) :=
      let m := (a + b) / 2
      let qa := invTaylorAnti c m a
      let qb := invTaylorAnti c m b
      (if 0 ≤ qa then qa * r_lo ^ ka else qa * r_hi ^ ka) -
        (if 0 ≤ qb then qb * r_hi ^ kb else qb * r_lo ^ kb)
    let segHi (a b : ℝ) (ka kb : ℕ) :=
      let m := (a + b) / 2
      let qa := invTaylorAnti c m a
      let qb := invTaylorAnti c m b
      (if 0 ≤ qa then qa * r_hi ^ ka else qa * r_lo ^ ka) -
        (if 0 ≤ qb then qb * r_lo ^ kb else qb * r_hi ^ kb) +
        ((b - a) / 2) ^ 4 / (a * m ^ 4) * ((r_hi ^ ka - r_lo ^ kb) / c)
    let E_lo := segLo 1 (3 / 2) 2 3 + segLo (3 / 2) 2 3 4 + segLo 2 3 4 6 +
      segLo 3 5 6 10 + segLo 5 9 10 18
    let E_hi := segHi 1 (3 / 2) 2 3 + segHi (3 / 2) 2 3 4 + segHi 2 3 4 6 +
      segHi 3 5 6 10 + segHi 5 9 10 18
    r_lo ^ 2 - r_hi ^ 18 / 9 + (e_lo ^ 2 - c - 1) * E_lo +
        (r_lo ^ 16 - r_hi ^ 18) / (c * 10) ≤ gmLimIntegral c ∧
      gmLimIntegral c ≤
        r_hi ^ 2 - r_lo ^ 18 / 9 + (e_hi ^ 2 - c - 1) * E_hi +
          (r_hi ^ 16 - r_lo ^ 18) / (c * 9) + r_hi ^ 18 / 90 := by
  intro r_lo r_hi segLo segHi E_lo E_hi
  have he_hi_pos : 0 < e_hi := lt_of_lt_of_le he0 (he_lo.trans he_hi)
  have hr_lo_pos : 0 < r_lo := by positivity
  have hr_bounds : r_lo ≤ Real.exp (-(c / 2)) ∧ Real.exp (-(c / 2)) ≤ r_hi := by
    rw [Real.exp_neg, ← one_div]
    exact ⟨one_div_le_one_div_of_le (Real.exp_pos _) he_hi,
      one_div_le_one_div_of_le he0 he_lo⟩
  have hpow_bounds (k : ℕ) :
      r_lo ^ k ≤ Real.exp (-c * ((k : ℝ) / 2)) ∧ Real.exp (-c * ((k : ℝ) / 2)) ≤ r_hi ^ k := by
    have heq : Real.exp (-c * ((k : ℝ) / 2)) = (Real.exp (-(c / 2))) ^ k := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [heq]
    exact ⟨pow_le_pow_left₀ hr_lo_pos.le hr_bounds.1 k,
      pow_le_pow_left₀ (Real.exp_pos _).le hr_bounds.2 k⟩
  have hec_bounds : e_lo ^ 2 ≤ Real.exp c ∧ Real.exp c ≤ e_hi ^ 2 := by
    have heq : Real.exp c = Real.exp (c / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [heq]
    exact ⟨pow_le_pow_left₀ he0.le he_lo 2, pow_le_pow_left₀ (Real.exp_pos _).le he_hi 2⟩
  have hseg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ka kb : ℕ}
      (hka : a = (ka : ℝ) / 2) (hkb : b = (kb : ℝ) / 2) :
      segLo a b ka kb ≤ ∫ w in a..b, Real.exp (-c * w) / w ∧
        ∫ w in a..b, Real.exp (-c * w) / w ≤ segHi a b ka kb := by
    have h1 := expInt_subinterval_bounds hc ha hab
    have hea : r_lo ^ ka ≤ Real.exp (-c * a) ∧ Real.exp (-c * a) ≤ r_hi ^ ka := by
      rw [hka]; exact hpow_bounds ka
    have heb : r_lo ^ kb ≤ Real.exp (-c * b) ∧ Real.exp (-c * b) ≤ r_hi ^ kb := by
      rw [hkb]; exact hpow_bounds kb
    have h2 := subinterval_bracket_eval
      (qa := invTaylorAnti c ((a + b) / 2) a) (qb := invTaylorAnti c ((a + b) / 2) b) hea heb
    have herr_le : ((b - a) / 2) ^ 4 / (a * ((a + b) / 2) ^ 4) *
        ((Real.exp (-c * a) - Real.exp (-c * b)) / c) ≤
        ((b - a) / 2) ^ 4 / (a * ((a + b) / 2) ^ 4) * ((r_hi ^ ka - r_lo ^ kb) / c) := by
      refine mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith [hea.2, heb.1]) hc.le) (by positivity)
    exact ⟨h2.1.trans h1.1, h1.2.trans (by linarith [h2.2])⟩
  have hint_E (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / w) volume a b :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      continuousOn_id fun w hw => by
        rw [Set.uIcc_of_le hab] at hw; exact (lt_of_lt_of_le ha hw.1).ne').intervalIntegrable
  have hsplit_E : ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w =
      (∫ w in (1 : ℝ)..(3 / 2), Real.exp (-c * w) / w) +
      (∫ w in (3 / 2 : ℝ)..2, Real.exp (-c * w) / w) +
      (∫ w in (2 : ℝ)..3, Real.exp (-c * w) / w) +
      (∫ w in (3 : ℝ)..5, Real.exp (-c * w) / w) +
      (∫ w in (5 : ℝ)..9, Real.exp (-c * w) / w) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_E 1 (3 / 2) zero_lt_one (by norm_num)) (hint_E (3 / 2) 2 (by norm_num) (by norm_num))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_E 1 2 zero_lt_one (by norm_num)) (hint_E 2 3 (by norm_num) (by norm_num))
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hint_E 1 3 zero_lt_one (by norm_num)) (hint_E 3 5 (by norm_num) (by norm_num))
    have h4 := intervalIntegral.integral_add_adjacent_intervals
      (hint_E 1 5 zero_lt_one (by norm_num)) (hint_E 5 9 (by norm_num) (by norm_num))
    linarith
  have hs1 := hseg (a := 1) (b := 3 / 2) (ka := 2) (kb := 3) zero_lt_one (by norm_num)
    (by norm_num) (by norm_num)
  have hs2 := hseg (a := 3 / 2) (b := 2) (ka := 3) (kb := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hs3 := hseg (a := 2) (b := 3) (ka := 4) (kb := 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hs4 := hseg (a := 3) (b := 5) (ka := 6) (kb := 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hs5 := hseg (a := 5) (b := 9) (ka := 10) (kb := 18) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hE_lo : E_lo ≤ ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w := by
    rw [hsplit_E]; simp only [E_lo]; linarith [hs1.1, hs2.1, hs3.1, hs4.1, hs5.1]
  have hE_hi : ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w ≤ E_hi := by
    rw [hsplit_E]; simp only [E_hi]; linarith [hs1.2, hs2.2, hs3.2, hs4.2, hs5.2]
  have hE_nn : 0 ≤ ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w :=
    intervalIntegral.integral_nonneg (by norm_num) fun w hw =>
      div_nonneg (Real.exp_pos _).le (by linarith [hw.1])
  -- Bound the tail e^c * ∫_9^{10} e^{-c w}/w dw = ∫_8^9 e^{-c u}/(u + 1) du.
  have htail_eq : Real.exp c * ∫ w in (9 : ℝ)..10, Real.exp (-c * w) / w =
      ∫ u in (8 : ℝ)..9, Real.exp (-c * u) / (u + 1) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun w : ℝ => Real.exp (-c * w) / w) (a := (8 : ℝ)) (b := 9) (d := 1)
    norm_num only at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [mul_div_assoc', ← Real.exp_add]
    congr 2; ring
  have hint_exp89 : IntervalIntegrable (fun u : ℝ => Real.exp (-c * u)) volume 8 9 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 8 9
  have hJ89 : ∫ u in (8 : ℝ)..9, Real.exp (-c * u) =
      (Real.exp (-c * 8) - Real.exp (-c * 9)) / c := by
    have hd : ∀ u ∈ Set.uIcc (8 : ℝ) 9,
        HasDerivAt (fun t : ℝ => -(Real.exp (-c * t) / c)) (Real.exp (-c * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) u := by
        simpa using (hasDerivAt_id u).const_mul (-c)
      refine ((h1.exp.div_const c).neg).congr_deriv ?_
      field_simp [hc.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_exp89]
    ring
  have hint_u1 : IntervalIntegrable (fun u : ℝ => Real.exp (-c * u) / (u + 1)) volume 8 9 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      (continuousOn_id.add continuousOn_const) fun u hu => by
        rw [Set.uIcc_of_le (by norm_num : (8 : ℝ) ≤ 9)] at hu
        dsimp only [Pi.add_apply, id_eq]
        exact ne_of_gt (by linarith [hu.1])).intervalIntegrable
  have htail_lo : (Real.exp (-c * 8) - Real.exp (-c * 9)) / (c * 10) ≤
      Real.exp c * ∫ w in (9 : ℝ)..10, Real.exp (-c * w) / w := by
    rw [htail_eq]
    have h1 : (∫ u in (8 : ℝ)..9, Real.exp (-c * u) / 10) ≤
        ∫ u in (8 : ℝ)..9, Real.exp (-c * u) / (u + 1) :=
      intervalIntegral.integral_mono_on (by norm_num) (hint_exp89.div_const 10) hint_u1
        fun u hu => div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith [hu.1])
          (by linarith [hu.2])
    rw [intervalIntegral.integral_div, hJ89] at h1
    linarith [show (Real.exp (-c * 8) - Real.exp (-c * 9)) / c / 10 =
      (Real.exp (-c * 8) - Real.exp (-c * 9)) / (c * 10) by ring]
  have htail_hi : Real.exp c * ∫ w in (9 : ℝ)..10, Real.exp (-c * w) / w ≤
      (Real.exp (-c * 8) - Real.exp (-c * 9)) / (c * 9) := by
    rw [htail_eq]
    have h1 : (∫ u in (8 : ℝ)..9, Real.exp (-c * u) / (u + 1)) ≤
        ∫ u in (8 : ℝ)..9, Real.exp (-c * u) / 9 :=
      intervalIntegral.integral_mono_on (by norm_num) hint_u1 (hint_exp89.div_const 9)
        fun u hu => div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num)
          (by linarith [hu.1])
    rw [intervalIntegral.integral_div, hJ89] at h1
    linarith [show (Real.exp (-c * 8) - Real.exp (-c * 9)) / c / 9 =
      (Real.exp (-c * 8) - Real.exp (-c * 9)) / (c * 9) by ring]
  have he1 := hpow_bounds 2
  have he8 := hpow_bounds 16
  have he9 := hpow_bounds 18
  norm_num only at he1 he8 he9
  have hfin := gmLimIntegral_finite_bracket hc (by norm_num : (1 : ℝ) < 9)
  have hfeq := gmFiniteIntegral_eq hc (by norm_num : (1 : ℝ) < 9)
  norm_num only at hfin hfeq
  have hcoeff_le : e_lo ^ 2 - c - 1 ≤ Real.exp c - c - 1 := by linarith [hec_bounds.1]
  have hcoeff_hi : Real.exp c - c - 1 ≤ e_hi ^ 2 - c - 1 := by linarith [hec_bounds.2]
  have hmul_lo : (e_lo ^ 2 - c - 1) * E_lo ≤
      (Real.exp c - c - 1) * ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w := by
    by_cases hE0 : 0 ≤ E_lo
    · exact mul_le_mul hcoeff_le hE_lo hE0 (hcoeff_pos.trans hcoeff_le)
    · have : (e_lo ^ 2 - c - 1) * E_lo ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcoeff_pos (le_of_not_ge hE0)
      have : 0 ≤ (Real.exp c - c - 1) * ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w :=
        mul_nonneg (hcoeff_pos.trans hcoeff_le) hE_nn
      linarith
  have hmul_hi : (Real.exp c - c - 1) * ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w ≤
      (e_hi ^ 2 - c - 1) * E_hi :=
    mul_le_mul hcoeff_hi hE_hi hE_nn (hcoeff_pos.trans (hcoeff_le.trans hcoeff_hi))
  have htail_lo' : (r_lo ^ 16 - r_hi ^ 18) / (c * 10) ≤
      (Real.exp (-c * 8) - Real.exp (-c * 9)) / (c * 10) :=
    div_le_div_of_nonneg_right (by linarith [he8.1, he9.2]) (by positivity)
  have htail_hi' : (Real.exp (-c * 8) - Real.exp (-c * 9)) / (c * 9) ≤
      (r_hi ^ 16 - r_lo ^ 18) / (c * 9) :=
    div_le_div_of_nonneg_right (by linarith [he8.2, he9.1]) (by positivity)
  have hneg1 : Real.exp (-c) = Real.exp (-c * 1) := by ring_nf
  rw [hneg1] at hfeq
  constructor
  · linarith [hfin.1, hfeq, he1.1, he9.2, hmul_lo, htail_lo, htail_lo']
  · linarith [hfin.2, hfeq, he1.2, he9.1, hmul_hi, htail_hi, htail_hi']

/-- **Rigorous lower bound on the Gilbert–Mosteller constant**:
`58 / 100 < gilbertMostellerConst`. -/
theorem gilbertMostellerConst_gt_58_div_100 : (58 / 100 : ℝ) < gilbertMostellerConst := by
  have hc_le : gmC ≤ 8044 / 10000 := gmC_mem_Ioo.2.le
  have hanti : gmLimIntegral (8044 / 10000) ≤ gilbertMostellerConst := by
    have h := (gmLimIntegral_sub_le gmC_pos.le hc_le (by linarith [gmC_mem_Ioo.1])).1
    unfold gilbertMostellerConst; linarith
  have hexp_lo : (149510 / 100000 : ℝ) ≤ Real.exp ((8044 / 10000 : ℝ) / 2) := by
    have h := Real.sum_le_exp_of_nonneg (x := (8044 / 10000 : ℝ) / 2) (by norm_num) 6
    refine le_trans ?_ h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hexp_hi : Real.exp ((8044 / 10000 : ℝ) / 2) ≤ (149514 / 100000 : ℝ) := by
    have h := Real.exp_bound' (x := (8044 / 10000 : ℝ) / 2) (by norm_num) (by norm_num)
      (by omega : 0 < 6)
    refine le_trans h ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hbr := (gmLimIntegral_rat_bracket (c := 8044 / 10000) (e_lo := 149510 / 100000)
    (e_hi := 149514 / 100000) (by norm_num) (by norm_num) hexp_lo hexp_hi (by norm_num)).1
  refine lt_of_lt_of_le ?_ (hbr.trans hanti)
  dsimp only [invTaylorAnti]
  norm_num

/-- **Rigorous upper bound on the Gilbert–Mosteller constant**:
`gilbertMostellerConst < 581 / 1000`. -/
theorem gilbertMostellerConst_lt_581_div_1000 : gilbertMostellerConst < (581 / 1000 : ℝ) := by
  have hc_ge : (8043 / 10000 : ℝ) ≤ gmC := gmC_mem_Ioo.1.le
  have hanti : gilbertMostellerConst ≤ gmLimIntegral (8043 / 10000) := by
    have h := (gmLimIntegral_sub_le (by norm_num : (0 : ℝ) ≤ 8043 / 10000) hc_ge
      (by linarith [gmC_mem_Ioo.2])).1
    unfold gilbertMostellerConst; linarith
  have hexp_lo : (149502 / 100000 : ℝ) ≤ Real.exp ((8043 / 10000 : ℝ) / 2) := by
    have h := Real.sum_le_exp_of_nonneg (x := (8043 / 10000 : ℝ) / 2) (by norm_num) 6
    refine le_trans ?_ h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hexp_hi : Real.exp ((8043 / 10000 : ℝ) / 2) ≤ (149506 / 100000 : ℝ) := by
    have h := Real.exp_bound' (x := (8043 / 10000 : ℝ) / 2) (by norm_num) (by norm_num)
      (by omega : 0 < 6)
    refine le_trans h ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hbr := (gmLimIntegral_rat_bracket (c := 8043 / 10000) (e_lo := 149502 / 100000)
    (e_hi := 149506 / 100000) (by norm_num) (by norm_num) hexp_lo hexp_hi (by norm_num)).2
  refine lt_of_le_of_lt (hanti.trans hbr) ?_
  dsimp only [invTaylorAnti]
  norm_num

/-- For every `n ≥ 1`, the Gilbert–Mosteller full-information rule wins with probability strictly
exceeding `58 / 100` (and in fact at least `gilbertMostellerConst > 0.58`). -/
theorem winProb_gmThresholdRule_gt_58_div_100 {n : ℕ} (hn : 1 ≤ n) :
    (58 / 100 : ℝ) < winProb (gmThresholdRule n) n := by
  rw [winProb_gmThresholdRule]
  exact lt_of_lt_of_le gilbertMostellerConst_gt_58_div_100
    (gilbertMostellerConst_le_gmValue_zero hn)

/-- **Strict separation from the no-information secretary problem**: for every `n ≥ 2` and every
rank-based rule `rule : Secretary.Rule`, the optimal full-information rule strictly beats the
no-information success probability. -/
theorem secretary_successProb_lt_fullInfo {n : ℕ} (hn : 2 ≤ n) (rule : Secretary.Rule) :
    Secretary.successProb rule n < winProb (gmThresholdRule n) n := by
  have hfi : (58 / 100 : ℝ) < winProb (gmThresholdRule n) n :=
    winProb_gmThresholdRule_gt_58_div_100 (by omega)
  by_cases hn5 : 5 ≤ n
  · have hno := Secretary.successProb_le_exp_neg_one_add rule n
    have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
      refine le_trans ?_ h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    have hexp_neg : Real.exp (-1) ≤ 3 / 8 := by
      rw [Real.exp_neg, ← one_div]
      calc 1 / Real.exp 1 ≤ 1 / (8 / 3 : ℝ) := one_div_le_one_div_of_le (by norm_num) hexp1
        _ = 3 / 8 := by norm_num
    have hinv : 1 / (n : ℝ) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn5)
    linarith
  · have hopt := Secretary.successProb_le_successProb_optimalCutoff rule n
    set r := Secretary.optimalCutoff n
    have hr1 : 1 ≤ r := Secretary.one_le_optimalCutoff n
    have hcut_le : Secretary.successProb (Secretary.cutoffRule r) n ≤ 1 / 2 := by
      rcases eq_or_lt_of_le hr1 with hr_eq | hr2
      · rw [← hr_eq, Secretary.successProb_cutoffRule_one]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
      · rw [Secretary.successProb_cutoffRule hr2]
        have hcases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
        by_cases hrn : n < r
        · have hempty : Finset.Icc r n = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty, mul_zero]; norm_num
        · rcases hcases with rfl | rfl | rfl
          · have hr_val : r = 2 := by omega
            rw [hr_val]; norm_num
          · have hr_val : r = 2 ∨ r = 3 := by omega
            rcases hr_val with h | h
            · rw [h, show Finset.Icc 2 3 = {2, 3} by decide,
                Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
              norm_num
            · rw [h]; norm_num
          · have hr_val : r = 2 ∨ r = 3 ∨ r = 4 := by omega
            rcases hr_val with h | h | h
            · rw [h, show Finset.Icc 2 4 = {2, 3, 4} by decide,
                Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
                Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
              norm_num
            · rw [h, show Finset.Icc 3 4 = {3, 4} by decide,
                Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
              norm_num
            · rw [h]; norm_num
    linarith

end Cslib.Probability.OptimalStopping.FullInfoSecretary
