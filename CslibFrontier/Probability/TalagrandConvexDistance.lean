/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MartonConditionalTransport
import CslibFrontier.Foundations.Topology.NonnegSumCompact
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Talagrand's convex distance and Marton–Dembo concentration inequalities

Defines Talagrand's convex distance `talagrandConvexDist x A` on finite product spaces
`∀ i : ι, α i` [Talagrand1995, BoucheronLugosiMassart2013] and derives Talagrand's
exponential-moment and two-event concentration inequalities—including Dembo's sharp support-floor
factor `4 * (1 - θ)` [Dembo1997] and the sharp factor `2` on the uniform Boolean hypercube
`{0, 1}^n`—via the Marton–Samson–Dembo conditional $T_2$ couplings proved in
`CslibFrontier.Probability.MartonConditionalTransport`.

## Main definitions

* `Cslib.Probability.PMF.talagrandConvexDist`: Talagrand's convex distance `d_T(x, A) : ℝ≥0∞` from
  a point `x : ∀ i, α i` to a set `A : Set (∀ i, α i)`, returning `⊤` on `A = ∅` and a finite
  distance whenever `A.Nonempty`.

## Main results

* `Cslib.Probability.PMF.talagrandConvexDist_empty`,
  `Cslib.Probability.PMF.talagrandConvexDist_eq_top_iff`,
  `Cslib.Probability.PMF.talagrandConvexDist_eq_zero_of_mem`,
  `Cslib.Probability.PMF.le_talagrandConvexDist_of_forall`: boundary values (`⊤` iff `A = ∅`,
  `0` on `A`) and lower bounds.
* `Cslib.Probability.PMF.talagrandConvexDist_sq_le_sum_disagree_sq`: weak duality against any
  probability distribution `ν` supported in `A`.
* `Cslib.Probability.PMF.exists_pmf_sum_disagree_sq_eq_talagrandConvexDist_sq`: exact finite
  primal-dual attainment (`d_T(x, A)² = min_{ν on A} ∑ i, Pr_ν[x i ≠ Y i]²`).
* `Cslib.Probability.PMF.sum_toReal_mul_talagrandConvexDist_sq_le`: expectation bound
  `E_P[d_T(X, A)²] ≤ 4 * (1 - θ) * (klSum P (pi p) + ln (1 / Pr[A]))`.
* `Cslib.Probability.PMF.sum_toReal_mul_exp_talagrandConvexDist_sq_div_le`: Talagrand–Dembo
  exponential-moment inequality `E[exp (d_T(X, A)² / (4 * (1 - θ)))] ≤ 1 / Pr[A]`.
* `Cslib.Probability.PMF.mul_toOuterMeasure_le_exp_neg_sq_div_dembo`,
  `Cslib.Probability.PMF.mul_toOuterMeasure_le_exp_neg_sq_div_four`: two-event convex-distance
  concentration `Pr[A] · Pr[B] ≤ exp (-t² / (4 * (1 - θ)))` and unconditional `exp (-t² / 4)`.
* `Cslib.Probability.PMF.sum_toReal_mul_exp_talagrandConvexDist_sq_div_two_le`,
  `Cslib.Probability.PMF.mul_toOuterMeasure_uniformBool_le_exp_neg_sq_div_two`: sharp uniform
  Boolean hypercube specialization `Pr[A] · Pr[B] ≤ exp (-t² / 2)`.

## References

* [S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*,
  2013][BoucheronLugosiMassart2013]
* [A. Dembo, *Information Inequalities and Concentration of Measure*, 1997][Dembo1997]
* [K. Marton, *Bounding $\bar{d}$-Distance by Informational Divergence: A Method to Prove Measure
  Concentration*, 1996][Marton1996]
* [M. Talagrand, *Concentration of Measure and Isoperimetric Inequalities in Product Spaces*,
  1995][Talagrand1995]
-/

public section

namespace Cslib.Probability.PMF

open Finset Set
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Section 1: Talagrand's convex distance and primal-dual attainment -/

section ConvexDistance

variable {ι : Type*} [Fintype ι] {α : ι → Type*}

/-- **Talagrand's convex distance** `d_T(x, A)` from a point `x : ∀ i, α i` to a set
`A : Set (∀ i, α i)`: the supremum in `ℝ≥0∞` over nonnegative `ℓ²`-unit coordinate weights
`w : ι → ℝ` of the infimum weighted Hamming distance from `x` to `A`. Taking the infimum in
`ℝ≥0∞` yields `talagrandConvexDist x ∅ = ⊤` on the empty set and a finite value whenever
`A.Nonempty`. -/
noncomputable def talagrandConvexDist (x : ∀ i, α i) (A : Set (∀ i, α i)) : ℝ≥0∞ :=
  ⨆ w : {w : ι → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i ^ 2 ≤ 1},
    ⨅ y ∈ A, ENNReal.ofReal (weightedHammingDist w.val x y)

@[simp] theorem talagrandConvexDist_empty (x : ∀ i, α i) :
    talagrandConvexDist x ∅ = ⊤ := by
  have : Nonempty {w : ι → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i ^ 2 ≤ 1} :=
    ⟨⟨fun _ => 0, fun _ => le_rfl, by simp⟩⟩
  simp [talagrandConvexDist]

theorem talagrandConvexDist_eq_top_iff (x : ∀ i, α i) (A : Set (∀ i, α i)) :
    talagrandConvexDist x A = ⊤ ↔ A = ∅ := by
  refine ⟨fun htop => ?_, fun hA => hA ▸ talagrandConvexDist_empty x⟩
  by_contra hne
  obtain ⟨y₀, hy₀⟩ := Set.ne_empty_iff_nonempty.mp hne
  have hle : talagrandConvexDist x A ≤ ENNReal.ofReal (Fintype.card ι) := by
    classical
    refine iSup_le fun ⟨w, hw0, hw1⟩ => (iInf₂_le y₀ hy₀).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold weightedHammingDist
    calc ∑ i : ι, (if x i ≠ y₀ i then w i else 0)
        ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          split_ifs
          · have hsq : w i ^ 2 ≤ 1 :=
              (Finset.single_le_sum (f := fun j => w j ^ 2) (fun _ _ => sq_nonneg _)
                (Finset.mem_univ i)).trans hw1
            nlinarith [hw0 i]
          · exact zero_le_one
      _ = Fintype.card ι := by simp
  exact ENNReal.ofReal_ne_top (top_unique (htop ▸ hle))

theorem talagrandConvexDist_eq_zero_of_mem {x : ∀ i, α i} {A : Set (∀ i, α i)} (hx : x ∈ A) :
    talagrandConvexDist x A = 0 :=
  le_antisymm (iSup_le fun _ => (iInf₂_le x hx).trans_eq (by simp)) bot_le

theorem le_talagrandConvexDist_of_forall {x : ∀ i, α i} {A : Set (∀ i, α i)}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ^ 2 ≤ 1) {t : ℝ≥0∞}
    (ht : ∀ y ∈ A, t ≤ ENNReal.ofReal (weightedHammingDist w x y)) :
    t ≤ talagrandConvexDist x A :=
  (le_iInf₂ ht).trans
    (le_iSup (fun w : {w : ι → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i ^ 2 ≤ 1} =>
      ⨅ y ∈ A, ENNReal.ofReal (weightedHammingDist w.val x y)) ⟨w, hw, hw1⟩)

/-- **Weak duality for Talagrand's convex distance**: for any probability distribution `ν` on a
finite product space with `ν.support ⊆ A`,
`talagrandConvexDist x A ^ 2 ≤ ∑ i, ν.toOuterMeasure {y | x i ≠ y i} ^ 2`. -/
theorem talagrandConvexDist_sq_le_sum_disagree_sq [∀ i, Finite (α i)]
    (x : ∀ i, α i) {A : Set (∀ i, α i)} (ν : PMF (∀ i, α i)) (hν : ν.support ⊆ A) :
    talagrandConvexDist x A ^ 2 ≤ ∑ i : ι, ν.toOuterMeasure {y | x i ≠ y i} ^ 2 := by
  classical
  let (i : ι) := Fintype.ofFinite (α i)
  obtain ⟨y₀, hy₀⟩ := ν.support_nonempty
  set S : ℝ := ∑ i : ι, (ν.toOuterMeasure {y | x i ≠ y i}).toReal ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_eq : ENNReal.ofReal S = ∑ i : ι, ν.toOuterMeasure {y | x i ≠ y i} ^ 2 := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (toOuterMeasure_ne_top ν _)]
  have hsqrt : talagrandConvexDist x A ≤ ENNReal.ofReal (Real.sqrt S) := by
    refine iSup_le fun ⟨w, hw0, hw1⟩ => ?_
    set m := ⨅ y ∈ A, ENNReal.ofReal (weightedHammingDist w x y)
    have hm_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le y₀ (hν hy₀))
    have hm_le : m.toReal ≤ ∑ y, (ν y).toReal * weightedHammingDist w x y :=
      le_sum_toReal_mul_of_support ν fun y hy => by
        have hle : m ≤ ENNReal.ofReal (weightedHammingDist w x y) := iInf₂_le y (hν hy)
        have _ := weightedHammingDist_nonneg hw0 x y
        ennreal_to_real at hle
        exact hle
    have hexp : ∑ y, (ν y).toReal * weightedHammingDist w x y =
        ∑ i : ι, w i * (ν.toOuterMeasure {y | x i ≠ y i}).toReal := by
      rw [← sum_map_mul ν (x, ·) (fun uv => weightedHammingDist w uv.1 uv.2)]
      exact (expectedWeightedHamming_eq_sum_mul_disagree w (ν.map (x, ·))).trans
        (Finset.sum_congr rfl fun i _ => by rw [PMF.toOuterMeasure_map_apply]; rfl)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w
      (fun i => (ν.toOuterMeasure {y | x i ≠ y i}).toReal)
    rw [hexp] at hm_le
    have hreal : m.toReal ≤ Real.sqrt S :=
      Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ ENNReal.toReal_nonneg hm_le 2).trans
        (hcs.trans (by nlinarith)))
    exact (ENNReal.ofReal_toReal hm_ne_top).symm.trans_le (ENNReal.ofReal_le_ofReal hreal)
  calc talagrandConvexDist x A ^ 2
      ≤ ENNReal.ofReal (Real.sqrt S) ^ 2 := pow_le_pow_left hsqrt 2
    _ = ENNReal.ofReal (Real.sqrt S ^ 2) := (ENNReal.ofReal_pow (Real.sqrt_nonneg S) 2).symm
    _ = ENNReal.ofReal S := by rw [Real.sq_sqrt hS_nn]
    _ = ∑ i : ι, ν.toOuterMeasure {y | x i ≠ y i} ^ 2 := hS_eq

private theorem simplex_first_order_optimality {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : κ → ι → ℝ} {c : κ → ℝ} (hc0 : ∀ y, 0 ≤ c y) (hc1 : ∑ y, c y = 1)
    (hmin : ∀ d : κ → ℝ, (∀ y, 0 ≤ d y) → ∑ y, d y = 1 →
      ∑ i, (∑ y, c y * u y i) ^ 2 ≤ ∑ i, (∑ y, d y * u y i) ^ 2)
    (y₀ : κ) :
    ∑ i, (∑ y, c y * u y i) ^ 2 ≤ ∑ i, (∑ y, c y * u y i) * u y₀ i := by
  classical
  set v : ι → ℝ := fun i => ∑ y, c y * u y i
  by_contra hlt
  push Not at hlt
  set A := ∑ i, v i * (v i - u y₀ i)
  have hA : 0 < A := by
    have : A = ∑ i, v i ^ 2 - ∑ i, v i * u y₀ i := by
      simp only [A, mul_sub, Finset.sum_sub_distrib, sq]
    linarith
  set B := ∑ i, (u y₀ i - v i) ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set t := min (1 : ℝ) (A / (B + 1))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hA (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  let d : κ → ℝ := fun y => (1 - t) * c y + t * if y = y₀ then 1 else 0
  have hd0 : ∀ y, 0 ≤ d y := fun y => by
    dsimp only [d]; split_ifs <;> nlinarith [hc0 y]
  have hd1 : ∑ y, d y = 1 := by
    simp only [d, Finset.sum_add_distrib, ← Finset.mul_sum, hc1, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hdv : ∀ i, ∑ y, d y * u y i = v i + t * (u y₀ i - v i) := fun i => by
    have hsum : ∑ y, d y * u y i = (1 - t) * v i + t * u y₀ i := by
      simp only [d, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, v]
    rw [hsum]; ring
  have hineq := hmin d hd0 hd1
  simp_rw [hdv] at hineq
  have hexp : ∑ i, (v i + t * (u y₀ i - v i)) ^ 2 =
      (∑ i, v i ^ 2) - 2 * t * A + t ^ 2 * B := by
    have hpt (i : ι) : (v i + t * (u y₀ i - v i)) ^ 2 =
        v i ^ 2 - 2 * t * (v i * (v i - u y₀ i)) + t ^ 2 * (u y₀ i - v i) ^ 2 := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, A, B]
  rw [hexp] at hineq
  have htB : t * B < 2 * A := by
    have h1 : t * (B + 1) ≤ A := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    nlinarith
  nlinarith

private theorem exists_pmf_from_simplex [DecidableEq ι] [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (x : ∀ i, α i) {A : Set (∀ i, α i)} [DecidablePred (· ∈ A)]
    (c : {y // y ∈ A} → ℝ) (hc0 : ∀ y, 0 ≤ c y) (hc1 : ∑ y, c y = 1) :
    ∃ ν : PMF (∀ i, α i), ν.support ⊆ A ∧
      ∀ i : ι, (ν.toOuterMeasure {y | x i ≠ y i}).toReal =
        ∑ y : {y // y ∈ A}, c y * if x i ≠ y.val i then (1 : ℝ) else 0 := by
  classical
  let f : (∀ i, α i) → ℝ≥0∞ := fun y => if hy : y ∈ A then ENNReal.ofReal (c ⟨y, hy⟩) else 0
  have hf_sum : ∑' y, f y = 1 := by
    rw [tsum_fintype, ← (Equiv.sumCompl (· ∈ A)).sum_comp, Fintype.sum_sum_type]
    have hcompl : ∑ y : {y // y ∉ A}, f y.val = 0 :=
      Finset.sum_eq_zero fun y _ => by simp [f, y.property]
    have hmem : ∑ y : {y // y ∈ A}, f y.val = ∑ y : {y // y ∈ A}, ENNReal.ofReal (c y) :=
      Finset.sum_congr rfl fun y _ => by simp [f, y.property]
    change (∑ y : {y // y ∈ A}, f y.val) + (∑ y : {y // y ∉ A}, f y.val) = 1
    rw [hcompl, add_zero, hmem, ← ENNReal.ofReal_sum_of_nonneg (fun y _ => hc0 y), hc1,
      ENNReal.ofReal_one]
  let ν : PMF (∀ i, α i) := ⟨f, CompleteLattice.summable.hasSum_iff.mpr hf_sum⟩
  refine ⟨ν, fun y hy => by
    by_contra hnot
    exact (PMF.mem_support_iff ν y).mp hy (show f y = 0 by simp [f, hnot]), fun i => ?_⟩
  rw [toOuterMeasure_apply_toReal, ← (Equiv.sumCompl (· ∈ A)).sum_comp, Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun y : {y // y ∉ A} => _) fun y _ => by
    have hz : ν y.val = 0 := show f y.val = 0 by simp [f, y.property]
    simp [hz], add_zero]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hval : (ν ((Equiv.sumCompl (· ∈ A)) (Sum.inl y))).toReal = c y := by
    change (f y.val).toReal = c y
    simp [f, y.property, ENNReal.toReal_ofReal (hc0 y)]
  by_cases hxy : x i ≠ y.val i
  · rw [ite_eq_left
        (show (Equiv.sumCompl (· ∈ A)) (Sum.inl y) ∈ {y : ∀ k, α k | x i ≠ y i} from hxy),
      ite_eq_left hxy, hval, mul_one]
  · rw [ite_eq_right
        (show (Equiv.sumCompl (· ∈ A)) (Sum.inl y) ∉ {y : ∀ k, α k | x i ≠ y i} from hxy),
      ite_eq_right hxy, mul_zero]

/-- **Exact finite primal-dual attainment for Talagrand's convex distance**: for any nonempty set
`A` in a finite product space `∀ i : ι, α i`, there exists a probability distribution `ν` supported
in `A` satisfying `∑ i, ν.toOuterMeasure {y | x i ≠ y i} ^ 2 = talagrandConvexDist x A ^ 2`. -/
theorem exists_pmf_sum_disagree_sq_eq_talagrandConvexDist_sq [∀ i, Finite (α i)]
    (x : ∀ i, α i) {A : Set (∀ i, α i)} (hA : A.Nonempty) :
    ∃ ν : PMF (∀ i, α i), ν.support ⊆ A ∧
      ∑ i : ι, ν.toOuterMeasure {y | x i ≠ y i} ^ 2 = talagrandConvexDist x A ^ 2 := by
  classical
  let (i : ι) := Fintype.ofFinite (α i)
  let S : Set ({y // y ∈ A} → ℝ) := {c | (∀ y, 0 ≤ c y) ∧ ∑ y, c y = 1}
  have hS_ne : S.Nonempty := ⟨fun y => if y = ⟨hA.choose, hA.choose_spec⟩ then 1 else 0,
    fun y => by dsimp only; split_ifs <;> norm_num, by simp⟩
  let u : {y // y ∈ A} → ι → ℝ := fun y i => if x i ≠ y.val i then 1 else 0
  let φ : ({y // y ∈ A} → ℝ) → ℝ := fun c => ∑ i : ι, (∑ y, c y * u y i) ^ 2
  have hφ_cont : Continuous φ := by fun_prop
  obtain ⟨c, hcS, hcmin⟩ := isCompact_nonneg_sum_eq_one.exists_isMinOn hS_ne hφ_cont.continuousOn
  obtain ⟨ν, hν_supp, hν_dis⟩ := exists_pmf_from_simplex x c hcS.1 hcS.2
  refine ⟨ν, hν_supp, le_antisymm ?_ (talagrandConvexDist_sq_le_sum_disagree_sq x ν hν_supp)⟩
  set v : ι → ℝ := fun i => ∑ y, c y * u y i
  have hv_nn : ∀ i, 0 ≤ v i := fun i =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hcS.1 y) (by dsimp only [u]; split_ifs <;> norm_num)
  have hsum_eq : ∑ i : ι, ν.toOuterMeasure {y | x i ≠ y i} ^ 2 =
      ENNReal.ofReal (∑ i, v i ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [v, u]
    rw [← hν_dis i, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (toOuterMeasure_ne_top ν _)]
  rw [hsum_eq]
  have hsum_nn : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hsum_nn.eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero]; exact bot_le
  set r := Real.sqrt (∑ i, v i ^ 2)
  have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
  let w : ι → ℝ := fun i => v i / r
  have hw0 : ∀ i, 0 ≤ w i := fun i => div_nonneg (hv_nn i) hrpos.le
  have hw1 : ∑ i, w i ^ 2 ≤ 1 := by
    have hsq : ∑ i, w i ^ 2 = (∑ i, v i ^ 2) / r ^ 2 := by simp only [w, div_pow, ← Finset.sum_div]
    rw [hsq, Real.sq_sqrt hsum_nn, div_self hpos.ne']
  have hopt : ∀ y₀ ∈ A, r ≤ weightedHammingDist w x y₀ := fun y₀ hy₀ => by
    have hfo := simplex_first_order_optimality hcS.1 hcS.2 (fun d hd0 hd1 => hcmin ⟨hd0, hd1⟩)
      ⟨y₀, hy₀⟩
    have hdist : weightedHammingDist w x y₀ = (∑ i, v i * u ⟨y₀, hy₀⟩ i) / r := by
      unfold weightedHammingDist
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hxy : x i ≠ y₀ i
      · simp [w, u, hxy]
      · simp [w, u, not_ne_iff.mp hxy]
    rw [hdist, le_div_iff₀ hrpos, Real.mul_self_sqrt hsum_nn]
    exact hfo
  have hr_le : ENNReal.ofReal r ≤ talagrandConvexDist x A :=
    le_talagrandConvexDist_of_forall hw0 hw1 fun y hy => ENNReal.ofReal_le_ofReal (hopt y hy)
  calc ENNReal.ofReal (∑ i, v i ^ 2)
      = ENNReal.ofReal (r ^ 2) := by rw [Real.sq_sqrt hsum_nn]
    _ = ENNReal.ofReal r ^ 2 := ENNReal.ofReal_pow hrpos.le 2
    _ ≤ talagrandConvexDist x A ^ 2 := pow_le_pow_left hr_le 2

end ConvexDistance

/-! ### Section 2: Coupling gluing bridge and Talagrand–Dembo concentration inequalities -/

section Concentration

variable {ι : Type*} [Fintype ι] {α : ι → Type*}

private theorem glued_conditional_disagree_le [DecidableEq ι] [∀ i, Fintype (α i)]
    {P Q : PMF (∀ i, α i)} {A : Set (∀ i, α i)} (hA : ∃ x ∈ A, x ∈ Q.support)
    {ωP ωA : PMF ((∀ i, α i) × (∀ i, α i))}
    (hωP : IsCoupling ωP P Q) (hωA : IsCoupling ωA (Q.filter A hA) Q)
    {x : ∀ i, α i} (hx : x ∈ P.support) :
    (talagrandConvexDist x A).toReal ^ 2 ≤
      2 * ∑ i : ι, ((conditionalSnd ωP x).toOuterMeasure {z | x i ≠ z i}).toReal ^ 2 +
      2 * ∑ z, ((conditionalSnd ωP x) z).toReal *
        ∑ i : ι, ((conditionalSnd (ωA.map Prod.swap) z).toOuterMeasure
          {y | z i ≠ y i}).toReal ^ 2 := by
  classical
  let μP := conditionalSnd ωP x
  let μA := conditionalSnd (ωA.map Prod.swap)
  let ν : PMF (∀ i, α i) := μP.bind μA
  have hν_supp : ν.support ⊆ A := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (PMF.support_bind μP μA ▸ hy)
    have hxz : (x, z) ∈ ωP.support :=
      (mem_support_conditionalSnd_iff ωP x (hωP.1.symm ▸ hx) z).mp hz
    have hzQ : z ∈ Q.support :=
      hωP.2 ▸ (PMF.mem_support_map_iff Prod.snd ωP z).mpr ⟨(x, z), hxz, rfl⟩
    have hzy : (z, y) ∈ (ωA.map Prod.swap).support :=
      (mem_support_conditionalSnd_iff _ z (hωA.symm.1.symm ▸ hzQ) y).mp hyz
    obtain ⟨ab, hab, heq⟩ := (PMF.mem_support_map_iff Prod.swap ωA (z, y)).mp hzy
    have hyzA : (y, z) ∈ ωA.support :=
      (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq) : ab = (y, z)) ▸ hab
    have hyF : y ∈ (Q.filter A hA).support :=
      hωA.1 ▸ (PMF.mem_support_map_iff Prod.fst ωA y).mpr ⟨(y, z), hyzA, rfl⟩
    exact ((PMF.mem_support_filter_iff hA).mp hyF).1
  have htri (i : ι) : (ν.toOuterMeasure {y | x i ≠ y i}).toReal ≤
      (μP.toOuterMeasure {z | x i ≠ z i}).toReal +
        ∑ z, (μP z).toReal * ((μA z).toOuterMeasure {y | z i ≠ y i}).toReal := by
    rw [toOuterMeasure_toReal_eq_sum_ite, sum_bind_mul]
    simp_rw [toOuterMeasure_toReal_eq_sum_ite, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      calc ∑ y, (μA z y).toReal * (if y ∈ {y : ∀ k, α k | x i ≠ y i} then (1 : ℝ) else 0)
          ≤ ∑ y, (μA z y).toReal * ((if z ∈ {z : ∀ k, α k | x i ≠ z i} then (1 : ℝ) else 0) +
              (if y ∈ {y : ∀ k, α k | z i ≠ y i} then (1 : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            by_cases hxy : x i ≠ y i
            · by_cases hxz : x i ≠ z i
              · simp only [Set.mem_ofPred_eq, ite_eq_left hxy, ite_eq_left hxz]
                split_ifs <;> linarith
              · have hzy : z i ≠ y i := fun h => hxy ((not_ne_iff.mp hxz).trans h)
                simp only [Set.mem_ofPred_eq, ite_eq_left hxy, ite_eq_right hxz, ite_eq_left hzy]
                linarith
            · simp only [Set.mem_ofPred_eq, ite_eq_right hxy]; positivity
        _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
  have hsq (i : ι) : (ν.toOuterMeasure {y | x i ≠ y i}).toReal ^ 2 ≤
      2 * (μP.toOuterMeasure {z | x i ≠ z i}).toReal ^ 2 +
        2 * ∑ z, (μP z).toReal * ((μA z).toOuterMeasure {y | z i ≠ y i}).toReal ^ 2 := by
    have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg (htri i) 2
    have h2 := sq_sum_toReal_mul_le μP (fun z => ((μA z).toOuterMeasure {y | z i ≠ y i}).toReal)
    nlinarith [sq_nonneg ((μP.toOuterMeasure {z | x i ≠ z i}).toReal -
      ∑ z, (μP z).toReal * ((μA z).toOuterMeasure {y | z i ≠ y i}).toReal)]
  have hdist_sq : (talagrandConvexDist x A).toReal ^ 2 ≤
      ∑ i : ι, (ν.toOuterMeasure {y | x i ≠ y i}).toReal ^ 2 := by
    have hle := talagrandConvexDist_sq_le_sum_disagree_sq x ν hν_supp
    ennreal_to_real at hle
    exact hle
  calc (talagrandConvexDist x A).toReal ^ 2
      ≤ ∑ i : ι, (ν.toOuterMeasure {y | x i ≠ y i}).toReal ^ 2 := hdist_sq
    _ ≤ ∑ i : ι, (2 * (μP.toOuterMeasure {z | x i ≠ z i}).toReal ^ 2 +
          2 * ∑ z, (μP z).toReal * ((μA z).toOuterMeasure {y | z i ≠ y i}).toReal ^ 2) :=
        Finset.sum_le_sum fun i _ => hsq i
    _ = _ := by
        sum_ring

/-- **Coupling gluing bridge for Talagrand's convex distance**: gluing any coupling `ωP` of `(P, Q)`
with the swap of any coupling `ωA` of `(Q.filter A hA, Q)` bounds
`E_P[d_T(X, A)²] ≤ 2 * condDisagreeSqLeft ωP + 2 * condDisagreeSqRight ωA`. -/
theorem sum_toReal_mul_talagrandConvexDist_sq_le_of_couplings [DecidableEq ι] [∀ i, Fintype (α i)]
    {P Q : PMF (∀ i, α i)} {A : Set (∀ i, α i)} (hA : ∃ x ∈ A, x ∈ Q.support)
    {ωP ωA : PMF ((∀ i, α i) × (∀ i, α i))}
    (hωP : IsCoupling ωP P Q) (hωA : IsCoupling ωA (Q.filter A hA) Q) :
    ∑ x, (P x).toReal * (talagrandConvexDist x A).toReal ^ 2 ≤
      2 * condDisagreeSqLeft ωP + 2 * condDisagreeSqRight ωA := by
  classical
  calc ∑ x, (P x).toReal * (talagrandConvexDist x A).toReal ^ 2
      ≤ ∑ x, (P x).toReal *
          (2 * ∑ i : ι, ((conditionalSnd ωP x).toOuterMeasure {z | x i ≠ z i}).toReal ^ 2 +
            2 * ∑ z, ((conditionalSnd ωP x) z).toReal *
              ∑ i : ι, ((conditionalSnd (ωA.map Prod.swap) z).toOuterMeasure
                {y | z i ≠ y i}).toReal ^ 2) :=
        sum_toReal_mul_mono_support P fun x hx => glued_conditional_disagree_le hA hωP hωA hx
    _ = 2 * condDisagreeSqLeft ωP +
          2 * ∑ z, (∑ x, (P x).toReal * ((conditionalSnd ωP x) z).toReal) *
            ∑ i : ι, ((conditionalSnd (ωA.map Prod.swap) z).toOuterMeasure
              {y | z i ≠ y i}).toReal ^ 2 := by
        sum_ring [condDisagreeSqLeft, hωP.1]
    _ = 2 * condDisagreeSqLeft ωP + 2 * condDisagreeSqRight ωA := by
        congr 2
        rw [condDisagreeSqRight, condDisagreeSqLeft, hωA.symm.1]
        refine Finset.sum_congr rfl fun z _ => ?_
        congr 1
        have hsum_eq : ∑ x, (P x).toReal * ((conditionalSnd ωP x) z).toReal =
            ∑ x, ((ωP.map Prod.swap) (z, x)).toReal :=
          Finset.sum_congr rfl fun x _ => by
            rw [← ENNReal.toReal_mul, ← hωP.1, marginal_mul_conditionalSnd]
            congr 1
            exact (map_equiv_apply ωP (Equiv.prodComm _ _) (z, x)).symm
        rw [hsum_eq, ← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
          ← tsum_fintype (L := SummationFilter.unconditional _), ← map_fst_apply, hωP.symm.1]

/-- **Expected squared Talagrand convex distance bound**: for any `P` supported inside `pi p`,
any `A` meeting `(pi p).support`, and any uniform coordinate support floor `θ ≤ p i a`,
`E_P[d_T(X, A)²] ≤ 4 * (1 - θ) * (klSum P (pi p) + ln (1 / Pr_{pi p}[A]))`. -/
theorem sum_toReal_mul_talagrandConvexDist_sq_le [DecidableEq ι] [∀ i, Fintype (α i)]
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support)
    {A : Set (∀ i, α i)} (hA : ∃ x ∈ A, x ∈ (pi p).support)
    {θ : ℝ} (hθ : ∀ i, ∀ a ∈ (p i).support, θ ≤ (p i a).toReal) :
    ∑ x, (P x).toReal * (talagrandConvexDist x A).toReal ^ 2 ≤
      4 * (1 - θ) * (klSum P (pi p) + Real.log (1 / ((pi p).toOuterMeasure A).toReal)) := by
  have hPA : ((pi p).filter A hA).support ⊆ (pi p).support := by
    rw [PMF.support_filter]; exact Set.inter_subset_right
  obtain ⟨ωP, hωP, hLP, _, _⟩ := exists_isCoupling_condDisagreeSq_le_dembo P p h hθ
  obtain ⟨ωA, hωA, _, hRA, _⟩ :=
    exists_isCoupling_condDisagreeSq_le_dembo ((pi p).filter A hA) p hPA hθ
  rw [klSum_filter_eq] at hRA
  have hglue := sum_toReal_mul_talagrandConvexDist_sq_le_of_couplings hA hωP hωA
  linarith

private theorem exists_gibbs_tilted_pmf {β : Type*} [Fintype β] (Q : PMF β) (f : β → ℝ) :
    ∃ P : PMF β, P.support ⊆ Q.support ∧
      klSum P Q = (∑ x, (P x).toReal * f x) -
        Real.log (∑ x, (Q x).toReal * Real.exp (f x)) := by
  set Z := ∑ x, (Q x).toReal * Real.exp (f x)
  have hZpos : 0 < Z := by
    obtain ⟨x₀, hx₀⟩ := Q.support_nonempty
    have h0 : 0 < (Q x₀).toReal * Real.exp (f x₀) :=
      mul_pos (ENNReal.toReal_pos hx₀ (PMF.apply_ne_top _ _)) (Real.exp_pos _)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun x => (Q x).toReal * Real.exp (f x))
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (Finset.mem_univ x₀))
  let w : β → ℝ≥0∞ := fun x => ENNReal.ofReal ((Q x).toReal * Real.exp (f x) / Z)
  have hw_sum : ∑' x, w x = 1 := by
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hZpos.le),
      ← Finset.sum_div, div_self hZpos.ne', ENNReal.ofReal_one]
  let P : PMF β := ⟨w, CompleteLattice.summable.hasSum_iff.mpr hw_sum⟩
  have hP_toReal : ∀ x, (P x).toReal = (Q x).toReal * Real.exp (f x) / Z := fun x =>
    ENNReal.toReal_ofReal
      (div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hZpos.le)
  have hP_supp : P.support ⊆ Q.support := fun x hx => by
    by_contra hnot
    rw [PMF.mem_support_iff, Classical.not_not] at hnot
    exact (PMF.mem_support_iff P x).mp hx (show w x = 0 by simp [w, hnot])
  refine ⟨P, hP_supp, ?_⟩
  unfold klSum
  have hterm : ∀ x, (P x).toReal * Real.log ((P x).toReal / (Q x).toReal) =
      (P x).toReal * f x - (P x).toReal * Real.log Z := fun x => by
    by_cases hQ : Q x = 0
    · have hP : P x = 0 := show w x = 0 by simp [w, hQ]
      simp [hP]
    have hQpos : 0 < (Q x).toReal := ENNReal.toReal_pos hQ (PMF.apply_ne_top _ _)
    rw [hP_toReal x, mul_div_assoc, mul_div_cancel_left₀ _ hQpos.ne',
      Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]

/-- **Talagrand–Dembo exponential-moment convex distance inequality** [Talagrand1995, Dembo1997,
BoucheronLugosiMassart2013]: for any product law `pi p` with uniform coordinate support floor
`θ < 1` and any event `A` meeting `(pi p).support`,
`E_{X ~ pi p}[exp (d_T(X, A)² / (4 * (1 - θ)))] ≤ 1 / Pr_{pi p}[A]`. -/
theorem sum_toReal_mul_exp_talagrandConvexDist_sq_div_le [DecidableEq ι] [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) {A : Set (∀ i, α i)} (hA : ∃ x ∈ A, x ∈ (pi p).support)
    {θ : ℝ} (hθ1 : θ < 1)
    (hθ : ∀ i, ∀ a ∈ (p i).support, θ ≤ (p i a).toReal) :
    ∑ x, (pi p x).toReal * Real.exp ((talagrandConvexDist x A).toReal ^ 2 / (4 * (1 - θ))) ≤
      1 / ((pi p).toOuterMeasure A).toReal := by
  have hcpos : 0 < 4 * (1 - θ) := by linarith
  let f : (∀ i, α i) → ℝ := fun x => (talagrandConvexDist x A).toReal ^ 2 / (4 * (1 - θ))
  obtain ⟨P, hP_supp, hP_kl⟩ := exists_gibbs_tilted_pmf (pi p) f
  have hbound := sum_toReal_mul_talagrandConvexDist_sq_le P p hP_supp hA hθ
  have hdiv : ∑ x, (P x).toReal * f x ≤
      klSum P (pi p) + Real.log (1 / ((pi p).toOuterMeasure A).toReal) := by
    have hrew : ∑ x, (P x).toReal * f x =
        (∑ x, (P x).toReal * (talagrandConvexDist x A).toReal ^ 2) / (4 * (1 - θ)) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by simp only [f, mul_div_assoc]
    rw [hrew, div_le_iff₀ hcpos]
    linarith
  have hlog : Real.log (∑ x, (pi p x).toReal * Real.exp (f x)) ≤
      Real.log (1 / ((pi p).toOuterMeasure A).toReal) := by linarith
  have hZpos : 0 < ∑ x, (pi p x).toReal * Real.exp (f x) := by
    obtain ⟨x₀, hx₀⟩ := (pi p).support_nonempty
    exact lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos hx₀ (PMF.apply_ne_top _ _)) (Real.exp_pos _))
      (Finset.single_le_sum (f := fun x => (pi p x).toReal * Real.exp (f x))
        (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (Finset.mem_univ x₀))
  have hApos : 0 < ((pi p).toOuterMeasure A).toReal :=
    (toOuterMeasure_toReal_pos_iff (pi p) A).mpr hA
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log hZpos, Real.exp_log (one_div_pos.mpr hApos)] at hexp

/-- **Talagrand–Dembo two-event convex distance concentration**: if `θ < 1` lower-bounds
`(p i a).toReal` on `(p i).support` and `ENNReal.ofReal t ≤ talagrandConvexDist x A` (`0 ≤ t`)
for all `x ∈ B`, then `Pr[A] · Pr[B] ≤ exp (-t² / (4 * (1 - θ)))`. -/
theorem mul_toOuterMeasure_le_exp_neg_sq_div_dembo [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (A B : Set (∀ i, α i)) {t θ : ℝ}
    (ht : 0 ≤ t) (hθ1 : θ < 1)
    (hθ : ∀ i, ∀ a ∈ (p i).support, θ ≤ (p i a).toReal)
    (hsep : ∀ x ∈ B, ENNReal.ofReal t ≤ talagrandConvexDist x A) :
    ((pi p).toOuterMeasure A).toReal * ((pi p).toOuterMeasure B).toReal ≤
      Real.exp (-t ^ 2 / (4 * (1 - θ))) := by
  classical
  let (i : ι) := Fintype.ofFinite (α i)
  set pA := ((pi p).toOuterMeasure A).toReal
  set pB := ((pi p).toOuterMeasure B).toReal
  rcases (ENNReal.toReal_nonneg : 0 ≤ pA).eq_or_lt with hA0 | hApos
  · linarith [mul_eq_zero_of_left hA0.symm pB, Real.exp_pos (-t ^ 2 / (4 * (1 - θ)))]
  have hA := (toOuterMeasure_toReal_pos_iff (pi p) A).mp hApos
  have hAne : A ≠ ∅ := Set.Nonempty.ne_empty ⟨hA.choose, hA.choose_spec.1⟩
  have hcpos : 0 < 4 * (1 - θ) := by linarith
  have hmgf := sum_toReal_mul_exp_talagrandConvexDist_sq_div_le p hA hθ1 hθ
  have hmarkov : pB * Real.exp (t ^ 2 / (4 * (1 - θ))) ≤
      ∑ x, (pi p x).toReal * Real.exp ((talagrandConvexDist x A).toReal ^ 2 / (4 * (1 - θ))) := by
    rw [show pB = ∑ x, if x ∈ B then (pi p x).toReal else 0 from toOuterMeasure_apply_toReal _ B,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ B
    · rw [ite_eq_left hx]
      have htx : t ≤ (talagrandConvexDist x A).toReal := by
        have _ : talagrandConvexDist x A ≠ ⊤ := (talagrandConvexDist_eq_top_iff x A).not.mpr hAne
        have hle := hsep x hx
        ennreal_to_real at hle
        exact hle
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ht htx 2) hcpos.le
    · rw [ite_eq_right hx, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hprod : pA * pB * Real.exp (t ^ 2 / (4 * (1 - θ))) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (hmarkov.trans hmgf) hApos.le
    rw [mul_one_div_cancel hApos.ne'] at this
    linarith
  rw [neg_div, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact hprod

/-- **Talagrand's classical two-event convex distance concentration** [Talagrand1995]:
unconditionally for any product law `pi p` on a finite product space, if
`ENNReal.ofReal t ≤ talagrandConvexDist x A` (`0 ≤ t`) for all `x ∈ B`, then
`Pr[A] · Pr[B] ≤ exp (-t² / 4)`. -/
theorem mul_toOuterMeasure_le_exp_neg_sq_div_four [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (A B : Set (∀ i, α i)) {t : ℝ} (ht : 0 ≤ t)
    (hsep : ∀ x ∈ B, ENNReal.ofReal t ≤ talagrandConvexDist x A) :
    ((pi p).toOuterMeasure A).toReal * ((pi p).toOuterMeasure B).toReal ≤
      Real.exp (-t ^ 2 / 4) := by
  have h := mul_toOuterMeasure_le_exp_neg_sq_div_dembo p A B ht zero_lt_one
    (fun _ _ _ => ENNReal.toReal_nonneg) hsep
  simpa only [sub_zero, mul_one] using h

/-- **Sharp uniform Boolean hypercube exponential-moment convex distance inequality**: on
`ι → Bool` under `Q = pi (fun _ => PMF.uniformOfFintype Bool)`,
`E_{X ~ Q}[exp (d_T(X, A)² / 2)] ≤ 1 / Pr_Q[A]`. -/
theorem sum_toReal_mul_exp_talagrandConvexDist_sq_div_two_le [DecidableEq ι]
    {A : Set (ι → Bool)} (hA : A.Nonempty) :
    let U : ι → PMF Bool := fun _ => PMF.uniformOfFintype Bool
    ∑ x, (pi U x).toReal * Real.exp ((talagrandConvexDist x A).toReal ^ 2 / 2) ≤
      1 / ((pi U).toOuterMeasure A).toReal := by
  intro U
  have hAsupp : ∃ x ∈ A, x ∈ (pi U).support := ⟨hA.choose, hA.choose_spec, by
    rw [mem_support_pi_iff]; intro i; simp [U, PMF.mem_support_iff]⟩
  have hθ : ∀ i : ι, ∀ a ∈ (U i).support, (1 / 2 : ℝ) ≤ (U i a).toReal := fun _ _ _ => by
    simp [U, PMF.uniformOfFintype_apply]
  have h := sum_toReal_mul_exp_talagrandConvexDist_sq_div_le U hAsupp (by norm_num) hθ
  have h4 : (4 : ℝ) * (1 - 1 / 2) = 2 := by norm_num
  simpa only [h4] using h

/-- **Sharp uniform Boolean hypercube two-event convex distance concentration**: on `ι → Bool`
under `Q = pi (fun _ => PMF.uniformOfFintype Bool)`, if
`ENNReal.ofReal t ≤ talagrandConvexDist x A` (`0 ≤ t`) for all `x ∈ B`, then
`Pr_Q[A] · Pr_Q[B] ≤ exp (-t² / 2)`. -/
theorem mul_toOuterMeasure_uniformBool_le_exp_neg_sq_div_two
    (A B : Set (ι → Bool)) {t : ℝ} (ht : 0 ≤ t)
    (hsep : ∀ x ∈ B, ENNReal.ofReal t ≤ talagrandConvexDist x A) :
    let U : ι → PMF Bool := fun _ => PMF.uniformOfFintype Bool
    ((pi U).toOuterMeasure A).toReal * ((pi U).toOuterMeasure B).toReal ≤
      Real.exp (-t ^ 2 / 2) := by
  intro U
  have hθ : ∀ i : ι, ∀ a ∈ (U i).support, (1 / 2 : ℝ) ≤ (U i a).toReal := fun _ _ _ => by
    simp [U, PMF.uniformOfFintype_apply]
  have h := mul_toOuterMeasure_le_exp_neg_sq_div_dembo U A B ht (by norm_num) hθ hsep
  have h4 : (4 : ℝ) * (1 - 1 / 2) = 2 := by norm_num
  simpa only [h4] using h

end Concentration

end Cslib.Probability.PMF
