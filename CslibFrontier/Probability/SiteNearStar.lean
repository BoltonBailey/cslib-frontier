/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SiteCentering
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogisticBias
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.ColumnRank
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierDilate
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierRecovery
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Vandermonde

/-!
# The exterior near-star estimate from two-line prices

At unit sites the total single-column budget bounds the price of every spanning column
matrix. For the midpoint biases at sites with barycenter at the tip, a Vandermonde matrix
attains this budget up to a loss of at most `200 M (1 + N/q²) log N`
[OpenAI2026HamiltonianPermanent, Theorem 8.1].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Theorem 8.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Filter Topology MeasureTheory Module Cslib.CAT0
namespace Cslib.SubspaceExpr.AdditiveSupplierValue

open Cslib.SubspaceExpr.SupplierValue

variable {K Z : Type} [Field K] [MetricSpace Z] {C : SiteCone Z}
  (V : AdditiveSupplierValue K C)

/-- At unit sites every spanning column matrix has price at most the sum of its
single-column budgets. This follows by integrating the nonnegative threshold rank loss. -/
theorem val_columns_le_sum_budget {N b : ℕ} (A : Matrix (Fin b) (Fin N) K)
    (y : Fin N → Z) (θ : Fin N → ℝ) (hA : ⨆ i, colSub A i = ⊤)
    (hy : ∀ i, dist (y i) C.tip = 1) (hp : V.HasPairPrices) :
    V.val (colSub A) (fun i => (y i, θ i)) ≤ ∑ i, Real.softplus (θ i) := by
  let lab := fun i => (y i, θ i)
  let R := fun s => V.rank (colSub A) (lower lab s)
  let F := fun i s => PPExpr.atom (K := K) (y i, θ i - s)
  have hF (i : Fin N) (s : ℝ) : V.toDimCalculus.dim (F i s) = Real.sigmoid (θ i - s) := by
    have h := hp.dim_atom (y i) (s - θ i)
    rw [hy, Logistic.scaledMeasure_real_Ioi one_pos, div_one] at h
    simpa [F, Real.sigmoid, neg_sub] using h
  have hle (s : ℝ) : R s ≤ ∑ i, Real.sigmoid (θ i - s) := by
    have h := dim_addImg_zero_le_sum V.toDimCalculus (fun i => F i s) (fun i r => A r i)
    change V.toDimCalculus.dim (PPExpr.addImg _ (fun i => PPExpr.atom (lower lab s i)) _) ≤
      ∑ i, V.toDimCalculus.dim (F i s) at h
    have hm : Matrix.of (fun r i => A r i) = A := rfl
    simpa only [R, hF, V.dim_addImg_atom, hm] using h
  have hR : Antitone R := fun s t hst => V.rank_mono_bias _ _ _
    fun i => ⟨rfl, by simp only [lower]; linarith⟩
  have hlim := V.tendsto_recovery_of_tendsto_rootVal (colSub A) lab (hp.tendsto_rootVal_sub _ _)
    (hp.tendsto_rootVal _ _ hA)
  apply le_of_tendsto_of_tendsto hlim (tendsto_finsetSum _ fun i _ =>
    Real.tendsto_intervalIntegral_sigmoid_sub (θ i))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hneg := intervalIntegral.integral_nonneg_of_forall (μ := volume) (neg_nonpos.mpr hT)
    (fun s => sub_nonneg.mpr (V.rank_le (colSub A) (lower lab s)))
  have hi (i : Fin N) : IntervalIntegrable (fun s => Real.sigmoid (θ i - s)) volume 0 T :=
    (continuous_sigmoid.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  refine (sub_le_self _ hneg).trans ?_
  rw [← intervalIntegral.integral_finsetSum fun i _ => hi i]
  apply intervalIntegral.integral_mono_on hT hR.intervalIntegrable _ (fun s _ => hle s)
  convert IntervalIntegrable.sum Finset.univ (fun i _ => hi i) using 1
  funext s
  simp [Finset.sum_apply]

private theorem dyadic_deficit_bound {N b q : ℕ} (hN : 2 ≤ N) (hb : b ≤ N) (hq : 0 < q)
    {M : ℝ} (hM : 100 * Real.log N ≤ M) :
    let L := Nat.log 2 N + 1
    2 * (M * (1 + 2 * 1 + ((L : ℝ) + 2) *
      ((√(5 * (N : ℝ)) + (1 / q + 2 * Real.exp (-(M / 4)) / M) * N) ^ 2 / (2 * N)))) +
        (N + b) * Real.exp (-M) ≤ 200 * M * (1 + N / (q : ℝ) ^ 2) * Real.log N := by
  dsimp only
  push_cast
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have htwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at htwo
  have hlog := htwo.trans (Real.log_le_log (by norm_num) hn)
  have hm : 1 ≤ M := by linarith
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlevel := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlevel
  have hL : ((Nat.log 2 N : ℕ) : ℝ) + 1 + 2 ≤ 8 * Real.log N := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (Nat.log 2 N) : 0 ≤ (Nat.log 2 N : ℝ))
      (sub_nonneg.mpr htwo)]
  have htrunc := Logistic.truncation_error_le_inv_pow hN hM
  have hNpow : (N : ℝ) ≤ (N : ℝ) ^ 10 := by
    simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N) (by decide : 1 ≤ 10)
  have he : 2 * Real.exp (-(M / 4)) / M * N ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right htrunc hn'.le).trans
    rw [one_div_mul_eq_div, div_le_one (by positivity)]
    exact hNpow
  let x := (N : ℝ) / q
  let r := √(5 * (N : ℝ))
  let a := 1 + (N : ℝ) / (q : ℝ) ^ 2
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have hr : r ^ 2 = 5 * N := Real.sq_sqrt (by positivity)
  have hs : (r + (1 / q + 2 * Real.exp (-(M / 4)) / M) * N) ^ 2 ≤ (r + x + 1) ^ 2 := by
    apply pow_le_pow_left₀ (by dsimp [r]; positivity)
    dsimp only [x]
    rw [add_mul, one_div_mul_eq_div]
    linarith
  have hx : x ^ 2 = (N : ℝ) * ((N : ℝ) / (q : ℝ) ^ 2) := by dsimp [x]; ring
  have hmix : (r + (1 / q + 2 * Real.exp (-(M / 4)) / M) * N) ^ 2 / (2 * N) ≤ 10 * a := by
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp only [a]
    nlinarith only [hs, hr, hx, hn, sq_nonneg (r - x), sq_nonneg (r - 1),
      sq_nonneg (x - 1), sq_nonneg x]
  have hproduct := mul_le_mul hL hmix (by positivity) (by linarith)
  have htail : ((N : ℝ) + b) * Real.exp (-M) ≤ 2 := by
    have he' : Real.exp (-M) ≤ (N : ℝ)⁻¹ := by
      rw [← Real.exp_log hn', ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have hb' : (b : ℝ) ≤ N := by exact_mod_cast hb
    calc
      _ ≤ (2 * N) * (N : ℝ)⁻¹ := mul_le_mul (by linarith) he' (by positivity) (by positivity)
      _ = 2 := by field_simp
  have hal : 1 / 2 ≤ a * Real.log N := by
    simpa using mul_le_mul ha hlog (by norm_num) (by linarith)
  have hmain : 3 + (((Nat.log 2 N : ℕ) : ℝ) + 1 + 2) *
      ((r + (1 / q + 2 * Real.exp (-(M / 4)) / M) * N) ^ 2 / (2 * N)) ≤
      86 * (a * Real.log N) := by linarith only [hal, hproduct]
  have hlast : 1 / 2 ≤ M * (a * Real.log N) := by
    simpa using mul_le_mul hm hal (by norm_num) (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left hmain (by linarith : 0 ≤ M), htail, hlast]

/-- **Exterior near-star estimate**, relative to the two-line exterior price formula.
Each unit site occurs once at each midpoint, in the increasing bias order of
[OpenAI2026HamiltonianPermanent, Theorem 8.1]. The absolute constant can be taken to be 200. -/
theorem exists_vandermonde_near_star [Infinite K] [CompleteCAT0Space Z]
    {ι : Type} [Fintype ι] {N b q : ℕ} (slots : Fin N ≃ ι × Fin q)
    (hNb : N = 2 * b) (hb : 0 < b)
    (y : ι → Z) (hbar : IsBarycenter (fun _ => 1) y C.tip)
    (hy : ∀ i, dist (y i) C.tip = 1) (θ : Fin N → ℝ) {M : ℝ}
    (hM : 100 * Real.log N ≤ M)
    (hθ : ∀ i, θ i = midpointGrid q M (slots i).2) (hp : V.HasPairPrices) :
    ∃ t : Fin N → K, Function.Injective t ∧
      let loss := ∑ i, Real.softplus (θ i) -
        V.val (colSub (Matrix.rectVandermonde t 1 b).transpose) (fun i => (y (slots i).1, θ i))
      0 ≤ loss ∧ loss ≤ 200 * M * (1 + N / (q : ℝ) ^ 2) * Real.log N := by
  have hN : 2 ≤ N := by omega
  have hq := Fin.pos (slots ⟨0, by omega⟩).2
  have hn : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hpos : 0 < M := lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos hn)) hM
  have hlevels : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  obtain ⟨t, ht, hbound⟩ := V.exists_vandermonde_deficit_le_of_site_prices slots hNb hb
    hlevels y hbar θ hpos hθ hy hp
  exact ⟨t, ht, sub_nonneg.mpr (V.val_columns_le_sum_budget _ _ θ
    (iSup_colSub_transpose_rectVandermonde t ht (by omega)) (fun i => hy (slots i).1) hp),
    hbound.trans (dyadic_deficit_bound hN (by omega) hq hM)⟩

end Cslib.SubspaceExpr.AdditiveSupplierValue
