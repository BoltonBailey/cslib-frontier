/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Complex/CanonicalProduct.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.WeierstrassFactor
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Canonical products

This file defines Weierstrass canonical products
`Cslib.ForMathlib.Complex.canonicalProduct m a z = ∏' n, weierstrassFactor m (z / a n)`
for a nonzero sequence `a : ℕ → ℂ` satisfying `∑ ‖a n‖⁻¹ ^ (m + 1) < ∞`, corresponding to the
infinite primary-factor product `∏ (1 - x / ξ_μ) exp (Q_μ(x))` of genus `m` in [Hadamard1893]
§1 eq. (1) (p. 171), as the named canonical-product building block toward the full finite-order
Hadamard factorization theorem `F(z) = e^{G(z)} ∏ E_m(z / a_n)` (deferred to a follow-up PR).

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CanonicalProduct`).

## Main definitions

* `Cslib.ForMathlib.Complex.canonicalProduct`: the canonical product `∏' n, E_m(z / a n)`.

## Main results

* `Cslib.ForMathlib.Complex.hasProdLocallyUniformlyOn_canonicalProduct`: locally uniform
  convergence on `ℂ`.
* `Cslib.ForMathlib.Complex.differentiable_canonicalProduct`: holomorphicity on all of `ℂ`.
* `Cslib.ForMathlib.Complex.canonicalProduct_eq_zero_iff`: the zero set of `canonicalProduct m a`
  is `Set.range a`.
* `Cslib.ForMathlib.Complex.logDeriv_canonicalProduct_eq_tsum`: logarithmic derivative of
  `canonicalProduct m a` away from `Set.range a` for any genus `m : ℕ`.
* `Cslib.ForMathlib.Complex.logDeriv_canonicalProduct_one_eq_tsum`: genus-one specialization
  `∑' n, (1 / (z - a n) + 1 / a n)`.

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Complex Filter Topology

namespace Cslib.ForMathlib.Complex

/-- The canonical product `∏' n, E_m(z / a_n)` attached to a sequence `a : ℕ → ℂ`. -/
def canonicalProduct (m : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∏' n : ℕ, weierstrassFactor m (z / a n)

/-- Defining infinite-product formula for `canonicalProduct m a z`. -/
theorem canonicalProduct_def (m : ℕ) (a : ℕ → ℂ) (z : ℂ) :
    canonicalProduct m a z = ∏' n : ℕ, weierstrassFactor m (z / a n) := by
  unfold canonicalProduct
  rfl

/-- At `z = 0`, every canonical product evaluates to `1`. -/
@[simp]
theorem canonicalProduct_at_zero (m : ℕ) (a : ℕ → ℂ) : canonicalProduct m a 0 = 1 := by
  simp [canonicalProduct]

/-- The canonical product converges locally uniformly on `ℂ` under `∑ ‖a n‖⁻¹ ^ (m + 1) < ∞`. -/
theorem hasProdLocallyUniformlyOn_canonicalProduct {m : ℕ} {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1))) (h_nonzero : ∀ n, a n ≠ 0) :
    HasProdLocallyUniformlyOn (fun n z => weierstrassFactor m (z / a n))
      (canonicalProduct m a) Set.univ := by
  rw [funext (canonicalProduct_def m a)]
  exact hasProdLocallyUniformlyOn_weierstrassFactor_div_of_summable_inv_pow h_sum h_nonzero

/-- The canonical product is locally uniformly multipliable on `ℂ`. -/
theorem multipliableLocallyUniformlyOn_canonicalProduct {m : ℕ} {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1))) (h_nonzero : ∀ n, a n ≠ 0) :
    MultipliableLocallyUniformlyOn (fun n z => weierstrassFactor m (z / a n)) Set.univ :=
  (hasProdLocallyUniformlyOn_canonicalProduct h_sum h_nonzero).multipliableLocallyUniformlyOn

/-- The canonical product converges uniformly on every compact subset of `ℂ`. -/
theorem hasProdUniformlyOn_canonicalProduct_compact {m : ℕ} {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1))) (h_nonzero : ∀ n, a n ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun n z => weierstrassFactor m (z / a n)) (canonicalProduct m a) K :=
  ((hasProdLocallyUniformlyOn_canonicalProduct h_sum h_nonzero).mono
    (Set.subset_univ K)).hasProdUniformlyOn_of_isCompact hK

/-- Uniform convergence on compact sets of finite partial products of `canonicalProduct`. -/
theorem canonicalProduct_converges_uniformOn_compact {m : ℕ} {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1))) (h_nonzero : ∀ n, a n ≠ 0) :
    ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun s z => ∏ n ∈ s, weierstrassFactor m (z / a n))
        (canonicalProduct m a) Filter.atTop K :=
  fun _ hK => hasProdUniformlyOn_iff_tendstoUniformlyOn.1
    (hasProdUniformlyOn_canonicalProduct_compact h_sum h_nonzero hK)

/-- The canonical product is entire under `∑ ‖a n‖⁻¹ ^ (m + 1) < ∞`. -/
@[fun_prop]
theorem differentiable_canonicalProduct {m : ℕ} {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1))) (h_nonzero : ∀ n, a n ≠ 0) :
    Differentiable ℂ (canonicalProduct m a) := by
  have hloc := (hasProdLocallyUniformlyOn_canonicalProduct
    h_sum h_nonzero).tendstoLocallyUniformlyOn_finsetRange
  have hpartial : ∀ᶠ N in Filter.atTop,
      DifferentiableOn ℂ (fun z => ∏ n ∈ Finset.range N, weierstrassFactor m (z / a n))
        Set.univ :=
    Filter.Eventually.of_forall fun _ => by fun_prop
  exact differentiableOn_univ.mp <| hloc.differentiableOn hpartial isOpen_univ

/-- The canonical product is analytic on `ℂ` under `∑ ‖a n‖⁻¹ ^ (m + 1) < ∞`. -/
theorem analyticOnNhd_canonicalProduct {m : ℕ} {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1))) (h_nonzero : ∀ n, a n ≠ 0) :
    AnalyticOnNhd ℂ (canonicalProduct m a) Set.univ :=
  (differentiableOn_univ.mpr (differentiable_canonicalProduct h_sum h_nonzero)).analyticOnNhd
    isOpen_univ

/-- The canonical product vanishes at each prescribed zero `a n` whenever `a n ≠ 0`. -/
theorem canonicalProduct_apply_eq_zero {m : ℕ} {a : ℕ → ℂ} {n : ℕ} (han : a n ≠ 0) :
    canonicalProduct m a (a n) = 0 :=
  tprod_of_exists_eq_zero ⟨n, by simp [han]⟩

/-- Away from `Set.range a`, the canonical product is nonzero. -/
theorem canonicalProduct_ne_zero {m : ℕ} {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1))) (h_nonzero : ∀ n, a n ≠ 0)
    {z : ℂ} (hz : z ∉ Set.range a) :
    canonicalProduct m a z ≠ 0 := by
  let f : ℕ → ℂ := fun n => weierstrassFactor m (z / a n) - 1
  have hfn : ∀ n, 1 + f n ≠ 0 := by
    intro n
    have hza : z ≠ a n := fun h => hz ⟨n, h.symm⟩
    simpa [f] using (weierstrassFactor_div_eq_zero_iff m (h_nonzero n)).not.2 hza
  have hnormsumm : Summable (fun n : ℕ => ‖weierstrassFactor m (z / a n) - 1‖) :=
    summable_norm_weierstrassFactor_div_sub_one_of_summable_inv_pow h_sum h_nonzero z
  simpa [canonicalProduct_def, f] using tprod_one_add_ne_zero_of_summable hfn hnormsumm

/-- The zero set of the canonical product is `Set.range a`. -/
theorem canonicalProduct_eq_zero_iff {m : ℕ} {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1))) (h_nonzero : ∀ n, a n ≠ 0)
    {z : ℂ} :
    canonicalProduct m a z = 0 ↔ z ∈ Set.range a := by
  refine ⟨fun hz0 => ?_, ?_⟩
  · by_contra hzrange
    exact canonicalProduct_ne_zero h_sum h_nonzero hzrange hz0
  · rintro ⟨n, rfl⟩
    exact canonicalProduct_apply_eq_zero (h_nonzero n)

/-- Logarithmic derivative of a scaled Weierstrass factor `w ↦ E_m(w / a)` at `z ≠ a`. -/
theorem logDeriv_weierstrassFactor_div (m : ℕ) {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ a) :
    logDeriv (fun w : ℂ => weierstrassFactor m (w / a)) z =
      1 / (z - a) + ∑ k ∈ Finset.range m, z ^ k / a ^ (k + 1) := by
  have hE : (fun w : ℂ => weierstrassFactor m (w / a)) =
      (fun w : ℂ => 1 - w / a) * fun w : ℂ => Complex.exp (partialLogSum m (w / a)) := by
    ext w
    exact weierstrassFactor_def m (w / a)
  have hf : 1 - z / a ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq ha).1 hz))
  rw [hE]
  rw [logDeriv_mul (f := fun w : ℂ => 1 - w / a)
    (g := fun w : ℂ => Complex.exp (partialLogSum m (w / a))) z hf (Complex.exp_ne_zero _)
    (by fun_prop) (by fun_prop)]
  have hleft : logDeriv (fun w : ℂ => 1 - w / a) z = 1 / (z - a) := by
    have hderiv : deriv (fun w : ℂ => 1 - w / a) z = -(1 / a) := by simp [one_div]
    rw [logDeriv_apply, hderiv]
    have haz : z - a ≠ 0 := sub_ne_zero.mpr hz
    field_simp [ha, haz]
    ring
  have hright : logDeriv (fun w : ℂ => Complex.exp (partialLogSum m (w / a))) z =
      ∑ k ∈ Finset.range m, z ^ k / a ^ (k + 1) := by
    have hcomp : HasDerivAt (fun w : ℂ => partialLogSum m (w / a))
        ((∑ k ∈ Finset.range m, (z / a) ^ k) * (1 / a)) z := by
      have hdiv : HasDerivAt (fun w : ℂ => w / a) (1 / a) z := by
        simpa [one_div] using (hasDerivAt_id z).div_const a
      exact (hasDerivAt_partialLogSum m (z / a)).comp z hdiv
    have hexp : HasDerivAt (fun w : ℂ => Complex.exp (partialLogSum m (w / a)))
        (Complex.exp (partialLogSum m (z / a)) *
          ((∑ k ∈ Finset.range m, (z / a) ^ k) * (1 / a))) z :=
      (Complex.hasDerivAt_exp (partialLogSum m (z / a))).comp z hcomp
    rw [logDeriv_apply, hexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, pow_succ]
    ring
  rw [hleft, hright]

/-- Genus-one specialization of `logDeriv_weierstrassFactor_div`. -/
theorem logDeriv_weierstrassFactor_one_div {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ a) :
    logDeriv (fun w : ℂ => weierstrassFactor 1 (w / a)) z = 1 / (z - a) + 1 / a := by
  simpa using logDeriv_weierstrassFactor_div 1 ha hz

/-- Rational telescoping identity for the logarithmic-derivative summand of `w ↦ E_m(w / a)` at
`a ≠ 0` and `z ≠ a`. -/
theorem one_div_sub_add_sum_eq (m : ℕ) {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ a) :
    1 / (z - a) + ∑ k ∈ Finset.range m, z ^ k / a ^ (k + 1) = z ^ m / (a ^ m * (z - a)) := by
  have haz : z - a ≠ 0 := sub_ne_zero.mpr hz
  induction m with
  | zero => simp
  | succ m hm =>
      rw [Finset.sum_range_succ, ← add_assoc, hm]
      have ham : a ^ m ≠ 0 := pow_ne_zero m ha
      field_simp [ha, ham, haz]
      ring

/-- The logarithmic derivative of a canonical product equals the sum of the factor logarithmic
derivatives away from `Set.range a`. -/
theorem logDeriv_canonicalProduct_eq_tsum {m : ℕ} {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1))) (h_nonzero : ∀ n, a n ≠ 0)
    {z : ℂ} (hz : z ∉ Set.range a) :
    logDeriv (canonicalProduct m a) z =
      ∑' n : ℕ, (1 / (z - a n) + ∑ k ∈ Finset.range m, z ^ k / a n ^ (k + 1)) := by
  let Φ : ℕ → ℂ → ℂ := fun n w => weierstrassFactor m (w / a n)
  have hf : ∀ n, Φ n z ≠ 0 := fun n =>
    (weierstrassFactor_div_eq_zero_iff m (h_nonzero n)).not.2 fun h => hz ⟨n, h.symm⟩
  have hd : ∀ n, DifferentiableOn ℂ (Φ n) Set.univ := fun n => by
    change DifferentiableOn ℂ (fun w => weierstrassFactor m (w / a n)) Set.univ
    fun_prop
  have hterm : ∀ n, logDeriv (Φ n) z =
      1 / (z - a n) + ∑ k ∈ Finset.range m, z ^ k / a n ^ (k + 1) :=
    fun n => logDeriv_weierstrassFactor_div m (h_nonzero n) fun h => hz ⟨n, h.symm⟩
  have hm : Summable fun n => logDeriv (Φ n) z := by
    have hbound : Summable fun n : ℕ => 2 * ‖z‖ ^ m * ‖a n‖⁻¹ ^ (m + 1) :=
      h_sum.mul_left (2 * ‖z‖ ^ m)
    refine Summable.of_norm_bounded_eventually_nat hbound ?_
    have htend := tendsto_norm_atTop_of_summable_inv_pow h_sum h_nonzero
    filter_upwards [(Filter.tendsto_atTop.1 htend) (2 * ‖z‖)] with n hn
    have hza : z ≠ a n := fun h => hz ⟨n, h.symm⟩
    rw [hterm n, one_div_sub_add_sum_eq m (h_nonzero n) hza, norm_div, norm_pow, norm_mul, norm_pow]
    have hsub : ‖a n‖ / 2 ≤ ‖z - a n‖ := by
      have htri := norm_sub_norm_le (a n) z
      rw [norm_sub_rev] at htri
      linarith
    have han_pos : 0 < ‖a n‖ := norm_pos_iff.mpr (h_nonzero n)
    have hden_pos : 0 < ‖a n‖ ^ m * (‖a n‖ / 2) := by positivity
    calc ‖z‖ ^ m / (‖a n‖ ^ m * ‖z - a n‖)
        ≤ ‖z‖ ^ m / (‖a n‖ ^ m * (‖a n‖ / 2)) :=
          div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) m) hden_pos (by gcongr)
      _ = 2 * ‖z‖ ^ m * ‖a n‖⁻¹ ^ (m + 1) := by
          rw [pow_succ, inv_pow]
          field_simp [han_pos.ne']
  have htend : MultipliableLocallyUniformlyOn Φ Set.univ :=
    multipliableLocallyUniformlyOn_canonicalProduct h_sum h_nonzero
  have hnez : (∏' n, Φ n z) ≠ 0 := by
    simpa [Φ, canonicalProduct_def] using canonicalProduct_ne_zero h_sum h_nonzero hz
  have hlog : logDeriv (∏' n, Φ n ·) z = ∑' n, logDeriv (Φ n) z :=
    logDeriv_tprod_eq_tsum isOpen_univ (by simp) hf hd hm htend hnez
  calc logDeriv (canonicalProduct m a) z
      = logDeriv (fun x => ∏' n, Φ n x) z := by rw [funext (canonicalProduct_def m a)]
    _ = ∑' n, logDeriv (Φ n) z := hlog
    _ = ∑' n : ℕ, (1 / (z - a n) + ∑ k ∈ Finset.range m, z ^ k / a n ^ (k + 1)) :=
        tsum_congr hterm

/-- Logarithmic derivative of a genus-one canonical product away from `Set.range a`. -/
theorem logDeriv_canonicalProduct_one_eq_tsum {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (2 : ℕ))) (h_nonzero : ∀ n, a n ≠ 0)
    {z : ℂ} (hz : z ∉ Set.range a) :
    logDeriv (canonicalProduct 1 a) z = ∑' n : ℕ, (1 / (z - a n) + 1 / a n) := by
  simpa using logDeriv_canonicalProduct_eq_tsum h_sum h_nonzero hz

private example : canonicalProduct 1 (fun n : ℕ => ((n + 1 : ℕ) : ℂ)) 0 = 1 := by simp

private example : canonicalProduct 1 (fun n : ℕ => ((n + 1 : ℕ) : ℂ)) 1 = 0 := by
  simpa using canonicalProduct_apply_eq_zero (m := 1) (n := 0)
    (a := fun n : ℕ => ((n + 1 : ℕ) : ℂ)) (by norm_num)

end Cslib.ForMathlib.Complex
