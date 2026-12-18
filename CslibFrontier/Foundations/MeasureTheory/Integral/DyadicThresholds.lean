/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Threshold losses

Two estimates for a loss `K t` that is antitone in a threshold `t ≥ 0`.

* **Positive parts.** The loss at a threshold is often the expected positive part of a sum above a
  level `v > 0`. Then `(z - v)₊ ≤ z² / (4 v)` bounds it by the second moment
  (`MeasureTheory.integral_max_sub_zero_le`).
* **Dyadic integration.** If `K 0 ≤ c 2^J` and `K (M / 2^j) ≤ a + b 2^j` at the dyadic tests
  `1 ≤ j ≤ J`, then `∫₀^{2M} K ≤ M (c + 2a + (J + 2) b)`
  (`AntitoneOn.intervalIntegral_zero_two_mul_le`): every dyadic interval costs `O(M)`.

These are the integration steps of the one-bias-per-site lemma
[Anonymous, Lemma 12][Anonymous2026MonotoneCNF] (Section 5.2), which integrates the deficit of the
exterior recovery formula [OpenAI2026HamiltonianPermanent, §10] over thresholds to get
`O(M log d)`. Since the tests there hold only on average over a random choice,
`Fintype.expect_intervalIntegral_zero_two_mul_le` integrates an average of antitone losses.

## Main results

* `MonotoneOn.intervalIntegral_bounds`, `AntitoneOn.intervalIntegral_bounds`: two-sided endpoint
  rectangle bounds for interval integrals of monotone and antitone functions.
* `MeasureTheory.integral_max_sub_zero_le`: `E (Z - v)₊ ≤ E Z² / (4 v)` for `v > 0`.
* `AntitoneOn.intervalIntegral_zero_two_mul_le`: dyadic tests bound the integral over `[0, 2M]`.
* `Fintype.expect_intervalIntegral_zero_two_mul_le`: the same for an average of antitone losses.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Lemma 12][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, §10
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Cslib.ForMathlib.Real

/-- The positive part of `z - v` is at most `z² / (4 v)` for `v > 0`. -/
theorem max_sub_zero_le_sq_div (z : ℝ) {v : ℝ} (hv : 0 < v) :
    max (z - v) 0 ≤ z ^ 2 / (4 * v) := by
  rw [le_div_iff₀ (by positivity)]
  rcases le_total (z - v) 0 with h | h
  · rw [max_eq_right h, zero_mul]; positivity
  · rw [max_eq_left h]; nlinarith [sq_nonneg (z - 2 * v)]

end Cslib.ForMathlib.Real

open Cslib.ForMathlib.Real (max_sub_zero_le_sq_div)

namespace MeasureTheory

/-- The expected positive part of `Z - v` is at most the second moment of `Z` over `4 v`. -/
theorem integral_max_sub_zero_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℝ}
    (hZ : Integrable (fun ω => Z ω ^ 2) μ) {v : ℝ} (hv : 0 < v) :
    ∫ ω, max (Z ω - v) 0 ∂μ ≤ (∫ ω, Z ω ^ 2 ∂μ) / (4 * v) := by
  rw [← integral_div]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => le_max_right _ _)
    (hZ.div_const _) (Filter.Eventually.of_forall fun ω => max_sub_zero_le_sq_div _ hv)

end MeasureTheory

section MonotoneBounds

open intervalIntegral

/-- For `f` monotone on `[a, b]` with `a ≤ b`,
`(b - a) * f a ≤ ∫ t in a..b, f t ≤ (b - a) * f b`. -/
theorem MonotoneOn.intervalIntegral_bounds {f : ℝ → ℝ} {a b : ℝ} (hf : MonotoneOn f (Set.Icc a b))
    (hab : a ≤ b) :
    (b - a) * f a ≤ ∫ t in a..b, f t ∧ ∫ t in a..b, f t ≤ (b - a) * f b := by
  have hint : IntervalIntegrable f volume a b := (Set.uIcc_of_le hab ▸ hf).intervalIntegrable
  refine ⟨?_, ?_⟩
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      integral_mono_on hab intervalIntegrable_const hint fun _ ht => hf ⟨le_rfl, hab⟩ ht ht.1
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      integral_mono_on hab hint intervalIntegrable_const fun _ ht => hf ht ⟨hab, le_rfl⟩ ht.2

/-- For `f` antitone on `[a, b]` with `a ≤ b`,
`(b - a) * f b ≤ ∫ t in a..b, f t ≤ (b - a) * f a`. -/
theorem AntitoneOn.intervalIntegral_bounds {f : ℝ → ℝ} {a b : ℝ} (hf : AntitoneOn f (Set.Icc a b))
    (hab : a ≤ b) :
    (b - a) * f b ≤ ∫ t in a..b, f t ∧ ∫ t in a..b, f t ≤ (b - a) * f a := by
  have ⟨h1, h2⟩ := hf.neg.intervalIntegral_bounds hab
  simp only [intervalIntegral.integral_neg, mul_neg, neg_le_neg_iff] at h1 h2
  exact ⟨h2, h1⟩

end MonotoneBounds

section AntitoneBounds

variable {K : ℝ → ℝ}

private theorem icc_of_ici (hK : AntitoneOn K (Ici 0)) {x y : ℝ} (hx : 0 ≤ x) :
    AntitoneOn K (Icc x y) :=
  hK.mono fun _ ht => le_trans hx ht.1

/-- An antitone function on the nonnegative ray is integrable on each finite subinterval. -/
theorem Cslib.ForMathlib.AntitoneOn.intervalIntegrable_of_ici
    (hK : AntitoneOn K (Ici 0)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable K volume x y :=
  AntitoneOn.intervalIntegrable (by rw [uIcc_of_le hxy]; exact icc_of_ici hK hx)

open Cslib.ForMathlib.AntitoneOn (intervalIntegrable_of_ici)

namespace AntitoneOn

/-- The dyadic intervals between `M / 2^(n+1)` and `M / 2` cost `b M` each, plus `a M / 2^(j+1)`
for the interval starting at `M / 2^(j+1)`. -/
private theorem intervalIntegral_dyadic_le {M a b : ℝ} (hM : 0 ≤ M) (hK : AntitoneOn K (Ici 0))
    (n : ℕ) (htest : ∀ j, 2 ≤ j → j ≤ n + 1 → K (M / 2 ^ j) ≤ a + b * 2 ^ j) :
    ∫ t in M / 2 ^ (n + 1)..M / 2, K t ≤ a * M * (1 / 2 - 1 / 2 ^ (n + 1)) + n * b * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : M / 2 ^ (n + 1 + 1) ≤ M / 2 ^ (n + 1) :=
      div_le_div_of_nonneg_left hM (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have h2 : M / 2 ^ (n + 1) ≤ M / 2 :=
      div_le_div_of_nonneg_left hM (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_ici hK (by positivity) h1)
      (intervalIntegrable_of_ici hK (by positivity) h2)]
    have hfirst := ((icc_of_ici hK (by positivity)).intervalIntegral_bounds h1).2
    have ht := mul_le_mul_of_nonneg_left (htest (n + 1 + 1) (by omega) le_rfl)
      (by positivity : 0 ≤ M / 2 ^ (n + 1 + 1))
    have hrest := ih fun j hj hjn => htest j hj (by omega)
    have hlen : M / 2 ^ (n + 1) - M / 2 ^ (n + 1 + 1) = M / 2 ^ (n + 1 + 1) := by
      rw [pow_succ _ (n + 1)]; field_simp; ring
    rw [hlen] at hfirst
    calc (∫ t in M / 2 ^ (n + 1 + 1)..M / 2 ^ (n + 1), K t) + ∫ t in M / 2 ^ (n + 1)..M / 2, K t
        ≤ M / 2 ^ (n + 1 + 1) * (a + b * 2 ^ (n + 1 + 1)) +
            (a * M * (1 / 2 - 1 / 2 ^ (n + 1)) + n * b * M) := by linarith
      _ = a * M * (1 / 2 - 1 / 2 ^ (n + 1 + 1)) + ↑(n + 1) * b * M := by
          push_cast; rw [pow_succ _ (n + 1)]; field_simp; ring

/-- **Dyadic integration.** An antitone function with `K 0 ≤ c 2^J` and `K (M / 2^j) ≤ a + b 2^j`
at the dyadic tests `1 ≤ j ≤ J` integrates over `[0, 2M]` to at most `M (c + 2a + (J + 2) b)`. -/
theorem intervalIntegral_zero_two_mul_le {M a b c : ℝ} {J : ℕ} (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hJ : 1 ≤ J) (hK : AntitoneOn K (Ici 0)) (h0 : K 0 ≤ c * 2 ^ J)
    (htest : ∀ j, 1 ≤ j → j ≤ J → K (M / 2 ^ j) ≤ a + b * 2 ^ j) :
    ∫ t in 0..2 * M, K t ≤ M * (c + 2 * a + (J + 2) * b) := by
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := ⟨J - 1, by omega⟩
  have h1 : 0 ≤ M / 2 ^ (n + 1) := by positivity
  have h2 : M / 2 ^ (n + 1) ≤ M / 2 :=
    div_le_div_of_nonneg_left hM (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have h3 : M / 2 ≤ 2 * M := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_of_ici hK le_rfl h1)
      (intervalIntegrable_of_ici hK h1 (h2.trans h3)),
    ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_of_ici hK h1 h2)
      (intervalIntegrable_of_ici hK (by positivity) h3)]
  have hA := ((icc_of_ici hK le_rfl).intervalIntegral_bounds h1).2
  have hA' := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ M / 2 ^ (n + 1) - 0)
  have hB := intervalIntegral_dyadic_le hM hK n fun j hj hjn => htest j (by omega) hjn
  have hC := ((icc_of_ici hK (by positivity)).intervalIntegral_bounds h3).2
  have hC' := mul_le_mul_of_nonneg_left (by simpa using htest 1 le_rfl (by omega))
    (by linarith : 0 ≤ 2 * M - M / 2)
  have hcM : (M / 2 ^ (n + 1) - 0) * (c * 2 ^ (n + 1)) = c * M := by
    rw [sub_zero]; field_simp
  have haM : 0 ≤ a * M * (1 / 2 ^ (n + 1)) := by positivity
  cast_nlinarith

end AntitoneOn

end AntitoneBounds

namespace Fintype

/-- **Dyadic integration of an average.** The bound of
`AntitoneOn.intervalIntegral_zero_two_mul_le` holds for the average of a finite family of antitone
functions when `K 0` and the dyadic tests are bounded only on average. -/
theorem expect_intervalIntegral_zero_two_mul_le {Ω : Type*} [Fintype Ω]
    {K : Ω → ℝ → ℝ} {M a b c : ℝ} {J : ℕ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hJ : 1 ≤ J)
    (hK : ∀ ω, AntitoneOn (K ω) (Ici 0)) (h0 : 𝔼 ω, K ω 0 ≤ c * 2 ^ J)
    (htest : ∀ j, 1 ≤ j → j ≤ J → 𝔼 ω, K ω (M / 2 ^ j) ≤ a + b * 2 ^ j) :
    𝔼 ω, ∫ t in 0..2 * M, K ω t ≤ M * (c + 2 * a + (J + 2) * b) := by
  have hint (ω : Ω) : IntervalIntegrable (K ω) volume 0 (2 * M) :=
    Cslib.ForMathlib.AntitoneOn.intervalIntegrable_of_ici (hK ω) le_rfl (by linarith)
  have hcomm : 𝔼 ω, ∫ t in 0..2 * M, K ω t = ∫ t in 0..2 * M, 𝔼 ω, K ω t := by
    simp only [Finset.expect_eq_sum_div_card, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_finsetSum fun ω _ => hint ω]
  rw [hcomm]
  exact AntitoneOn.intervalIntegral_zero_two_mul_le hM ha hJ
    (fun x hx y hy hxy => Finset.expect_le_expect fun ω _ => hK ω hx hy hxy) h0 htest

end Fintype

end
