/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.DecoyCores
import CslibFrontier.Probability.Distinguishing
import CslibFrontier.Probability.DitherMixture
import CslibFrontier.Probability.Divergence.FisherHellinger
import CslibFrontier.Probability.Divergence.FisherMixture
import CslibFrontier.Probability.Divergence.Gaussian
import Mathlib.Data.ZMod.Basic
import Mathlib.Probability.UniformOn

set_option linter.privateModule false

/-!
# Distinguishing signals in Gaussian noise: rational instances

The trace-count lower bound instantiated with rational parameters, in the shape an attenuation
certificate supplies them: a signal amplitude `a = ε · I` from a gain bound `ε` and a source
bound `I`, and a noise variance of at least `σ²`. With `ε = 1/1000`, `I = 1/100` and
`σ² = 10⁻⁶`, a test with advantage `1/2` needs at least `10⁴` scalar traces.
-/

namespace Cslib.Probability.DistinguishingTests

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal

/-- The divergence between `𝓝(1, 1)` and `𝓝(0, 1)` is `1/2` nat. -/
example : klDiv (gaussianReal 1 1) (gaussianReal 0 1) = ENNReal.ofReal (1 / 2) := by
  rw [klDiv_gaussianReal _ _ one_ne_zero one_ne_zero]
  norm_num

/-- Scalar traces (`d = 1`) with amplitude `a = ε · I = (1/1000) · (1/100)` and noise variance
at least `σ² = 10⁻⁶`: advantage `1/2` needs at least `10⁴` traces. -/
example {N : ℕ} {s₀ s₁ : Fin N → Fin 1 → ℝ} {v : ℝ≥0} (hv : (1 / 10 ^ 6 : ℝ) ≤ v)
    (hs : ∀ j, |s₀ j 0 - s₁ j 0| ≤ 1 / 1000 * (1 / 100))
    {A : Set (Fin N → Fin 1 → ℝ)} (hA : MeasurableSet A)
    (hadv : (1 / 2 : ℝ) ≤
      |(Measure.pi fun j => Measure.pi fun k => gaussianReal (s₀ j k) v).real A -
        (Measure.pi fun j => Measure.pi fun k => gaussianReal (s₁ j k) v).real A|) :
    10000 ≤ N := by
  have hs' : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ (1 / 1000 * (1 / 100) : ℝ) ^ 2 := fun j => by
    rw [Fin.sum_univ_one]
    exact sq_le_sq' (abs_le.mp (hs j)).1 (abs_le.mp (hs j)).2
  have h := four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub (by norm_num) hv hs' hA
    (by norm_num) hadv
  have hN : (10000 : ℝ) ≤ N := by linarith
  exact_mod_cast hN

end Cslib.Probability.DistinguishingTests

/-!
# Decoy cores: an AES-shaped instance

Sixteen bytes per block, each byte `Fin 8 → ZMod 2` (so key addition is XOR), any S-box, the
Hamming weight as the per-byte weight and a single-sample trace scaled by the current `c` per
unit of weight:
* the law of the decoy sum is the same for every input, whatever the S-box;
* with `m` decoys, a floor of variance at least `σ² > 0` and real-core leakage differing by at most
  `16 · 8 · |c|` between two keys, a test on `N` traces has advantage at most
  `√(N (128 c)² / (4 σ²))`, the floor bound without decoys.
-/


namespace Cslib.Probability.DecoyCoresTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A byte, with XOR as addition. -/
abbrev Byte := Fin 8 → ZMod 2

/-- The Hamming weight of a byte. -/
noncomputable def hw (b : Byte) : ℝ := ((Finset.univ.filter fun i => b i ≠ 0).card : ℝ)

/-- The decoy sum of the Hamming-weight model on AES blocks does not depend on the input. -/
example (S : Byte ≃ Byte) (c : ℝ) (m : ℕ) (x x' : Fin 16 → Byte) :
    decoyLaw (sboxLeak S hw fun _ : Fin 1 => c) m x =
      decoyLaw (sboxLeak S hw fun _ : Fin 1 => c) m x' := by
  rw [decoyLaw_sboxLeak, decoyLaw_sboxLeak]

/-- The Hamming weight of a byte is at most `8`. -/
theorem hw_le (b : Byte) : hw b ≤ 8 := by
  unfold hw
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- Two keys of the real core leak at most `16 · 8 · |c|` apart in the single sample. -/
theorem sq_sboxLeak_sub_le (S : Byte ≃ Byte) (c : ℝ) (x k₀ k₁ : Fin 16 → Byte) :
    ∑ i, (sboxLeak S hw (fun _ : Fin 1 => c) x k₀ i -
        sboxLeak S hw (fun _ : Fin 1 => c) x k₁ i) ^ 2 ≤ (128 * c) ^ 2 := by
  have h0 (k : Fin 16 → Byte) : 0 ≤ ∑ i, hw (S (x i + k i)) :=
    Finset.sum_nonneg fun i _ => by unfold hw; positivity
  have h1 (k : Fin 16 → Byte) : ∑ i, hw (S (x i + k i)) ≤ 128 :=
    (Finset.sum_le_sum fun i _ => hw_le _).trans (by simp; norm_num)
  simp only [sboxLeak, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, ← sub_mul, mul_pow]
  gcongr ?_ * _
  exact sq_le_sq' (by linarith [h0 k₀, h1 k₁]) (by linarith [h0 k₁, h1 k₀])

/-- **The floor bound with decoys** on AES blocks under the Hamming-weight model. -/
example (S : Byte ≃ Byte) (c : ℝ) (m N : ℕ) {v : ℝ≥0} {σsq : ℝ} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (x : Fin N → Fin 16 → Byte) (k₀ k₁ : Fin 16 → Byte) {A : Set (Fin N → Fin 1 → ℝ)}
    (hA : MeasurableSet A) :
    |(Measure.pi fun j => decoyTraceLaw (sboxLeak S hw fun _ => c) m v (x j) k₀).real A -
        (Measure.pi fun j => decoyTraceLaw (sboxLeak S hw fun _ => c) m v (x j) k₁).real A| ≤
      √(N * (128 * c) ^ 2 / (4 * σsq)) :=
  abs_measureReal_pi_decoyTraceLaw_sub_le _ m hσ hv (fun j => sq_sboxLeak_sub_le S c (x j) k₀ k₁) hA

/-- A test of advantage `δ` needs `4 δ² σ² ≤ N (128 c)²` traces. -/
example (S : Byte ≃ Byte) (c : ℝ) (m N : ℕ) {v : ℝ≥0} {σsq δ : ℝ} (hσ : 0 < σsq)
    (hv : σsq ≤ v) (x : Fin N → Fin 16 → Byte) (k₀ k₁ : Fin 16 → Byte)
    {A : Set (Fin N → Fin 1 → ℝ)} (hA : MeasurableSet A) (hδ : 0 ≤ δ)
    (hadv : δ ≤
      |(Measure.pi fun j => decoyTraceLaw (sboxLeak S hw fun _ => c) m v (x j) k₀).real A -
        (Measure.pi fun j => decoyTraceLaw (sboxLeak S hw fun _ => c) m v (x j) k₁).real A|) :
    4 * δ ^ 2 * σsq ≤ N * (128 * c) ^ 2 :=
  four_mul_sq_mul_le_of_le_abs_measureReal_pi_decoyTraceLaw_sub _ m hσ hv
    (fun j => sq_sboxLeak_sub_le S c (x j) k₀ k₁) hA hδ hadv

end Cslib.Probability.DecoyCoresTests

/-!
# The Fisher-information trace bound: the Gaussian check

For Gaussian noise of variance `v`, the Fisher information is `1 / v`
(`Cslib.Probability.fisherInformation_gaussianPDFReal`), so the trace bound
`Cslib.Probability.abs_measureReal_withDensity_prod_sub_le` on `N` samples, each shifted by at
most `a`, is `√(N a² / (4 v))`: the bound that
`Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le` (`Probability/Distinguishing`) obtains
from the Kullback–Leibler divergence for one sample per trace.
-/


namespace Cslib.Probability.FisherHellingerTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **The Gaussian check.** Gaussian noise of variance `v ≠ 0` on `N` samples whose means differ by
at most `a` gives advantage at most `√(N a² / (4 v))`. -/
theorem gaussian_abs_measureReal_withDensity_prod_sub_le {N : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {m₀ m₁ : Fin N → ℝ} {a : ℝ} (hs : ∀ i, (m₀ i - m₁ i) ^ 2 ≤ a ^ 2)
    {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    |(volume.withDensity fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (x i - m₀ i))).real A -
        (volume.withDensity fun x =>
          ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (x i - m₁ i))).real A| ≤
      √(N * a ^ 2 / (4 * v)) := by
  refine (abs_measureReal_withDensity_prod_sub_le (f := fun _ => gaussianPDFReal 0 v)
    (fun _ x => gaussianPDFReal_nonneg 0 v x) (fun _ => integrable_gaussianPDFReal 0 v)
    (fun _ => integral_gaussianPDFReal_eq_one 0 hv)
    (fun _ => absolutelyContinuousOnInterval_sqrt_gaussianPDFReal 0 v)
    (fun _ => integrable_deriv_sqrt_gaussianPDFReal_sq 0 hv) m₀ m₁ hA).trans ?_
  have hv' : (0 : ℝ) < v := by positivity
  simp only [fisherInformation_gaussianPDFReal 0 hv]
  rw [show √(N * a ^ 2 / (4 * v)) = √(N * a ^ 2 / v) / 2 by
    rw [show (4 : ℝ) * v = v * 2 ^ 2 by ring, ← div_div, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]]
  gcongr
  calc ∑ i, (v : ℝ)⁻¹ * (m₀ i - m₁ i) ^ 2 ≤ ∑ _i : Fin N, (v : ℝ)⁻¹ * a ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (by positivity)
    _ = N * a ^ 2 / v := by simp; ring

/-- The numbers: with `v = 1`, `N = 4` samples and shifts of at most `1/2`, every test has
advantage at most `1/2`. -/
example {m₀ m₁ : Fin 4 → ℝ} (hs : ∀ i, (m₀ i - m₁ i) ^ 2 ≤ (1 / 2) ^ 2)
    {A : Set (Fin 4 → ℝ)} (hA : MeasurableSet A) :
    |(volume.withDensity fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i - m₀ i))).real A -
        (volume.withDensity fun x =>
          ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i - m₁ i))).real A| ≤ 1 / 2 := by
  refine (gaussian_abs_measureReal_withDensity_prod_sub_le one_ne_zero hs hA).trans_eq ?_
  rw [show ((4 : ℕ) : ℝ) * (1 / 2) ^ 2 / (4 * ((1 : ℝ≥0) : ℝ)) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- A `module` client with an ordinary import can bound and unfold `fisherInformation` for a
density of its own: the constant zero function has Fisher information `0`. -/
example : 0 ≤ fisherInformation (fun _ => 0) ∧ fisherInformation (fun _ => 0) = 0 := by
  refine ⟨fisherInformation_nonneg _, ?_⟩
  simp [fisherInformation_def]

end Cslib.Probability.FisherHellingerTests

/-!
# A two-point dither on the Gaussian floor

The dither takes the levels `0` and `1` with probability `1/2` each, and the Gaussian floor has
variance `1`. The noise density `(φ(x) + φ(x - 1)) / 2` has Fisher information at most `1`
(`Cslib.Probability.fisherInformation_sum_gaussianPDFReal_le`), so with `N = 4` samples whose
means differ by at most `1/2`, every test has advantage at most `1/2`
(`Cslib.Probability.abs_measureReal_withDensity_prod_sum_gaussianPDFReal_sub_le`).
-/


namespace Cslib.Probability.FisherMixtureTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The two dither levels. -/
private def levels : Fin 2 → ℝ := ![0, 1]

/-- The uniform law on the two levels gives each probability `1/2`. -/
private theorem uniformOn_real_singleton (t : Fin 2) :
    (uniformOn (Set.univ : Set (Fin 2))).real {t} = 1 / 2 := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
  simp

/-- The two-point dither on a unit-variance floor has Fisher information at most `1`. -/
example :
    fisherInformation (fun x => ∑ t : Fin 2, 1 / 2 * gaussianPDFReal (levels t) 1 x) ≤ 1 := by
  have h := fisherInformation_sum_gaussianPDFReal_le (uniformOn (Set.univ : Set (Fin 2))) levels
    one_ne_zero
  simpa [uniformOn_real_singleton] using h

/-- The numbers: four samples, means differing by at most `1/2`, advantage at most `1/2`. -/
example {m₀ m₁ : Fin 4 → ℝ} (hs : ∀ i, (m₀ i - m₁ i) ^ 2 ≤ (1 / 2) ^ 2)
    {A : Set (Fin 4 → ℝ)} (hA : MeasurableSet A) :
    |(volume.withDensity fun x => ENNReal.ofReal
          (∏ i, ∑ t : Fin 2, 1 / 2 * gaussianPDFReal (levels t) 1 (x i - m₀ i))).real A -
        (volume.withDensity fun x => ENNReal.ofReal
          (∏ i, ∑ t : Fin 2, 1 / 2 * gaussianPDFReal (levels t) 1 (x i - m₁ i))).real A| ≤
      1 / 2 := by
  have h := abs_measureReal_withDensity_prod_sum_gaussianPDFReal_sub_le
    (uniformOn (Set.univ : Set (Fin 2))) levels one_ne_zero hs hA
  simp only [uniformOn_real_singleton] at h
  refine h.trans_eq ?_
  rw [show ((4 : ℕ) : ℝ) * (1 / 2) ^ 2 / (4 * ((1 : ℝ≥0) : ℝ)) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

end Cslib.Probability.FisherMixtureTests

/-!
# Gaussian traces with a discrete dither: a uniform-dither client

One sample per trace. The dither takes `L = n + 1` equally likely levels `0, s, 2 s, …, n s`,
and the leakage equals the step: the mean is `s` under secret `0` and `0` under secret `1`. So
level `t` under secret `0` has the same mean as level `t + 1` under secret `1`, and the cyclic
coupling `t ↦ t + 1` pays only for its wrap-around pair `n ↦ 0`, of mass `1 / L`. Every test on
`N` traces then has advantage at most `√(2 N / L)` (`uniformDither_abs_measureReal_sub_le`),
whatever the noise variance, while the Gaussian-floor bound is `√(N s² / (4 σ²))`.

Numeric instance (`L = 16`, `s = 1`, `σ² = 1`, `N = 2`): the dither bound is `1/2`, below the
floor's `√(1/2) ≈ 0.707` and the diagonal coupling's `√(1 - exp (-1/2)) ≈ 0.627`.

The last example runs the rational form with `L = 4`: the coupling check and the per-trace sum
are discharged by `decide +kernel`.
-/


namespace Cslib.Probability.DitherMixtureTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The uniform law on `n + 1` levels gives each level probability `1 / (n + 1)`. -/
theorem uniformOn_real_singleton (n : ℕ) (t : Fin (n + 1)) :
    (uniformOn (Set.univ : Set (Fin (n + 1)))).real {t} = 1 / (n + 1) := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
  simp only [Fintype.card_fin, one_div, ENNReal.toReal_inv]
  rw [ENNReal.toReal_natCast, Nat.cast_add_one]

/-- The cyclic coupling of the uniform law with itself: level `t` with level `t + 1`. -/
noncomputable def cyclicCoupling (n : ℕ) (t t' : Fin (n + 1)) : ℝ :=
  if t' = t + 1 then 1 / (n + 1) else 0

theorem cyclicCoupling_row (n : ℕ) (t : Fin (n + 1)) :
    ∑ t', cyclicCoupling n t t' = (uniformOn (Set.univ : Set (Fin (n + 1)))).real {t} := by
  simp [cyclicCoupling, uniformOn_real_singleton]

theorem cyclicCoupling_col (n : ℕ) (t' : Fin (n + 1)) :
    ∑ t, cyclicCoupling n t t' = (uniformOn (Set.univ : Set (Fin (n + 1)))).real {t'} := by
  simp only [cyclicCoupling, uniformOn_real_singleton, eq_comm (a := t'), ← eq_sub_iff_add_eq]
  simp

/-- **The uniform-dither client.** With `n + 1` equally likely dither levels of step `s` and
leakage `s`, every measurable test on `N` traces has advantage at most `√(2 N / (n + 1))`. -/
theorem uniformDither_abs_measureReal_sub_le (n N : ℕ) {s σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq)
    (hv : σsq ≤ v) {A : Set (Fin N → Fin 1 → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin N => gaussianMixture (uniformOn (Set.univ : Set (Fin (n + 1))))
          (fun t _ => s + (t : ℕ) * s) v).real A -
        (Measure.pi fun _ : Fin N => gaussianMixture (uniformOn (Set.univ : Set (Fin (n + 1))))
          (fun t _ => 0 + (t : ℕ) * s) v).real A| ≤
      √(2 * N * (1 / (n + 1))) := by
  refine abs_measureReal_pi_ditherMixture_sub_le_sqrt _
    (fun (t : Fin (n + 1)) _ => ((t : ℕ) : ℝ) * s)
    (m₀ := fun _ _ => s) (m₁ := fun _ _ => 0) (π := fun _ => cyclicCoupling n) hσ hv
    (fun _ => ⟨fun t t' => ?_, cyclicCoupling_row n, cyclicCoupling_col n⟩) (fun j => ?_) hA
  · unfold cyclicCoupling
    split_ifs <;> positivity
  · have hterm (t : Fin (n + 1)) : (1 / (n + 1) : ℝ) * min 1
        ((s + (t : ℕ) * s - (0 + ((t + 1 : Fin (n + 1)) : ℕ) * s)) ^ 2 / (8 * σsq)) ≤
        if t = Fin.last n then (1 / (n + 1) : ℝ) else 0 := by
      split_ifs with ht
      · exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
      · simp only [Fin.val_add_one, ht, ite_false]
        push_cast
        rw [show s + ((t : ℕ) : ℝ) * s - (0 + (((t : ℕ) : ℝ) + 1) * s) = 0 by ring]
        simp
    calc ∑ t, ∑ t', cyclicCoupling n t t' * min 1 ((∑ k : Fin 1,
          (s + ((t : ℕ) : ℝ) * s - (0 + ((t' : ℕ) : ℝ) * s)) ^ 2) / (8 * σsq))
        = ∑ t : Fin (n + 1), (1 / (n + 1) : ℝ) * min 1
            ((s + (t : ℕ) * s - (0 + ((t + 1 : Fin (n + 1)) : ℕ) * s)) ^ 2 / (8 * σsq)) := by
          simp [cyclicCoupling]
      _ ≤ ∑ t : Fin (n + 1), if t = Fin.last n then (1 / (n + 1) : ℝ) else 0 :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = 1 / (n + 1) := by simp

/-- **The numeric instance.** Sixteen levels, step and leakage `1`, noise variance at least `1`,
two traces: every test has advantage at most `1/2`. -/
theorem uniformDither_sixteen {v : ℝ≥0} (hv : 1 ≤ (v : ℝ)) {A : Set (Fin 2 → Fin 1 → ℝ)}
    (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn (Set.univ : Set (Fin 16)))
          (fun t _ => 1 + (t : ℕ) * 1) v).real A -
        (Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn (Set.univ : Set (Fin 16)))
          (fun t _ => 0 + (t : ℕ) * 1) v).real A| ≤ 1 / 2 := by
  refine (uniformDither_abs_measureReal_sub_le 15 2 one_pos hv hA).trans_eq ?_
  rw [show (2 : ℝ) * (2 : ℕ) * (1 / ((15 : ℕ) + 1)) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- **The floor is weaker here.** For the same traces, the Gaussian-floor bound of
`Probability/ShiftMixture` is `√(1/2)`, and the dither bound `1/2` is strictly below it. -/
example {v : ℝ≥0} (hv : 1 ≤ (v : ℝ)) {A : Set (Fin 2 → Fin 1 → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn (Set.univ : Set (Fin 16)))
          (fun t _ => 1 + (t : ℕ) * 1) v).real A -
        (Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn (Set.univ : Set (Fin 16)))
          (fun t _ => 0 + (t : ℕ) * 1) v).real A| ≤ √(1 / 2) ∧
      (1 / 2 : ℝ) < √(1 / 2) := by
  refine ⟨(abs_measureReal_pi_gaussianMixture_sub_le (a := 1) _ one_pos hv
    (fun _ _ => by simp) hA).trans_eq (by norm_num), ?_⟩
  exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)

/-- **The diagonal coupling.** For the same traces the diagonal coupling gives
`√(1 - exp (-1/2))`, which is at most the floor's `√(1/2)` and above the dither bound `1/2`. -/
example {v : ℝ≥0} (hv : 1 ≤ (v : ℝ)) {A : Set (Fin 2 → Fin 1 → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn (Set.univ : Set (Fin 16)))
          (fun t _ => 1 + (t : ℕ) * 1) v).real A -
        (Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn (Set.univ : Set (Fin 16)))
          (fun t _ => 0 + (t : ℕ) * 1) v).real A| ≤ √(1 - Real.exp (-(1 / 2))) ∧
      √(1 - Real.exp (-(1 / 2))) ≤ √(1 / 2) ∧ (1 / 2 : ℝ) < √(1 - Real.exp (-(1 / 2))) := by
  refine ⟨(abs_measureReal_pi_ditherMixture_sub_le_of_diag _
    (fun (t : Fin 16) _ => ((t : ℕ) : ℝ) * 1)
    (m₀ := fun _ _ => 1) (m₁ := fun _ _ => 0) (a := 1) one_pos hv (fun _ => by simp) hA).trans_eq
    (by norm_num), Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]),
    (Real.lt_sqrt (by norm_num)).2 ?_⟩
  -- `exp (-1/2) < 3/4`, since `exp (1/2) ≥ 3/2`
  have hmul : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.add_one_le_exp (1 / 2 : ℝ), Real.exp_pos (-(1 / 2) : ℝ)]

/-- **The rational form**, for four levels and one trace: the coupling check and the per-trace
sum are decided over `ℚ`, giving advantage at most `√(2 · 1/4)`. -/
example {v : ℝ≥0} (hv : 1 ≤ (v : ℝ)) {A : Set (Fin 1 → Fin 1 → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin 1 => gaussianMixture (uniformOn (Set.univ : Set (Fin 4)))
          (fun t _ => (((1 + (t : ℕ) : ℕ) : ℚ) : ℝ)) v).real A -
        (Measure.pi fun _ : Fin 1 => gaussianMixture (uniformOn (Set.univ : Set (Fin 4)))
          (fun t _ => (((t : ℕ) : ℚ) : ℝ)) v).real A| ≤
      √(2 * (1 : ℕ) * ((1 / 4 : ℚ) : ℝ)) :=
  abs_measureReal_pi_gaussianMixture_sub_le_sqrt_of_rat (T := Fin 4) _ (w := fun _ => 1 / 4)
    (fun t => by rw [uniformOn_real_singleton 3]; norm_num)
    (π := fun _ t t' => if t' = t + 1 then 1 / 4 else 0) (by decide +kernel)
    (M₀ := fun _ t _ => ((1 + (t : ℕ) : ℕ) : ℚ)) (M₁ := fun _ t _ => ((t : ℕ) : ℚ))
    (σsq := 1) (by norm_num) (by exact_mod_cast hv) (by decide +kernel) hA

end Cslib.Probability.DitherMixtureTests
