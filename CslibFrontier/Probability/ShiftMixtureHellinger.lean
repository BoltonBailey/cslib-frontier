/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.ShiftMixture
public import Mathlib.Probability.UniformOn
import CslibFrontier.Probability.DitherMixture

/-!
# Randomly shifted Gaussian traces: Hellinger coupling bounds

The random-shift model of `Probability/ShiftMixture` (milestone 6 of #10769): each trace is the
signal of the secret, delayed by a shift `τ` drawn afresh per trace from a declared law that is
independent of the secret, plus independent Gaussian noise of variance `v` per sample. Its law is
`Cslib.Probability.gaussianMixture`. `Probability/ShiftMixture` bounds the advantage of every test
through the KL divergence; this file applies the Hellinger coupling bound of
`Probability/DitherMixture`
(`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_of_coupling`) to shifts. A coupling
pairs a shift `τ` under secret `0` with a shift `τ'` under secret `1`, and the bound charges each
pair by the distance of the two shifted signals.

* **Aligned pairs.** The diagonal coupling pairs equal shifts. For random cyclic delays of two
  signals `s₀`, `s₁`, every test on `N` traces has advantage at most
  `√(1 - exp (-N ‖s₀ - s₁‖² / (4 σ²)))`
  (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_cyclic_sub_le`): the number for aligned
  traces, in the form of `Cslib.Probability.klDiv_gaussianMixture_cyclic_le`.
* **A strict gain.** When secret `1`'s signal is secret `0`'s delayed by one sample and the delay
  is uniform over `K` positions, pairing `τ` with `τ - 1` matches the two signals exactly except
  on one pair of mass `1 / K`. Every test on `N` traces then has advantage at most `√(2 N / K)`,
  whatever the signal amplitude and the noise variance `v ≠ 0`
  (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_delay_sub_le`, from the general
  `Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_of_succ`). The aligned bound tends
  to `1` as the amplitude grows.

**Where couplings do not help.** The trace is usually a data-independent part, the same under both
secrets, plus a small data-dependent leakage, both delayed by the same shift. If the
data-independent part reveals the shift (its shifted copies are far apart compared with the noise),
every pair of distinct shifts costs nearly `1`, so the best coupling is close to the diagonal one
and the bound is close to the aligned-trace bound. That matches the attack: such traces can be
realigned. When the data-independent part is weak, the shift stays hidden, but the gain over aligned
traces is a second-order effect of the smoothing by the shift law, which a coupling of the shifts
does not see; it needs a small-signal (Fisher-information) analysis, which is not done here.

## Main results

* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_cyclic_sub_le`: the diagonal coupling for
  random cyclic delays.
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_of_succ`: shifted copies that
  coincide for consecutive shifts.
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_delay_sub_le`: a one-sample delay under a
  uniform shift over `K` positions.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {d N : ℕ}

/-- **The diagonal coupling for random cyclic delays.** Let every trace be a cyclic delay of the
signal `s_b` of the secret, by a shift of law `π` on `Fin d`, plus Gaussian noise of variance
`v ≥ σsq > 0` per sample. Every measurable test on `N` traces has advantage at most
`√(1 - exp (-(N ‖s₀ - s₁‖² / (4 σsq))))`, the bound for aligned traces. -/
theorem abs_measureReal_pi_gaussianMixture_cyclic_sub_le [NeZero d] (π : Measure (Fin d))
    [IsProbabilityMeasure π] (s₀ s₁ : Fin d → ℝ) {σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq)
    (hv : σsq ≤ v) {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin N => gaussianMixture π (fun τ k => s₀ (k - τ)) v).real A -
        (Measure.pi fun _ : Fin N => gaussianMixture π (fun τ k => s₁ (k - τ)) v).real A| ≤
      √(1 - Real.exp (-(N * (∑ k, (s₀ k - s₁ k) ^ 2) / (4 * σsq)))) := by
  have hS : 0 ≤ ∑ k, (s₀ k - s₁ k) ^ 2 := by positivity
  have h := abs_measureReal_pi_gaussianMixture_sub_le_of_diag π
    (M₀ := fun _ τ k => s₀ (k - τ)) (M₁ := fun _ τ k => s₁ (k - τ))
    (a := √(∑ k, (s₀ k - s₁ k) ^ 2)) hσ hv (fun _ τ => by
      rw [Real.sq_sqrt hS]
      exact ((Equiv.subRight τ).sum_comp fun k => (s₀ k - s₁ k) ^ 2).le) hA
  rwa [Real.sq_sqrt hS] at h

/-- **Shifted copies that coincide for consecutive shifts.** Let the shift be uniform on `n + 1`
positions, and let the component means satisfy `M₁ j u = M₀ j (u + 1)` for every shift `u` but
the last. Every measurable test on `N` traces has advantage at most `√(2 N / (n + 1))`, whatever
the means and the noise variance `v ≠ 0`. The coupling pairs `u + 1` with `u` at no cost; only its
wrap-around pair, of mass `1 / (n + 1)`, pays. The bound goes through the Hellinger affinity of
the trace densities, which is why `v ≠ 0`. -/
theorem abs_measureReal_pi_gaussianMixture_sub_le_of_succ (n : ℕ)
    {M₀ M₁ : Fin N → Fin (n + 1) → Fin d → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hM : ∀ j (u : Fin n), M₁ j u.castSucc = M₀ j u.succ) {A : Set (Fin N → Fin d → ℝ)}
    (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture (uniformOn Set.univ) (M₀ j) v).real A -
        (Measure.pi fun j => gaussianMixture (uniformOn Set.univ) (M₁ j) v).real A| ≤
      √(2 * N * (1 / (n + 1))) := by
  have hunif (t : Fin (n + 1)) :
      (uniformOn (Set.univ : Set (Fin (n + 1)))).real {t} = 1 / (n + 1) := by
    simp [measureReal_def, uniformOn_univ, ENNReal.toReal_add]
  refine abs_measureReal_pi_gaussianMixture_sub_le_sqrt_of_coupling _ (σsq := v)
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)) le_rfl
    (π := fun _ t t' => if t = t' + 1 then 1 / (n + 1) else 0)
    (fun _ => ⟨fun _ _ => by split_ifs <;> positivity,
      fun t => by simp [hunif, eq_comm (a := t), ← eq_sub_iff_add_eq],
      fun _ => by simp [hunif]⟩) (fun j => ?_) hA
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine (Finset.sum_le_sum fun t' _ => ?_).trans_eq (by simp :
    ∑ t' : Fin (n + 1), (if t' = Fin.last n then (1 / (n + 1) : ℝ) else 0) = 1 / (n + 1))
  split_ifs with ht
  · exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  · obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq.2 ht
    rw [Fin.coeSucc_eq_succ, ← hM j u]
    simp

/-- **A one-sample delay under a uniform shift.** Let the shift be uniform on the first `n + 1`
positions of `Fin d`, let secret `0`'s trace be the signal `s` cyclically delayed by the shift,
and secret `1`'s the same signal delayed by one more sample. Every measurable test on `N` traces
has advantage at most `√(2 N / (n + 1))`, whatever the signal and the noise variance `v ≠ 0`. -/
theorem abs_measureReal_pi_gaussianMixture_delay_sub_le [NeZero d] {n : ℕ} (hn : n + 1 ≤ d)
    (s : Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin N => gaussianMixture (uniformOn Set.univ)
          (fun (τ : Fin (n + 1)) k => s (k - Fin.castLE hn τ)) v).real A -
        (Measure.pi fun _ : Fin N => gaussianMixture (uniformOn Set.univ)
          (fun (τ : Fin (n + 1)) k => s (k - Fin.castLE hn τ - 1)) v).real A| ≤
      √(2 * N * (1 / (n + 1))) := by
  refine abs_measureReal_pi_gaussianMixture_sub_le_of_succ n hv (fun _ u => funext fun k => ?_) hA
  rw [sub_sub]
  congr 2
  ext
  simp [Fin.val_add, Nat.add_mod_mod, Nat.mod_eq_of_lt (show u.val + 1 < d by omega)]

end Cslib.Probability
