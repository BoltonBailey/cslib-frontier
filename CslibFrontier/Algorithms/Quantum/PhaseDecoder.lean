/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Quantum.AngleEstimate
public import CslibFrontier.Algorithms.Quantum.PhaseRefinement
public import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event

/-!
# Decoding a phase from repeated Hadamard tests

Kitaev's phase estimation ([Kitaev, Shen, Vyalyi][KitaevShenVyalyi2002], §13.5) runs, for each
level `ℓ < m`, `K` cosine tests and `K` sine tests of the angle `2π 2^ℓ θ`. A cosine test
outputs `false` with probability `(1 + cos (2π 2^ℓ θ)) / 2`, a sine test with probability
`(1 - sin (2π 2^ℓ θ)) / 2`. The decoder (`Cslib.Quantum.phaseDecode`) turns the frequencies of
`false` into estimates of the cosine and the sine, each level's pair into an angle
(`Cslib.Quantum.angleEstimate`), and the `m` angles into one phase
(`Cslib.Quantum.refinePhase`).

If all `2m` frequencies are within `1 / 40` of their probabilities, every angle is within `1 / 8`
of `2^ℓ θ`, so the phase is within `2^-(m + 2)` of `θ` on the circle. By Hoeffding's inequality and
a union bound (`Cslib.Probability.PMF.pi_iid_freq_hoeffding_union`), the decoder fails with
probability at most `4 m exp (-K / 800)` (`Cslib.Quantum.phaseDecode_far_le`).

**Scope.** This is the classical decoding part of step 4c of the Shor plan (issue 20506). The
outcomes of the tests are an abstract product distribution here; matching it with the measurement
law of the Kitaev circuit is a separate step.

## Main definitions

* `Cslib.Quantum.phaseDecode`: the phase estimate from the test outcomes.

## Main results

* `Cslib.Quantum.phaseDecode_far_le`: the estimate is within `2^-(m + 2)` of `θ` except with
  probability at most `4 m exp (-K / 800)`.

## References

* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
-/

public section

namespace Cslib.Quantum

open Real Cslib.Probability.PMF

/-- The distance of `x` to the nearest integer: the norm of `x` on the unit circle. -/
local notation "‖" x "‖ₒ" => ‖((x : ℝ) : UnitAddCircle)‖

/-- The phase estimate from `K` outcomes of the cosine test `(ℓ, false)` and of the sine test
`(ℓ, true)` at each level `ℓ < m`. -/
@[expose] noncomputable def phaseDecode {m K : ℕ} (ω : Fin m × Bool → Fin K → Bool) : ℝ :=
  refinePhase (List.ofFn fun ℓ : Fin m =>
    angleEstimate (2 * empiricalFrequency {false} (ω (ℓ, false)) - 1)
    (1 - 2 * empiricalFrequency {false} (ω (ℓ, true))))

/-- **Decoding Kitaev's tests.** If the cosine test at level `ℓ` outputs `false` with probability
`(1 + cos (2π 2^ℓ θ)) / 2` and the sine test with probability `(1 - sin (2π 2^ℓ θ)) / 2`, and
each is repeated `K` times independently, the decoded phase is farther than `2^-(m + 2)` from `θ`
on the circle with probability at most `4 m exp (-K / 800)`. -/
theorem phaseDecode_far_le {m K : ℕ} (hm : 0 < m) (θ : ℝ)
    (q : Fin m × Bool → PMF Bool)
    (hcos : ∀ ℓ : Fin m, (q (ℓ, false) false).toReal = (1 + cos (2 * π * (2 ^ (ℓ : ℕ) * θ))) / 2)
    (hsin : ∀ ℓ : Fin m, (q (ℓ, true) false).toReal = (1 - sin (2 * π * (2 ^ (ℓ : ℕ) * θ))) / 2) :
    ((pi fun i => pi fun _ : Fin K => q i).toOuterMeasure
      {ω | 1 / 2 ^ (m + 2) < ‖phaseDecode ω - θ‖ₒ}).toReal ≤
      4 * m * exp (-(K : ℝ) / 800) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans ?_
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    simp only [ENNReal.toReal_one, CharP.cast_eq_zero, neg_zero, zero_div, exp_zero, mul_one]
    linarith
  have h := pi_iid_freq_hoeffding_union hK q (fun _ => false) (γ := 1 / 40) (by norm_num)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  have hexp : 2 * ((m * 2 : ℕ) : ℝ) * exp (-2 * (K : ℝ) * (1 / 40) ^ 2) =
      4 * m * exp (-(K : ℝ) / 800) := by
    push_cast
    ring_nf
  rw [hexp] at h
  refine le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono ?_)) h
  intro ω hω
  by_contra hgood
  simp only [Set.mem_ofPred_eq, not_exists, not_le] at hgood hω
  have hfreq (i : Fin m × Bool) :
      |2 * empiricalFrequency {false} (ω i) - 2 * (q i false).toReal| ≤ 1 / 20 := by
    have := (hgood i).le
    rw [← mul_sub, abs_mul, abs_two]
    rw [empiricalFrequency_eq]
    simp only [Set.mem_singleton_iff]
    linarith
  let as := List.ofFn fun ℓ : Fin m =>
    angleEstimate (2 * empiricalFrequency {false} (ω (ℓ, false)) - 1)
      (1 - 2 * empiricalFrequency {false} (ω (ℓ, true)))
  have hlen : as.length = m := List.length_ofFn
  have has (j : ℕ) (hj : j < as.length) : ‖as[j] - 2 ^ j * θ‖ₒ < 1 / 8 := by
    have hj' : j < m := hlen ▸ hj
    have hget : as[j] = angleEstimate (2 * empiricalFrequency {false} (ω (⟨j, hj'⟩, false)) - 1)
        (1 - 2 * empiricalFrequency {false} (ω (⟨j, hj'⟩, true))) := List.getElem_ofFn ..
    rw [hget]
    refine norm_angleEstimate_sub_lt ?_ ?_
    · have := hfreq (⟨j, hj'⟩, false)
      rw [hcos] at this
      calc _ = |2 * empiricalFrequency {false} (ω (⟨j, hj'⟩, false)) -
            2 * ((1 + cos (2 * π * (2 ^ j * θ))) / 2)| := by ring_nf
        _ ≤ 1 / 20 := this
    · have := hfreq (⟨j, hj'⟩, true)
      rw [hsin] at this
      calc _ = |2 * empiricalFrequency {false} (ω (⟨j, hj'⟩, true)) -
            2 * ((1 - sin (2 * π * (2 ^ j * θ))) / 2)| := by
              rw [← abs_neg]
              ring_nf
        _ ≤ 1 / 20 := this
  have hle := norm_refinePhase_sub_le (List.ofFn_eq_nil_iff.not.2 hm.ne') has
  rw [hlen] at hle
  exact hω.not_ge hle

end Cslib.Quantum
