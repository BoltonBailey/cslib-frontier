/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Basic
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate

/-!
# Observing a vector in Gaussian noise

The observation of one of countably many vectors in Gaussian noise that has the same standard
deviation in every direction, as a Markov kernel. The vectors are in any finite-dimensional real
inner product space. In coordinates, the components of the observation are independent normal random
variables.

## Main definitions

* `Cslib.Probability.gaussianObservation`: the observation of a vector in Gaussian noise.

## Main results

* `Cslib.Probability.gaussianObservation_toLp_map_ofLp`: the law of the coordinates.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Cslib.Probability

variable {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Countable M]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The observation of the vector `s m` in Gaussian noise. The noise has independent components of
standard deviation `|σ|` in every orthonormal basis. For `σ = 0` there is no noise.

The Borel σ-algebra makes `z ↦ s m + σ • z` measurable. Without it `Measure.map` could be a point
mass, and the kernel would not be the law of the observation. -/
@[nolint unusedArguments]
noncomputable def gaussianObservation [BorelSpace E] (s : M → E) (σ : ℝ) : Kernel M E :=
  Kernel.ofFunOfCountable fun m => (stdGaussian E).map fun z => s m + σ • z

/-- The observation of `s m` is a scaled standard Gaussian vector moved to `s m`. -/
theorem gaussianObservation_apply [BorelSpace E] (s : M → E) (σ : ℝ) (m : M) :
    gaussianObservation s σ m = (stdGaussian E).map fun z => s m + σ • z := by
  rfl

instance [BorelSpace E] (s : M → E) (σ : ℝ) : IsMarkovKernel (gaussianObservation s σ) :=
  ⟨fun m => by
    rw [gaussianObservation_apply]
    infer_instance⟩

end

/-- The coordinates of an observation in Gaussian noise are independent and normal, with the
coordinates of the vector as means and variance `σ ^ 2`. For `σ = 0` they are constant. -/
theorem gaussianObservation_toLp_map_ofLp {ι : Type*} [Fintype ι] (s : M → ι → ℝ) (σ : ℝ) (m : M) :
    (gaussianObservation (fun m => WithLp.toLp 2 (s m)) σ m).map WithLp.ofLp =
      Measure.pi fun i => gaussianReal (s m i) (σ ^ 2).toNNReal := by
  rw [gaussianObservation_apply, ← (measurePreserving_toLp_pi_gaussianReal ι).map_eq,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  have h (i : ι) : (gaussianReal 0 1).map (fun x => s m i + σ * x) =
      gaussianReal (s m i) (σ ^ 2).toNNReal := by
    refine (gaussianReal_const_add (gaussianReal_const_mul HasLaw.id σ) (s m i)).map_eq.trans ?_
    rw [mul_zero, zero_add, mul_one, Real.toNNReal_of_nonneg (sq_nonneg σ)]
  simp only [← h]
  exact Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun i x => s m i + σ * x)
    fun i => by fun_prop

end Cslib.Probability
