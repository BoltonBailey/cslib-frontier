/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.AffineComplexity
public import CslibFrontier.Computability.Circuit.Linear.BatchedTimeExpansion
public import CslibFrontier.Computability.Circuit.Linear.FourierBlock
import CslibFrontier.Computability.Circuit.Linear.FourierUpper
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt

/-!
# The acyclic batched Fourier size bounds

[OpenAI, Theorem 1.1][OpenAI2026FiniteFourier] states uniform lower and upper bounds for
independently chosen finite abelian Fourier transforms of equal order over a splitting field,
with an upper estimate at exponent parameter `ε = 1/2` linear in `1 + log₂ n`.
`Cslib.Circuits.FourierSizeBounds` packages this acyclic specialization directly in terms of
`Cslib.Circuits.linearComplexity` (minimum `Circuit.multiarySize` over fan-in-two circuits on
`affineSignature K`, which coincides over every field with the binary linear circuit gate count of
[OpenAI2026FiniteFourier]).

This module discharges `FourierSizeBounds K batchFourierLowerConst 75` over every algebraically
closed field `K` admitting a homogeneous, jointly convex planar spectral space
(`fourierSizeBounds_of_spectralPlane_isAlgClosed`) or satisfying `TwoCases.FlatCase K`
(`fourierSizeBounds_of_flatCase_isAlgClosed`), advancing #8463. Removing the planar spectral-space
hypothesis unconditionally over every field requires the Euclidean-plane existence theorem of
[OpenAI2026EuclideanSpectrum], and removing `IsAlgClosed K` on arbitrary prime-order upper bounds
requires field-general prime-order FFT upper bounds.

## Main definitions

* `Cslib.Circuits.FourierSizeBounds`: hypothesis predicate for the acyclic specialization
  of [OpenAI, Theorem 1.1][OpenAI2026FiniteFourier] at `ε = 1/2`.

## Main results

* `Cslib.Circuits.fourierSizeBounds_of_spectralPlane_isAlgClosed`: proves
  `FourierSizeBounds K batchFourierLowerConst 75` over any algebraically closed field equipped with
  a homogeneous, jointly convex spectral plane.
* `Cslib.Circuits.fourierSizeBounds_of_flatCase_isAlgClosed`: proves
  `FourierSizeBounds K batchFourierLowerConst 75` over any algebraically closed field satisfying
  `TwoCases.FlatCase K`.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*][OpenAI2026EuclideanSpectrum]
* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier],
  Theorem 1.1
-/

public section

namespace Cslib.Circuits

/-- Hypothesis predicate for the acyclic estimates of [OpenAI, Theorem 1.1][OpenAI2026FiniteFourier]
at `ε = 1/2`, for one field and fixed constants.
Each block carries a finite abelian group, proof of invertibility of its order, a splitting root,
point and character enumerations, and a transform direction. Gate counts are measured by
`Cslib.Circuits.linearComplexity`, with all gates shared across the batch. -/
@[expose] def FourierSizeBounds (K : Type) [Field K] (c C : ℝ) : Prop :=
  ∀ {J n : ℕ} (B : Fin J → FourierBlock.{0, 0} K n), 1 ≤ J → 2 ≤ n →
    let h : ℝ := J * (n : ℝ)
    c * h * Real.sqrt (Real.logb 2 n) ≤ (linearComplexity (batchMatrix B) : ℝ) ∧
      (linearComplexity (batchMatrix B) : ℝ) ≤ C * h * (1 + Real.logb 2 n)

/-- Over any algebraically closed field equipped with a homogeneous, jointly convex spectral plane,
`FourierSizeBounds K batchFourierLowerConst 75` holds. -/
theorem fourierSizeBounds_of_spectralPlane_isAlgClosed {K : Type} [Field K] [IsAlgClosed K]
    (S : PartyTensor.SpectralSpace K Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone) :
    FourierSizeBounds K batchFourierLowerConst 75 := by
  intro J n B _ hn
  refine ⟨batchFourier_lower_of_spectralPlane S hhom hconv (RingHom.id K) B hn, ?_⟩
  have hup := linearComplexity_batchMatrix_le_of_isAlgClosed B
  have h0 : (0 : ℝ) ≤ (J : ℝ) * (n : ℝ) := by positivity
  linarith

/-- Over any algebraically closed field satisfying `TwoCases.FlatCase K`,
`FourierSizeBounds K batchFourierLowerConst 75` holds. -/
theorem fourierSizeBounds_of_flatCase_isAlgClosed {K : Type} [Field K] [IsAlgClosed K]
    (hflat : Arithmetic.Separation.TwoCases.FlatCase K) :
    FourierSizeBounds K batchFourierLowerConst 75 := by
  obtain ⟨S, hhom, hconv⟩ := exists_spectralPlane_of_flatCase hflat
  exact fourierSizeBounds_of_spectralPlane_isAlgClosed S hhom hconv

end Cslib.Circuits
