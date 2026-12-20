/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the series and parallel connections of LTI models)

import CslibFrontier.Algorithms.LinearAlgebra.RatLTIInterconnection

/-! # Tests for series and parallel connections of LTI models

Two buffered first-order RC low-pass sections in normalized time, `rc₁ : ẋ = -x + u` and
`rc₂ : ẋ = -2 x + 2 u`, both with output `y = x` and unit DC gain. Each section drives the next
through a buffer, so neither loads the other and the cascade is the series connection.

* The cascade `rc₁ ⟶ rc₂` has `A = [[-1, 0], [2, -2]]`: the coupling `B₂ C₁ = 2` is below the
  diagonal, from the first state into the second. Its impulse response is
  `h t = 2 (exp (-t) - exp (-2 t))`, with energy `∫₀^∞ h² = 1/3`, certified by the existing exact
  energy checker `EnergyCert` on the composite model, with Gramian `[[1/3, 1/6], [1/6, 1/4]]` and
  the Lyapunov matrix `[[5/6, 1/6], [1/6, 1/4]]` (`-(Aᵀ P + P A) = 1`). Through
  `RatLTI.toSystem_series` the energy is that of the real cascade of the real sections. The
  incorrect claim `1/4` is rejected, and so is the same certificate for the cascade in the other
  order.
* The parallel connection `rc₁ ∥ rc₂` has impulse response `exp (-t) + 2 exp (-2 t)` and energy
  `17/6`, certified with the diagonal Lyapunov matrix `P = diag (1/2, 1/4)` (`-(Aᵀ P + P A) = 1`)
  and the Gramian `W = [[1/2, 1/3], [1/3, 1/4]]`, which is not diagonal.
* The RC sections have no feedthrough. Two models with `D ≠ 0` and pairwise distinct
  coefficients check every feedthrough term of the rational connections: `B₂ D₁`, `D₂ C₁` and
  `D₂ D₁` in series, `D₁ + D₂` in parallel.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LTIInterconnection

open Set Matrix MeasureTheory Mathlib.Tactic.Matrix Cslib.LinearAlgebra

/-- The first section, `τ = 1`. -/
def rc₁ : RatLTI 1 1 1 := ⟨[[-1]], [[1]], [[1]], [[0]]⟩

/-- The second section, `τ = 1/2`. -/
def rc₂ : RatLTI 1 1 1 := ⟨[[-2]], [[2]], [[1]], [[0]]⟩

/-! ### The cascade -/

/-- The cascade `rc₁ ⟶ rc₂`, computed on rows. -/
def cascade : RatLTI 2 1 1 := rc₁.series rc₂

/-- The coupling `B₂ C₁` sits below the diagonal: the first state drives the second. -/
example : cascade.A = [[-1, 0], [2, -2]] ∧ cascade.B = [[1], [0]] ∧ cascade.C = [[0, 1]] ∧
    cascade.D = [[0]] := by
  decide +kernel

/-- The exact energy certificate of the cascade: `P` with `-(Aᵀ P + P A) = 1`, the Gramian `W`
with `Aᵀ W + W A + Cᵀ C = 0`, and the energy `tr (Bᵀ W B) = 1/3`. -/
def cascadeEnergy : EnergyCert :=
  ⟨[[5/6, 1/6], [1/6, 1/4]], ⟨⟨[[1], [1/5, 1]], [5/6, 13/60]⟩, ⟨[[1], [0, 1]], [1, 1]⟩⟩,
    [[1/3, 1/6], [1/6, 1/4]], 1/3⟩

theorem cascadeEnergy_ok : cascadeEnergy.check cascade = true := by decide +kernel

/-- The incorrect energy claim `1/4` is rejected: the checker accepts only the exact value
`1/3`. -/
example : ({ cascadeEnergy with energy := 1/4 } : EnergyCert).check cascade = false := by
  decide +kernel

/-- The same certificate is rejected for the cascade in the other order, `rc₂ ⟶ rc₁`: it has
the same transfer function and energy, but another realization and so another Gramian. -/
example : cascadeEnergy.check (rc₂.series rc₁) = false := by decide +kernel

/-- **The energy of the real cascade.** For the series connection of the real RC sections,
`∫₀^∞ h(t)² dt = 1/3`, with integrability, from the certificate checked on the rational
composite. -/
example : IntegrableOn
      (fun t => (Cslib.ForMathlib.LTISystem.series rc₁.toSystem rc₂.toSystem).responseKernel t 0 0
        ^ 2) (Ioi 0) ∧
    ∫ t in Ioi 0,
        (Cslib.ForMathlib.LTISystem.series rc₁.toSystem rc₂.toSystem).responseKernel t 0 0 ^ 2 =
      1 / 3 := by
  have h := EnergyCert.integrableOn_Ioi_and_integral_eq cascadeEnergy_ok
  simp only [cascade, RatLTI.toSystem_series,
    Cslib.ForMathlib.LTISystem.responseKernel_reindexState] at h
  simpa [cascadeEnergy] using h

/-! ### The parallel connection -/

/-- The parallel connection `rc₁ ∥ rc₂`, computed on rows. -/
def both : RatLTI 2 1 1 := rc₁.parallel rc₂

example : both.A = [[-1, 0], [0, -2]] ∧ both.B = [[1], [2]] ∧ both.C = [[1, 1]] ∧
    both.D = [[0]] := by
  decide +kernel

/-- The energy `∫₀^∞ (exp (-t) + 2 exp (-2 t))² dt = 17/6`. The witness is the diagonal Lyapunov
matrix `P = diag (1/2, 1/4)` with `-(Aᵀ P + P A) = 1` (with `LDLᵀ` witnesses for `P ≻ 0` and
`-(Aᵀ P + P A) ≻ 0`), the Gramian `W = [[1/2, 1/3], [1/3, 1/4]]` with `Aᵀ W + W A + Cᵀ C = 0`, and
`tr (Bᵀ W B) = 17/6`. -/
theorem bothEnergy_ok : (⟨[[1/2, 0], [0, 1/4]], ⟨⟨[[1], [0, 1]], [1/2, 1/4]⟩,
    ⟨[[1], [0, 1]], [1, 1]⟩⟩, [[1/2, 1/3], [1/3, 1/4]], 17/6⟩ : EnergyCert).check both = true := by
  decide +kernel

/-! ### Direct feedthrough -/

/-- `ẋ = -x + u`, `y = 2 x + 3 u`. -/
def ff₁ : RatLTI 1 1 1 := ⟨[[-1]], [[1]], [[2]], [[3]]⟩

/-- `ẋ = -2 x + 5 u`, `y = 7 x + 11 u`. -/
def ff₂ : RatLTI 1 1 1 := ⟨[[-2]], [[5]], [[7]], [[11]]⟩

/-- The series connection `ff₁ ⟶ ff₂` carries the feedthrough `D₁ = 3` of the first model into
the second state (`B₂ D₁ = 15`) and the output (`D₂ C₁ = 22`, `D₂ D₁ = 33`). -/
example : (ff₁.series ff₂).A = [[-1, 0], [10, -2]] ∧ (ff₁.series ff₂).B = [[1], [15]] ∧
    (ff₁.series ff₂).C = [[22, 7]] ∧ (ff₁.series ff₂).D = [[33]] := by
  decide +kernel

/-- The parallel connection `ff₁ ∥ ff₂` adds the feedthroughs, `D₁ + D₂ = 14`. -/
example : (ff₁.parallel ff₂).A = [[-1, 0], [0, -2]] ∧ (ff₁.parallel ff₂).B = [[1], [5]] ∧
    (ff₁.parallel ff₂).C = [[2, 7]] ∧ (ff₁.parallel ff₂).D = [[14]] := by
  decide +kernel

end CslibFrontierTests.LTIInterconnection
