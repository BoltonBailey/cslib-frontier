/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.RatLTIInterconnection
import CslibFrontier.Tactic.LinarithCast

/-!
# Gain bounds of series and parallel connections from the stages' bounds

The band checks `RatLTI.gainLe` and `RatLTI.gainGe` of
`CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate` bound one entry of a model's
transfer function on a frequency band. This module composes them for the interconnections
`RatLTI.series` and `RatLTI.parallel`, so that a chain of stages gets certified frequency
specifications from the stages' certificates, with no check on the composite.

## Series

For a cascade whose intermediate signal is scalar (`G₁ : RatLTI n₁ m 1`, `G₂ : RatLTI n₂ 1 q`),
`H (s) i j = H₂ (s) i 0 · H₁ (s) 0 j` wherever neither stage has a pole
(`RatLTI.transferFunction_series_apply`). An accepted gain check excludes poles from its band
(`RatLTI.isUnit_of_gainLe`, `RatLTI.isUnit_of_gainGe`), so on the intersection of a band of each
stage the upper bounds multiply, `‖H‖² ≤ γ₁² γ₂²` (`RatLTI.sq_norm_series_le_of_gainLe`), the
nonnegative lower bounds multiply (`RatLTI.le_sq_norm_series_of_gainGe`), and decibel levels add
(`RatLTI.norm_series_le_db_of_gainLe`, `RatLTI.rpow_le_norm_series_of_gainGe`). Two band lists
compose on their common refinement, the nonempty pairwise intersections; when the stages share
their band edges, as in the clients, that is band by band.

The composed bound brackets the gain of the cascade but is in general wider than a direct check:
the product of the maxima of `‖H₁‖` and `‖H₂‖` on a band exceeds the maximum of the product unless
both are attained at the same frequency.

## Parallel

A parallel connection adds the transfer functions (`RatLTI.transferFunction_parallel_apply`), so
upper bounds add (`RatLTI.norm_parallel_le_of_gainLe`). Lower bounds alone do not compose: the
branches can cancel (`CslibFrontierTests.InterconnectionGain` has two branches with lower bound
`1/2` whose sum is `0`). A lower bound of one branch less an upper bound of the other is a lower
bound of the sum (`RatLTI.sub_le_norm_parallel_of_gainGe_of_gainLe`).

## Loading

`RatLTI.series` is a signal-flow cascade: the input of stage 2 draws nothing from stage 1, and
stage 1's model is unchanged by what it drives. For circuits this holds only when the stage
models already contain the loads they see (an ideal buffer between them, or stage 1 modelled
with stage 2's input impedance as its load). Otherwise the composite of the stage models is not
the joined circuit, and the bounds here are bounds on the former. Loaded composition is the
two-port cascade (`CslibFrontier.Languages.Electrical.TwoPort`). The TIDA-060021 client
`CslibFrontierTests.TIDA060021Cascade` compares the two.

## Main results

* `Cslib.LinearAlgebra.RatLTI.transferFunction_series_apply`,
  `Cslib.LinearAlgebra.RatLTI.transferFunction_parallel_apply`.
* `Cslib.LinearAlgebra.RatLTI.sq_norm_series_le_of_gainLe`,
  `Cslib.LinearAlgebra.RatLTI.le_sq_norm_series_of_gainGe`: `γ²` bounds multiply in series.
* `Cslib.LinearAlgebra.RatLTI.norm_series_le_db_of_gainLe`,
  `Cslib.LinearAlgebra.RatLTI.rpow_le_norm_series_of_gainGe`: decibel levels add.
* `Cslib.LinearAlgebra.RatLTI.norm_parallel_le_of_gainLe`,
  `Cslib.LinearAlgebra.RatLTI.sub_le_norm_parallel_of_gainGe_of_gainLe`: parallel connections.
-/

public section

open Matrix Complex
open Cslib.ForMathlib.LTISystem (transferFunction_reindexState transferFunction_series
  transferFunction_parallel)

namespace Cslib.LinearAlgebra.RatLTI

variable {n₁ n₂ m p q : ℕ}

/-! ### Transfer functions -/

/-- **The transfer function of a cascade through a scalar signal is the product**, off the
poles of both stages: `H (s) i j = H₂ (s) i 0 · H₁ (s) 0 j`. -/
theorem transferFunction_series_apply (G₁ : RatLTI n₁ m 1) (G₂ : RatLTI n₂ 1 q) {s : ℂ}
    (h₁ : IsUnit (s • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - G₁.toSystem.A.map (algebraMap ℝ ℂ)))
    (h₂ : IsUnit (s • (1 : Matrix (Fin n₂) (Fin n₂) ℂ) - G₂.toSystem.A.map (algebraMap ℝ ℂ)))
    (i : Fin q) (j : Fin m) :
    (G₁.series G₂).toSystem.transferFunction s i j =
      G₂.toSystem.transferFunction s i 0 * G₁.toSystem.transferFunction s 0 j := by
  rw [toSystem_series, transferFunction_reindexState, transferFunction_series _ _ h₁ h₂,
    Matrix.mul_apply, Fin.sum_univ_one]

/-- **The transfer function of a parallel connection is the sum**, off the poles of both
branches. -/
theorem transferFunction_parallel_apply (G₁ : RatLTI n₁ m p) (G₂ : RatLTI n₂ m p) {s : ℂ}
    (h₁ : IsUnit (s • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - G₁.toSystem.A.map (algebraMap ℝ ℂ)))
    (h₂ : IsUnit (s • (1 : Matrix (Fin n₂) (Fin n₂) ℂ) - G₂.toSystem.A.map (algebraMap ℝ ℂ)))
    (i : Fin p) (j : Fin m) :
    (G₁.parallel G₂).toSystem.transferFunction s i j =
      G₁.toSystem.transferFunction s i j + G₂.toSystem.transferFunction s i j := by
  rw [toSystem_parallel, transferFunction_reindexState, transferFunction_parallel _ _ h₁ h₂,
    Matrix.add_apply]

/-! ### Series -/

variable {G₁ : RatLTI n₁ m 1} {G₂ : RatLTI n₂ 1 q} {i : Fin q} {j : Fin m} {B₁ B₂ : FreqBand}
  {ω : ℝ}

/-- **Upper bounds multiply in series.** On the intersection of a band `B₁` of stage 1 with
`‖H₁‖² ≤ γ₁²` and a band `B₂` of stage 2 with `‖H₂‖² ≤ γ₂²`, the cascade has
`‖H‖² ≤ γ₁² γ₂²`. -/
theorem sq_norm_series_le_of_gainLe {a b : ℚ} (h₁ : G₁.gainLe 0 j B₁ a = true)
    (h₂ : G₂.gainLe i 0 B₂ b = true) (hω₁ : B₁.Mem ω) (hω₂ : B₂.Mem ω) :
    ‖(G₁.series G₂).toSystem.transferFunction ((ω : ℂ) * I) i j‖ ^ 2 ≤ a * b := by
  rw [transferFunction_series_apply G₁ G₂ (G₁.isUnit_of_gainLe h₁ hω₁)
    (G₂.isUnit_of_gainLe h₂ hω₂), norm_mul, mul_pow, mul_comm]
  have ha := G₁.sq_norm_le_of_gainLe h₁ hω₁
  have hb := G₂.sq_norm_le_of_gainLe h₂ hω₂
  exact mul_le_mul ha hb (by positivity) ((sq_nonneg _).trans ha)

/-- **Lower bounds multiply in series.** On the intersection of a band of stage 1 with
`γ₁² ≤ ‖H₁‖²` and a band of stage 2 with `γ₂² ≤ ‖H₂‖²`, with `γ₁² ≥ 0`, the cascade has
`γ₁² γ₂² ≤ ‖H‖²`. Some sign condition is needed: two negative (vacuous) lower bounds multiply
to a positive one. -/
theorem le_sq_norm_series_of_gainGe {a b : ℚ} (ha : 0 ≤ a)
    (h₁ : G₁.gainGe 0 j B₁ a = true) (h₂ : G₂.gainGe i 0 B₂ b = true) (hω₁ : B₁.Mem ω)
    (hω₂ : B₂.Mem ω) :
    ((a * b : ℚ) : ℝ) ≤ ‖(G₁.series G₂).toSystem.transferFunction ((ω : ℂ) * I) i j‖ ^ 2 := by
  rw [transferFunction_series_apply G₁ G₂ (G₁.isUnit_of_gainGe h₁ hω₁)
    (G₂.isUnit_of_gainGe h₂ hω₂), norm_mul, mul_pow]
  push_cast
  rw [mul_comm (a : ℝ)]
  exact mul_le_mul (G₂.le_sq_norm_of_gainGe h₂ hω₂) (G₁.le_sq_norm_of_gainGe h₁ hω₁)
    (by exact_mod_cast ha) (by positivity)

/-- **Upper decibel levels add in series**: from `gainLe` checks with `γᵢ² ≤ 10 ^ (Lᵢ / 10)`
(`dbLe`), the cascade has `‖H‖ ≤ 10 ^ ((L₁ + L₂) / 20)` on the intersection of the bands. -/
theorem norm_series_le_db_of_gainLe {a b L₁ L₂ : ℚ} (h₁ : G₁.gainLe 0 j B₁ a = true)
    (hdb₁ : dbLe a L₁ = true) (h₂ : G₂.gainLe i 0 B₂ b = true) (hdb₂ : dbLe b L₂ = true)
    (hω₁ : B₁.Mem ω) (hω₂ : B₂.Mem ω) :
    ‖(G₁.series G₂).toSystem.transferFunction ((ω : ℂ) * I) i j‖ ≤
      (10 : ℝ) ^ (((L₁ + L₂ : ℚ) : ℝ) / 20) := by
  rw [transferFunction_series_apply G₁ G₂ (G₁.isUnit_of_gainLe h₁ hω₁)
    (G₂.isUnit_of_gainLe h₂ hω₂), norm_mul, Rat.cast_add, ← ten_rpow_mul, mul_comm]
  exact mul_le_mul (G₁.norm_le_db_of_gainLe h₁ hdb₁ hω₁) (G₂.norm_le_db_of_gainLe h₂ hdb₂ hω₂)
    (norm_nonneg _) (by positivity)

/-- **Lower decibel levels add in series**: from `gainGe` checks with `10 ^ (Lᵢ / 10) ≤ γᵢ²`
(`dbGe`), the cascade has `10 ^ ((L₁ + L₂) / 20) ≤ ‖H‖` on the intersection of the bands. -/
theorem rpow_le_norm_series_of_gainGe {a b L₁ L₂ : ℚ} (h₁ : G₁.gainGe 0 j B₁ a = true)
    (hdb₁ : dbGe a L₁ = true) (h₂ : G₂.gainGe i 0 B₂ b = true) (hdb₂ : dbGe b L₂ = true)
    (hω₁ : B₁.Mem ω) (hω₂ : B₂.Mem ω) :
    (10 : ℝ) ^ (((L₁ + L₂ : ℚ) : ℝ) / 20) ≤
      ‖(G₁.series G₂).toSystem.transferFunction ((ω : ℂ) * I) i j‖ := by
  rw [transferFunction_series_apply G₁ G₂ (G₁.isUnit_of_gainGe h₁ hω₁)
    (G₂.isUnit_of_gainGe h₂ hω₂), norm_mul, Rat.cast_add, add_comm, ← ten_rpow_mul]
  exact mul_le_mul (G₂.rpow_le_norm_of_gainGe h₂ hdb₂ hω₂)
    (G₁.rpow_le_norm_of_gainGe h₁ hdb₁ hω₁) (by positivity) (norm_nonneg _)

/-! ### Parallel -/

variable {H₁ : RatLTI n₁ m p} {H₂ : RatLTI n₂ m p} {k : Fin p}

/-- **Upper bounds add in parallel**: from `‖H₁‖ ≤ γ₁` and `‖H₂‖ ≤ γ₂` on bands `B₁` and `B₂`,
the parallel connection has `‖H₁ + H₂‖ ≤ γ₁ + γ₂` on their intersection. -/
theorem norm_parallel_le_of_gainLe {γ₁ γ₂ : ℚ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (h₁ : H₁.gainLe k j B₁ (γ₁ ^ 2) = true) (h₂ : H₂.gainLe k j B₂ (γ₂ ^ 2) = true)
    (hω₁ : B₁.Mem ω) (hω₂ : B₂.Mem ω) :
    ‖(H₁.parallel H₂).toSystem.transferFunction ((ω : ℂ) * I) k j‖ ≤ ((γ₁ + γ₂ : ℚ) : ℝ) := by
  rw [transferFunction_parallel_apply H₁ H₂ (H₁.isUnit_of_gainLe h₁ hω₁)
    (H₂.isUnit_of_gainLe h₂ hω₂)]
  push_cast
  exact (norm_add_le _ _).trans (add_le_add (H₁.norm_le_of_gainLe hγ₁ h₁ hω₁)
    (H₂.norm_le_of_gainLe hγ₂ h₂ hω₂))

/-- **A lower bound in parallel needs the other branch's upper bound**: from `γ₁ ≤ ‖H₁‖` and
`‖H₂‖ ≤ γ₂`, the parallel connection has `γ₁ - γ₂ ≤ ‖H₁ + H₂‖` on the intersection of the bands.
Two lower bounds give nothing, since the branches may cancel. No sign condition on `γ₁` is
needed: a negative `γ₁` is below every norm. -/
theorem sub_le_norm_parallel_of_gainGe_of_gainLe {γ₁ γ₂ : ℚ} (hγ₂ : 0 ≤ γ₂)
    (h₁ : H₁.gainGe k j B₁ (γ₁ ^ 2) = true) (h₂ : H₂.gainLe k j B₂ (γ₂ ^ 2) = true)
    (hω₁ : B₁.Mem ω) (hω₂ : B₂.Mem ω) :
    ((γ₁ - γ₂ : ℚ) : ℝ) ≤ ‖(H₁.parallel H₂).toSystem.transferFunction ((ω : ℂ) * I) k j‖ := by
  rw [transferFunction_parallel_apply H₁ H₂ (H₁.isUnit_of_gainGe h₁ hω₁)
    (H₂.isUnit_of_gainLe h₂ hω₂)]
  have h := norm_sub_norm_le (H₁.toSystem.transferFunction ((ω : ℂ) * I) k j)
    (-H₂.toSystem.transferFunction ((ω : ℂ) * I) k j)
  rw [norm_neg, sub_neg_eq_add] at h
  cast_linarith only [h, H₁.le_norm_of_gainGe h₁ hω₁, H₂.norm_le_of_gainLe hγ₂ h₂ hω₂]

end Cslib.LinearAlgebra.RatLTI
