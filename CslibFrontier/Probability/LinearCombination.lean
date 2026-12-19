/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Uniform
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.TotalProbability

/-!
# Uniform random linear combinations over finite fields

A nonzero linear functional on uniformly sampled field vectors is uniform. This shared API
supports polynomial-evaluation batching, Ligero row consistency and VOLE constraint batching.

## Main definitions

* `linearCombAddHom`: the additive homomorphism `r ↦ ∑ i, r i * d i`.

## Main results

* `uniformOfFintype_map_linearComb`: a nonzero functional maps the uniform law to the uniform law.
* `toOuterMeasure_uniform_linearComb_eq`: each field element has probability exactly `1 / |F|`.
* `toOuterMeasure_uniform_linearBatch_le`: independent-weight batch soundness split
  `|F|⁻¹ + (1 - |F|⁻¹) * ε` for any kernel bounded by `ε` on non-canceling weights.
-/

public section

namespace Cslib.Probability

open scoped BigOperators ENNReal

section LinearComb

variable {ι F : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The additive homomorphism `r ↦ ∑ i, r i * d i`. -/
def linearCombAddHom [Semiring F] (d : ι → F) : (ι → F) →+ F where
  toFun r := ∑ i, r i * d i
  map_zero' := by simp
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
@[simp]
theorem linearCombAddHom_apply [Semiring F] (d r : ι → F) :
    linearCombAddHom d r = ∑ i, r i * d i := by
  rfl

omit [DecidableEq ι] in
/-- If `d i₀ ≠ 0` for some coordinate `i₀`, the linear functional `r ↦ ∑ i, r i * d i` is
surjective. -/
theorem linearCombAddHom_surjective [Field F] {d : ι → F} {i₀ : ι} (hd : d i₀ ≠ 0) :
    Function.Surjective (linearCombAddHom d) := by
  classical
  intro v
  refine ⟨Pi.single i₀ (v * (d i₀)⁻¹), ?_⟩
  simp [Pi.single_apply, inv_mul_cancel_right₀ hd]

/-- **Uniformity of a random linear combination**: if `d i₀ ≠ 0`, then for a uniformly random vector
`r : ι → F` over a finite field, `∑ i, r i * d i` is uniformly distributed on `F`. -/
theorem uniformOfFintype_map_linearComb [Field F] [Fintype F] {d : ι → F} {i₀ : ι}
    (hd : d i₀ ≠ 0) :
    (PMF.uniformOfFintype (ι → F)).map (fun r => ∑ i, r i * d i) = PMF.uniformOfFintype F := by
  exact Cslib.Probability.PMF.uniformOfFintype_map_addHom (linearCombAddHom d)
    (linearCombAddHom_surjective hd)

/-- If `d i₀ ≠ 0`, a uniform random linear combination `∑ i, r i * d i` hits any fixed target
`t : F` with probability *exactly* `1 / |F|`. -/
theorem toOuterMeasure_uniform_linearComb_eq [Field F] [Fintype F] {d : ι → F} {i₀ : ι}
    (hd : d i₀ ≠ 0) (t : F) :
    (PMF.uniformOfFintype (ι → F)).toOuterMeasure {r | ∑ i, r i * d i = t} =
      1 / (Fintype.card F : ℝ≥0∞) := by
  have hpre : {r : ι → F | ∑ i, r i * d i = t} = (fun r : ι → F => ∑ i, r i * d i) ⁻¹' {t} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, uniformOfFintype_map_linearComb hd,
    PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div]

/-- If `d i₀ ≠ 0`, a uniform random linear combination `∑ i, r i * d i` vanishes with probability
*exactly* `1 / |F|`. -/
theorem toOuterMeasure_uniform_linearComb_eq_zero [Field F] [Fintype F] {d : ι → F} {i₀ : ι}
    (hd : d i₀ ≠ 0) :
    (PMF.uniformOfFintype (ι → F)).toOuterMeasure {r | ∑ i, r i * d i = 0} =
      1 / (Fintype.card F : ℝ≥0∞) :=
  toOuterMeasure_uniform_linearComb_eq hd 0

/-- **Independent-weight linear-combination batch soundness split**: if some coordinate of `coeff`
is nonzero and `kernel r` reaches `event` with probability at most `ε` whenever
`∑ i, r i * coeff i ≠ 0`, then under uniform `r : ι → F` the event occurs with probability at
most `|F|⁻¹ + (1 - |F|⁻¹) * ε`. -/
theorem toOuterMeasure_uniform_linearBatch_le [Field F] [Fintype F] {β : Type*}
    (coeff : ι → F) (hfalse : ∃ i₀, coeff i₀ ≠ 0)
    (kernel : (ι → F) → PMF β) (event : Set β) {ε : ℝ≥0∞}
    (hnoncancel : ∀ r : ι → F, ∑ i, r i * coeff i ≠ 0 →
      (kernel r).toOuterMeasure event ≤ ε) :
    ((PMF.uniformOfFintype (ι → F)).bind kernel).toOuterMeasure event ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ + (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * ε := by
  obtain ⟨i₀, hi₀⟩ := hfalse
  let cancel : Set (ι → F) := {r | ∑ i, r i * coeff i = 0}
  have hcancel : (PMF.uniformOfFintype (ι → F)).toOuterMeasure cancel =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
    simpa only [cancel, one_div] using toOuterMeasure_uniform_linearComb_eq_zero (d := coeff) hi₀
  have hcompl := PMF.toOuterMeasure_compl_le_one_sub
    (PMF.uniformOfFintype (ι → F)) cancel hcancel.ge
  refine (PMF.toOuterMeasure_bind_le_mul_add_mul (PMF.uniformOfFintype (ι → F)) kernel cancel event
    (fun r _ _ => PMF.toOuterMeasure_le_one _ _) (fun r _ hr => hnoncancel r hr)).trans ?_
  rw [hcancel, mul_one]
  gcongr

end LinearComb

end Cslib.Probability
