/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.IMM.Algorithm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Expected scan volume for IMM

`Schedule.volume` charges the returned prefix once and each probe prefix once.
`Schedule.integral_volume_le` replaces both random cutoffs by deterministic bounds
on an event and its complement separately. This permits unconditioned
averaging of the sampled costs, including records that occur in several probes.
-/

public section

namespace Cslib.GameTheory.Network.IMM

open Finset MeasureTheory

variable {V : Type*} {N : ℕ}

private theorem work_mono (P : Schedule) (cost : Finset V → ℕ) (ω : Fin N → Finset V)
    {T M j J : ℕ} (ht : T ≤ M) (hj : j ≤ J) :
    P.work cost ω T j ≤ P.work cost ω M J := by
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg
      (monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h ht) fun _ _ _ => Nat.cast_nonneg _
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hj))
      fun _ _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem prefix_sum_le {f : Fin N → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ i, f i ≤ b) (t : ℕ) : (∑ i : Fin N with i.val < t, f i) ≤ t * b := by
  refine (sum_le_sum fun i _ => hf i).trans ?_
  rw [sum_const, nsmul_eq_mul, Fin.card_filter_val_lt]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hb

private theorem probe_sum_le (P : Schedule) (T j : ℕ) {f : ℕ → ℝ} {b : ℝ}
    (hf : ∀ t : ℕ, f t ≤ t * b) :
    f T + ∑ i ∈ range (j + 1), f (P.probe i) ≤
      ((T : ℝ) + ∑ i ∈ range (j + 1), (P.probe i : ℝ)) * b := by
  rw [add_mul, sum_mul]
  exact add_le_add (hf T) (sum_le_sum fun _ _ => hf _)

/-- A deterministic envelope on each of two events controls the mean scan volume.
Only the exceptional event `D` is charged the worst per-record cost. No independence
between the stopping decision and individual records is required. -/
theorem Schedule.integral_volume_le [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    (P : Schedule) (cost : Finset V → ℕ) (xs : List V) (k : ℕ) (μ : PMF (Finset V))
    {N j T J M : ℕ} {D : Set (Fin N → Finset V)} {w q : ℝ}
    (hw : ∀ R, (cost R : ℝ) ≤ w) (hm : (∫ R, (cost R : ℝ) ∂μ.toMeasure) ≤ w * q)
    (hgood : ∀ ω, ω ∉ D → P.length xs k ω ≤ T ∧ P.stop xs k ω ≤ j)
    (hall : ∀ ω ∈ D, P.length xs k ω ≤ M ∧ P.stop xs k ω ≤ J) :
    let ν := Measure.pi (fun _ : Fin N => μ.toMeasure)
    (∫ ω, P.volume cost xs k ω ∂ν) ≤
      ((T : ℝ) + ∑ i ∈ range (j + 1), (P.probe i : ℝ)) * (w * q) +
        ν.real D * (((M : ℝ) + ∑ i ∈ range (J + 1), (P.probe i : ℝ)) * w) := by
  intro ν
  let worst := ((M : ℝ) + ∑ i ∈ range (J + 1), (P.probe i : ℝ)) * w
  have hw0 : 0 ≤ w := (Nat.cast_nonneg _).trans (hw ∅)
  have hmean : 0 ≤ w * q := (integral_nonneg fun _ => Nat.cast_nonneg _).trans hm
  have hpath (ω : Fin N → Finset V) :
      P.volume cost xs k ω ≤ P.work cost ω T j + D.indicator (fun _ => worst) ω := by
    by_cases hω : ω ∈ D
    · rw [Set.indicator_of_mem hω]
      refine (work_mono P cost ω (hall ω hω).1 (hall ω hω).2).trans ?_
      have hnonneg : 0 ≤ P.work cost ω T j :=
        add_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)
      exact (probe_sum_le P M J (f := scans cost ω)
        (prefix_sum_le hw0 fun i => hw (ω i))).trans (le_add_of_nonneg_left hnonneg)
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact work_mono P cost ω (hgood ω hω).1 (hgood ω hω).2
  have hfixed (t : ℕ) : (∫ ω, scans cost ω t ∂ν) ≤ t * (w * q) := by
    unfold scans
    rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
    refine prefix_sum_le hmean (fun i => ?_) t
    rw [integral_comp_eval (μ := fun _ : Fin N => μ.toMeasure) (i := i)
      (f := fun R => (cost R : ℝ)) Integrable.of_finite.aestronglyMeasurable]
    exact hm
  refine (integral_mono Integrable.of_finite Integrable.of_finite hpath).trans ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_indicator_const _ (Set.toFinite D).measurableSet, smul_eq_mul]
  refine add_le_add_left ?_ _
  unfold work
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_finsetSum _ fun _ _ => Integrable.of_finite]
  exact probe_sum_le P T j (f := fun t => ∫ ω, scans cost ω t ∂ν) hfixed

end Cslib.GameTheory.Network.IMM
