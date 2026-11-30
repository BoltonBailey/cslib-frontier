/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.GameTheory.Succinct.EllipsoidAgainstHope
import CslibFrontierTests.GameTheory.Correlated

/-!
# Tests for Ellipsoid Against Hope

Checked nonvacuous instances for `CslibFrontier/GameTheory/Succinct/EllipsoidAgainstHope.lean`:
* matrix characterization `isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero` on both a
  correlated equilibrium (`trafficLight`) and a non-equilibrium (`rpsNoTie`);
* support sparsification `exists_isCorrelatedEquilibrium_support_subset_and_card_le`;
* Papadimitriou's stationary-oracle orthogonality, conditional-expectation derandomization,
  unconditional dual infeasibility, and exact/approximate Ellipsoid Against Hope on Matching
  Pennies;
* empty-player boundary check for `ellipsoidAgainstHope_exact`.
-/

namespace CslibFrontierTests.GameTheory.EllipsoidAgainstHope

open Matrix Cslib.GameTheory Cslib.GameTheory.Succinct
open CslibFrontierTests.GameTheory.Correlated CslibFrontierTests.GameTheory.Strategic

/-! ### Matrix characterization: positive and negative witnesses -/

example : ceMatrix traffic *ᵥ (fun s => trafficLight.weights s) ≤ 0 :=
  (isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero traffic trafficLight).1
    traffic_isCorrelatedEquilibrium_trafficLight

example : ¬ (ceMatrix rps *ᵥ (fun s => rpsNoTie.weights s) ≤ 0) :=
  fun h => rps_not_isCorrelatedEquilibrium_rpsNoTie
    ((isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero rps rpsNoTie).2 h)

/-! ### Basic-solution support sparsification -/

example : ∃ σ, traffic.IsCorrelatedEquilibrium σ ∧
    σ.weights.support ⊆ trafficLight.weights.support ∧
    σ.weights.support.card ≤ 9 := by
  obtain ⟨σ, hce, hsub, hcard⟩ :=
    exists_isCorrelatedEquilibrium_support_subset_and_card_le traffic
      traffic_isCorrelatedEquilibrium_trafficLight
  have hdev : Fintype.card (Deviation (Fin 2) (fun _ => Bool)) = 8 := by
    rw [card_deviation]
    norm_num
  rw [hdev] at hcard
  exact ⟨σ, hce, hsub, hcard⟩

/-! ### Stationary oracle, derandomization, and Ellipsoid Against Hope on Matching Pennies -/

private def sampleDual (d : Deviation (Fin 2) (fun _ => Bool)) : ℝ :=
  match d.1.val, d.2.1, d.2.2 with
  | 0, false, true => 2
  | 0, true, false => 1
  | 1, false, true => 3
  | 1, true, false => 1
  | _, _, _ => 0

private theorem sampleDual_nonneg : 0 ≤ sampleDual := by
  rintro ⟨i, a, b⟩
  fin_cases i <;> cases a <;> cases b <;> norm_num [sampleDual]

example : dualTransitionMatrix sampleDual 0 ∈ Matrix.rowStochastic ℝ Bool :=
  dualTransitionMatrix_mem_rowStochastic sampleDual_nonneg 0

example : productDeviationVec pennies (stationaryProfile sampleDual) ⬝ᵥ sampleDual = 0 :=
  dotProduct_productDeviationVec_stationaryProfile pennies sampleDual_nonneg

example :
    (sampleDual ᵥ* ceMatrix pennies)
      (derandomizeProfile pennies sampleDual (stationaryProfile sampleDual)) ≤ 0 :=
  derandomizeProfile_stationaryProfile_nonpos pennies sampleDual_nonneg

example : ¬ ∃ y : Deviation (Fin 2) (fun _ => Bool) → ℝ,
    0 ≤ y ∧ ∀ s, 1 ≤ (y ᵥ* ceMatrix pennies) s :=
  not_exists_dual_ceMatrix pennies

private def penniesCostInt (i : Fin 2) (s : Fin 2 → Bool) : ℤ :=
  if (s 0 == s 1) = (i == 0) then 0 else 1

private theorem pennies_cost_eq_int (i : Fin 2) (s : Fin 2 → Bool) :
    pennies.cost i s = penniesCostInt i s := by
  fin_cases i <;> cases h0 : s 0 <;> cases h1 : s 1 <;>
    simp [pennies, penniesCostInt, h0, h1]

private theorem pennies_costInt_le (i : Fin 2) (s : Fin 2 → Bool) :
    |penniesCostInt i s| ≤ (1 : ℕ) := by
  fin_cases i <;> cases h0 : s 0 <;> cases h1 : s 1 <;>
    norm_num [penniesCostInt, h0, h1]

/-- Nonvacuous instantiation of `ellipsoidAgainstHope_approx` on Matching Pennies. -/
example : ∃ (N : ℕ) (α : Fin N → ℝ), IsMixedStrategy α ∧
    ∃ σ : Convexity.StdSimplex ℝ (Fin 2 → Bool),
      pennies.IsApproxCorrelatedEquilibrium (fun _ => 4 * (2 : ℝ) * (1 / 10 : ℝ)) σ := by
  have hB : ∀ i s, |pennies.cost i s| ≤ (1 : ℝ) := fun i s => by
    rw [pennies_cost_eq_int]
    exact_mod_cast pennies_costInt_le i s
  obtain ⟨N, hN⟩ := exists_nat_gt
    (2 * (Fintype.card (Deviation (Fin 2) (fun _ => Bool)) : ℝ) *
      ((Fintype.card (Deviation (Fin 2) (fun _ => Bool)) : ℝ) + 1) *
      Real.log (max (6 * (Fintype.card (Deviation (Fin 2) (fun _ => Bool)) : ℝ))
        (3 * (Fintype.card (Deviation (Fin 2) (fun _ => Bool)) : ℝ) * (2 * (1 : ℝ) + 1) /
          (1 / 10 : ℝ))))
  obtain ⟨α, hα, _, σ, _, hce⟩ :=
    ellipsoidAgainstHope_approx pennies (B := 1) (ε := 1 / 10) zero_le_one hB (by norm_num) hN
  refine ⟨N, α, hα, σ, ?_⟩
  simpa using hce

/-- Nonvacuous instantiation of `ellipsoidAgainstHope_exact` on Matching Pennies: extracts an exact
correlated equilibrium supported on at most `9` visited derandomized pure profiles. -/
example : ∃ σ : Convexity.StdSimplex ℝ (Fin 2 → Bool),
    pennies.IsCorrelatedEquilibrium σ ∧ σ.weights.support.card ≤ 9 := by
  obtain ⟨N, hN⟩ := exists_nat_gt
    (2 * (Fintype.card (Deviation (Fin 2) (fun _ => Bool)) : ℝ) *
      ((Fintype.card (Deviation (Fin 2) (fun _ => Bool)) : ℝ) + 1) *
      Real.log (exactCramerRadius (Fintype.card (Deviation (Fin 2) (fun _ => Bool))) 1 /
        exactInnerRadius (Fintype.card (Deviation (Fin 2) (fun _ => Bool))) 1))
  obtain ⟨σ, hce, _, hcard⟩ :=
    ellipsoidAgainstHope_exact pennies (B := 1)
      ⟨penniesCostInt, pennies_cost_eq_int, pennies_costInt_le⟩ hN
  have hdev : Fintype.card (Deviation (Fin 2) (fun _ => Bool)) = 8 := by
    rw [card_deviation]
    norm_num
  exact ⟨σ, hce, hcard.trans ((min_le_right _ _).trans (by rw [hdev]))⟩

/-- Empty-player boundary check for `ellipsoidAgainstHope_exact`. -/
example : ∃ σ : Convexity.StdSimplex ℝ (Empty → Bool),
    (⟨fun i => Empty.elim i⟩ : CostGame Empty (fun _ => Bool)).IsCorrelatedEquilibrium σ := by
  let G0 : CostGame Empty (fun _ => Bool) := ⟨fun i => Empty.elim i⟩
  have hN : 2 * (Fintype.card (Deviation Empty (fun _ => Bool)) : ℝ) *
      ((Fintype.card (Deviation Empty (fun _ => Bool)) : ℝ) + 1) *
      Real.log (exactCramerRadius (Fintype.card (Deviation Empty (fun _ => Bool))) 0 /
        exactInnerRadius (Fintype.card (Deviation Empty (fun _ => Bool))) 0) < (1 : ℕ) := by
    simp
  obtain ⟨σ, hce, _, _⟩ :=
    ellipsoidAgainstHope_exact G0 (B := 0) ⟨fun i => Empty.elim i, fun i => Empty.elim i,
      fun i => Empty.elim i⟩ hN
  exact ⟨σ, hce⟩

end CslibFrontierTests.GameTheory.EllipsoidAgainstHope
