/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.GameTheory.LoadBalancing.GeneralBallsIntoBins
public import CslibFrontier.GameTheory.LoadBalancing.UtilitarianAndFMNE
public import CslibFrontier.Init
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# General balls-into-bins, utilitarian PoA, and fully mixed NE counterexamples: checked witnesses

Concrete checked witnesses and boundary tests exercising:

* `CslibFrontier.GameTheory.LoadBalancing.GeneralBallsIntoBins` ([Vocking2007], §20.4.1,
  Proposition 20.11, p. 530): single-bin boundary `m = 1` (`expectedMaxOccupancy 5 1 = 5`),
  two-sided `Θ(log m / log (1 + (m / n) * log m))` sandwich across sparse (`n = 1, m = 4`),
  balanced (`n = m`), dense (`n = 100, m = 2`), and arbitrary `(n ≥ 1, m ≥ 2)` regimes.
* `CslibFrontier.GameTheory.LoadBalancing.UtilitarianAndFMNE`:
  - [RoughgardenTardos2007], Example 17.4 & Exercise 17.3 (pp. 450–452, 459): pure NE bijection
    characterization and non-bijection counterexample on `m = 3`, utilitarian social cost minimum
    `m`, per-player expected cost bound `≤ 2 - 1 / m`, and exact utilitarian mixed PoA `2 - 1 / m`
    attained at `uniformMixedProfile m` for `m = 1, 2, 3` and general `m ≥ 1`.
  - [Vocking2007], §20.1.2 (pp. 520–521): four-task `{2, 2, 1, 1}` uniform totally mixed NE with
    expected makespan `17 / 4 = 4.25`, strictly exceeding every pure NE (`≤ 4`).
  - [FischerVocking2005]; [Vocking2007], §20.4.1 (p. 531): `k = 1` and `k = 2` witnesses for the
    unique totally mixed NE (`expectedMakespan ≤ 60`), the segregated mixed NE, the
    `(1 / 2400) * (log m / log (log m))` ratio separation, and the unbounded refutation (`C = 10`)
    of the Fully Mixed Nash Equilibrium Conjecture.
-/

public section

namespace CslibFrontierTests.LoadBalancingGeneralNRTV

open Cslib.GameTheory
open Cslib.GameTheory.LoadBalancingGame

section GeneralBallsIntoBinsWitnesses

/-- Single-bin boundary `m = 1`: all `5` balls land in the unique bin. -/
example : expectedMaxOccupancy 5 1 = 5 := by
  simpa using expectedMaxOccupancy_one 5

/-- General two-sided Proposition 20.11 sandwich for arbitrary `n ≥ 1` balls and `m ≥ 2` bins. -/
example (n m : ℕ) [NeZero m] (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (1 / 47 : ℝ) * (Real.log (m : ℝ) / Real.log (1 + (m : ℝ) / (n : ℝ) * Real.log (m : ℝ))) ≤
        expectedMaxOccupancy n m ∧
      expectedMaxOccupancy n m ≤
        12 * (Real.log (m : ℝ) / Real.log (1 + (m : ℝ) / (n : ℝ) * Real.log (m : ℝ))) :=
  ⟨expectedMaxOccupancy_ge hn hm, expectedMaxOccupancy_le hn hm⟩

/-- Sparse (`n = 1, m = 4`) and dense (`n = 100, m = 2`) concrete regime witnesses. -/
example :
    1 ≤ expectedMaxOccupancy 1 4 ∧
      expectedMaxOccupancy 1 4 ≤ 12 * (Real.log 4 / Real.log (1 + 4 / 1 * Real.log 4)) :=
  ⟨one_le_expectedMaxOccupancy le_rfl,
    by simpa using expectedMaxOccupancy_le (n := 1) (m := 4) le_rfl (by omega)⟩

example :
    (50 : ℝ) ≤ expectedMaxOccupancy 100 2 ∧
      expectedMaxOccupancy 100 2 ≤ 12 * (Real.log 2 / Real.log (1 + 2 / 100 * Real.log 2)) := by
  refine ⟨?_, by simpa using expectedMaxOccupancy_le (n := 100) (m := 2) (by omega) le_rfl⟩
  have h := div_le_expectedMaxOccupancy 100 2
  norm_num at h
  exact h

end GeneralBallsIntoBinsWitnesses

section UtilitarianWitnesses

/-- Pure NE bijection characterization on `unitIdenticalGame 3`: `id` is a pure NE of utilitarian
cost `3`, whereas assigning all jobs to machine `0` is neither a pure NE nor utilitarian-optimal.
-/
example :
    (unitIdenticalGame 3).toCostGame.IsPureNash id ∧
    (unitIdenticalGame 3).toCostGame.socialCost id = 3 ∧
    ¬ (unitIdenticalGame 3).toCostGame.IsPureNash (fun _ => 0) ∧
    (unitIdenticalGame 3).toCostGame.socialCost (fun _ => 0) ≠ 3 := by
  have hnotbij : ¬ Function.Bijective (fun _ : Fin 3 => (0 : Fin 3)) := fun h => by
    have := h.1 (a₁ := 0) (a₂ := 1) rfl
    contradiction
  refine ⟨(isPureNash_unitIdenticalGame_iff_bijective id).mpr Function.bijective_id,
    by
      simpa using (socialCost_unitIdenticalGame_eq_iff_bijective (m := 3) id).mpr
        Function.bijective_id,
    fun h => hnotbij ((isPureNash_unitIdenticalGame_iff_bijective _).mp h),
    fun h => hnotbij ((socialCost_unitIdenticalGame_eq_iff_bijective _).mp (by simpa using h))⟩

/-- Exercise 17.3 exact tightness for `m = 3`: every mixed NE has utilitarian social cost at most
`(2 - 1 / 3) * 3 = 5`, attained with exact equality by `uniformMixedProfile 3`. -/
example :
    (unitIdenticalGame 3).toCostGame.IsMixedNash (uniformMixedProfile 3) ∧
    (∀ i : Fin 3, (unitIdenticalGame 3).toCostGame.expectedCost (uniformMixedProfile 3) i = 5 / 3) ∧
    (∑ B : Fin 3 → Fin 3,
      productWeight (uniformMixedProfile 3) B * (unitIdenticalGame 3).toCostGame.socialCost B) =
      5 := by
  refine ⟨isMixedNash_uniformMixedProfile 3, fun i => ?_, ?_⟩
  · rw [expectedCost_uniformMixedProfile 3 i]; norm_num
  · rw [expectedSocialCost_uniformMixedProfile 3]; norm_num

/-- Exercise 17.3 general `m ≥ 1` sandwich: every mixed NE is bounded above by `(2 - 1 / m)` times
the optimal utilitarian cost `m`, attained by `uniformMixedProfile m`. -/
example (m : ℕ) [NeZero m] {p : Fin m → Fin m → ℝ}
    (hp : (unitIdenticalGame m).toCostGame.IsMixedNash p) :
    (∑ B : Fin m → Fin m, productWeight p B * (unitIdenticalGame m).toCostGame.socialCost B) ≤
      (∑ B : Fin m → Fin m,
        productWeight (uniformMixedProfile m) B *
          (unitIdenticalGame m).toCostGame.socialCost B) := by
  rw [expectedSocialCost_uniformMixedProfile m]
  have hopt := (socialCost_unitIdenticalGame_eq_iff_bijective (m := m) id).mpr Function.bijective_id
  simpa only [hopt] using expectedSocialCost_le_of_isMixedNash hp id

end UtilitarianWitnesses

section FourTaskAndFMNEWitnesses

/-- §20.1.2 four-task `{2, 2, 1, 1}` witness: `optMakespan = 3`, pure NE `finnHorowitzTightNE 2`
has makespan `4`, and the uniform totally mixed NE has expected makespan `17 / 4 = 4.25 > 4`. -/
example :
    (finnHorowitzTight 2).toCostGame.IsTotallyMixedNash finnHorowitzTightTwoUniform ∧
    (finnHorowitzTight 2).expectedMakespan finnHorowitzTightTwoUniform = 17 / 4 ∧
    (finnHorowitzTight 2).makespan (finnHorowitzTightNE 2) <
      (finnHorowitzTight 2).expectedMakespan finnHorowitzTightTwoUniform :=
  ⟨isTotallyMixedNash_finnHorowitzTightTwoUniform,
    expectedMakespan_finnHorowitzTightTwoUniform,
    makespan_lt_expectedMakespan_finnHorowitzTightTwoUniform (isPureNash_finnHorowitzTightNE 2)⟩

/-- Fischer–Vöcking `k = 1` witness (`m = 4` machines): unique totally mixed NE has expected
makespan in `[1, 60]`, and `fischerVockingSegregated 1` is a valid mixed NE. -/
example :
    (fischerVockingGame 1).toCostGame.IsTotallyMixedNash (fischerVockingFullyMixed 1) ∧
    (fischerVockingGame 1).toCostGame.IsMixedNash (fischerVockingSegregated 1) ∧
    1 ≤ (fischerVockingGame 1).expectedMakespan (fischerVockingFullyMixed 1) ∧
    (fischerVockingGame 1).expectedMakespan (fischerVockingFullyMixed 1) ≤ 60 :=
  ⟨isTotallyMixedNash_fischerVockingFullyMixed 1,
    isMixedNash_fischerVockingSegregated le_rfl,
    one_le_expectedMakespan_fischerVockingFullyMixed 1,
    expectedMakespan_fischerVockingFullyMixed_le le_rfl⟩

/-- Fischer–Vöcking `k = 2` witness (`m = 16` machines) and `C = 10` unbounded refutation of the
Fully Mixed Nash Equilibrium Conjecture. -/
example :
    (1 / 2400 : ℝ) * (Real.log 16 / Real.log (Real.log 16)) *
        (fischerVockingGame 2).expectedMakespan (fischerVockingFullyMixed 2) ≤
      (fischerVockingGame 2).expectedMakespan (fischerVockingSegregated 2) := by
  simpa using expectedMakespan_fischerVockingSegregated_ge_mul_fullyMixed (k := 2) le_rfl

example :
    ∃ k : ℕ, 1 ≤ k ∧
      (fischerVockingGame k).toCostGame.IsTotallyMixedNash (fischerVockingFullyMixed k) ∧
      (fischerVockingGame k).toCostGame.IsMixedNash (fischerVockingSegregated k) ∧
      10 * (fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) <
        (fischerVockingGame k).expectedMakespan (fischerVockingSegregated k) :=
  exists_mixedNash_expectedMakespan_gt_mul_fullyMixed 10

end FourTaskAndFMNEWitnesses

end CslibFrontierTests.LoadBalancingGeneralNRTV
