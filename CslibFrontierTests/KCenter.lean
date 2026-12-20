/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.Lean.KCenter.DominatingSet
import CslibFrontier.Algorithms.Lean.KCenter.Gonzalez
import CslibFrontier.Algorithms.Lean.KCenter.HochbaumShmoys
import CslibFrontier.Algorithms.Lean.KCenter.KSupplier

/-!
# Metric k-center and k-supplier: concrete sharpness and boundary witnesses

Kernel-checked executable and boundary witnesses exercising `gonzalez`, `hochbaumShmoys`,
`hochbaumShmoysSupplier`, `optRadius`, `supplierOptimum`, and the dominating-set / hitting-set
gap thresholds (`ρ < 2` and `ρ < 3`):

1. Tight factor `2` for Gonzalez and Hochbaum–Shmoys on line metrics (`Fin 3`, `Fin 6`).
2. Unbounded ratio without triangle inequality (`badDist`) and repeated centers under a
   pseudometric (`zeroDist`) or when `k > |V|`.
3. Tight `ρ < 2` dominating-set gap on `path3` and empty-graph `optRadius = 2`.
4. Tight factor `3` for `hochbaumShmoysSupplier` (`Fin 4`) and sharp `ρ < 3` hitting-set gap.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.KCenter

open Cslib.Algorithms.Lean.KCenter
open Cslib.ForMathlib.SimpleGraph (IsDominatingSet)

/-! ### 1. Line metric sharpness (Gonzalez and Hochbaum–Shmoys) -/

private def lineDist {n : ℕ} (i j : Fin n) : ℕ := max i.val j.val - min i.val j.val

-- On `Fin 3`, OPT = 1 (at `{1}`), while Gonzalez and Hochbaum–Shmoys both pick `{0}` (radius 2).
-- On `Fin 6` with `k = 2`, OPT = 1 (at `{1, 4}`), while Hochbaum–Shmoys picks `{0, 3}` (radius 2).
example :
    gonzalez (lineDist (n := 3)) (List.finRange 3) 1 = [0] ∧
    gonzalez (lineDist (n := 3)) (List.finRange 3) 2 = [0, 2] ∧
    gonzalez (lineDist (n := 3)) (List.finRange 3) 3 = [0, 2, 1] ∧
    radius (lineDist (n := 3)) (gonzalez lineDist (List.finRange 3) 1).toFinset = (2 : ℕ) ∧
    optRadius (lineDist (n := 3)) 1 = (1 : ℕ) ∧
    radius (lineDist (n := 3)) (gonzalez lineDist (List.finRange 3) 2).toFinset = (1 : ℕ) ∧
    (thresholdCenters (lineDist (n := 3)) (List.finRange 3) 0).card = 3 ∧
    hochbaumShmoys (lineDist (n := 3)) (List.finRange 3) 1 = {0} ∧
    radius (lineDist (n := 3)) (hochbaumShmoys lineDist (List.finRange 3) 1) = (2 : ℕ) ∧
    radius (lineDist (n := 6)) ({1, 4} : Finset (Fin 6)) = (1 : ℕ) ∧
    hochbaumShmoys (lineDist (n := 6)) (List.finRange 6) 2 = {0, 3} ∧
    radius (lineDist (n := 6)) (hochbaumShmoys lineDist (List.finRange 6) 2) = (2 : ℕ) := by
  decide

/-! ### 2. Triangle-inequality failure and repeated centers -/

private def badDist (i j : Fin 3) : ℕ :=
  if i = j then 0 else if i.val + j.val = 2 then 100 else 1

private def zeroDist (_ _ : Fin 2) : ℕ := 0

-- Without triangle inequality Gonzalez pays `100` vs `OPT = 1`; with zero off-diagonal distance or
-- `k > |V|`, Gonzalez repeats centers.
example :
    (¬ ∀ i j l : Fin 3, badDist i l ≤ badDist i j + badDist j l) ∧
    radius badDist (gonzalez badDist (List.finRange 3) 1).toFinset = (100 : ℕ) ∧
    optRadius badDist 1 = (1 : ℕ) ∧
    gonzalez zeroDist (List.finRange 2) 2 = [0, 0] ∧
    ¬ (gonzalez zeroDist (List.finRange 2) 2).Nodup := by
  decide

/-! ### 3. Dominating-set `ρ < 2` gap sharpness -/

private def path3 : SimpleGraph (Fin 3) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private instance : DecidableRel path3.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

example :
    IsDominatingSet path3 ({1} : Finset (Fin 3)) ∧
    ¬ IsDominatingSet path3 ({0} : Finset (Fin 3)) ∧
    radius (domDist (α := ℕ) path3)
      (gonzalez (domDist (α := ℕ) path3) (List.finRange 3) 1).toFinset = (2 : ℕ) ∧
    gonzalez (domDist (α := ℕ) path3) (List.finRange 3) 5 = [0, 2, 1, 0, 0] ∧
    ¬ ((∃ T : Finset (Fin 3), T.card ≤ 1 ∧ IsDominatingSet path3 T) ↔
        IsDominatingSet path3 ((gonzalez (domDist (α := ℕ) path3) (List.finRange 3) 1).toFinset :
          Finset (Fin 3))) := by
  decide

-- Sharpness of `ρ < 2`: Gonzalez achieves `ρ = 2` on `path3` yet does not dominate.
example : (∀ r : ℕ, optRadius (domDist (α := ℕ) path3) 1 ≤ (r : WithTop ℕ) →
      radius (domDist (α := ℕ) path3)
        (gonzalez (domDist (α := ℕ) path3) (List.finRange 3) 1).toFinset ≤
          ((2 * r : ℕ) : WithTop ℕ)) ∧
    ¬ IsDominatingSet path3
      ((gonzalez (domDist (α := ℕ) path3) (List.finRange 3) 1).toFinset : Set (Fin 3)) :=
  ⟨fun _ hr => radius_gonzalez_le_two_mul domDist_symm domDist_triangle List.mem_finRange hr,
    by decide⟩

-- Empty graph on two vertices has no dominating vertex and optimum `2`.
example : optRadius (domDist (α := ℕ) (⊥ : SimpleGraph (Fin 2))) 1 = (2 : ℕ) :=
  optRadius_domDist_eq_two Nat.one_pos (by decide)

/-! ### 4. Tight factor-3 `k`-supplier and sharp `ρ < 3` Hitting Set gap -/

private def supF : List (Fin 4) := [0, 2]
private def supC : List (Fin 4) := [1, 3]
private theorem supC_nonempty : supC.toFinset.Nonempty := ⟨1, by decide⟩

-- Facilities `{0, 2}`, clients `{1, 3}`: OPT = 1 (at `{2}`), `hochbaumShmoysSupplier` picks `{0}`
-- (radius 3).
example :
    supplierRadius (lineDist (n := 4)) supC.toFinset supC_nonempty {2} = (1 : ℕ) ∧
    supplierOptimum (lineDist (n := 4)) supF.toFinset supC.toFinset supC_nonempty 1 = (1 : ℕ) ∧
    hochbaumShmoysSupplier (lineDist (n := 4)) supF supC 1 = {0} ∧
    supplierRadius (lineDist (n := 4)) supC.toFinset supC_nonempty
      (hochbaumShmoysSupplier lineDist supF supC 1) = (3 : ℕ) := by
  decide

private def relYes (u w : Fin 2) : Prop := u = 0 ∨ (u = 1 ∧ w = 1)
private instance : DecidableRel relYes := fun u w =>
  inferInstanceAs (Decidable (u = 0 ∨ (u = 1 ∧ w = 1)))

private def relNo (u w : Fin 2) : Prop := u = w
private instance : DecidableRel relNo := fun u w => inferInstanceAs (Decidable (u = w))

private def yesF : List (Fin 2 ⊕ Fin 2) := [.inl 1, .inl 0]
private def yesC : List (Fin 2 ⊕ Fin 2) := [.inr 1, .inr 0]
private theorem yesF_toFinset : yesF.toFinset = hittingFacilities (Fin 2) (Fin 2) := by decide
private theorem yesC_toFinset : yesC.toFinset = hittingClients (Fin 2) (Fin 2) := by decide

-- Sharpness of `ρ < 3`: on YES instance, `hochbaumShmoysSupplier` is `3`-approx yet not a
-- hitting set; on NO instance, no 1-hitting set exists and `supplierOptimum = 3`.
example :
    supplierOptimum (hittingDist (α := ℕ) relYes)
      (hittingFacilities (Fin 2) (Fin 2)) (hittingClients (Fin 2) (Fin 2))
      hittingClients_nonempty 1 = (1 : ℕ) ∧
    hochbaumShmoysSupplier (hittingDist (α := ℕ) relYes) yesF yesC 1 = {.inl 1} ∧
    ¬ ∃ H : Finset (Fin 2), H.card ≤ 1 ∧ IsHittingSet relNo (H : Set (Fin 2)) := by
  decide

example : (∀ r : ℕ,
      supplierOptimum (hittingDist (α := ℕ) relYes) (hittingFacilities (Fin 2) (Fin 2))
        (hittingClients (Fin 2) (Fin 2)) hittingClients_nonempty 1 ≤ (r : WithTop ℕ) →
      supplierRadius (hittingDist (α := ℕ) relYes) (hittingClients (Fin 2) (Fin 2))
        hittingClients_nonempty
        (hochbaumShmoysSupplier (hittingDist (α := ℕ) relYes) yesF yesC 1) ≤
        ((3 * r : ℕ) : WithTop ℕ)) ∧
    ¬ IsHittingSet relYes
        {u | Sum.inl u ∈ hochbaumShmoysSupplier (hittingDist (α := ℕ) relYes) yesF yesC 1} := by
  refine ⟨fun r hr => ?_, by decide⟩
  have hC : yesC.toFinset.Nonempty := by rw [yesC_toFinset]; exact hittingClients_nonempty
  have hr' : supplierOptimum (hittingDist (α := ℕ) relYes) yesF.toFinset yesC.toFinset hC 1 ≤
      WithTop.some r := by
    simpa [yesF_toFinset, yesC_toFinset] using hr
  simpa [yesC_toFinset] using
    hochbaumShmoysSupplier_approx (α := ℕ) hittingDist_symm hittingDist_triangle hC hr'

example : supplierOptimum (hittingDist (α := ℕ) relNo)
    (hittingFacilities (Fin 2) (Fin 2)) (hittingClients (Fin 2) (Fin 2))
    hittingClients_nonempty 1 = (3 : ℕ) :=
  supplierOptimum_eq_three_of_not_exists_hittingSet Nat.one_pos (by decide)

end CslibFrontierTests.KCenter
