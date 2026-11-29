/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Algorithms.Lean.KCenter.HochbaumShmoys
public import CslibFrontier.Algorithms.Lean.KCenter.KSupplier

/-!
# Worked Hochbaum–Shmoys k-center and k-supplier examples

These kernel-checked examples (using no `native_decide`) exercise:

1. **Hochbaum–Shmoys `2`-approximation for metric `k`-center**:
   - Three points `0, 1, 2` on a line with `k = 1`: `optRadius = 1`, `hochbaumShmoys` returns `{0}`
     with radius `2 = 2 * OPT`, attaining the factor `2`; threshold `r = 0` gives `3 > 1` centers
     and certifies `0 < optRadius`.
   - Six points `0, …, 5` on a line with `k = 2`: `optRadius = 1` (centers `{1, 4}`), while
     `hochbaumShmoys` returns `{0, 3}` with radius `2 = 2 * OPT`.
2. **Hochbaum–Shmoys `3`-approximation for metric `k`-supplier and tight factor-3 instance**:
   - Four points `0, 1, 2, 3` on a line with facilities `F = [0, 2]`, clients `C = [1, 3]`, and
     `k = 1`: optimal facility `{2}` achieves `supplierRadius = 1`, while `hochbaumShmoysSupplier`
     selects `{0}` with `supplierRadius = 3 = 3 * OPT`, proving the factor `3` is tight.
   - With `k = 2`, `hochbaumShmoysSupplier` stays within `F` and achieves radius `≤ 3 * OPT`.
3. **Tight `3 - ε` hardness gap for `k`-supplier via Hitting Set**:
   - **YES instance** (`R_yes` on `Fin 2 × Fin 2` where `0` hits both clients and `1` hits only
     client `1`): `supplierOptimum = 1`, `{inl 0}` is a `1`-hitting set with radius `1`, while
     `hochbaumShmoysSupplier` with facility order `[inl 1, inl 0]` and client order `[inr 1, inr 0]`
     returns `{inl 1}`, which is `3`-approximate (radius `3`) yet NOT a hitting set—witnessing
     that `ρ < 3` is necessary in `exists_isHittingSet_iff_of_supplierRadius_le_mul`.
   - **NO instance** (`R_no` diagonal matching on `Fin 2 × Fin 2` with `k = 1`): no single element
     hits both sets, so `supplierOptimum = 3`.
-/

public section

namespace CslibFrontierTests.KCenterHochbaumShmoys

open Cslib.Algorithms.Lean.KCenter

/-! ### 1. Hochbaum–Shmoys 2-approximation for metric k-center -/

/-- Line metric `|i - j|` on `Fin n`. -/
def lineDist {n : ℕ} (i j : Fin n) : ℕ := max i.val j.val - min i.val j.val

theorem lineDist_symm {n : ℕ} (i j : Fin n) : lineDist i j = lineDist j i := by
  unfold lineDist
  rw [max_comm, min_comm]

theorem lineDist_triangle {n : ℕ} (i j l : Fin n) :
    lineDist i l ≤ lineDist i j + lineDist j l := by
  unfold lineDist
  omega

/-- On `Fin 3`, threshold `r = 0` yields `3` centers (`{0, 1, 2}`), certifying `0 < optRadius` for
`k = 1`. -/
example : (thresholdCenters (lineDist (n := 3)) (List.finRange 3) 0).card = 3 := by decide

example : ((0 : ℕ) : WithTop ℕ) < optRadius (lineDist (n := 3)) 1 :=
  lt_optRadius_of_lt_card_thresholdCenters lineDist_symm lineDist_triangle (P := List.finRange 3)
    (by decide)

/-- At threshold `r = 1`, `thresholdCenters` picks `{0}` with radius `2 = 2 * 1`, and is both
independent and dominating in `thresholdGraph lineDist 2`. -/
example : thresholdCenters (lineDist (n := 3)) (List.finRange 3) 1 = {0} := by decide

example : (thresholdGraph (lineDist (n := 3)) 2).IsIndepSet
    (thresholdCenters (lineDist (n := 3)) (List.finRange 3) 1 : Set (Fin 3)) :=
  isIndepSet_thresholdCenters lineDist_symm (List.finRange 3) 1

example : (thresholdGraph (lineDist (n := 3)) 2).IsDominatingSet
    (thresholdCenters (lineDist (n := 3)) (List.finRange 3) 1 : Set (Fin 3)) :=
  isDominatingSet_thresholdCenters lineDist_symm List.mem_finRange 1

example : radius (lineDist (n := 3)) (thresholdCenters lineDist (List.finRange 3) 1) ≤
    ((2 * 1 : ℕ) : WithTop ℕ) :=
  radius_thresholdCenters_le List.mem_finRange (by decide)

/-- On `Fin 3` with `k = 1`, `optRadius = 1` (at `{1}`) while `hochbaumShmoys` returns `{0}` with
radius `2 = 2 * OPT`. -/
example : hochbaumShmoys (lineDist (n := 3)) (List.finRange 3) 1 = {0} := by decide

example : optRadius (lineDist (n := 3)) 1 = (1 : ℕ) := by decide

example : radius (lineDist (n := 3)) (hochbaumShmoys lineDist (List.finRange 3) 1) = (2 : ℕ) := by
  decide

example : radius (lineDist (n := 3)) (hochbaumShmoys lineDist (List.finRange 3) 1) ≤
    ((2 * 1 : ℕ) : WithTop ℕ) :=
  hochbaumShmoys_approx lineDist_symm lineDist_triangle List.mem_finRange
    (optRadius_le_radius (S := {1}) (by decide) |>.trans (by decide))

/-- On `Fin 6` with `k = 2`, `{1, 4}` achieves radius `1`, while `hochbaumShmoys` returns `{0, 3}`
with cardinality `2` and radius `2 = 2 * 1`. -/
example : radius (lineDist (n := 6)) ({1, 4} : Finset (Fin 6)) = (1 : ℕ) := by decide

example : hochbaumShmoys (lineDist (n := 6)) (List.finRange 6) 2 = {0, 3} := by decide

example : radius (lineDist (n := 6)) (hochbaumShmoys lineDist (List.finRange 6) 2) = (2 : ℕ) := by
  decide

example : (hochbaumShmoys (lineDist (n := 6)) (List.finRange 6) 2).card ≤ 2 :=
  card_hochbaumShmoys_le _ _ _

/-! ### 2. Hochbaum–Shmoys 3-approximation for metric k-supplier (tight factor-3 witness) -/

/-- Four points `0, 1, 2, 3` on a line: facilities at `0, 2` and clients at `1, 3`. -/
private def supF : List (Fin 4) := [0, 2]

private def supC : List (Fin 4) := [1, 3]

private theorem supC_nonempty : supC.toFinset.Nonempty := ⟨1, by decide⟩

/-- The single facility `{2}` covers both clients `1` and `3` within distance `1`. -/
example : supplierRadius (lineDist (n := 4)) supC.toFinset supC_nonempty {2} = (1 : ℕ) := by
  decide

/-- The optimal `1`-supplier radius is `1`. -/
example : supplierOptimum (lineDist (n := 4)) supF.toFinset supC.toFinset supC_nonempty 1 =
    (1 : ℕ) := by
  decide

/-- `hochbaumShmoysSupplier` packs client `1` (covering `3` within `2 * 1`) and picks facility `0`,
achieving radius `3 = 3 * OPT`: the factor `3` is tight. -/
example : hochbaumShmoysSupplier (lineDist (n := 4)) supF supC 1 = {0} := by decide

example : supplierRadius (lineDist (n := 4)) supC.toFinset supC_nonempty
    (hochbaumShmoysSupplier lineDist supF supC 1) = (3 : ℕ) := by
  decide

example : hochbaumShmoysSupplier (lineDist (n := 4)) supF supC 1 ⊆ supF.toFinset ∧
    (hochbaumShmoysSupplier (lineDist (n := 4)) supF supC 1).card ≤ 1 ∧
    supplierRadius (lineDist (n := 4)) supC.toFinset supC_nonempty
      (hochbaumShmoysSupplier lineDist supF supC 1) ≤ ((3 * 1 : ℕ) : WithTop ℕ) :=
  ⟨hochbaumShmoysSupplier_subset _ _ _ _,
   card_hochbaumShmoysSupplier_le _ _ _ _,
   hochbaumShmoysSupplier_approx lineDist_symm lineDist_triangle supC_nonempty (by decide)⟩

/-- With `k = 2`, `hochbaumShmoysSupplier` still stays within `F` and satisfies the
`3`-approximation guarantee. -/
example : hochbaumShmoysSupplier (lineDist (n := 4)) supF supC 2 ⊆ supF.toFinset ∧
    (hochbaumShmoysSupplier (lineDist (n := 4)) supF supC 2).card ≤ 2 ∧
    supplierRadius (lineDist (n := 4)) supC.toFinset supC_nonempty
      (hochbaumShmoysSupplier lineDist supF supC 2) ≤ ((3 * 1 : ℕ) : WithTop ℕ) :=
  ⟨hochbaumShmoysSupplier_subset _ _ _ _,
   card_hochbaumShmoysSupplier_le _ _ _ _,
   hochbaumShmoysSupplier_approx lineDist_symm lineDist_triangle supC_nonempty (by decide)⟩

/-! ### 3. Tight `3 - ε` hardness gap via Hitting Set -/

/-- YES instance on `Fin 2 × Fin 2`: element `0` hits both sets `0` and `1`; element `1` hits
only set `1`. -/
private def relYes (u w : Fin 2) : Prop := u = 0 ∨ (u = 1 ∧ w = 1)

private instance : DecidableRel relYes := fun u w =>
  inferInstanceAs (Decidable (u = 0 ∨ (u = 1 ∧ w = 1)))

/-- NO instance on `Fin 2 × Fin 2`: element `u` hits only set `w = u`, so no `1`-hitting set
exists. -/
private def relNo (u w : Fin 2) : Prop := u = w

private instance : DecidableRel relNo := fun u w =>
  inferInstanceAs (Decidable (u = w))

example : IsHittingSet relYes ({0} : Finset (Fin 2)) := by decide

example : ¬ IsHittingSet relYes ({1} : Finset (Fin 2)) := by decide

/-- On the YES instance, the optimal `1`-supplier radius of `hittingDist relYes` is `1`. -/
example : supplierOptimum (hittingDist (α := ℕ) relYes)
    (hittingFacilities (Fin 2) (Fin 2)) (hittingClients (Fin 2) (Fin 2))
    hittingClients_nonempty 1 = (1 : ℕ) := by
  decide

/-- The gap theorem applies with `ρ = 2 < 3` to the optimal facility `{inl 0}`, confirming it is a
hitting set. -/
example : IsHittingSet relYes {u | Sum.inl u ∈ ({Sum.inl 0} : Finset (Fin 2 ⊕ Fin 2))} := by
  refine isHittingSet_of_supplierRadius_le_mul (α := ℕ) (k := 1) (ρ := 2) (by decide) (by decide)
    ?_ ⟨{0}, by decide, by decide⟩
  intro r hr
  have h1 : supplierRadius (hittingDist (α := ℕ) relYes) (hittingClients (Fin 2) (Fin 2))
      hittingClients_nonempty ({Sum.inl 0} : Finset (Fin 2 ⊕ Fin 2)) = (1 : ℕ) := by decide
  have hopt : supplierOptimum (hittingDist (α := ℕ) relYes) (hittingFacilities (Fin 2) (Fin 2))
      (hittingClients (Fin 2) (Fin 2)) hittingClients_nonempty 1 = (1 : ℕ) := by decide
  rw [h1]
  rw [hopt] at hr
  have h1r : (1 : ℕ) ≤ r := WithTop.coe_le_coe.1 hr
  exact WithTop.coe_le_coe.2 (by omega)

/-- With facility order `[inl 1, inl 0]` and client order `[inr 1, inr 0]`, `hochbaumShmoysSupplier`
on `hittingDist relYes` selects `{inl 1}`, which is `3`-approximate (radius `3` against `OPT = 1`)
yet is NOT a hitting set: the hypothesis `ρ < 3` in the gap theorem is sharp. -/
private def yesF : List (Fin 2 ⊕ Fin 2) := [.inl 1, .inl 0]

private def yesC : List (Fin 2 ⊕ Fin 2) := [.inr 1, .inr 0]

private theorem yesF_toFinset : yesF.toFinset = hittingFacilities (Fin 2) (Fin 2) := by decide

private theorem yesC_toFinset : yesC.toFinset = hittingClients (Fin 2) (Fin 2) := by decide

example : hochbaumShmoysSupplier (hittingDist (α := ℕ) relYes) yesF yesC 1 = {.inl 1} := by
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
  have hres := hochbaumShmoysSupplier_approx (α := ℕ) hittingDist_symm hittingDist_triangle hC hr'
  simpa [yesC_toFinset] using hres

/-- On the NO instance (`relNo` on `Fin 2 × Fin 2` with `k = 1`), no `1`-hitting set exists, so
the optimal `1`-supplier radius of `hittingDist relNo` is exactly `3`. -/
example : ¬ ∃ H : Finset (Fin 2), H.card ≤ 1 ∧ IsHittingSet relNo (H : Set (Fin 2)) := by decide

example : supplierOptimum (hittingDist (α := ℕ) relNo)
    (hittingFacilities (Fin 2) (Fin 2)) (hittingClients (Fin 2) (Fin 2))
    hittingClients_nonempty 1 = (3 : ℕ) :=
  supplierOptimum_eq_three_of_not_exists_hittingSet Nat.one_pos (by decide)

end CslibFrontierTests.KCenterHochbaumShmoys
