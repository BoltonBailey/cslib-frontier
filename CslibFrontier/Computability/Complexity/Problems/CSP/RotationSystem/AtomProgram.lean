/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import Mathlib.Data.List.GetD

/-!
# Atom/probe rotation certificate

The literal list has four darts per argument. Even darts exchange opposite occurrences;
odd darts advance within their own center. The probe arguments retain their reversed scope.
The occurrence initializer obtains the argument count from the length of the scope list.
-/

public section

namespace Cslib.Complexity.CSP.OrderedBoundary

/-- The successor index of dart `d` in the arity-`n` atom/probe table, for `d < 4 * n`. -/
@[expose] def atomBoundaryEntry (n d : ℕ) : ℕ :=
  let e := d / 2
  if d % 2 = 0 then 2 * (2 * n - 1 - e) else
    let base := if e < n then 0 else n
    let k := e - base
    2 * (base + (if k + 1 = n then 0 else k + 1)) + 1

/-- The ordered atom/probe table, with four darts per argument and no entries at arity zero. -/
@[expose] def atomBoundaryCertificate (n : ℕ) : Graph.RotationCertificate :=
  ⟨(List.range (4 * n)).map (atomBoundaryEntry n)⟩

/-- Exactly four darts are emitted per actual argument position. -/
theorem length_atomBoundaryCertificate (n : ℕ) :
    (atomBoundaryCertificate n).successor.length = 4 * n := by
  simp only [atomBoundaryCertificate, List.length_map, List.length_range]

/-- The complete raw lookup, including zero arity and every outside-window index. -/
theorem getD_atomBoundaryCertificate (n d : ℕ) :
    (atomBoundaryCertificate n).successor.getD d 0 =
      if d < 4 * n then atomBoundaryEntry n d else 0 := by
  by_cases h : d < 4 * n
  · rw [List.getD_eq_getElem _ _ (by simpa only [length_atomBoundaryCertificate] using h)]
    simp only [atomBoundaryCertificate, List.getElem_map, List.getElem_range, ite_eq_left h]
  · rw [List.getD_eq_default _ _ (by
      simpa only [length_atomBoundaryCertificate] using Nat.le_of_not_gt h)]
    exact (ite_eq_right h).symm

/-- Every emitted entry names a dart. At zero arity the list is empty. -/
theorem entries_atomBoundaryCertificate_lt (n : ℕ) :
    ∀ v ∈ (atomBoundaryCertificate n).successor, v < 4 * n := by
  intro v hv
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
  have hd' := List.mem_range.mp hd
  have he : d / 2 < 2 * n := by omega
  dsimp only [atomBoundaryEntry]
  split
  · omega
  · split <;> split <;> omega

end Cslib.Complexity.CSP.OrderedBoundary
