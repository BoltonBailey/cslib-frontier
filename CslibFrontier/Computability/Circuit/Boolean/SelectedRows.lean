/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.BigOperators
import CslibFrontier.Computability.Circuit.Boolean.BinaryFieldSimulation
import CslibFrontier.Computability.Circuit.SpanProgram.SelectedRows
import Mathlib.Algebra.Field.ZMod

/-!
# Boolean circuits for binary span predicates

Rows can share an input bit and the row and coordinate types can be any finite
types. The prescribed-entry kernel circuit decides span membership in the full
binary basis of `ZMod 2`. A single bit per field element suffices for the simulation.
-/

public section

namespace Cslib.Circuits.Boolean

variable {n : ℕ} {R D : Type*} [Fintype R]

/-- Reindexing rows and coordinates preserves the existence of a supported solution. -/
private theorem reindex_solution (A : R → D → ZMod 2) (v : D → ZMod 2)
    (on : R → Prop) {I J : Type*} [Fintype I] (e : I ≃ R) (u : J ≃ D) :
    (∃ w : I → ZMod 2, (∀ i, w i ≠ 0 → on (e i)) ∧
      ∑ i, w i • (A (e i) ∘ u) = v ∘ u) ↔
    ∃ w : R → ZMod 2, (∀ i, w i ≠ 0 → on i) ∧ ∑ i, w i • A i = v := by
  constructor
  · rintro ⟨w, enabled, sum⟩
    refine ⟨w ∘ e.symm, fun i => by simpa using enabled (e.symm i), ?_⟩
    rw [← Equiv.sum_comp e]
    funext j
    simpa [Finset.sum_apply] using congrFun sum (u.symm j)
  · rintro ⟨w, enabled, sum⟩
    refine ⟨w ∘ e, fun i => enabled (e i), ?_⟩
    rw [← Equiv.sum_comp e] at sum
    funext j
    simpa [Finset.sum_apply] using congrFun sum (u j)

/-- The input enables a collection of rows of a fixed binary matrix. Test whether
their span contains the fixed target using a cubic number of De Morgan gates. -/
theorem exists_boolean_selected_rows [Fintype D] (A : R → D → ZMod 2) (v : D → ZMod 2)
    (port : R → Fin n) :
    ∃ c : Circuit signature n 1, c.size ≤ 2500 * (Fintype.card R + Fintype.card D + 1) ^ 3 ∧
      ∀ x : BitString n, c.eval interpretation x 0 = true ↔
        ∃ w : R → ZMod 2, (∀ i, w i ≠ 0 → x (port i) = true) ∧ ∑ i, w i • A i = v := by
  let e := (Fintype.equivFin R).symm
  let u := (Fintype.equivFin D).symm
  obtain ⟨c, hc, eq⟩ := exists_full_selected_rows
    (fun i => A (e i) ∘ u) (v ∘ u) (port ∘ e)
  obtain ⟨d, hd, eval⟩ := exists_of_full_zmod_two c
  refine ⟨d, hd.trans ?_, fun x => ?_⟩
  · simpa only [← mul_assoc, show 25 * 100 = 2500 by rfl] using Nat.mul_le_mul_left 25 hc
  · rw [eval, decide_eq_true_eq, eq]
    simpa using reindex_solution A v (fun i => x (port i) = true) e u

end Cslib.Circuits.Boolean
