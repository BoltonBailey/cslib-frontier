/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Powerset

/-!
# Balanced index tables

Bob specifies a table by the set of letters mapped to one. The equality of
the two fiber sizes is expressed without division, including for empty alphabets.
-/

public section

namespace Cslib.Communication.Lifting

/-- A balanced Boolean table is specified by the half of the alphabet mapped to one. -/
abbrev BalancedTable (A : Type*) [Fintype A] := {Y : Finset A // Y.card * 2 = Fintype.card A}

/-- A balanced sixteen-letter lookup can realize every Boolean word. -/
theorem BalancedTable.exists_encoding {ι : Type*} (z : ι → Bool) :
    ∃ (a : ι → Fin 16) (b : ι → BalancedTable (Fin 16)),
      ∀ i, decide (a i ∈ (b i).val) = z i := by
  let t : BalancedTable (Fin 16) := ⟨{0,1,2,3,4,5,6,7}, by decide⟩
  refine ⟨fun i => if z i then 0 else 8, fun _ => t, fun i => ?_⟩
  change decide ((if z i then (0 : Fin 16) else 8) ∈ t.val) = z i
  cases z i <;> decide

end Cslib.Communication.Lifting
