/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Kolmogorov.SymmetryOfInformation
import CslibFrontier.Foundations.Computability.DistinctValues

/-!
Boundary checks for `Nat.distinctValues` / `Cslib.ForMathlib.Nat.nthDistinctValue` and separation
of conditional
from unconditional Kolmogorov complexity (`C(x | x) < C(x)`).
-/

namespace CslibFrontierTests.KolmogorovSymmetryOfInformation

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Nat.Partrec
open Cslib.ForMathlib.Nat (exists_eq_some_of_mem_nthDistinctValue
  lt_ncard_of_mem_nthDistinctValue mem_nthDistinctValue_iff nthDistinctValue)

example : Nat.distinctValues (fun n => some (n % 3)) 7 = [0, 1, 2] := by decide

example :
    Nat.distinctValues (fun n => if n % 2 = 0 then some (5 - n / 2) else none) 8 =
      [5, 4, 3, 2] := by
  decide

example : Nat.distinctValues (fun n => some (2 - n % 3)) 5 = [2, 1, 0] := by decide

example : 2 ∈ nthDistinctValue (fun n => some (n % 3)) 2 :=
  mem_nthDistinctValue_iff.mpr ⟨3, by decide⟩

-- A sequence that never reports a value has no distinct values.
example (i b : ℕ) : b ∉ nthDistinctValue (fun _ => (none : Option ℕ)) i := fun h => by
  obtain ⟨n, hn⟩ := exists_eq_some_of_mem_nthDistinctValue h
  cases hn

-- With a range of three values there is no fourth distinct value.
example (b : ℕ) : b ∉ nthDistinctValue (fun n => some (n % 3)) 3 := fun h => by
  have hrange : {b | ∃ n, some (n % 3) = some b} = ({0, 1, 2} : Set ℕ) := by
    ext b
    simp only [Option.some.injEq, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      omega
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hlt := lt_ncard_of_mem_nthDistinctValue (hrange ▸ Set.toFinite _) h
  rw [hrange, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)] at hlt
  omega

-- The condition matters: `C(x | x)` is bounded, `C(x)` is not.
example : ∃ x : ℕ, (condUniversal x).complexity x < universal.complexity x := by
  obtain ⟨c, hc⟩ := exists_complexity_condUniversal_self_le
  obtain ⟨x, hx⟩ := exists_le_complexity_universal (c + 1)
  exact ⟨x, by have := hc x; omega⟩

end CslibFrontierTests.KolmogorovSymmetryOfInformation
