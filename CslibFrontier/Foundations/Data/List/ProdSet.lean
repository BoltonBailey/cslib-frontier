/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Algebra/BigOperators/Group/List/Basic.lean)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group

/-!
# Prefix products after list replacement

## Main results

* `Cslib.ForMathlib.List.prod_take_set_of_lt`: replacing an element inside a prefix left-multiplies
  its product by a correction expressed using the two original prefixes around that element. The
  result holds in an arbitrary group, with multiplication in its original order, including prefixes
  longer than the list.
-/

public section

namespace Cslib.ForMathlib.List

variable {G : Type*} [Group G]

/-- Replacing an element inside a prefix corrects its product using the two prefixes around
that element. The prefix length may exceed the list length. No commutativity hypothesis is
needed. -/
theorem prod_take_set_of_lt (s : List G) (p m : ℕ) (value : G)
    (hp : p < m) (hs : p < s.length) :
    ((s.set p value).take m).prod =
      (s.take p).prod * value * (s.take (p + 1)).prod⁻¹ * (s.take m).prod := by
  have hpm : p < (s.take m).length := by
    simpa only [List.length_take, lt_min_iff] using And.intro hp hs
  simp only [List.take_set, List.prod_set, hpm, ↓reduceIte, List.take_take,
    Nat.min_eq_left hp.le]
  have hsplit :
      (s.take (p + 1)).prod * ((s.take m).drop (p + 1)).prod = (s.take m).prod := by
    simpa only [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hp)] using
      List.prod_take_mul_prod_drop (s.take m) (p + 1)
  rw [← hsplit]
  group

end Cslib.ForMathlib.List
