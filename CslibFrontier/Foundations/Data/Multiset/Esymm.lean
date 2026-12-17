/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Multiset.esymm` cons recurrence)

public import CslibFrontier.Init
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Elementary Symmetric Polynomials on Multisets

Recurrence identities for `Multiset.esymm`.

## Main results

* `Cslib.ForMathlib.Multiset.esymm_cons_succ`: cons recurrence
  `(a ::ₘ s).esymm (j + 1) = s.esymm (j + 1) + a * s.esymm j`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.ForMathlib.Multiset

/-- Cons recurrence for elementary symmetric functions of a multiset:
`(a ::ₘ s).esymm (j + 1) = s.esymm (j + 1) + a * s.esymm j`. -/
theorem esymm_cons_succ {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (j : ℕ) :
    (a ::ₘ s).esymm (j + 1) = s.esymm (j + 1) + a * s.esymm j := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

end Cslib.ForMathlib.Multiset
