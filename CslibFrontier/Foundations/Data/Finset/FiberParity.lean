/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Odd-multiplicity fiber cardinality and involution product collapse

Finite fiberwise parity helpers for maps `f : κ → ι`:

## Main results

* `Cslib.ForMathlib.Finset.odd_coordMult_card_le`: at most `Fintype.card κ` coordinates in `ι`
  occur with odd multiplicity under `f : κ → ι`.
* `Cslib.ForMathlib.Finset.prod_sign_comp_eq_prod_filter_odd`: a product `∏ t, g (f t)` of
  involutive values (`g i ^ 2 = 1`) collapses to the product over coordinates occurring with odd
  multiplicity.
-/

public section

namespace Cslib.ForMathlib.Finset

open scoped BigOperators

/-- The number of coordinates occurring an odd number of times in `f : κ → ι` is at most
`Fintype.card κ`. -/
theorem odd_coordMult_card_le {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] (f : κ → ι) :
    (Finset.univ.filter fun i : ι => Odd (Finset.univ.filter fun t => f t = i).card).card ≤
      Fintype.card κ := by
  calc (Finset.univ.filter fun i : ι => Odd (Finset.univ.filter fun t => f t = i).card).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card fun i hi => by
        obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).right
        obtain ⟨t, ht⟩ :=
          Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun t => f t = i).card)
        exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, (Finset.mem_filter.mp ht).right⟩
    _ ≤ (Finset.univ : Finset κ).card := Finset.card_image_le
    _ = Fintype.card κ := Finset.card_univ

/-- Fiberwise sign collapse: a product of involutive values (`g i ^ 2 = 1`) indexed by
`f : κ → ι` collapses to coordinates with odd multiplicity. -/
theorem prod_sign_comp_eq_prod_filter_odd {κ ι M : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [CommMonoid M] (f : κ → ι) (g : ι → M) (hg : ∀ i : ι, g i ^ 2 = 1) :
    (∏ t : κ, g (f t)) =
      ∏ i ∈ Finset.univ.filter fun i : ι => Odd (Finset.univ.filter fun t => f t = i).card,
        g i := by
  rw [← Finset.prod_fiberwise' (Finset.univ : Finset κ) f g, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_const]
  rcases Nat.even_or_odd (Finset.univ.filter fun t => f t = i).card with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr ⟨r, hr⟩), hr, ← two_mul, pow_mul, hg i, one_pow]
  · rw [ite_eq_left ⟨r, hr⟩, hr, pow_add, pow_mul, hg i, one_pow, one_mul, pow_one]

end Cslib.ForMathlib.Finset
