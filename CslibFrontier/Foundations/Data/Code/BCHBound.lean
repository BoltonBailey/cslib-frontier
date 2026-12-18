/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
public import CslibFrontier.Foundations.Data.Code.Basic
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.RoosBCHBounds

/-!
# The BCH bound in minimum-distance form

Let `g` be a polynomial over a field `F` and let `α` have multiplicative order `n` in a field
receiving `F`. If `α ^ b, α ^ (b + c), …, α ^ (b + (δ - 2) c)` are roots of `g`, with `c` coprime to
`n`, then the code `cyclicCodeOfGen n g` of multiples of `g` has minimum distance at least `δ`
(`Cslib.Code.BerlekampMasseyBCHForney.le_minDist_cyclicCodeOfGen`). This is the BCH bound of
[Roth, *Introduction to Coding Theory*, Proposition 8.7, p. 253][Roth2006], stated with the
library's minimum distance `Cslib.Code.minDist` and proved from the minimum-weight form
`BerlekampMasseyBCHForney.bch_cyclic_minWeight_bound`. It generalizes Roth's statement: the step
`c` may be any number coprime to `n` (Roth's statement is `c = 1`), Roth's `D ≥ 2` is not needed,
`F` is any field rather than a finite one, `α` may lie in any field receiving `F` rather than the
splitting field of `X ^ n - 1`, and `g` need not divide `X ^ n - 1`, in which case the code is a
polynomial code rather than a cyclic one. Roth's integer `b` is a natural number here, which loses
nothing since `α ^ n = 1`. Roth's `gcd(n, q) = 1` is not assumed: for `n > 0` it follows from
`orderOf α = n`. Codes with at most one word (for `n = 0`, or when `g` has no nonzero multiple of
degree below `n`, as for `g = 0` or `deg g ≥ n`) are admitted, with minimum distance `⊤`; Roth's
`[n, k, d]` code presupposes at least two words.

## Main results

* `Cslib.Code.BerlekampMasseyBCHForney.le_minDist_cyclicCodeOfGen`: the BCH bound.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

namespace Cslib.Code.BerlekampMasseyBCHForney

open Polynomial

/-- **The BCH bound** [Roth, *Introduction to Coding Theory*, Proposition 8.7][Roth2006]: if `α`
has order `n` and `g` vanishes at the progression `α ^ (b + i * c)`, `i < δ - 1`, with step
coprime to `n`, then the code of multiples of `g` of length `n` has minimum distance at least `δ`.
The module documentation lists the differences from Roth's statement. -/
theorem le_minDist_cyclicCodeOfGen {F E : Type*} [Field F] [DecidableEq F] [Field E]
    (ι : F →+* E) {n : ℕ} {α : E} (hα : orderOf α = n) (g : F[X]) (b c δ : ℕ)
    (hcop : Nat.Coprime c n) (hroots : ∀ i < δ - 1, eval₂ ι (α ^ (b + i * c)) g = 0) :
    (δ : ℕ∞) ≤ minDist (cyclicCodeOfGen n g : Set (Fin n → F)) := by
  rw [le_minDist_iff_hammingNorm]
  intro x hx hx0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Subsingleton.elim x 0) hx0
  rw [Nat.cast_le]
  rcases le_or_gt δ 1 with hδ | hδ
  · exact hδ.trans (hammingNorm_pos_iff.mpr hx0)
  · exact bch_cyclic_minWeight_bound ι hn ((IsPrimitiveRootOfOrder.iff_orderOf_eq hn).mpr hα)
      g b c δ hδ hcop hroots hx hx0

end Cslib.Code.BerlekampMasseyBCHForney
