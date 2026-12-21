/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.Defs
import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.DiophantineApprox

/-!
# Continued-fraction recovery of a period

The classical post-processing step of Shor's order-finding algorithm in the general case, where
the period `r` need not divide the size `q` of the Fourier register ([Shor][Shor1997], §5).

Measuring the Fourier register returns some `y` with `y / q` close to a fraction `c / r`. If
`|y / q - c / r| ≤ 1 / (2q)`, `r ^ 2 < q` and `c` is coprime to `r`, then `c / r` is a
continued-fraction convergent of `y / q`, so its denominator `r` is found among the convergent
denominators of `y / q` (`Cslib.Quantum.exists_convergent_eq_of_abs_sub_le`). Shor takes
`q` with `M ^ 2 ≤ q` for the modulus `M`; since the order `r` of a unit modulo `M ≥ 2` is less
than `M`, this gives `r ^ 2 < q`. The step is Legendre's criterion
(`Cslib.NumberTheory.ContinuedFractionsAndNegPell.legendre_convergent_of_lt_inv_two_sq_and_sharp`)
applied to `1 / (2q) < 1 / (2r²)`.

**Scope.** This is not Shor's algorithm. It assumes the closeness bound, which the quantum step
supplies with probability bounded below; that probability bound for `r ∤ q` is not proved here.
The exact case `r ∣ q`, where no approximation is needed, is
`Cslib.Quantum.HasExactPeriod.periodFindingOutcome_recover`. No running time is claimed for
computing the convergents.

## Main results

* `Cslib.Quantum.exists_convergent_eq_of_abs_sub_le`: a measured `y` within `1 / (2q)` of a
  reduced fraction `c / r` with `r ^ 2 < q` has `c / r` among the convergents of `y / q`.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §5
-/

public section

namespace Cslib.Quantum

open Cslib.NumberTheory.ContinuedFractionsAndNegPell

/-- **Continued-fraction recovery of a period** ([Shor][Shor1997], §5). If `y / q` is within
`1 / (2q)` of a reduced fraction `c / r` and `r ^ 2 < q`, then `c / r` is a convergent of `y / q`:
some convergent has numerator `c` and denominator `r`.

This is the classical post-processing step of Shor's algorithm, not the algorithm itself: the
closeness hypothesis is what the quantum measurement supplies with bounded-below probability, and
that bound is not proved here. -/
theorem exists_convergent_eq_of_abs_sub_le {q r c : ℕ} {y : ℤ} (hr : 0 < r)
    (hcop : Nat.Coprime c r) (hrq : r ^ 2 < q)
    (happrox : |(y : ℚ) / q - (c : ℚ) / r| ≤ (2 * (q : ℚ))⁻¹) :
    ∃ k ≤ (ratCF ((y : ℚ) / q)).2.length,
      cfConvNum (ratCF ((y : ℚ) / q)).1 (ratCF ((y : ℚ) / q)).2 k = c ∧
      cfConvDen (ratCF ((y : ℚ) / q)).1 (ratCF ((y : ℚ) / q)).2 k = r := by
  have hlt : (2 * (q : ℚ))⁻¹ < (2 * (r : ℚ) ^ 2)⁻¹ := by
    have : ((r ^ 2 : ℕ) : ℚ) < q := by exact_mod_cast hrq
    push_cast at this
    gcongr
  exact (legendre_convergent_of_lt_inv_two_sq_and_sharp).1
    ((y : ℚ) / q) (c : ℤ) r hr (by simpa using hcop) (by push_cast; exact happrox.trans_lt hlt)

/-- The measurement `y = 5` from a register of size `q = 16` approximates `1 / 3` within
`1 / 32`, and `1 / 3` is the convergent `[0; 3]` of `5 / 16 = [0; 3, 5]`. -/
private example : ∃ k ≤ (ratCF ((5 : ℤ) / (16 : ℕ) : ℚ)).2.length,
    cfConvNum (ratCF ((5 : ℤ) / (16 : ℕ) : ℚ)).1 (ratCF ((5 : ℤ) / (16 : ℕ) : ℚ)).2 k = (1 : ℕ) ∧
    cfConvDen (ratCF ((5 : ℤ) / (16 : ℕ) : ℚ)).1 (ratCF ((5 : ℤ) / (16 : ℕ) : ℚ)).2 k = 3 :=
  exists_convergent_eq_of_abs_sub_le (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_le]; constructor <;> norm_num)

end Cslib.Quantum
