/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots

/-!
# Cyclotomic cosets of exponents

Let `α` have finite multiplicative order `e` in a domain over a finite field `F` with `q`
elements. The conjugates of `α ^ s` are `α ^ (s * q ^ i)`, so they are indexed by the
*cyclotomic coset* `{s, s q, s q ^ 2, …}` of `s` modulo `e`, and the size `t` of that coset, the
least positive `t` with `s q ^ t ≡ s (mod e)`, is the degree of the minimal polynomial of `α ^ s`
[Roth2006, §7.5]. Exponents are natural numbers compared by `Nat.ModEq`, so no representatives
are chosen and no coset is built as a set.

## Main results

* `Cslib.isConjRoot_pow_iff_modEq`: `α ^ s` and `α ^ t` are conjugate iff
  `s * q ^ i ≡ t [MOD e]` for some `i` below the degree of `α ^ s`.
* `Cslib.natDegree_minpoly_pow_dvd_iff_modEq`: the degree of the minimal polynomial of `α ^ s`
  divides `i` iff `s * q ^ i ≡ s [MOD e]`.

## Differences from the source

Roth takes `e` coprime to `q` and `α` of order `e` in the splitting field of `X ^ e - 1`. Here
`α` is any element of finite order in a domain that is an `F`-algebra, and `e` is its order;
coprimality to `q` then holds and is not assumed. Roth states the coset size as a least positive
integer; the divisibility form implies it.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §7.5, p. 230, the discussion after
  Proposition 7.20.
-/

public section

namespace Cslib

variable {F E : Type*} [Field F] [Fintype F] [CommRing E] [IsDomain E] [Algebra F E]
  {α : E}

omit [IsDomain E] in
private theorem integral_pow_of_finOrder (F : Type*) [Field F] [Algebra F E]
    (hα : IsOfFinOrder α) (s : ℕ) : IsIntegral F (α ^ s) :=
  (IsIntegral.of_pow hα.orderOf_pos (by rw [pow_orderOf_eq_one]; exact isIntegral_one)).pow s

/-- **Conjugate powers have exponents in one cyclotomic coset** [Roth2006, §7.5]: for `α` of
finite order `e` over a finite field with `q` elements, `α ^ s` and `α ^ t` have the same minimal
polynomial iff `s * q ^ i ≡ t [MOD e]` for some `i` below the degree of `α ^ s`. -/
theorem isConjRoot_pow_iff_modEq (hα : IsOfFinOrder α) {s t : ℕ} :
    IsConjRoot F (α ^ s) (α ^ t) ↔
      ∃ i < (minpoly F (α ^ s)).natDegree, s * Fintype.card F ^ i ≡ t [MOD orderOf α] := by
  rw [isConjRoot_iff_exists_pow_card_pow (integral_pow_of_finOrder F hα s)]
  simp only [← pow_mul, hα.pow_eq_pow_iff_modEq]

/-- **The size of a cyclotomic coset is the degree of the minimal polynomial** [Roth2006, §7.5]:
`s * q ^ i ≡ s [MOD e]` exactly when the degree of the minimal polynomial of `α ^ s` divides
`i`. -/
theorem natDegree_minpoly_pow_dvd_iff_modEq (hα : IsOfFinOrder α) {s i : ℕ} :
    (minpoly F (α ^ s)).natDegree ∣ i ↔ s * Fintype.card F ^ i ≡ s [MOD orderOf α] := by
  have hi := integral_pow_of_finOrder F hα s
  rw [← pow_card_pow_eq_self_iff (minpoly.irreducible hi) (minpoly.aeval F (α ^ s)),
    ← pow_mul, hα.pow_eq_pow_iff_modEq]

end Cslib
