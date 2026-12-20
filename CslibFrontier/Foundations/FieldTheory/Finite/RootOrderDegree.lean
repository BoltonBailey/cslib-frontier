/-
Copyright (c) 2026 The Tau Ceti contributors, 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Orders of roots and degrees of irreducible polynomials

For an irreducible polynomial `p` over a field `F`, every root of `p` in an extension has the
multiplicative order of the class of `X` in `F[X] / (p)`, which Roth calls the exponent of `p`
[Roth2006, Proposition 7.14]. When `F` is finite with `q` elements and the root is nonzero, that
order `e` determines the degree: `deg p ∣ m ↔ e ∣ q ^ m - 1`, so `deg p` is the least positive
`m` with `e ∣ q ^ m - 1` [Roth2006, Propositions 7.15 and 7.16].

## Main results

* `Cslib.orderOf_eq_orderOf_root`: all roots share the order of `AdjoinRoot.root p`.
* `Cslib.natDegree_dvd_iff_orderOf_dvd`: `deg p ∣ m ↔ orderOf x ∣ q ^ m - 1` at a nonzero
  root `x`.

## Differences from the source

Roth excludes scalar multiples of `X`; `orderOf_eq_orderOf_root` includes them (both orders are
then `0`), and `natDegree_dvd_iff_orderOf_dvd` assumes the root is nonzero instead. Roth states
the degree as the least positive `m`; the divisibility form implies it, since `deg p` divides
every such `m` and is itself one. The target `F`-algebra need not be commutative. The order identity
requires a nontrivial ring, which follows from the nonzero root in the degree criterion.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §7.4, pp. 227–228: the exponent of
  a polynomial (p. 227) and Propositions 7.14–7.16 (p. 228).
* `orderOf_eq_orderOf_root` generalizes the statement from Tau Ceti’s
  [Basic.lean](https://github.com/TauCetiProject/TauCeti/blob/0e9d92a3853f25ee45d1b1d8c857c001e078f638/TauCeti/RingTheory/AdjoinRoot/Basic.lean),
  and `natDegree_dvd_iff_orderOf_dvd` adapted to an actual root from its
  [Order.lean](https://github.com/TauCetiProject/TauCeti/blob/0e9d92a3853f25ee45d1b1d8c857c001e078f638/TauCeti/FieldTheory/Finite/Irreducible/Order.lean).
  Both are by the Tau Ceti contributors and released under Apache 2.0. The proof of
  the first result here compares divisibility of `X ^ n - 1` at both roots, which
  avoids assuming that the target ring is commutative.
-/

public section

namespace Cslib

open Polynomial

variable {F E : Type*} [Field F] {p : F[X]}

/-- **Every root of an irreducible polynomial has the order of `X` modulo it**
[Roth2006, Proposition 7.14]. At the zero root both orders are zero. -/
theorem orderOf_eq_orderOf_root [Ring E] [Nontrivial E] [Algebra F E]
    (hp : Irreducible p) {x : E} (hx : aeval x p = 0) :
    orderOf x = orderOf (AdjoinRoot.root p) := by
  have := Fact.mk hp
  have hr : aeval (AdjoinRoot.root p) p = 0 := by simp
  refine orderOf_eq_orderOf_iff.mpr fun n => ?_
  have h := (hp.dvd_iff_aeval_eq_zero (q := X ^ n - 1) hx).trans
    (hp.dvd_iff_aeval_eq_zero hr).symm
  simpa only [aeval_sub, aeval_X_pow, aeval_one, sub_eq_zero] using h

/-- **The order of a root determines the degree** [Roth2006, Propositions 7.15 and 7.16]: for a
nonzero root `x` of an irreducible `p` over a finite field with `q` elements,
`deg p ∣ m ↔ orderOf x ∣ q ^ m - 1`. The nonzero root ensures the ring is nontrivial. -/
theorem natDegree_dvd_iff_orderOf_dvd [Fintype F] [Ring E] [Algebra F E]
    (hp : Irreducible p) {x : E} (hx : aeval x p = 0) (hx0 : x ≠ 0) {m : ℕ} :
    p.natDegree ∣ m ↔ orderOf x ∣ Fintype.card F ^ m - 1 := by
  have := Fact.mk hp
  have := nontrivial_of_ne x 0 hx0
  have hr : aeval (AdjoinRoot.root p) p = 0 := by simp
  have hr0 : AdjoinRoot.root p ≠ 0 := by
    have h := (hp.dvd_iff_aeval_eq_zero (q := X) hr).trans (hp.dvd_iff_aeval_eq_zero hx).symm
    simp only [aeval_X] at h
    exact mt h.mp hx0
  rw [orderOf_eq_orderOf_root hp hx, ← pow_card_pow_eq_self_iff hp hr, orderOf_dvd_iff_pow_eq_one,
    ← pow_sub_one_mul (pow_ne_zero m (Fintype.card_ne_zero (α := F))), mul_eq_right₀ hr0]

end Cslib
