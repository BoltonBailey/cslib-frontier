/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
import CslibFrontier.Foundations.FieldTheory.Finite.PolynomialExponent
import Mathlib.FieldTheory.Finite.Basic

/-!
# Splitting field degree from the exponent of a polynomial

The degree of the splitting field is the order of Frobenius. A power of Frobenius
acts trivially on the field exactly when it fixes each root.

## Main results

* `Cslib.isLeast_finrank_of_isSplittingField` computes the least extension degree needed
  for a finite-field polynomial to split when its exponent is coprime to the field size.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, §8.3, Proposition 8.6(ii), p. 248][Roth2006]
-/

public section

namespace Cslib

open Polynomial FiniteField

/-- Roth [Roth2006], Proposition 8.6(ii), p. 248. Write `q = |K|` and let `e` be the order
of `X` modulo `a`. If `e` is coprime to `q`, the splitting field of `a` over `K` has degree
the least positive `m` such that `e ∣ q ^ m - 1`, hence has `q ^ m` elements by
`Module.card_eq_pow_finrank`. Roth's hypothesis that `a` is coprime to `X` follows from
`e > 0`. Nonzero constants give `e = m = 1`. -/
theorem isLeast_finrank_of_isSplittingField {K : Type*} [Field K] [Fintype K]
    (L : Type*) [Field L] [Algebra K L] {a : K[X]} [IsSplittingField K L a]
    (hc : Nat.Coprime (orderOf (AdjoinRoot.root a)) (Fintype.card K)) :
    IsLeast {m : ℕ | 0 < m ∧ orderOf (AdjoinRoot.root a) ∣ Fintype.card K ^ m - 1}
      (Module.finrank K L) := by
  have := IsSplittingField.finiteDimensional L a
  have : Finite L := Module.finite_of_finite K
  refine ⟨⟨Module.finrank_pos, ?_⟩, ?_⟩
  · -- All roots are simple, so the polynomial divides `X ^ |L| - X`.
    let := Fintype.ofFinite L
    have ha : IsCoprime a X := orderOf_root_pos_iff.mp (Nat.pos_of_ne_zero fun hz =>
      (Fintype.one_lt_card (α := K)).ne' (by simpa [hz] using hc))
    have hs := separable_of_coprime_orderOf_root hc
    rw [← Module.card_eq_pow_finrank (V := L), ← dvd_X_pow_sub_one_iff_orderOf_root_dvd,
      ← ha.dvd_mul_right_iff, sub_mul, one_mul, ← pow_succ,
      Nat.sub_add_cancel Fintype.card_pos, ← map_dvd_map' (algebraMap K L)]
    apply (IsSplittingField.splits L a).dvd_of_roots_le_roots hs.map.ne_zero
    rw [Multiset.le_iff_subset (nodup_roots hs.map), Polynomial.map_sub, Polynomial.map_pow,
      map_X, roots_X_pow_card_sub_X]
    exact fun x _ => Finset.mem_univ x
  · -- Conversely, any such m fixes all the roots under the m-th power of Frobenius.
    rintro m ⟨hm, hd⟩
    apply Nat.le_of_dvd hm
    rw [← orderOf_frobeniusAlgHom K L, orderOf_dvd_iff_pow_eq_one]
    apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet L a)
    intro x hx
    have h := aeval_dvd x (dvd_X_pow_sub_one_iff_orderOf_root_dvd.mpr hd)
    rw [aeval_eq_zero_of_mem_rootSet hx, zero_dvd_iff, map_sub, map_pow, aeval_X,
      map_one, sub_eq_zero] at h
    rw [AlgHom.coe_pow, coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply]
    simpa only [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ Fintype.card_pos), one_mul]
      using congrArg (· * x) h

-- Splitting-field degrees in [Roth2006], Examples 8.11–8.13, pp. 255–256.
private theorem finrank_X_pow_sub_one_of_least {q n m : ℕ} [Fact q.Prime]
    (L : Type*) [Field L] [Algebra (ZMod q) L]
    [IsSplittingField (ZMod q) L (X ^ n - 1)]
    (hc : Nat.Coprime n q) (hm : 0 < m) (hd : n ∣ q ^ m - 1)
    (hs : ∀ i : Fin m, 0 < i.val → ¬ n ∣ q ^ i.val - 1) :
    Module.finrank (ZMod q) L = m := by
  have he := orderOf_root_X_pow_sub_one (ZMod q) n
  have h := isLeast_finrank_of_isSplittingField L (a := (X ^ n - 1 : (ZMod q)[X]))
    (by rwa [he, ZMod.card])
  rw [he, ZMod.card] at h
  exact h.unique ⟨⟨hm, hd⟩, fun i hi =>
    Nat.le_of_not_lt fun hlt => hs ⟨i, hlt⟩ hi.1 hi.2⟩

private example (L : Type*) [Field L] [Algebra (ZMod 2) L]
    [IsSplittingField (ZMod 2) L (X ^ 9 - 1)] : Module.finrank (ZMod 2) L = 6 := by
  apply finrank_X_pow_sub_one_of_least (n := 9) <;> decide

private example (L : Type*) [Field L] [Algebra (ZMod 2) L]
    [IsSplittingField (ZMod 2) L (X ^ 23 - 1)] : Module.finrank (ZMod 2) L = 11 := by
  apply finrank_X_pow_sub_one_of_least (n := 23) <;> decide

private example (L : Type*) [Field L] [Algebra (ZMod 3) L]
    [IsSplittingField (ZMod 3) L (X ^ 11 - 1)] : Module.finrank (ZMod 3) L = 5 := by
  apply finrank_X_pow_sub_one_of_least (n := 11) <;> decide

end Cslib
