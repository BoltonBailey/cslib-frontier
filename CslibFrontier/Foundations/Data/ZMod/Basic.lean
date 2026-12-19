/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/ZMod/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.Totient
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Properties of `ZMod` residues

Elementary properties of finite residues `ZMod m` for `[NeZero m]`: valuation preservation
under `ZMod.finEquiv`, residue subtraction on values without truncated subtraction below zero,
equivalence of list range sums with residue sums, and recovery of a unit from its residue
(`ZMod.unitOfCoprime_val`).

The centered representative `ZMod.valMinAbs` minimizes absolute value among the integer
representatives of a residue. This module records the comparison with an arbitrary chosen
integer representative.

In `ZMod (N ^ 2)` the residue `N` squares to zero. So `1 + N` behaves like `1 + ε` with
`ε ^ 2 = 0`: `(1 + N) ^ a = 1 + a * N`, and `1 + N` has order exactly `N` for positive `N`. An
`N`-th power modulo `N ^ 2` depends only on its base modulo `N`, and the units satisfy Euler's
theorem with exponent `φ(N ^ 2) = N * φ(N)`. These facts underlie Paillier encryption
([KatzLindell2020], Claim 15.8 and the proof of Claim 15.9).

Provides `ZMod.liftPoly R` (univariate `(ZMod m)[X] → R[X]`) and `ZMod.liftMvPoly R` (multivariate
`MvPolynomial σ (ZMod m) → MvPolynomial σ R`), lifting each coefficient `c : ZMod m` to
`(c.val : R)`, together with coefficient, degree, reduction, and evaluation compatibility lemmas.

When `p` is a prime with `p % 4 = 3`, `-1` is a quadratic non-residue modulo `p`. Consequently:

* `u ^ 2 + v ^ 2 = 0` in `ZMod p` has only the trivial solution `u = 0 ∧ v = 0`;
* the circle `{(u, v) : ZMod p × ZMod p | u ^ 2 + v ^ 2 = 0}` has cardinality `1`;
* every nonzero circle `{(u, v) : ZMod p × ZMod p | u ^ 2 + v ^ 2 = c}` (`c ≠ 0`) has exact
  cardinality `p + 1`, proved via Gaussian-integer rotation from Mathlib's `ZMod.sq_add_sq`.

## Main results

* `ZMod.val_finEquiv`: valuation preservation under `ZMod.finEquiv`.
* `ZMod.finEquiv_eq_natCast`: `ZMod.finEquiv m i = (i.val : ZMod m)`.
* `ZMod.val_finEquiv_symm`: valuation preservation under `(ZMod.finEquiv m).symm`.
* `ZMod.val_sub_eq_mod`: residue subtraction on values.
* `ZMod.toNat_emod_eq_val`: nonnegative integer remainder `(z % (m : ℤ)).toNat` equals
  `(z : ZMod m).val`.
* `ZMod.sum_range_eq_sum_zmod`: a sum over `List.range m` is a sum over `ZMod m`.
* `ZMod.abs_valMinAbs_intCast_le`, `Cslib.ForMathlib.ZMod.abs_valMinAbs_sub_le`,
  `Cslib.ForMathlib.ZMod.abs_valMinAbs_sum_le`:
  the centered representative of an integer modulo `q` has no greater magnitude than that integer,
  and satisfies difference and finite-sum triangle inequalities.
* `Cslib.ForMathlib.ZMod.natCast_mul_self_eq_zero`: `N * N = 0` in `ZMod (N ^ 2)`.
* `ZMod.one_add_natCast_pow`, `ZMod.one_add_natCast_pow_self`, `ZMod.orderOf_one_add_natCast`:
  `(1 + N) ^ a = 1 + a * N`, so `(1 + N) ^ N = 1`, and `1 + N` has order `N` when `0 < N`.
* `ZMod.val_one_add_natCast_mul`: the least representative of `1 + k * N` is `1 + (k % N) * N`.
* `ZMod.add_natCast_mul_pow_self`, `ZMod.natCast_pow_self_mod`: an `N`-th power modulo `N ^ 2`
  only depends on the base modulo `N`.
* `ZMod.natCast_pow_mul_totient`: `r ^ (N * φ(N)) = 1` modulo `N ^ 2` for `r` coprime to `N`.
* `ZMod.sq_add_sq_eq_zero_iff`: for prime `p ≡ 3 (mod 4)`, `u ^ 2 + v ^ 2 = 0 ↔ u = 0 ∧ v = 0`.
* `ZMod.card_sq_add_sq_eq_zero`: for prime `p ≡ 3 (mod 4)`, the zero circle in `(ZMod p)²` has
  cardinality `1`.
* `ZMod.card_sq_add_sq_eq_of_ne_zero`: for prime `p ≡ 3 (mod 4)` and `c ≠ 0`, the circle
  `u ^ 2 + v ^ 2 = c` in `(ZMod p)²` has cardinality `p + 1`.

## References

The result is derived from Mathlib's minimality and range API for `ZMod.valMinAbs`.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15,
  Claims 15.8 and 15.9.
-/

assert_not_exists Real

public section

namespace ZMod

variable {m : ℕ} [NeZero m]

/-- Valuation is preserved under the ring equivalence `ZMod.finEquiv`. -/
lemma val_finEquiv (i : Fin m) : (ZMod.finEquiv m i).val = i.val := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

/-- The equivalence from `Fin m` sends an index to its natural-number cast. -/
lemma finEquiv_eq_natCast (i : Fin m) : ZMod.finEquiv m i = (i.val : ZMod m) := by
  rw [← val_finEquiv i, natCast_zmod_val]

/-- `(ZMod.finEquiv m).symm` preserves the underlying natural-number value. -/
lemma val_finEquiv_symm (z : ZMod m) :
    ((ZMod.finEquiv m).symm z).val = z.val := by
  rw [← val_finEquiv, RingEquiv.apply_symm_apply]

/-- A sum over `List.range m` is a sum over the residues modulo `m`. -/
lemma sum_range_eq_sum_zmod {A : Type*} [AddCommMonoid A] (m : ℕ) [NeZero m] (f : ℕ → A) :
    ((List.range m).map f).sum = ∑ z : ZMod m, f z.val := by
  rw [List.sum_map_range]
  exact Fintype.sum_equiv (ZMod.finEquiv m).toEquiv _ _ fun i => by
    change f i.val = f (ZMod.finEquiv m i).val
    rw [val_finEquiv]

/-- Residue subtraction on values, without truncated subtraction below zero. -/
lemma val_sub_eq_mod (u v : ZMod m) :
    (u - v).val = (u.val + m - v.val) % m := by
  have hv := v.val_lt
  rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_zero]

/-- The nonnegative integer remainder `(z % (m : ℤ)).toNat` equals the canonical residue
`(z : ZMod m).val`. -/
lemma toNat_emod_eq_val (z : ℤ) :
    (z % (m : ℤ)).toNat = (z : ZMod m).val := by
  rw [← ZMod.val_intCast, Int.toNat_natCast]

/-- `ZMod.unitOfCoprime` recovers a unit from its canonical residue: the rewriting form of
`ZMod.unitsEquivCoprime.left_inv`. -/
lemma unitOfCoprime_val (u : (ZMod m)ˣ) :
    unitOfCoprime (u : ZMod m).val (val_coe_unit_coprime u) = u :=
  unitsEquivCoprime.left_inv u

end ZMod

namespace ZMod

/-- The centered representative of an integer modulo `q` has no greater magnitude than the
chosen integer representative. -/
theorem abs_valMinAbs_intCast_le {q : ℕ} [NeZero q] (z : ℤ) :
    |((z : ZMod q).valMinAbs)| ≤ |z| := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  norm_cast
  exact natAbs_min_of_le_div_two q ((z : ZMod q).valMinAbs) z
    (by rw [coe_valMinAbs]) (natAbs_valMinAbs_le (z : ZMod q))

end ZMod

namespace Cslib.ForMathlib.ZMod

/-- Difference triangle inequality for centered `ℓ_∞` representatives in `ZMod q`. -/
theorem abs_valMinAbs_sub_le {q : ℕ} (a b : ZMod q) :
    |(a - b).valMinAbs| ≤ |a.valMinAbs| + |b.valMinAbs| := by
  calc |(a - b).valMinAbs|
      = |(((a.valMinAbs - b.valMinAbs : ℤ) : ZMod q)).valMinAbs| := by
        rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
    _ ≤ |a.valMinAbs - b.valMinAbs| := by
        cases q with
        | zero => exact le_rfl
        | succ _ => exact ZMod.abs_valMinAbs_intCast_le _
    _ ≤ |a.valMinAbs| + |b.valMinAbs| := abs_sub _ _

/-- Finite-sum triangle inequality for centered `ℓ_∞` representatives in `ZMod q`. -/
theorem abs_valMinAbs_sum_le {q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    |(∑ i ∈ s, f i).valMinAbs| ≤ ∑ i ∈ s, |(f i).valMinAbs| := by
  calc |(∑ i ∈ s, f i).valMinAbs|
      = |(((∑ i ∈ s, (f i).valMinAbs : ℤ) : ZMod q)).valMinAbs| := by
        rw [Int.cast_sum]
        congr 2
        exact Finset.sum_congr rfl fun i _ => (ZMod.coe_valMinAbs (f i)).symm
    _ ≤ |∑ i ∈ s, (f i).valMinAbs| := by
        cases q with
        | zero => exact le_rfl
        | succ _ => exact ZMod.abs_valMinAbs_intCast_le _
    _ ≤ ∑ i ∈ s, |(f i).valMinAbs| := Finset.abs_sum_le_sum_abs _ _

/-- `N * N` vanishes modulo `N ^ 2`. -/
theorem natCast_mul_self_eq_zero (N : ℕ) : (N : ZMod (N ^ 2)) * N = 0 := by
  rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]

end Cslib.ForMathlib.ZMod

namespace ZMod

/-- `(1 + N) ^ a = 1 + a * N` in `ZMod (N ^ 2)` ([KatzLindell2020], Claim 15.8). -/
theorem one_add_natCast_pow (N a : ℕ) :
    (1 + (N : ZMod (N ^ 2))) ^ a = 1 + (a : ZMod (N ^ 2)) * N := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ (1 + (N : ZMod (N ^ 2))) a, ih]
    push_cast
    linear_combination (a : ZMod (N ^ 2)) * Cslib.ForMathlib.ZMod.natCast_mul_self_eq_zero N

/-- For `1 < N`, the least representative of `1 + k * N` modulo `N ^ 2` is `1 + (k % N) * N`. -/
theorem val_one_add_natCast_mul {N : ℕ} (hN : 1 < N) (k : ℕ) :
    (1 + (k : ZMod (N ^ 2)) * N).val = 1 + k % N * N := by
  have hlt : 1 + k % N * N < N ^ 2 := by
    have := Nat.mod_lt k (by lia : 0 < N)
    nlinarith
  rw [← ZMod.val_cast_of_lt hlt]
  congr 1
  conv_lhs => rw [← Nat.mod_add_div k N]
  push_cast
  linear_combination ((k / N : ℕ) : ZMod (N ^ 2)) *
    Cslib.ForMathlib.ZMod.natCast_mul_self_eq_zero N

/-- `(1 + N) ^ N = 1` in `ZMod (N ^ 2)` ([KatzLindell2020], Claim 15.8). -/
theorem one_add_natCast_pow_self (N : ℕ) : (1 + (N : ZMod (N ^ 2))) ^ N = 1 := by
  rw [one_add_natCast_pow, Cslib.ForMathlib.ZMod.natCast_mul_self_eq_zero, add_zero]

/-- For positive `N`, the residue `1 + N` has order exactly `N` in `ZMod (N ^ 2)`
([KatzLindell2020], Claim 15.8). -/
theorem orderOf_one_add_natCast {N : ℕ} (hN : 0 < N) :
    orderOf (1 + (N : ZMod (N ^ 2))) = N := by
  rw [orderOf_eq_iff hN]
  refine ⟨one_add_natCast_pow_self N, fun a ha ha0 h => ?_⟩
  rw [one_add_natCast_pow, add_eq_left, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_two] at h
  have := Nat.le_of_dvd ha0 (Nat.dvd_of_mul_dvd_mul_right hN h)
  lia

/-- Adding a multiple of `N` does not change an `N`-th power in `ZMod (N ^ 2)`. -/
theorem add_natCast_mul_pow_self (N : ℕ) (v k : ZMod (N ^ 2)) :
    (v + (N : ZMod (N ^ 2)) * k) ^ N = v ^ N := by
  have h := dvd_sub_pow_of_dvd_sub (p := N) (a := v + N * k) (b := v) ⟨k, by ring⟩ 1
  rwa [pow_one, one_add_one_eq_two, pow_two (N : ZMod (N ^ 2)),
    Cslib.ForMathlib.ZMod.natCast_mul_self_eq_zero, zero_dvd_iff, sub_eq_zero] at h

/-- The `N`-th power of a natural number in `ZMod (N ^ 2)` depends only on its residue
modulo `N`. -/
theorem natCast_pow_self_mod (N m : ℕ) :
    (m : ZMod (N ^ 2)) ^ N = ((m % N : ℕ) : ZMod (N ^ 2)) ^ N := by
  conv_lhs => rw [← Nat.mod_add_div m N]
  rw [Nat.cast_add, Nat.cast_mul, add_natCast_mul_pow_self]

/-- A natural number coprime to `N` has `N * φ(N)`-th power `1` modulo `N ^ 2`. -/
theorem natCast_pow_mul_totient {N r : ℕ} (hr : r.Coprime N) :
    (r : ZMod (N ^ 2)) ^ (N * N.totient) = 1 := by
  have hunit := ZMod.pow_totient (ZMod.unitOfCoprime r (Nat.Coprime.pow_right 2 hr))
  rw [Nat.totient_sq] at hunit
  simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using
    congrArg Units.val hunit

end ZMod

namespace ZMod

open Finset

/-- Lift a univariate polynomial over `ZMod m` into `R[X]` coefficientwise via `ZMod.val`. -/
@[expose] noncomputable def liftPoly (R : Type*) [Semiring R] {m : ℕ}
    (f : Polynomial (ZMod m)) : Polynomial R :=
  ∑ i ∈ f.support, Polynomial.C ((f.coeff i).val : R) * Polynomial.X ^ i

/-- The `i`-th coefficient of `liftPoly R f` is `((f.coeff i).val : R)`. -/
theorem coeff_liftPoly (R : Type*) [Semiring R] {m : ℕ} (f : Polynomial (ZMod m)) (i : ℕ) :
    (liftPoly R f).coeff i = ((f.coeff i).val : R) := by
  classical
  simp only [liftPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hi
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hi, ZMod.val_zero, Nat.cast_zero]

/-- Coefficientwise lifting does not increase `natDegree`. -/
theorem natDegree_liftPoly_le (R : Type*) [Semiring R] {m : ℕ} (f : Polynomial (ZMod m)) :
    (liftPoly R f).natDegree ≤ f.natDegree :=
  Polynomial.natDegree_sum_le_of_forall_le f.support _ fun i hi =>
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le i).trans (Polynomial.le_natDegree_of_mem_supp i hi))

/-- Any ring homomorphism `φ : R →+* ZMod m` (`m ≠ 0`) reduces `liftPoly R f` back to `f`. -/
theorem map_liftPoly {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    (φ : R →+* ZMod m) (f : Polynomial (ZMod m)) :
    (liftPoly R f).map φ = f := by
  ext i
  rw [Polynomial.coeff_map, coeff_liftPoly, map_natCast, ZMod.natCast_zmod_val]

/-- Evaluating `liftPoly R f` at `r : R` and applying `φ : R →+* ZMod m` equals `f.eval (φ r)`. -/
theorem eval_liftPoly {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    (φ : R →+* ZMod m) (f : Polynomial (ZMod m)) (r : R) :
    φ ((liftPoly R f).eval r) = f.eval (φ r) := by
  rw [← Polynomial.eval_map_apply, map_liftPoly]

/-- Lift a multivariate polynomial over `ZMod m` into `MvPolynomial σ R` via `ZMod.val`. -/
@[expose] noncomputable def liftMvPoly (R : Type*) [CommSemiring R] {σ : Type*} {m : ℕ}
    (p : MvPolynomial σ (ZMod m)) : MvPolynomial σ R :=
  ∑ d ∈ p.support, MvPolynomial.monomial d ((p.coeff d).val : R)

/-- The `d`-th coefficient of `liftMvPoly R p` is `((p.coeff d).val : R)`. -/
theorem coeff_liftMvPoly (R : Type*) [CommSemiring R] {σ : Type*} {m : ℕ}
    (p : MvPolynomial σ (ZMod m)) (d : σ →₀ ℕ) :
    (liftMvPoly R p).coeff d = ((p.coeff d).val : R) := by
  classical
  simp only [liftMvPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hd, ZMod.val_zero, Nat.cast_zero]

/-- Coefficientwise lifting does not increase `totalDegree`. -/
theorem totalDegree_liftMvPoly_le (R : Type*) [CommSemiring R] {σ : Type*} {m : ℕ}
    (p : MvPolynomial σ (ZMod m)) :
    (liftMvPoly R p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun _ hd =>
    (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hd)

/-- Mapping `liftMvPoly R p` along `φ : R →+* S` agrees with mapping `p` along `ψ : ZMod m →+* S`
for any `m ≠ 0`. -/
theorem map_liftMvPoly_eq_map {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : Type*} {m : ℕ}
    [NeZero m] (φ : R →+* S) (ψ : ZMod m →+* S) (p : MvPolynomial σ (ZMod m)) :
    MvPolynomial.map φ (liftMvPoly R p) = MvPolynomial.map ψ p := by
  rw [liftMvPoly, map_sum]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial, map_natCast]
  congr 1
  conv_rhs => rw [← ZMod.natCast_zmod_val (p.coeff d), map_natCast]

/-- Any ring homomorphism `φ : R →+* ZMod m` (`m ≠ 0`) reduces `liftMvPoly R p` back to `p`. -/
theorem map_liftMvPoly {R : Type*} [CommSemiring R] {σ : Type*} {m : ℕ} [NeZero m]
    (φ : R →+* ZMod m) (p : MvPolynomial σ (ZMod m)) :
    MvPolynomial.map φ (liftMvPoly R p) = p :=
  (map_liftMvPoly_eq_map φ (.id _) p).trans (MvPolynomial.map_id p)

end ZMod

namespace ZMod

open Finset

section PrimeThreeModFour

variable {p : ℕ} [Fact p.Prime]

/-- For a prime `p ≡ 3 (mod 4)`, a sum of two squares in `ZMod p` vanishes iff both summands
vanish. -/
theorem sq_add_sq_eq_zero_iff (hp : p % 4 = 3) (u v : ZMod p) :
    u ^ 2 + v ^ 2 = 0 ↔ u = 0 ∧ v = 0 := by
  refine ⟨fun huv => ?_, fun ⟨hu, hv⟩ => by simp [hu, hv]⟩
  by_cases hv : v = 0
  · exact ⟨by simpa [hv] using huv, hv⟩
  · exfalso
    have hnot : ¬ IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.not.mpr (by omega)
    exact hnot ⟨u * v⁻¹, by
      linear_combination -(v⁻¹ ^ 2) * huv + (v * v⁻¹ + 1) * mul_inv_cancel₀ hv⟩

/-- For a prime `p ≡ 3 (mod 4)`, the zero circle `q.1 ^ 2 + q.2 ^ 2 = 0` in `ZMod p × ZMod p`
has cardinality `1`. -/
theorem card_sq_add_sq_eq_zero (hp : p % 4 = 3) :
    #(univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = 0) = 1 := by
  suffices (univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = 0) = {(0, 0)} by
    rw [this, card_singleton]
  ext ⟨u, v⟩
  simp [sq_add_sq_eq_zero_iff hp]

private theorem card_sq_add_sq_eq_one {c : ZMod p} (hc : c ≠ 0) :
    #(univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = c) =
      #(univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = 1) := by
  -- Multiplication by the Gaussian integer `(a + b i) / c`, where `a ^ 2 + b ^ 2 = c`.
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p c
  have hcc := mul_inv_cancel₀ hc
  refine card_bij (fun q _ => ((a * q.1 + b * q.2) * c⁻¹, (a * q.2 - b * q.1) * c⁻¹)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    simp only [mem_filter, mem_univ, true_and] at hxy ⊢
    linear_combination (x ^ 2 + y ^ 2) * c⁻¹ ^ 2 * hab + c * c⁻¹ ^ 2 * hxy + (c * c⁻¹ + 1) * hcc
  · rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
    simp only [Prod.mk.injEq] at h
    have h₁ := mul_right_cancel₀ (inv_ne_zero hc) h.1
    have h₂ := mul_right_cancel₀ (inv_ne_zero hc) h.2
    exact Prod.ext (mul_left_cancel₀ hc (by linear_combination a * h₁ - b * h₂ - (x₁ - x₂) * hab))
      (mul_left_cancel₀ hc (by linear_combination b * h₁ + a * h₂ - (y₁ - y₂) * hab))
  · rintro ⟨u, v⟩ huv
    simp only [mem_filter, mem_univ, true_and] at huv
    refine ⟨(a * u - b * v, b * u + a * v), ?_, Prod.ext ?_ ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      linear_combination (u ^ 2 + v ^ 2) * hab + c * huv
    · linear_combination u * c⁻¹ * hab + u * hcc
    · linear_combination v * c⁻¹ * hab + v * hcc

/-- For a prime `p ≡ 3 (mod 4)` and nonzero `c : ZMod p`, the circle `q.1 ^ 2 + q.2 ^ 2 = c` in
`ZMod p × ZMod p` has exact cardinality `p + 1`. -/
theorem card_sq_add_sq_eq_of_ne_zero (hp : p % 4 = 3) {c : ZMod p} (hc : c ≠ 0) :
    #(univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = c) = p + 1 := by
  have hpart : ∑ d : ZMod p, #(univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = d) =
      p ^ 2 := by
    simpa only [card_univ, Fintype.card_prod, ZMod.card, ← sq] using
      (card_eq_sum_card_fiberwise (s := univ) (t := univ)
        (f := fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2) fun _ _ => mem_univ _).symm
  rw [← add_sum_erase _ _ (mem_univ 0), card_sq_add_sq_eq_zero hp,
    sum_congr rfl fun d hd => card_sq_add_sq_eq_one (ne_of_mem_erase hd), sum_const,
    smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at hpart
  rw [card_sq_add_sq_eq_one hc]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 + 1 := ⟨p - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hpart
  nlinarith

end PrimeThreeModFour

end ZMod
