/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Quotient Ring `ℤ[T] / (Φ_{p^e}(T))`

This internal module develops the elementary integral ring theory of the prime-power cyclotomic
quotient `CycPow p q := ℤ[X] / (cycPowPoly p q)` where `cycPowPoly p q = ∑ j < p, X ^ (j * q)`,
strictly without `Real` or complex roots of unity:

* Normal-form polynomial representatives `cycToPoly : CycPow p q →+ ℤ[X]` via `modByMonic`,
  showing `CycPow p q` is torsion-free over `ℤ` and injects `ℤ`.
* Non-zerodivisor properties for `1 - ζ ^ d` (`d ∣ q`) via congruence-class polynomial slicing
  (`polyModSlice`), and for differences `ζ ^ a - ζ ^ b` (`b < a < p ^ e`).
* Explicit factorization `Φ_{p^e}(X) = ∏_{a < p^e, p ∤ a} (X - ζ ^ a)` over
  `CycPow p (p ^ (e - 1))`, yielding the ramification identity `p = (1 - ζ) ^ φ(p ^ e) * u` with a
  unit `u`.
* Prime-power divisibility lifting from `(1 - ζ_p) ^ k ∣ m` in `ℤ[ζ_p]` to
  `p ^ ⌈k / (p - 1)⌉ ∣ m` in `ℤ`.

## Main definitions

* `Cslib.NumberTheory.BooleanAxKatz.cycPowPoly`: the polynomial `∑ j < p, X ^ (j * q)` over `ℤ`.
* `Cslib.NumberTheory.BooleanAxKatz.CycPow`: the quotient ring `ℤ[X] / (cycPowPoly p q)`.
* `Cslib.NumberTheory.BooleanAxKatz.cycZeta`: the distinguished root `X mod (cycPowPoly p q)`.
* `Cslib.NumberTheory.BooleanAxKatz.cycToPoly`: additive normal-form representative in `ℤ[X]`.

## Main results

* `Cslib.NumberTheory.BooleanAxKatz.prime_eq_one_sub_cycZeta_pow_mul_unit`: integral ramification
  `p = (1 - ζ) ^ ((p - 1) * p ^ (e - 1)) * u` with `IsUnit u`.
* `Cslib.NumberTheory.BooleanAxKatz.prime_pow_dvd_of_one_sub_cycZeta_pow_dvd_intCast`: lifts
  `(1 - ζ_p) ^ k ∣ (m : CycPow p 1)` to `(p : ℤ) ^ ((k + p - 2) / (p - 1)) ∣ m`.

## Implementation notes

Working directly in `ℤ[X] / (Φ_{p^e}(X))` via `Polynomial.modByMonic` keeps the entire cyclotomic
argument purely integral and avoids importing `Real`, `Complex`, or field embeddings. This module is
imported privately by `SignedAxKatz` and `FleckWeisman` and is not re-exported by the top-level
`PrimePowerBooleanAxKatz` umbrella module.
-/

assert_not_exists Real

public section

namespace Cslib.NumberTheory.BooleanAxKatz

open Finset

/-! ### Cyclotomic polynomial `Φ_{p * q}`, quotient ring `CycPow`, and normal forms -/

/-- The polynomial `∑ j ∈ range p, X ^ (j * q)` over `ℤ` (equal to `Φ_{p^e}` when `q = p^(e-1)`). -/
@[expose] noncomputable def cycPowPoly (p q : ℕ) : Polynomial ℤ :=
  ∑ j ∈ range p, Polynomial.X ^ (j * q)

/-- The integral cyclotomic quotient ring `ℤ[X] / (cycPowPoly p q)`. -/
abbrev CycPow (p q : ℕ) :=
  Polynomial ℤ ⧸ Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))

/-- The canonical image of `Polynomial.X` in `CycPow p q`. -/
@[expose] noncomputable def cycZeta (p q : ℕ) : CycPow p q :=
  Ideal.Quotient.mk _ Polynomial.X

section BasicQuotient

variable (p q : ℕ)

private theorem coeff_cycPowPoly (m : ℕ) (hq : 1 ≤ q) :
    (cycPowPoly p q).coeff m = if m % q = 0 ∧ m / q < p then 1 else 0 := by
  simp only [cycPowPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  by_cases hmod : m % q = 0
  · have heq : ∀ j, m = j * q ↔ j = m / q := fun j =>
      ⟨fun h => by rw [h, Nat.mul_div_left j hq],
        fun h => by rw [h, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]⟩
    simp [hmod, heq]
  · rw [ite_eq_right fun h => hmod h.1]
    exact sum_eq_zero fun j _ => ite_eq_right fun (h : m = j * q) => hmod (h ▸ Nat.mul_mod_left j q)

/-- Degree of `cycPowPoly p q` is `(p - 1) * q` for `2 ≤ p` and `1 ≤ q`. -/
theorem natDegree_cycPowPoly (hp : 2 ≤ p) (hq : 1 ≤ q) :
    (cycPowPoly p q).natDegree = (p - 1) * q := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_) ?_
  · rw [coeff_cycPowPoly p q m hq, ite_eq_right]
    rintro ⟨hmod, hlt⟩
    have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    have : m / q ≤ p - 1 := by omega
    nlinarith
  · rw [coeff_cycPowPoly p q _ hq, ite_eq_left]
    · exact one_ne_zero
    · refine ⟨Nat.mul_mod_left _ _, ?_⟩
      rw [Nat.mul_div_left _ hq]
      omega

/-- `cycPowPoly p q` is monic for `2 ≤ p` and `1 ≤ q`. -/
theorem monic_cycPowPoly (hp : 2 ≤ p) (hq : 1 ≤ q) :
    (cycPowPoly p q).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_cycPowPoly p q hp hq,
    coeff_cycPowPoly p q _ hq, ite_eq_left]
  refine ⟨Nat.mul_mod_left _ _, ?_⟩
  rw [Nat.mul_div_left _ hq]
  omega

private theorem eval_one_cycPowPoly : (cycPowPoly p q).eval 1 = (p : ℤ) := by
  simp [cycPowPoly, Polynomial.eval_finsetSum]

/-- The defining cyclotomic relation `∑ j < p, (cycZeta p q) ^ (j * q) = 0`. -/
theorem cycZeta_sum_eq_zero : ∑ j ∈ range p, cycZeta p q ^ (j * q) = 0 := by
  have hmk : Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ)))
      (∑ j ∈ range p, Polynomial.X ^ (j * q)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sum] at hmk
  simpa only [map_pow, cycZeta] using hmk

/-- `(cycZeta p q) ^ (p * q) = 1`. -/
theorem cycZeta_pow_mul_eq_one : cycZeta p q ^ (p * q) = 1 := by
  have h := geom_sum_mul (cycZeta p q ^ q) p
  have hsum : ∑ j ∈ range p, (cycZeta p q ^ q) ^ j = 0 := by
    simpa only [← pow_mul, mul_comm q] using cycZeta_sum_eq_zero p q
  rw [hsum, zero_mul, ← pow_mul, mul_comm q p] at h
  exact sub_eq_zero.mp h.symm

end BasicQuotient

/-- Canonical additive section `CycPow p q →+ ℤ[X]` taking each residue class to its remainder
modulo the monic polynomial `cycPowPoly p q`. -/
@[expose] noncomputable def cycToPoly (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) :
    CycPow p q →+ Polynomial ℤ :=
  QuotientAddGroup.lift (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))).toAddSubgroup
    { toFun := fun f => f %ₘ cycPowPoly p q
      map_zero' := Polynomial.zero_modByMonic _
      map_add' := fun f g => Polynomial.add_modByMonic f g }
    (fun _ hf =>
      (Polynomial.modByMonic_eq_zero_iff_dvd (monic_cycPowPoly p q hp hq)).mpr
        (Ideal.mem_span_singleton.mp hf))

section CycToPoly

variable (p q : ℕ)

/-- On a quotient coset `mk f`, `cycToPoly` computes `f %ₘ cycPowPoly p q`. -/
theorem cycToPoly_mk (hp : 2 ≤ p) (hq : 1 ≤ q) (f : Polynomial ℤ) :
    cycToPoly p q hp hq (Ideal.Quotient.mk _ f) = f %ₘ cycPowPoly p q := by
  rfl

private theorem cycToPoly_eq_zero_iff (hp : 2 ≤ p) (hq : 1 ≤ q) (x : CycPow p q) :
    cycToPoly p q hp hq x = 0 ↔ x = 0 := by
  refine Quotient.inductionOn x fun f => ?_
  change f %ₘ cycPowPoly p q = 0 ↔
    Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))) f = 0
  rw [Polynomial.modByMonic_eq_zero_iff_dvd (monic_cycPowPoly p q hp hq),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Projecting `cycToPoly x` back to `CycPow p q` recovers `x`. -/
theorem cycToPoly_mk_self (hp : 2 ≤ p) (hq : 1 ≤ q) (x : CycPow p q) :
    Ideal.Quotient.mk _ (cycToPoly p q hp hq x) = x := by
  refine Quotient.inductionOn x fun f => ?_
  change Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ)))
      (f %ₘ cycPowPoly p q) = Ideal.Quotient.mk _ f
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact Polynomial.dvd_modByMonic_sub f (cycPowPoly p q)

private theorem cycToPoly_natDegree_lt (hp : 2 ≤ p) (hq : 1 ≤ q) (x : CycPow p q) :
    cycToPoly p q hp hq x = 0 ∨ (cycToPoly p q hp hq x).natDegree < (p - 1) * q := by
  refine Quotient.inductionOn x fun g => (eq_or_ne (g %ₘ cycPowPoly p q) 0).imp_right fun hg0 => ?_
  have hlt := Polynomial.degree_modByMonic_lt g (monic_cycPowPoly p q hp hq)
  rw [Polynomial.degree_eq_natDegree hg0,
    Polynomial.degree_eq_natDegree (monic_cycPowPoly p q hp hq).ne_zero,
    natDegree_cycPowPoly p q hp hq] at hlt
  exact WithBot.coe_lt_coe.mp hlt

/-- `CycPow p q` is `ℤ`-torsion-free. -/
theorem cycPow_intCast_mul_eq_zero (hp : 2 ≤ p) (hq : 1 ≤ q)
    {m : ℤ} (hm : m ≠ 0) {x : CycPow p q} (hx : (m : CycPow p q) * x = 0) :
    x = 0 := by
  have hpoly : m • cycToPoly p q hp hq x = 0 := by
    rw [← map_zsmul, zsmul_eq_mul, hx, map_zero]
  refine (cycToPoly_eq_zero_iff p q hp hq x).mp ?_
  ext k
  have hk := congr_arg (fun g : Polynomial ℤ => g.coeff k) hpoly
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_zero] at hk
  exact (mul_eq_zero.mp hk).resolve_left hm

end CycToPoly

/-! ### Congruence-class slicing and non-zerodivisor properties -/

/-- Extracts the `t`-th congruence slice modulo `d`: coefficients `F.coeff (k * d + t)`. -/
private noncomputable def polyModSlice (d t : ℕ) (F : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ range (F.natDegree / d + 1), Polynomial.C (F.coeff (k * d + t)) * Polynomial.X ^ k

private theorem coeff_polyModSlice {d t : ℕ} (hd : 1 ≤ d) (F : Polynomial ℤ) (m : ℕ) :
    (polyModSlice d t F).coeff m = F.coeff (m * d + t) := by
  simp only [polyModSlice, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  split_ifs with hm
  · rfl
  · symm
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have := Nat.div_add_mod F.natDegree d
    have := Nat.mod_lt F.natDegree hd
    have := Nat.mul_le_mul_right d (Nat.le_of_not_lt hm)
    nlinarith

private theorem mul_one_sub_X_eq_zero_of_natDegree_lt {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    {g k : Polynomial ℤ} (hg : g = 0 ∨ g.natDegree < (p - 1) * r)
    (heq : (1 - Polynomial.X) * g = cycPowPoly p r * k) : g = 0 := by
  rcases hg with rfl | hdeg
  · rfl
  · rcases eq_or_ne k 0 with rfl | hk
    · rw [mul_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_left fun h => by
        simpa using congr_arg (fun f : Polynomial ℤ => f.coeff 0) h
    · have h1x : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le (Polynomial.natDegree_one (R := ℤ) ▸ Nat.zero_le 1) Polynomial.natDegree_X_le)
      have hdeg_lhs : ((1 - Polynomial.X) * g).natDegree ≤ 1 + g.natDegree :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right h1x _)
      rw [heq, (monic_cycPowPoly p r hp hr).natDegree_mul' hk, natDegree_cycPowPoly p r hp hr]
        at hdeg_lhs
      have hkC : k = Polynomial.C (k.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hev := congr_arg (Polynomial.eval 1) heq
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        sub_self, zero_mul, Polynomial.eval_mul, eval_one_cycPowPoly, hkC, Polynomial.eval_C]
        at hev
      have hc0 : k.coeff 0 = 0 := (mul_eq_zero.mp hev.symm).resolve_left (by omega)
      exact absurd (hkC.trans (by rw [hc0, map_zero])) hk

private theorem polyModSlice_mul_one_sub_X_pow {d t : ℕ} (hd : 1 ≤ d) (ht : t < d)
    (f : Polynomial ℤ) (m : ℕ) :
    ((1 - Polynomial.X) * polyModSlice d t f).coeff m =
      ((1 - Polynomial.X ^ d) * f).coeff (m * d + t) := by
  rw [sub_mul, one_mul, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
    coeff_polyModSlice hd f m, Polynomial.coeff_X_pow_mul']
  cases m with
  | zero =>
    rw [zero_mul, zero_add, Polynomial.coeff_X_mul_zero, ite_eq_right (not_le.mpr ht)]
  | succ m =>
    rw [Polynomial.coeff_X_mul, coeff_polyModSlice hd f m, ite_eq_left (by nlinarith)]
    congr 2
    rw [add_one_mul]
    omega

private theorem polyModSlice_mul_cycPowPoly {p d r t : ℕ} (hd : 1 ≤ d) (ht : t < d)
    (h : Polynomial ℤ) (m : ℕ) :
    (cycPowPoly p r * polyModSlice d t h).coeff m =
      (cycPowPoly p (d * r) * h).coeff (m * d + t) := by
  simp only [cycPowPoly, sum_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']
  refine sum_congr rfl fun j _ => ?_
  have hiff : j * r ≤ m ↔ j * (d * r) ≤ m * d + t := by
    have : j * (d * r) = j * r * d := by ring
    constructor <;> intro hle <;> nlinarith
  by_cases hj : j * r ≤ m
  · rw [ite_eq_left hj, ite_eq_left (hiff.mp hj), coeff_polyModSlice hd]
    congr 1
    rw [Nat.sub_mul]
    have : j * (d * r) = j * r * d := by ring
    have := Nat.mul_le_mul_right d hj
    omega
  · rw [ite_eq_right hj, ite_eq_right (mt hiff.mpr hj)]

private theorem mul_one_sub_X_pow_eq_zero_of_natDegree_lt {p d r : ℕ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hr : 1 ≤ r)
    {f h : Polynomial ℤ} (hf : f = 0 ∨ f.natDegree < (p - 1) * (d * r))
    (heq : (1 - Polynomial.X ^ d) * f = cycPowPoly p (d * r) * h) : f = 0 := by
  rcases hf with rfl | hdeg
  · rfl
  · ext N
    rw [Polynomial.coeff_zero, ← Nat.div_add_mod' N d]
    have ht : N % d < d := Nat.mod_lt N hd
    have hrel : (1 - Polynomial.X) * polyModSlice d (N % d) f =
        cycPowPoly p r * polyModSlice d (N % d) h := by
      ext m
      rw [polyModSlice_mul_one_sub_X_pow hd ht, polyModSlice_mul_cycPowPoly hd ht, heq]
    have hsl_deg :
        polyModSlice d (N % d) f = 0 ∨ (polyModSlice d (N % d) f).natDegree < (p - 1) * r :=
      (eq_or_ne _ 0).imp_right fun h0 => by
        by_contra hge
        have hnz := Polynomial.leadingCoeff_ne_zero.mpr h0
        rw [Polynomial.leadingCoeff, coeff_polyModSlice hd] at hnz
        have := Nat.mul_le_mul_right d (not_lt.mp hge)
        have : (p - 1) * (d * r) = (p - 1) * r * d := by ring
        exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    rw [← coeff_polyModSlice hd f,
      mul_one_sub_X_eq_zero_of_natDegree_lt hp hr hsl_deg hrel, Polynomial.coeff_zero]

private theorem one_sub_cycZeta_pow_mul_eq_zero {p d q : ℕ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hq : 1 ≤ q) (hdq : d ∣ q) {x : CycPow p q}
    (hx : (1 - cycZeta p q ^ d) * x = 0) : x = 0 := by
  have hr : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  have hqeq : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
  let f := cycToPoly p q hp hq x
  have hmk : Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))) f = x :=
    cycToPoly_mk_self p q hp hq x
  have hzero : Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ)))
      ((1 - Polynomial.X ^ d) * f) = 0 := by
    simpa only [map_mul, map_sub, map_one, map_pow, cycZeta, hmk] using hx
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  refine (cycToPoly_eq_zero_iff p q hp hq x).mp
    (mul_one_sub_X_pow_eq_zero_of_natDegree_lt hp hd hr ?_ (hqeq ▸ hh))
  exact hqeq ▸ cycToPoly_natDegree_lt p q hp hq x

/-! ### Ramification `p = (1 - ζ)^φ * u` and divisibility lifting in `ℤ[ζ_p]` -/

section Ramification

variable {p e : ℕ} [hp : Fact p.Prime]

private theorem sum_range_pow_mul {R : Type*} [CommSemiring R] (x : R) (a b : ℕ) :
    ∑ m ∈ range (a * b), x ^ m =
      (∑ i ∈ range a, x ^ i) * ∑ j ∈ range b, (x ^ a) ^ j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_mul, mul_comm (x ^ i)]

omit hp in
private theorem cycZeta_pow_sum_eq_zero {s : ℕ} (hs : s < e) :
    ∑ r ∈ range (p ^ (e - s)), (cycZeta p (p ^ (e - 1)) ^ p ^ s) ^ r = 0 := by
  have hsplit : p ^ (e - s) = p ^ (e - 1 - s) * p := by
    rw [← pow_succ, show e - 1 - s + 1 = e - s by omega]
  rw [hsplit, sum_range_pow_mul]
  have hpow : (cycZeta p (p ^ (e - 1)) ^ p ^ s) ^ p ^ (e - 1 - s) =
      cycZeta p (p ^ (e - 1)) ^ p ^ (e - 1) := by
    rw [← pow_mul, ← pow_add, show s + (e - 1 - s) = e - 1 by omega]
  have h0 : ∑ j ∈ range p, (cycZeta p (p ^ (e - 1)) ^ p ^ (e - 1)) ^ j = 0 := by
    simpa only [← pow_mul, mul_comm (p ^ (e - 1))] using cycZeta_sum_eq_zero p (p ^ (e - 1))
  rw [hpow, h0, mul_zero]

private theorem isUnit_geomSum_cycZeta {s c : ℕ} (hs : s < e) (hc : ¬ p ∣ c) :
    IsUnit (∑ t ∈ range c, (cycZeta p (p ^ (e - 1)) ^ p ^ s) ^ t) := by
  let x := cycZeta p (p ^ (e - 1)) ^ p ^ s
  have hcop : Nat.Coprime c (p ^ (e - s)) :=
    (hp.out.coprime_iff_not_dvd.mpr hc).symm.pow_right (e - s)
  obtain ⟨b, -, hcb_mod⟩ :=
    Nat.exists_mul_mod_eq_one_of_coprime hcop (one_lt_pow₀ hp.out.one_lt (by omega))
  refine isUnit_iff_exists_inv.mpr ⟨∑ u ∈ range b, (x ^ c) ^ u, ?_⟩
  rw [← sum_range_pow_mul, ← Nat.div_add_mod (c * b) (p ^ (e - s)), hcb_mod,
    sum_range_succ', pow_zero]
  have htail : ∑ m ∈ range (p ^ (e - s) * (c * b / p ^ (e - s))), x ^ (m + 1) = 0 := by
    simp_rw [pow_succ']
    rw [← mul_sum, sum_range_pow_mul, cycZeta_pow_sum_eq_zero hs, zero_mul, mul_zero]
  rw [htail, zero_add]

private theorem cycZeta_pow_sub_mul_eq_zero {a b : ℕ}
    (he : 1 ≤ e) (hab : a ≠ b) (ha : a < p ^ e) (hb : b < p ^ e) {x : CycPow p (p ^ (e - 1))}
    (hx : (cycZeta p (p ^ (e - 1)) ^ a - cycZeta p (p ^ (e - 1)) ^ b) * x = 0) :
    x = 0 := by
  wlog hba : b < a generalizing a b
  · refine this hab.symm hb ha ?_ (by omega)
    calc (cycZeta p (p ^ (e - 1)) ^ b - cycZeta p (p ^ (e - 1)) ^ a) * x
        = -((cycZeta p (p ^ (e - 1)) ^ a - cycZeta p (p ^ (e - 1)) ^ b) * x) := by ring
      _ = 0 := by rw [hx, neg_zero]
  let q := p ^ (e - 1)
  let ζ := cycZeta p q
  have hζ_unit : IsUnit (ζ ^ b) :=
    (isUnit_iff_exists_inv.mpr ⟨ζ ^ (p * q - 1), by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.mul_pos hp.out.pos (pow_pos hp.out.pos _)),
        cycZeta_pow_mul_eq_one]⟩).pow b
  let s := multiplicity p (a - b)
  have hs_lt : s < e := by
    by_contra hge
    have hdvd : p ^ e ∣ a - b :=
      (pow_dvd_pow p (not_lt.mp hge)).trans (pow_multiplicity_dvd p (a - b))
    exact absurd (Nat.le_of_dvd (Nat.sub_pos_of_lt hba) hdvd) (not_le.mpr (by omega))
  let c := (a - b) / p ^ s
  have hc_mul : p ^ s * c = a - b := Nat.mul_div_cancel' (pow_multiplicity_dvd p (a - b))
  have hc_ndvd : ¬ p ∣ c := fun ⟨t, ht⟩ => by
    have hsucc : p ^ (s + 1) ∣ a - b := ⟨t, by rw [← hc_mul, ht, pow_succ, mul_assoc]⟩
    have hle := (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (by omega)).mp hsucc
    omega
  have hgeom : (1 - ζ ^ p ^ s) * ∑ t ∈ range c, (ζ ^ p ^ s) ^ t = 1 - ζ ^ (a - b) := by
    have h1 := mul_geom_sum (ζ ^ p ^ s) c
    rw [← pow_mul, hc_mul] at h1
    calc (1 - ζ ^ p ^ s) * ∑ t ∈ range c, (ζ ^ p ^ s) ^ t
        = -((ζ ^ p ^ s - 1) * ∑ t ∈ range c, (ζ ^ p ^ s) ^ t) := by ring
      _ = 1 - ζ ^ (a - b) := by rw [h1, neg_sub]
  have hfact : ζ ^ a - ζ ^ b = -(ζ ^ b * ((1 - ζ ^ p ^ s) * ∑ t ∈ range c, (ζ ^ p ^ s) ^ t)) := by
    rw [hgeom, mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hba.le, neg_sub]
  have hx1 : ζ ^ b * (((1 - ζ ^ p ^ s) * ∑ t ∈ range c, (ζ ^ p ^ s) ^ t) * x) = 0 := by
    have : -(ζ ^ b * (((1 - ζ ^ p ^ s) * ∑ t ∈ range c, (ζ ^ p ^ s) ^ t) * x)) = 0 := by
      calc -(ζ ^ b * (((1 - ζ ^ p ^ s) * ∑ t ∈ range c, (ζ ^ p ^ s) ^ t) * x))
          = (ζ ^ a - ζ ^ b) * x := by
            rw [hfact]
            ring
        _ = 0 := hx
    exact neg_eq_zero.mp this
  rw [hζ_unit.mul_right_eq_zero, mul_assoc] at hx1
  exact (isUnit_geomSum_cycZeta hs_lt hc_ndvd).mul_right_eq_zero.mp
    (one_sub_cycZeta_pow_mul_eq_zero hp.out.two_le (pow_pos hp.out.pos s)
      (pow_pos hp.out.pos _) (pow_dvd_pow p (by omega)) hx1)

private theorem cycPowPoly_isRoot_cycZeta_pow {a : ℕ} (handvd : ¬ p ∣ a) :
    Polynomial.IsRoot
      ((cycPowPoly p (p ^ (e - 1))).map (Int.castRingHom (CycPow p (p ^ (e - 1)))))
      (cycZeta p (p ^ (e - 1)) ^ a) := by
  let q := p ^ (e - 1)
  let ζ := cycZeta p q
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  change Polynomial.eval₂RingHom (Int.castRingHom (CycPow p q)) (ζ ^ a)
    (∑ j ∈ range p, Polynomial.X ^ (j * q)) = 0
  rw [map_sum]
  have hpow : ∀ j ∈ range p,
      Polynomial.eval₂RingHom (Int.castRingHom (CycPow p q)) (ζ ^ a) (Polynomial.X ^ (j * q)) =
        ζ ^ ((a * j % p) * q) := fun j _ => by
    rw [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, ← pow_mul]
    have hmul : a * (j * q) = (p * q) * (a * j / p) + (a * j % p) * q := by
      have := Nat.div_add_mod (a * j) p
      nlinarith
    rw [hmul, pow_add, pow_mul, cycZeta_pow_mul_eq_one, one_pow, one_mul]
  rw [sum_congr rfl hpow]
  obtain ⟨b, -, hab⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (hp.out.coprime_iff_not_dvd.mpr handvd).symm hp.out.one_lt
  have hbij : ∑ j ∈ range p, ζ ^ ((a * j % p) * q) = ∑ j ∈ range p, ζ ^ (j * q) := by
    refine sum_nbij' (fun j => a * j % p) (fun k => b * k % p)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.out.pos))
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.out.pos)) ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      rw [Nat.mul_mod_mod, ← mul_assoc, mul_comm b a, ← Nat.mod_mul_mod, hab, one_mul,
        Nat.mod_eq_of_lt (mem_range.mp hj)]
    · intro k hk
      rw [Nat.mul_mod_mod, ← mul_assoc, ← Nat.mod_mul_mod, hab, one_mul,
        Nat.mod_eq_of_lt (mem_range.mp hk)]
  rw [hbij]
  exact cycZeta_sum_eq_zero p q

private theorem prod_X_sub_cycZeta_pow_dvd_cycPowPoly (he : 1 ≤ e)
    (T : Finset ℕ) (hT : T ⊆ (range (p ^ e)).filter (fun a => ¬ p ∣ a)) :
    (∏ a ∈ T, (Polynomial.X - Polynomial.C (cycZeta p (p ^ (e - 1)) ^ a))) ∣
      (cycPowPoly p (p ^ (e - 1))).map (Int.castRingHom (CycPow p (p ^ (e - 1)))) := by
  let q := p ^ (e - 1)
  let ζ := cycZeta p q
  let S := (range (p ^ e)).filter (fun a => ¬ p ∣ a)
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hTsub : T ⊆ S := (subset_insert a T).trans hT
    obtain ⟨Q, hQ⟩ := ih hTsub
    have haS : a ∈ S := hT (mem_insert_self a T)
    have hmul : (∏ b ∈ T, (ζ ^ a - ζ ^ b)) * Q.eval (ζ ^ a) = 0 := by
      have h0 : Polynomial.eval (ζ ^ a)
          ((∏ b ∈ T, (Polynomial.X - Polynomial.C (ζ ^ b))) * Q) = 0 :=
        hQ ▸ cycPowPoly_isRoot_cycZeta_pow (mem_filter.mp haS).2
      simpa only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] using h0
    have hroot : Polynomial.IsRoot Q (ζ ^ a) := by
      clear hQ ih hT
      induction T using Finset.induction_on with
      | empty => simpa using hmul
      | insert b T hb ihU =>
        rw [prod_insert hb, mul_assoc] at hmul
        refine ihU (fun h => ha (mem_insert_of_mem h)) ((subset_insert b T).trans hTsub)
          (cycZeta_pow_sub_mul_eq_zero he (fun (h : a = b) => ha (h ▸ mem_insert_self b T))
            (mem_range.mp (mem_filter.mp haS).1)
            (mem_range.mp (mem_filter.mp (hTsub (mem_insert_self b T))).1) hmul)
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨Q', ?_⟩
    rw [hQ, hQ', prod_insert ha]
    ring

private theorem card_filter_not_dvd_prime_pow (he : 1 ≤ e) :
    ((range (p ^ e)).filter (fun a => ¬ p ∣ a)).card = (p - 1) * p ^ (e - 1) := by
  have hpe : p * p ^ (e - 1) = p ^ e := mul_pow_sub_one (by omega) p
  have hpart : (range (p ^ e)).filter (fun a => p ∣ a) =
      (range (p ^ (e - 1))).image (p * ·) := by
    ext a
    simp only [mem_filter, mem_range, mem_image, dvd_def, ← hpe]
    exact ⟨fun ⟨h, k, hk⟩ => ⟨k, Nat.lt_of_mul_lt_mul_left (hk ▸ h), hk.symm⟩,
      fun ⟨k, hk, h⟩ => ⟨h ▸ Nat.mul_lt_mul_of_pos_left hk hp.out.pos, k, h.symm⟩⟩
  have hcompl := card_filter_add_card_filter_not (s := range (p ^ e)) (p := (p ∣ ·))
  rw [card_range, hpart, card_image_of_injective _ (mul_right_injective₀ hp.out.ne_zero),
    card_range] at hcompl
  have hadd : (p - 1) * p ^ (e - 1) + p ^ (e - 1) = p ^ e := by
    rw [← add_one_mul, Nat.sub_add_cancel hp.out.one_le, hpe]
  omega

/-- **Ramification of `p` in `CycPow p (p ^ (e - 1))`:** `(p : CycPow p (p ^ (e - 1)))` factors as
`(1 - ζ) ^ ((p - 1) * p ^ (e - 1)) * u` for a unit `u`. -/
theorem prime_eq_one_sub_cycZeta_pow_mul_unit (he : 1 ≤ e) :
    ∃ u : CycPow p (p ^ (e - 1)), IsUnit u ∧
      (p : CycPow p (p ^ (e - 1))) =
        (1 - cycZeta p (p ^ (e - 1))) ^ ((p - 1) * p ^ (e - 1)) * u := by
  let q := p ^ (e - 1)
  let φ := (p - 1) * q
  let ζ := cycZeta p q
  let S := (range (p ^ e)).filter (fun a => ¬ p ∣ a)
  have hqpos : 1 ≤ q := pow_pos hp.out.pos _
  have : Nontrivial (CycPow p q) := ⟨⟨0, 1, fun h => by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h.symm)
    have hev := congr_arg (Polynomial.eval 1) hg
    rw [Polynomial.eval_one, Polynomial.eval_mul, eval_one_cycPowPoly] at hev
    have := Int.le_of_dvd zero_lt_one ⟨_, hev⟩
    have := hp.out.two_le
    omega⟩⟩
  have hS_card : S.card = φ := card_filter_not_dvd_prime_pow he
  have hmon_lhs : (∏ a ∈ S, (Polynomial.X - Polynomial.C (ζ ^ a))).Monic :=
    Polynomial.monic_prod_of_monic S _ fun a _ => Polynomial.monic_X_sub_C (ζ ^ a)
  have hmon_rhs : ((cycPowPoly p q).map (Int.castRingHom (CycPow p q))).Monic :=
    (monic_cycPowPoly p q hp.out.two_le hqpos).map _
  have hdeg_lhs : (∏ a ∈ S, (Polynomial.X - Polynomial.C (ζ ^ a))).natDegree = φ := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (ζ ^ a)]
    simpa only [Polynomial.natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one] using hS_card
  have hdeg_rhs : ((cycPowPoly p q).map (Int.castRingHom (CycPow p q))).natDegree = φ := by
    rw [(monic_cycPowPoly p q hp.out.two_le hqpos).natDegree_map,
      natDegree_cycPowPoly p q hp.out.two_le hqpos]
  have hpoly_eq : (cycPowPoly p q).map (Int.castRingHom (CycPow p q)) =
      ∏ a ∈ S, (Polynomial.X - Polynomial.C (ζ ^ a)) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_lhs hmon_rhs
      (prod_X_sub_cycZeta_pow_dvd_cycPowPoly he S Subset.rfl) (by rw [hdeg_lhs, hdeg_rhs])
  have hev := congr_arg (Polynomial.eval 1) hpoly_eq
  rw [Polynomial.eval_map, Polynomial.eval_prod] at hev
  have hev_lhs : Polynomial.eval₂ (Int.castRingHom (CycPow p q)) 1 (cycPowPoly p q) =
      (p : CycPow p q) := by
    rw [← map_one (Int.castRingHom (CycPow p q)), Polynomial.eval₂_hom, eval_one_cycPowPoly]
    simp
  have hterm : ∀ a ∈ S, Polynomial.eval 1 (Polynomial.X - Polynomial.C (ζ ^ a)) =
      (1 - ζ) * ∑ t ∈ range a, ζ ^ t := fun a _ => by
    have h1 := mul_geom_sum ζ a
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    calc 1 - ζ ^ a = -((ζ - 1) * ∑ t ∈ range a, ζ ^ t) := by rw [h1, neg_sub]
      _ = (1 - ζ) * ∑ t ∈ range a, ζ ^ t := by ring
  rw [hev_lhs, prod_congr rfl hterm, prod_mul_distrib, prod_const, hS_card] at hev
  refine ⟨∏ a ∈ S, ∑ t ∈ range a, ζ ^ t, IsUnit.prod_iff.mpr fun a ha => ?_, hev⟩
  simpa only [pow_zero, pow_one] using
    isUnit_geomSum_cycZeta (e := e) (s := 0) (by omega) (mem_filter.mp ha).2

end Ramification

private theorem prime_dvd_of_one_sub_cycZeta_dvd_intCast {p : ℕ} {m : ℤ}
    (hdvd : (1 - cycZeta p 1) ∣ (m : CycPow p 1)) : (p : ℤ) ∣ m := by
  rcases hdvd with ⟨y, hy⟩
  refine Quotient.inductionOn y (fun g hg => ?_) hy
  change Ideal.Quotient.mk (Ideal.span ({cycPowPoly p 1} : Set (Polynomial ℤ))) (Polynomial.C m) =
    Ideal.Quotient.mk _ ((1 - Polynomial.X) * g) at hg
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hg
  obtain ⟨h, hh⟩ := hg
  have hev := congr_arg (Polynomial.eval 1) hh
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_X, sub_self, zero_mul, sub_zero, eval_one_cycPowPoly] at hev
  exact ⟨h.eval 1, hev⟩

section DivisibilityLift

variable {p : ℕ} [hp : Fact p.Prime]

/-- Specializes `prime_eq_one_sub_cycZeta_pow_mul_unit` to `e = 1`: `p = (1 - ζ_p) ^ (p - 1) * u`.
-/
theorem prime_eq_one_sub_cycZeta_one_mul_unit :
    ∃ u : CycPow p 1, IsUnit u ∧
      (p : CycPow p 1) = (1 - cycZeta p 1) ^ (p - 1) * u := by
  have h := prime_eq_one_sub_cycZeta_pow_mul_unit (p := p) (e := 1) le_rfl
  rw [show p ^ (1 - 1) = 1 by simp, mul_one] at h
  exact h

/-- Cancels `(1 - cycZeta p 1) ^ t` from an equality in `CycPow p 1`. -/
theorem one_sub_cycZeta_pow_cancel (t : ℕ) {x y : CycPow p 1}
    (h : (1 - cycZeta p 1) ^ t * x = (1 - cycZeta p 1) ^ t * y) : x = y := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ', mul_assoc, mul_assoc] at h
    exact ih (sub_eq_zero.mp (one_sub_cycZeta_pow_mul_eq_zero hp.out.two_le le_rfl le_rfl dvd_rfl
      (by rw [pow_one, mul_sub, h, sub_self])))

/-- **Divisibility lifting from `ℤ[ζ_p]` to `ℤ`:** if `(1 - ζ_p) ^ k` divides `m` in `CycPow p 1`,
then `(p : ℤ) ^ ⌈k / (p - 1)⌉` divides `m` in `ℤ`. -/
theorem prime_pow_dvd_of_one_sub_cycZeta_pow_dvd_intCast
    (k : ℕ) (m : ℤ) (hdvd : (1 - cycZeta p 1) ^ k ∣ (m : CycPow p 1)) :
    (p : ℤ) ^ ((k + p - 2) / (p - 1)) ∣ m := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    have hp2 : 2 ≤ p := hp.out.two_le
    by_cases hk0 : k = 0
    · subst hk0
      rw [Nat.div_eq_of_lt (by omega), pow_zero]
      exact one_dvd m
    · have h1 : (1 - cycZeta p 1) ∣ (m : CycPow p 1) := by
        simpa only [pow_one] using (pow_dvd_pow (1 - cycZeta p 1) (by omega : 1 ≤ k)).trans hdvd
      obtain ⟨m', rfl⟩ := prime_dvd_of_one_sub_cycZeta_dvd_intCast h1
      by_cases hkp : k < p
      · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega), pow_one]
        exact dvd_mul_right _ _
      · obtain ⟨u, hu, hpu⟩ := prime_eq_one_sub_cycZeta_one_mul_unit (p := p)
        obtain ⟨z, hz⟩ := hdvd
        have hkpow : (1 - cycZeta p 1) ^ k =
            (1 - cycZeta p 1) ^ (p - 1) * (1 - cycZeta p 1) ^ (k - (p - 1)) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [Int.cast_mul, Int.cast_natCast, hpu, hkpow, mul_assoc, mul_assoc] at hz
        have hcancel := one_sub_cycZeta_pow_cancel (p - 1) hz
        obtain ⟨uinv, huinv⟩ := hu.exists_left_inv
        have hdvd' : (1 - cycZeta p 1) ^ (k - (p - 1)) ∣ (m' : CycPow p 1) :=
          ⟨uinv * z, by rw [← mul_left_comm, ← hcancel, ← mul_assoc, huinv, one_mul]⟩
        have hexp : (k + p - 2) / (p - 1) = (k - (p - 1) + p - 2) / (p - 1) + 1 := by
          rw [show k + p - 2 = (k - (p - 1) + p - 2) + (p - 1) by omega,
            Nat.add_div_right _ (by omega)]
        rw [hexp, pow_succ']
        exact mul_dvd_mul_left (p : ℤ) (ih (k - (p - 1)) (by omega) m' hdvd')

end DivisibilityLift

end Cslib.NumberTheory.BooleanAxKatz
