/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.Cartier
import CslibFrontier.Foundations.RingTheory.LaurentSeries

/-!
# Cartier on a change of parameter

Section 18 of [OpenAI2026HamiltonianPermanent] uses the inverse Cartier rule
for a differential written in another coordinate. We first differentiate a universal
lift of the Laurent series in characteristic zero, cancel the factor `p`
there, and then specialize its coefficients.

`exists_frobenius_expansion` groups the exponents modulo `p`. The parameter rules
`cartier_parameter_zpow` and `cartier_parameter_zpow_iterate` allow integer powers,
including poles. The one-variable pullback identity `cartier_map` holds for all Laurent
field embeddings between perfect coefficient fields of the same exponential characteristic.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 18, proof of the Cartier formula][OpenAI2026HamiltonianPermanent]
-/

public section

namespace LaurentSeries

open HahnSeries Finset Cslib.RingTheory.LaurentSeries
open scoped LaurentSeries

variable {R : Type*} [CommRing R]

private noncomputable def euler (f : R⸨X⸩) : R⸨X⸩ where
  coeff j := (j : R) * f.coeff j
  isPWO_support' := f.isPWO_support.mono (fun j hj h => hj (by simp [h]))

private theorem euler_coeff (f : R⸨X⸩) (i : ℤ) :
    (euler f).coeff i = (i : R) * f.coeff i := rfl

private theorem euler_mul (x y : R⸨X⸩) :
    euler (x * y) = euler x * y + x * euler y := by
  have hs (f : R⸨X⸩) : (euler f).support ⊆ f.support :=
    fun j hj h => hj (by rw [euler_coeff, h, mul_zero])
  ext i
  rw [euler_coeff, coeff_mul, Finset.mul_sum, coeff_add,
    coeff_mul_left' x.isPWO_support (hs x), coeff_mul_right' y.isPWO_support (hs y),
    ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have ht' := (mem_antidiagonal.mp ht).2.2
  rw [euler_coeff, euler_coeff, ← ht', Int.cast_add]
  ring

private theorem euler_eq (f : R⸨X⸩) : euler f = derivative R f * single 1 1 := by
  ext j
  simp [euler_coeff, coeff_mul_single, derivative_apply, zsmul_eq_mul]

end LaurentSeries

namespace Cslib.ForMathlib.LaurentSeries

open _root_.LaurentSeries HahnSeries Finset Cslib.RingTheory.LaurentSeries
open scoped LaurentSeries

variable {R : Type*} [CommRing R]

/-- The ordinary Laurent-series derivative satisfies the product rule. -/
theorem derivative_mul (x y : R⸨X⸩) :
    derivative R (x * y) = derivative R x * y + x * derivative R y := by
  have h := euler_mul x y
  rw [euler_eq, euler_eq, euler_eq] at h
  ext i
  have hh := congrArg (fun f : R⸨X⸩ => f.coeff (i + 1)) h
  rw [mul_right_comm ((derivative R) x), ← mul_assoc x, coeff_add,
    coeff_mul_single_add, coeff_mul_single_add, coeff_mul_single_add] at hh
  simpa only [coeff_add, mul_one] using hh

end Cslib.ForMathlib.LaurentSeries

namespace LaurentSeries

open HahnSeries Finset Cslib.RingTheory.LaurentSeries
open Cslib.ForMathlib.LaurentSeries (derivative_mul)
open scoped LaurentSeries

variable {R : Type*} [CommRing R]

private theorem euler_pow_succ (x : R⸨X⸩) (m : ℕ) :
    euler (x ^ (m + 1)) = (m + 1 : ℕ) * x ^ m * euler x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ x (m + 1), euler_mul, ih, pow_succ]
    push_cast
    ring

private theorem coeff_pow_derivative_lift {S : Type*} [CommRing S] [IsDomain S] [CharZero S]
    (x : S⸨X⸩) {p : ℕ} (hp : 0 < p) (j : ℤ) :
    (x ^ (p - 1) * euler x).coeff ((p : ℤ) * j) = (j : S) * (x ^ p).coeff ((p : ℤ) * j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h := congrArg (fun f : S⸨X⸩ => f.coeff (((m + 1 : ℕ) : ℤ) * j)) (euler_pow_succ x m)
  rw [mul_assoc, ← nsmul_eq_mul (m + 1) (x ^ m * euler x), coeff_nsmul, Pi.smul_apply,
    nsmul_eq_mul] at h
  simp only [euler_coeff, Int.cast_mul, Int.cast_natCast] at h
  change (x ^ m * euler x).coeff (((m + 1 : ℕ) : ℤ) * j) = _
  apply mul_left_cancel₀ (show ((m + 1 : ℕ) : S) ≠ 0 by exact_mod_cast hp.ne')
  linear_combination -h

private theorem coeff_pow_euler (x : R⸨X⸩) {p : ℕ} (hp : 0 < p) (j : ℤ) :
    (x ^ (p - 1) * euler x).coeff ((p : ℤ) * j) = (j : R) * (x ^ p).coeff ((p : ℤ) * j) := by
  classical
  let A := MvPolynomial ℤ ℤ
  let φ : A →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) x.coeff
  let X : A⸨X⸩ :=
    ⟨fun i => if x.coeff i = 0 then 0 else MvPolynomial.X i,
      x.isPWO_support.mono (fun i hi h => hi (by simp [h]))⟩
  have hφ : mapHom φ X = x := by
    ext i
    change φ (if x.coeff i = 0 then 0 else MvPolynomial.X i) = x.coeff i
    split_ifs with h
    · simp [h]
    · exact MvPolynomial.eval₂_X ..
  have he : mapHom φ (euler X) = euler x := by
    ext i
    rw [coeff_mapHom, euler_coeff, map_mul, map_intCast, ← coeff_mapHom, hφ, euler_coeff]
  have h := congrArg φ (coeff_pow_derivative_lift X hp j)
  rwa [map_mul, map_intCast, ← coeff_mapHom, ← coeff_mapHom, map_mul, map_pow, map_pow,
    hφ, he] at h

variable {k : Type*} [Field k] (p : ℕ) [ExpChar k p] [PerfectRing k p]

private theorem coeff_frobenius_mul (f : k⸨X⸩) (j : ℤ) :
    (f ^ p).coeff ((p : ℤ) * j) = f.coeff j ^ p := by
  have hm : cartier p 1 (single (-1) (1 : k)) = single (-1) 1 := by
    ext i
    have hp : 0 < (p : ℤ) := by exact_mod_cast expChar_pos k p
    by_cases hi : i = -1
    · subst i
      simp
    · have hne : (p : ℤ) * (i + 1) - 1 ≠ -1 := by
        intro h
        have hmul : (p : ℤ) * (i + 1) = 0 := by omega
        have := (mul_eq_zero.mp hmul).resolve_left hp.ne'
        omega
      simp [coeff_single_of_ne, hne, hi]
  have h := congrArg (fun g : k⸨X⸩ => g.coeff (j - 1)) (cartier_pow_mul p 1 f (single (-1) 1))
  simp only [pow_one, hm, coeff_cartier, sub_add_cancel, coeff_mul_single, mul_one] at h
  have h' := congrArg (iterateFrobeniusEquiv k p 1) h
  simpa [frobenius_def] using h'

private theorem coeff_frobenius_of_not_dvd (f : k⸨X⸩) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    (f ^ p).coeff n = 0 := by
  have hz : cartier p 1 (single (-n - 1) (1 : k)) = 0 := by
    ext i
    have hi : (p : ℤ) * (i + 1) - 1 ≠ -n - 1 := by
      intro h
      exact hn ⟨-(i + 1), by linarith only [h]⟩
    simp [coeff_single_of_ne hi]
  have h := congrArg (fun g : k⸨X⸩ => g.coeff (-1)) (cartier_pow_mul p 1 f (single (-n - 1) 1))
  simpa [hz, coeff_mul_single, show (-1 : ℤ) - (-n - 1) = n by ring] using h

/-- The exponents modulo `p` give a finite expansion of any Laurent series over the
subfield of Frobenius powers. -/
theorem exists_frobenius_expansion (f : k⸨X⸩) :
    ∃ a : Fin p → k⸨X⸩, f = ∑ r, a r ^ p * (single 1 (1 : k)) ^ (r : ℕ) := by
  have hp : 0 < (p : ℤ) := by exact_mod_cast expChar_pos k p
  let a (r : Fin p) := cartier p 1 (f * single ((p : ℤ) - 1 - r) 1)
  refine ⟨a, ?_⟩
  ext n
  let r : Fin p := ⟨(n % p).toNat, by
    have := Int.emod_nonneg n hp.ne'
    have := Int.emod_lt_of_pos n hp
    omega⟩
  have hr : (r : ℤ) = n % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single r]
  · have he : n - (r : ℤ) = p * (n / p) := by
      rw [hr]
      have := Int.emod_add_mul_ediv n p
      omega
    simp only [single_pow, nsmul_eq_mul, mul_one, one_pow, coeff_mul_single, he,
      coeff_frobenius_mul, a, coeff_cartier, pow_one]
    have ha (c : k) : ((iterateFrobeniusEquiv k p 1).symm c) ^ p = c := by
      simpa only [iterateFrobeniusEquiv_def, pow_one] using
        (iterateFrobeniusEquiv k p 1).apply_symm_apply c
    rw [ha]
    congr 1
    linarith only [he]
  · intro b _ hb
    have hnd : ¬(p : ℤ) ∣ n - (b : ℤ) := by
      intro hd
      have he := Int.modEq_iff_dvd.mpr hd
      change (b : ℤ) % p = n % p at he
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast b.isLt), ← hr] at he
      exact hb (Fin.ext (by exact_mod_cast he))
    simp only [single_pow, nsmul_eq_mul, mul_one, one_pow, coeff_mul_single,
      coeff_frobenius_of_not_dvd p _ _ hnd]
  · simp

/-- Under any Laurent change of parameter `t`, Cartier sends `t^(p-1) dt` to `dt`. -/
theorem cartier_parameter_derivative (t : k⸨X⸩) :
    cartier p 1 (t ^ (p - 1) * derivative k t) = derivative k t := by
  ext i
  rw [coeff_cartier, pow_one]
  apply (iterateFrobeniusEquiv k p 1).injective
  rw [RingEquiv.apply_symm_apply]
  have h := coeff_pow_euler t (expChar_pos k p) (i + 1)
  rw [euler_eq, ← mul_assoc, coeff_mul_single, mul_one, coeff_frobenius_mul] at h
  rw [h]
  simp only [derivative_apply, hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right,
    zsmul_eq_mul, map_mul, map_intCast, iterateFrobeniusEquiv_def, pow_one]

/-- The derivative of an integral power of a nonzero Laurent series. -/
theorem derivative_zpow (t : k⸨X⸩) (ht : t ≠ 0) (n : ℤ) :
    derivative k (t ^ n) = (n : k⸨X⸩) * (t ^ (n - 1) * derivative k t) := by
  let L : ℤ →+ k⸨X⸩ :=
    { toFun i := derivative k (t ^ i) / t ^ i
      map_zero' := by
        simp only [zpow_zero, div_one]
        have h := derivative_mul (R := k) 1 1
        simp only [mul_one, one_mul] at h
        exact (add_eq_left.mp h.symm)
      map_add' i j := by
        rw [zpow_add₀ ht, derivative_mul]
        field_simp [zpow_ne_zero _ ht] }
  have h : L n = n • L 1 := by simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using L.map_zsmul n 1
  change derivative k (t ^ n) / t ^ n = n • (derivative k (t ^ (1 : ℤ)) / t ^ (1 : ℤ)) at h
  rw [zpow_one, zsmul_eq_mul] at h
  rw [zpow_sub₀ ht, zpow_one]
  field_simp [ht, zpow_ne_zero _ ht] at h ⊢
  linear_combination h

/-- Cartier in any nonzero parameter reads the exponent class `-1` modulo the
exponential characteristic, allowing poles as well as regular powers. -/
theorem cartier_parameter_zpow (t : k⸨X⸩) (ht : t ≠ 0) (n : ℤ) :
    cartier p 1 (t ^ n * derivative k t) =
      if (p : ℤ) ∣ n + 1 then t ^ ((n + 1) / p - 1) * derivative k t else 0 := by
  split_ifs with hd
  · obtain ⟨m, hm⟩ := hd
    have hp : 0 < (p : ℤ) := by exact_mod_cast expChar_pos k p
    rw [hm, Int.mul_ediv_cancel_left _ hp.ne']
    have hpow : t ^ n = (t ^ (m - 1)) ^ p * t ^ (p - 1) := by
      rw [← zpow_natCast (t ^ (m - 1)), ← zpow_mul, ← zpow_natCast t, ← zpow_add₀ ht]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      linarith only [hm]
    rw [hpow, mul_assoc]
    simpa only [pow_one, cartier_parameter_derivative] using
      cartier_pow_mul p 1 (t ^ (m - 1)) (t ^ (p - 1) * derivative k t)
  · have : CharP k p := by
      cases ‹ExpChar k p› with
      | zero => simp at hd
      | prime => assumption
    have hc : ((n + 1 : ℤ) : k) ≠ 0 := mt (CharP.intCast_eq_zero_iff k p _).mp hd
    have h := cartier_derivative p 1 Nat.zero_lt_one (t ^ (n + 1))
    rw [derivative_zpow t ht, add_sub_cancel_right, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (fun hz => hc (by
      have h' := congrArg (fun f : k⸨X⸩ => f.coeff 0) hz
      simpa only [← map_intCast (C : k →+* k⸨X⸩), C_apply, coeff_single_same, coeff_zero] using h'))

/-- Iterated Cartier in the parameter `t` reads exactly the Laurent exponents that are
`-1` modulo `p^u`, without assuming that `t` is the formal series variable. -/
theorem cartier_parameter_zpow_iterate (u : ℕ) (t : k⸨X⸩) (ht : t ≠ 0) (n : ℤ) :
    cartier p u (t ^ n * derivative k t) =
      if (p : ℤ) ^ u ∣ n + 1 then t ^ ((n + 1) / (p : ℤ) ^ u - 1) * derivative k t
      else 0 := by
  have hp : 0 < (p : ℤ) := by exact_mod_cast expChar_pos k p
  induction u generalizing n with
  | zero =>
    simp only [pow_zero, one_dvd, ↓reduceIte, Int.ediv_one, add_sub_cancel_right]
    exact cartier_zero_apply ..
  | succ u ih =>
    rw [cartier_succ, cartier_parameter_zpow p t ht, pow_succ']
    by_cases hd : (p : ℤ) ∣ n + 1
    · obtain ⟨m, hm⟩ := hd
      rw [ite_eq_left (show (p : ℤ) ∣ n + 1 from ⟨m, hm⟩), hm, Int.mul_ediv_cancel_left _ hp.ne',
        ih, sub_add_cancel]
      simp only [mul_dvd_mul_iff_left hp.ne']
      rw [mul_comm (p : ℤ) m, mul_comm (p : ℤ) ((p : ℤ) ^ u), Int.mul_ediv_mul_of_pos_left _ _ hp]
    · rw [ite_eq_right hd, map_zero, ite_eq_right (fun h => hd ((dvd_mul_right _ _).trans h))]

private theorem cartier_expansion (t : k⸨X⸩) (ht : t ≠ 0) (a : Fin p → k⸨X⸩) :
    cartier p 1 ((∑ r, a r ^ p * t ^ (r : ℕ)) * derivative k t) =
      a ⟨p - 1, by have := expChar_pos k p; omega⟩ * derivative k t := by
  have hp := expChar_pos k p
  let last : Fin p := ⟨p - 1, by omega⟩
  have hstep (r : Fin p) :
      cartier p 1 ((a r ^ p * t ^ (r : ℕ)) * derivative k t) =
        a r * cartier p 1 (t ^ (r : ℕ) * derivative k t) := by
    simpa only [pow_one, mul_assoc] using cartier_pow_mul p 1 (a r) (t ^ (r : ℕ) * derivative k t)
  rw [sum_mul, map_sum, sum_eq_single last]
  · rw [hstep]
    exact congrArg (a last * ·) (cartier_parameter_derivative p t)
  · intro r _ hr
    have hnd : ¬(p : ℤ) ∣ ((r : ℕ) : ℤ) + 1 := by
      intro hd
      have hd' : p ∣ (r : ℕ) + 1 := by exact_mod_cast hd
      have := Nat.le_of_dvd (Nat.succ_pos _) hd'
      exact hr (Fin.ext (by dsimp [last]; omega))
    rw [hstep, ← zpow_natCast t, cartier_parameter_zpow p t ht, ite_eq_right hnd, mul_zero]
  · simp

/-- Cartier commutes with field embeddings after pulling back the differential by the
image of the local parameter. The embedding may be ramified or inseparable. -/
theorem cartier_map {K : Type*} [Field K] [ExpChar K p]
    [PerfectRing K p] (φ : k⸨X⸩ →+* K⸨X⸩) (u : ℕ) (f : k⸨X⸩) :
    let t := φ (single 1 1)
    cartier p u (φ f * derivative K t) = φ (cartier p u f) * derivative K t := by
  let T : k⸨X⸩ := single 1 1
  let t := φ T
  have hT : T ≠ 0 := single_ne_zero one_ne_zero
  have ht : t ≠ 0 := φ.injective.ne hT |>.trans_eq (map_zero φ)
  have hdT : derivative k T = 1 := by simp [T, hasseDeriv_single]
  have step (g : k⸨X⸩) :
      cartier p 1 (φ g * derivative K t) = φ (cartier p 1 g) * derivative K t := by
    obtain ⟨a, ha⟩ := exists_frobenius_expansion p g
    have hsrc := cartier_expansion p T hT a
    rw [← ha, hdT, mul_one, mul_one] at hsrc
    have htgt := cartier_expansion p t ht (φ ∘ a)
    rw [hsrc, ha, map_sum]
    simpa only [map_mul, map_pow, Function.comp_apply, t, T] using htgt
  change cartier p u (φ f * derivative K t) = φ (cartier p u f) * derivative K t
  induction u generalizing f with
  | zero => simp only [cartier_zero_apply]
  | succ u ih => rw [cartier_succ, cartier_succ p u f, step, ih]

end LaurentSeries
