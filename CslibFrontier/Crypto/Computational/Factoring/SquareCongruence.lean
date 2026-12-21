/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.ModEq

/-!
# Factoring from a square congruence

If `x ^ 2 ≡ y ^ 2 [MOD N]` with `x ≢ ±y [MOD N]`, then `gcd(x ± y, N)` is a proper factor of `N`
([Boneh–Shoup, §16.4.1, p. 697][BonehShoup2023]); with `y = 1`, a nontrivial square root of `1`
modulo `N` gives a proper factor ([Arora–Barak, Lemma 20.24][AroraBarak07]). These lemmas need no
machine model, so they live here for reuse by the RSA key-recovery reductions, the `TFNP`
factoring classes and Shor's reduction from factoring to order finding.

## Main results

* `Cslib.Crypto.gcd_sub_proper_of_sq_modEq`, `Cslib.Crypto.gcd_add_proper_of_sq_modEq`:
  factoring from `x ^ 2 ≡ y ^ 2 [MOD N]`.
* `Cslib.Crypto.gcd_sub_one_proper_of_sq_modEq_one`,
  `Cslib.Crypto.gcd_add_one_proper_of_sq_modEq_one`: factoring from a nontrivial square root of
  `1`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], §16.4.1
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak07], Lemma 20.24
-/

public section

namespace Cslib.Crypto

/-- If `N > 1` divides `a * b` without dividing either `a` or `b`, then `gcd(a, N)` is a proper
factor of `N`. -/
private theorem proper_gcd_of_dvd_mul {N a b : ℕ} (hN : 1 < N) (hdvd : N ∣ a * b)
    (ha : ¬ N ∣ a) (hb : ¬ N ∣ b) : 1 < Nat.gcd a N ∧ Nat.gcd a N < N :=
  ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨(Nat.gcd_pos_of_pos_right a (by omega)).ne',
      fun h1 => hb (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm h1) hdvd)⟩,
    lt_of_le_of_ne (Nat.gcd_le_right a (by omega)) fun h => ha (h ▸ Nat.gcd_dvd_left a N)⟩

/-- If `x ^ 2 ≡ y ^ 2 [MOD N]` and `x ≢ y [MOD N]`, then `1 < N`. -/
private theorem one_lt_of_sq_modEq {N x y : ℕ} (hsq : x ^ 2 ≡ y ^ 2 [MOD N])
    (hsub : ¬ x ≡ y [MOD N]) : 1 < N := by
  rcases N with _ | _ | N
  · exact absurd (Nat.modEq_zero_iff.mpr
      (Nat.pow_left_injective two_ne_zero (Nat.modEq_zero_iff.mp hsq))) hsub
  · exact absurd Nat.modEq_one hsub
  · omega

/-- If `y ≤ x` and `x ^ 2 ≡ y ^ 2 [MOD N]`, then `N ∣ (x - y) * (x + y)`. -/
private theorem dvd_sub_mul_add_of_sq_modEq {N x y : ℕ} (hyx : y ≤ x)
    (hsq : x ^ 2 ≡ y ^ 2 [MOD N]) : N ∣ (x - y) * (x + y) :=
  mul_comm (x + y) (x - y) ▸ Nat.pow_two_sub_pow_two x y ▸
    (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hyx 2)).mp hsq.symm

/-- **Square-congruence factoring (`gcd(x - y, N)`)**: for any `N` and `y ≤ x`, if
`x ^ 2 ≡ y ^ 2 [MOD N]`, `x ≢ y [MOD N]`, and `x + y ≢ 0 [MOD N]`, then `gcd(x - y, N)` is a
proper factor of `N` [Boneh–Shoup, §16.4.1, p. 697][BonehShoup2023]. -/
theorem gcd_sub_proper_of_sq_modEq {N x y : ℕ} (hyx : y ≤ x)
    (hsq : x ^ 2 ≡ y ^ 2 [MOD N]) (hsub : ¬ x ≡ y [MOD N]) (hadd : ¬ x + y ≡ 0 [MOD N]) :
    1 < Nat.gcd (x - y) N ∧ Nat.gcd (x - y) N < N :=
  proper_gcd_of_dvd_mul (one_lt_of_sq_modEq hsq hsub) (dvd_sub_mul_add_of_sq_modEq hyx hsq)
    (fun h => hsub ((Nat.modEq_iff_dvd' hyx).mpr h).symm)
    (fun h => hadd (Nat.modEq_zero_iff_dvd.mpr h))

/-- **Square-congruence factoring (`gcd(x + y, N)`)**: for any `N`, `x`, and `y`, if
`x ^ 2 ≡ y ^ 2 [MOD N]`, `x ≢ y [MOD N]`, and `x + y ≢ 0 [MOD N]`, then `gcd(x + y, N)` is a
proper factor of `N` [Boneh–Shoup, §16.4.1, p. 697][BonehShoup2023]. -/
theorem gcd_add_proper_of_sq_modEq {N x y : ℕ} (hsq : x ^ 2 ≡ y ^ 2 [MOD N])
    (hsub : ¬ x ≡ y [MOD N]) (hadd : ¬ x + y ≡ 0 [MOD N]) :
    1 < Nat.gcd (x + y) N ∧ Nat.gcd (x + y) N < N := by
  wlog hyx : y ≤ x generalizing x y
  · exact add_comm y x ▸ this hsq.symm (hsub ·.symm) (add_comm x y ▸ hadd) (by omega)
  exact proper_gcd_of_dvd_mul (one_lt_of_sq_modEq hsq hsub)
    (mul_comm (x - y) (x + y) ▸ dvd_sub_mul_add_of_sq_modEq hyx hsq)
    (fun h => hadd (Nat.modEq_zero_iff_dvd.mpr h))
    (fun h => hsub ((Nat.modEq_iff_dvd' hyx).mpr h).symm)

/-- **Nontrivial square root of `1` gives a proper factor (`gcd(y - 1, N)`)**: for any `N` and `y`,
if `y ^ 2 ≡ 1 [MOD N]`, `y ≢ 1 [MOD N]`, and `y + 1 ≢ 0 [MOD N]`, then `gcd(y - 1, N)` is a proper
factor of `N` [Arora–Barak, Lemma 20.24][AroraBarak07]. -/
theorem gcd_sub_one_proper_of_sq_modEq_one {N y : ℕ} (hsq : y ^ 2 ≡ 1 [MOD N])
    (hone : ¬ y ≡ 1 [MOD N]) (hneg : ¬ y + 1 ≡ 0 [MOD N]) :
    1 < Nat.gcd (y - 1) N ∧ Nat.gcd (y - 1) N < N := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · have hN := one_lt_of_sq_modEq ((Nat.one_pow 2).symm ▸ hsq) hone
    simp [Nat.ModEq, Nat.mod_eq_of_lt hN] at hsq
  · exact gcd_sub_proper_of_sq_modEq hy ((Nat.one_pow 2).symm ▸ hsq) hone hneg

/-- **Nontrivial square root of `1` gives a proper factor (`gcd(y + 1, N)`)**: for any `N` and `y`,
if `y ^ 2 ≡ 1 [MOD N]`, `y ≢ 1 [MOD N]`, and `y + 1 ≢ 0 [MOD N]`, then `gcd(y + 1, N)` is a proper
factor of `N` [Arora–Barak, Lemma 20.24][AroraBarak07]. -/
theorem gcd_add_one_proper_of_sq_modEq_one {N y : ℕ} (hsq : y ^ 2 ≡ 1 [MOD N])
    (hone : ¬ y ≡ 1 [MOD N]) (hneg : ¬ y + 1 ≡ 0 [MOD N]) :
    1 < Nat.gcd (y + 1) N ∧ Nat.gcd (y + 1) N < N :=
  gcd_add_proper_of_sq_modEq ((Nat.one_pow 2).symm ▸ hsq) hone hneg

end Cslib.Crypto
