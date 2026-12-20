/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.SelfDual
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.Gleason
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mallows–Sloane Extremal Minimum-Weight Bounds for Self-Dual Codes

This module proves the Mallows–Sloane upper bounds on the minimum nonzero Hamming weight of
binary Type II, binary Type I, and ternary Type III self-dual linear codes via truncated polynomial
Bürmann–Lagrange inversion over `ℚ[X]` (with no `Real` or `Complex` imports):

* Binary Type II (`8 ≤ n`): `d ≤ 4 ⌊n / 24⌋ + 4` (`mallows_sloane_typeII_minWeight_le`).
* Binary Type I (`2 ≤ n`): `d ≤ 2 ⌊n / 8⌋ + 2` (`mallows_sloane_typeI_minWeight_le`).
* Ternary Type III (`4 ≤ n`): `d ≤ 3 ⌊n / 12⌋ + 3` (`mallows_sloane_typeIII_minWeight_le`).

## Main results

* `Cslib.Code.MacWilliamsGleason.mallows_sloane_typeII_minWeight_le`: Mallows–Sloane upper bound
  `4 * (n / 24) + 4` on the minimum nonzero weight of a Type II code (`8 ≤ n`).
* `Cslib.Code.MacWilliamsGleason.mallows_sloane_typeI_minWeight_le`: Mallows–Sloane upper bound
  `2 * (n / 8) + 2` on the minimum nonzero weight of a binary self-dual code (`2 ≤ n`).
* `Cslib.Code.MacWilliamsGleason.mallows_sloane_typeIII_minWeight_le`: Mallows–Sloane upper bound
  `3 * (n / 12) + 3` on the minimum nonzero weight of a ternary self-dual code (`4 ≤ n`).

## Implementation notes

Rather than working with formal power series or complex contour integrals, we work purely in `ℚ[X]`
modulo `X^k` (`CongMod k A B := X^k ∣ A - B`) with truncated Neumann inverses `pInv N p`.
Given the Gleason polynomial representation of `W_C(X, Y)`, extracting the degree-`n` slice under
`homEv : ℤ[X, Y] → ℚ[S][T]` yields a univariate identity
`W_t(X) = ∑_{b ≤ μ} c_b ψ_t^{m - r b} φ_t^b`.
If the first `μ = m / r` non-constant coefficients of `W_t` vanish, `extremal_coeff_pos` applies
truncated Bürmann–Lagrange differentiation to prove `W_t.coeff (μ + 1) > 0`, exhibiting a nonzero
codeword of weight `s * (μ + 1)`.

## References

* C. L. Mallows and N. J. A. Sloane, *An upper bound for self-dual codes*, Inform. and Control 22
  (1973).
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977].
-/

assert_not_exists Real

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset

universe u

/-! ### Truncated polynomial Bürmann–Lagrange extremal coefficient lemma -/

section CongModAPI

variable {k : ℕ} {A B D A₁ B₁ A₂ B₂ : Polynomial ℚ}

private def CongMod (k : ℕ) (A B : Polynomial ℚ) : Prop :=
  (Polynomial.X ^ k : Polynomial ℚ) ∣ A - B

private theorem congMod_iff_coeff (k : ℕ) (A B : Polynomial ℚ) :
    CongMod k A B ↔ ∀ j < k, A.coeff j = B.coeff j := by
  simp only [CongMod, Polynomial.X_pow_dvd_iff, Polynomial.coeff_sub, sub_eq_zero]

private theorem congMod_refl (k : ℕ) (A : Polynomial ℚ) : CongMod k A A := by
  simp [CongMod]

private theorem congMod_symm (h : CongMod k A B) : CongMod k B A := by
  rw [CongMod, ← neg_sub]
  exact h.neg_right

private theorem congMod_trans (h1 : CongMod k A B) (h2 : CongMod k B D) : CongMod k A D := by
  simpa only [CongMod, sub_add_sub_cancel] using dvd_add h1 h2

private theorem congMod_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : CongMod k₂ A B) : CongMod k₁ A B :=
  dvd_trans (pow_dvd_pow Polynomial.X hk) h

private theorem congMod_add (h1 : CongMod k A₁ B₁) (h2 : CongMod k A₂ B₂) :
    CongMod k (A₁ + A₂) (B₁ + B₂) := by
  simpa only [CongMod, add_sub_add_comm] using dvd_add h1 h2

private theorem congMod_mul (h1 : CongMod k A₁ B₁) (h2 : CongMod k A₂ B₂) :
    CongMod k (A₁ * A₂) (B₁ * B₂) := by
  have hsub : A₁ * A₂ - B₁ * B₂ = (A₁ - B₁) * A₂ + B₁ * (A₂ - B₂) := by ring
  rw [CongMod, hsub]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

private theorem congMod_pow (h : CongMod k A B) (e : ℕ) : CongMod k (A ^ e) (B ^ e) := by
  induction e with
  | zero => simpa using congMod_refl k 1
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact congMod_mul ih h

private theorem congMod_sum {ι : Type*} (s : Finset ι) {f g : ι → Polynomial ℚ}
    (h : ∀ i ∈ s, CongMod k (f i) (g i)) :
    CongMod k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [CongMod, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum h

private theorem congMod_X_mul (h : CongMod k A B) :
    CongMod (k + 1) (Polynomial.X * A) (Polynomial.X * B) := by
  rw [CongMod, ← mul_sub, pow_succ']
  exact mul_dvd_mul_left Polynomial.X h

private theorem congMod_derivative (h : CongMod (k + 1) A B) :
    CongMod k (Polynomial.derivative A) (Polynomial.derivative B) := by
  rw [congMod_iff_coeff] at h ⊢
  intro j hj
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, h (j + 1) (by omega)]

end CongModAPI

private noncomputable def pInv (N : ℕ) (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ j ∈ range N, (-Polynomial.X * p.divX) ^ j

private theorem congMod_mul_pInv (N : ℕ) {p : Polynomial ℚ} (hp : p.coeff 0 = 1) :
    CongMod N (p * pInv N p) 1 := by
  have hp_eq : p = -((-Polynomial.X * p.divX) - 1) := by
    have h := Polynomial.X_mul_divX_add p
    rw [hp, Polynomial.C_1] at h
    exact h.symm.trans (by ring)
  refine ⟨-((-p.divX) ^ N), ?_⟩
  rw [pInv]
  conv_lhs =>
    lhs
    lhs
    rw [hp_eq]
  rw [neg_mul, mul_geom_sum]
  ring

private theorem pInv_coeff_zero {N : ℕ} (hN : 1 ≤ N) {p : Polynomial ℚ} (hp : p.coeff 0 = 1) :
    (pInv N p).coeff 0 = 1 := by
  have h0 := (congMod_iff_coeff N _ _).mp (congMod_mul_pInv N hp) 0 (by omega)
  simpa [Polynomial.mul_coeff_zero, hp] using h0

private theorem lagrange_vanish_step {μ d : ℕ} (hd : 1 ≤ d) {g h : Polynomial ℚ}
    (hgh : CongMod (μ + 1) (g * h) 1) :
    CongMod (μ + 1)
      ((g + Polynomial.X * Polynomial.derivative g) * h ^ (d + 1))
      (h ^ d - Polynomial.C ((d : ℚ)⁻¹) * (Polynomial.X * Polynomial.derivative (h ^ d))) := by
  have hderiv : CongMod (μ + 1)
      (Polynomial.X * (Polynomial.derivative g * h + g * Polynomial.derivative h)) 0 := by
    simpa [Polynomial.derivative_mul] using congMod_X_mul (congMod_derivative hgh)
  have hpow_d : Polynomial.C ((d : ℚ)⁻¹) * (Polynomial.X * Polynomial.derivative (h ^ d)) =
      Polynomial.X * h ^ (d - 1) * Polynomial.derivative h := by
    rw [Polynomial.derivative_pow,
      show Polynomial.C ((d : ℚ)⁻¹) *
          (Polynomial.X * (Polynomial.C (d : ℚ) * h ^ (d - 1) * Polynomial.derivative h)) =
        (Polynomial.C ((d : ℚ)⁻¹) * Polynomial.C (d : ℚ)) *
          (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h) by ring,
      ← Polynomial.C_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Polynomial.C_1,
      one_mul]
  have hhd : h * h ^ (d - 1) = h ^ d := by
    simpa [Nat.sub_add_cancel hd] using (pow_succ' h (d - 1)).symm
  have hdiff :
      (g + Polynomial.X * Polynomial.derivative g) * h ^ (d + 1) -
        (h ^ d - Polynomial.X * h ^ (d - 1) * Polynomial.derivative h) =
      (g * h - 1) * (h ^ d - Polynomial.X * h ^ (d - 1) * Polynomial.derivative h) +
        (Polynomial.X * (Polynomial.derivative g * h + g * Polynomial.derivative h) - 0) *
          h ^ d := by
    rw [pow_succ, ← hhd]
    ring
  rw [CongMod, hpow_d, hdiff]
  exact dvd_add (dvd_mul_of_dvd_left hgh _) (dvd_mul_of_dvd_left hderiv _)

private theorem coeff_lagrange_vanish {d : ℕ} (hd : 1 ≤ d) (h : Polynomial ℚ) :
    (h ^ d - Polynomial.C ((d : ℚ)⁻¹) * (Polynomial.X * Polynomial.derivative (h ^ d))).coeff d =
      0 := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_derivative, Nat.cast_succ]
  have hne : (d' : ℚ) + 1 ≠ 0 := by positivity
  rw [mul_comm _ ((d' : ℚ) + 1), ← mul_assoc, inv_mul_cancel₀ hne, one_mul, sub_self]

private theorem coeff_mul_nonneg {P Q : Polynomial ℚ}
    (hP : ∀ i, 0 ≤ P.coeff i) (hQ : ∀ i, 0 ≤ Q.coeff i) (i : ℕ) :
    0 ≤ (P * Q).coeff i := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)

private theorem coeff_pow_nonneg {P : Polynomial ℚ} (hP : ∀ i, 0 ≤ P.coeff i) (k i : ℕ) :
    0 ≤ (P ^ k).coeff i := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg ih hP i

/-- Bürmann–Lagrange vanishing of the degree-`μ` coefficient of
`derivative (∑_{b ≤ μ} c_b u^b) * h^(μ + 1)` when `u = X * g` and `g * h ≡ 1 (mod X^(μ + 1))`. -/
private theorem lagrange_lhs_coeff_zero {μ : ℕ} {g h : Polynomial ℚ}
    (hgh : CongMod (μ + 1) (g * h) 1) (c : ℕ → ℚ) :
    (Polynomial.derivative (∑ b ∈ range (μ + 1), Polynomial.C (c b) * (Polynomial.X * g) ^ b) *
      h ^ (μ + 1)).coeff μ = 0 := by
  rw [Polynomial.derivative_sum, Finset.sum_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  cases b with
  | zero => simp
  | succ b' =>
    have hb_le : b' < μ := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hb)
    set d := μ - b'
    have hterm :
        Polynomial.derivative (Polynomial.C (c (b' + 1)) * (Polynomial.X * g) ^ (b' + 1)) *
            h ^ (μ + 1) =
          Polynomial.C (c (b' + 1) * ((b' + 1 : ℕ) : ℚ)) *
            (Polynomial.X ^ b' * (g * h) ^ b' *
              ((g + Polynomial.X * Polynomial.derivative g) * h ^ (d + 1))) := by
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Nat.add_sub_cancel,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        show μ + 1 = b' + (d + 1) by omega, pow_add h b' (d + 1), Polynomial.C_mul]
      ring
    rw [hterm, Polynomial.coeff_C_mul]
    have hc1 : CongMod (μ + 1) (Polynomial.X ^ b' * (g * h) ^ b') (Polynomial.X ^ b') := by
      simpa only [CongMod, mul_sub, one_pow, mul_one] using
        dvd_mul_of_dvd_right (congMod_pow hgh b') (Polynomial.X ^ b')
    have hcong := congMod_mul hc1 (lagrange_vanish_step (by omega : 1 ≤ d) hgh)
    rw [(congMod_iff_coeff (μ + 1) _ _).mp hcong μ (by omega), show μ = d + b' by omega,
      Polynomial.coeff_X_pow_mul, coeff_lagrange_vanish (by omega : 1 ≤ d) h, mul_zero]

/-- Derivative identity modulo `X^(μ + 1)` for `invΨ^m * (S^α * ψ^r)^(μ + 1)`. -/
private theorem congMod_derivative_pInv_pow {m r α μ e : ℕ} {ψ invΨ S : Polynomial ℚ}
    (hm : 1 ≤ m) (hψ_inv : CongMod (μ + 2) (ψ * invΨ) 1) (hexp_r : (m + 1) + e = r * (μ + 1)) :
    CongMod (μ + 1)
      (Polynomial.derivative (invΨ ^ m) * (S ^ α * ψ ^ r) ^ (μ + 1))
      (-Polynomial.C (m : ℚ) * (Polynomial.derivative ψ * (ψ ^ e * S ^ (α * (μ + 1))))) := by
  have hψ_inv_μ : CongMod (μ + 1) (ψ * invΨ) 1 := congMod_mono (by omega) hψ_inv
  have hinv_deriv :
      CongMod (μ + 1) (Polynomial.derivative invΨ) (-Polynomial.derivative ψ * invΨ ^ 2) := by
    have hd :
        CongMod (μ + 1) (Polynomial.derivative ψ * invΨ + ψ * Polynomial.derivative invΨ) 0 := by
      simpa [Polynomial.derivative_mul] using congMod_derivative hψ_inv
    have hdiff :
        Polynomial.derivative invΨ - (-Polynomial.derivative ψ * invΨ ^ 2) =
          invΨ * (Polynomial.derivative ψ * invΨ + ψ * Polynomial.derivative invΨ - 0) -
            (ψ * invΨ - 1) * Polynomial.derivative invΨ := by ring
    rw [CongMod, hdiff]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left hψ_inv_μ _)
  have hh_pow : (S ^ α * ψ ^ r) ^ (μ + 1) = S ^ (α * (μ + 1)) * (ψ ^ (m + 1) * ψ ^ e) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← hexp_r, pow_add]
  have hinv_pow : invΨ ^ (m - 1) * invΨ ^ 2 = invΨ ^ (m + 1) := by
    rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
  have hdiff :
      Polynomial.derivative (invΨ ^ m) * (S ^ α * ψ ^ r) ^ (μ + 1) -
        (-Polynomial.C (m : ℚ) * (Polynomial.derivative ψ * (ψ ^ e * S ^ (α * (μ + 1))))) =
      Polynomial.C (m : ℚ) * invΨ ^ (m - 1) *
          (Polynomial.derivative invΨ - (-Polynomial.derivative ψ * invΨ ^ 2)) *
          (S ^ α * ψ ^ r) ^ (μ + 1) -
        Polynomial.C (m : ℚ) * Polynomial.derivative ψ *
          ((ψ * invΨ) ^ (m + 1) - 1) * (ψ ^ e * S ^ (α * (μ + 1))) := by
    rw [Polynomial.derivative_pow, hh_pow, mul_pow, ← hinv_pow]
    ring
  rw [CongMod, hdiff]
  exact dvd_sub
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hinv_deriv _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (by simpa only [CongMod, one_pow] using congMod_pow hψ_inv_μ (m + 1)) _) _)

/-- Positivity of the degree-`μ` coefficient of `ψ' * ψ^e * (∑_{i ≤ μ} X^i)^K` for `K ≥ 1`. -/
private theorem extremal_pos_term_pos {μ e K : ℕ} (hK : 1 ≤ K) {ψ : Polynomial ℚ}
    (hψ0 : ψ.coeff 0 = 1) (hψ_nonneg : ∀ j, 0 ≤ ψ.coeff j) (hψ1 : 0 < ψ.coeff 1) :
    0 < (Polynomial.derivative ψ * (ψ ^ e *
      (∑ i ∈ range (μ + 1), (Polynomial.X : Polynomial ℚ) ^ i) ^ K)).coeff μ := by
  set S : Polynomial ℚ := ∑ i ∈ range (μ + 1), (Polynomial.X : Polynomial ℚ) ^ i
  have hS_coeff (t : ℕ) : S.coeff t = if t ≤ μ then 1 else 0 := by
    simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff]
  have hS_nonneg (i : ℕ) : 0 ≤ S.coeff i := by
    rw [hS_coeff]
    split_ifs <;> norm_num
  have hP_nonneg : ∀ i, 0 ≤ (Polynomial.derivative ψ * (ψ ^ e * S ^ (K - 1))).coeff i :=
    coeff_mul_nonneg
      (fun i => by
        rw [Polynomial.coeff_derivative]
        exact mul_nonneg (hψ_nonneg (i + 1)) (by positivity))
      (coeff_mul_nonneg (coeff_pow_nonneg hψ_nonneg e) (coeff_pow_nonneg hS_nonneg (K - 1)))
  have hP0 : (Polynomial.derivative ψ * (ψ ^ e * S ^ (K - 1))).coeff 0 = ψ.coeff 1 := by
    rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_derivative,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
    simp [← Polynomial.coeff_zero_eq_eval_zero, hψ0, hS_coeff]
  have hsplit : Polynomial.derivative ψ * (ψ ^ e * S ^ K) =
      (Polynomial.derivative ψ * (ψ ^ e * S ^ (K - 1))) * S := by
    rw [mul_assoc, mul_assoc, ← pow_succ, Nat.sub_add_cancel hK]
  rw [hsplit, Polynomial.coeff_mul]
  have hle := Finset.single_le_sum (f := fun x : ℕ × ℕ =>
      (Polynomial.derivative ψ * (ψ ^ e * S ^ (K - 1))).coeff x.1 * S.coeff x.2)
    (fun x _ => mul_nonneg (hP_nonneg x.1) (hS_nonneg x.2)) (by simp : (0, μ) ∈ antidiagonal μ)
  rw [hP0, hS_coeff μ, ite_eq_left le_rfl, mul_one] at hle
  exact lt_of_lt_of_le hψ1 hle

/-- Auxiliary Lagrange-inversion variable `u = X * (1 - X)^α * (pInv (m / r + 2) ψ)^r`. -/
private noncomputable def extremalU (m r α : ℕ) (ψ : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.X * ((1 - Polynomial.X) ^ α * pInv (m / r + 2) ψ ^ r)

/-- Auxiliary Gleason polynomial sum `∑_{b ≤ m / r} c_b ψ^{m - r b} (X (1 - X)^α)^b`. -/
private noncomputable def extremalW (m r α : ℕ) (ψ : Polynomial ℚ) (c : ℕ → ℚ) : Polynomial ℚ :=
  ∑ b ∈ range (m / r + 1),
    Polynomial.C (c b) * ψ ^ (m - r * b) * (Polynomial.X * (1 - Polynomial.X) ^ α) ^ b

private theorem extremalW_coeff_zero {m r α : ℕ} {ψ : Polynomial ℚ} (hψ0 : ψ.coeff 0 = 1)
    (c : ℕ → ℚ) : (extremalW m r α ψ c).coeff 0 = c 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, extremalW, Polynomial.eval_finsetSum,
    Finset.sum_range_succ', Finset.sum_eq_zero fun _ _ => by simp, zero_add]
  simp [← Polynomial.coeff_zero_eq_eval_zero, hψ0]

/-- Truncation congruence modulo `X^(m / r + 2)` relating the Lagrange-inversion expansion `W` to
`invΨ^m + W_{μ + 1} X^{μ + 1}`. -/
private theorem extremal_congMod_W {m r α : ℕ} (ψ : Polynomial ℚ) (hψ0 : ψ.coeff 0 = 1)
    (c : ℕ → ℚ) (hc0 : c 0 = 1)
    (hvanish : ∀ j ∈ Icc 1 (m / r), (extremalW m r α ψ c).coeff j = 0) :
    CongMod (m / r + 2)
      (∑ b ∈ range (m / r + 1), Polynomial.C (c b) * extremalU m r α ψ ^ b)
      (pInv (m / r + 2) ψ ^ m +
        Polynomial.C ((extremalW m r α ψ c).coeff (m / r + 1)) *
          Polynomial.X ^ (m / r + 1)) := by
  set μ := m / r
  set invΨ : Polynomial ℚ := pInv (μ + 2) ψ
  set u : Polynomial ℚ := extremalU m r α ψ
  set W : Polynomial ℚ := extremalW m r α ψ c
  have hψ_inv : CongMod (μ + 2) (ψ * invΨ) 1 := congMod_mul_pInv (μ + 2) hψ0
  have hW_lhs :
      CongMod (μ + 2) (W * invΨ ^ m) (∑ b ∈ range (μ + 1), Polynomial.C (c b) * u ^ b) := by
    dsimp only [W, extremalW]
    rw [Finset.sum_mul]
    refine congMod_sum (range (μ + 1)) fun b hb => ?_
    have hrb : r * b ≤ m := le_trans
      (Nat.mul_le_mul_left r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))) (Nat.mul_div_le m r)
    have hterm :
        Polynomial.C (c b) * ψ ^ (m - r * b) * (Polynomial.X * (1 - Polynomial.X) ^ α) ^ b *
            invΨ ^ m - Polynomial.C (c b) * u ^ b =
          Polynomial.C (c b) * u ^ b * ((ψ * invΨ) ^ (m - r * b) - 1) := by
      rw [show invΨ ^ m = invΨ ^ (m - r * b) * (invΨ ^ r) ^ b by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hrb]]
      dsimp only [u, extremalU, invΨ, μ]
      ring
    rw [CongMod, hterm]
    simpa only [one_pow] using dvd_mul_of_dvd_right (congMod_pow hψ_inv (m - r * b)) _
  have hW_trunc :
      CongMod (μ + 2) W (1 + Polynomial.C (W.coeff (μ + 1)) * Polynomial.X ^ (μ + 1)) := by
    rw [congMod_iff_coeff]
    intro j hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [W, Polynomial.coeff_X_pow, extremalW_coeff_zero hψ0, hc0]
    · rcases eq_or_ne j (μ + 1) with rfl | hjμ
      · simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
      · simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, hj0, hjμ,
          hvanish j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  have hX_inv : CongMod (μ + 2) (Polynomial.X ^ (μ + 1) * invΨ ^ m) (Polynomial.X ^ (μ + 1)) := by
    have hdvd : Polynomial.X ∣ invΨ ^ m - 1 := Polynomial.X_dvd_iff.mpr (by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [invΨ, ← Polynomial.coeff_zero_eq_eval_zero,
        pInv_coeff_zero (Nat.succ_le_succ (Nat.zero_le _)) hψ0])
    simpa only [CongMod, mul_sub, mul_one, pow_succ] using
      mul_dvd_mul_left (Polynomial.X ^ (μ + 1)) hdvd
  have hmul := congMod_mul hW_trunc (congMod_refl (μ + 2) (invΨ ^ m))
  rw [add_mul, one_mul, mul_assoc] at hmul
  exact congMod_trans (congMod_symm hW_lhs) (congMod_trans hmul
    (congMod_add (congMod_refl (μ + 2) _) (congMod_mul (congMod_refl (μ + 2) _) hX_inv)))

private theorem extremal_coeff_pos {m r α : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hα : 1 ≤ α)
    (ψ : Polynomial ℚ) (hψ0 : ψ.coeff 0 = 1) (hψ_nonneg : ∀ j, 0 ≤ ψ.coeff j)
    (hψ1 : 0 < ψ.coeff 1) (c : ℕ → ℚ) (hc0 : c 0 = 1)
    (hvanish : ∀ j ∈ Icc 1 (m / r), (extremalW m r α ψ c).coeff j = 0) :
    0 < (extremalW m r α ψ c).coeff (m / r + 1) := by
  set μ := m / r
  set W : Polynomial ℚ := extremalW m r α ψ c
  set invΨ : Polynomial ℚ := pInv (μ + 2) ψ
  set g : Polynomial ℚ := (1 - Polynomial.X) ^ α * invΨ ^ r
  set S : Polynomial ℚ := ∑ i ∈ range (μ + 1), (Polynomial.X : Polynomial ℚ) ^ i
  set h : Polynomial ℚ := S ^ α * ψ ^ r
  have hψ_inv : CongMod (μ + 2) (ψ * invΨ) 1 := congMod_mul_pInv (μ + 2) hψ0
  have hderiv_eq := congMod_mul
    (congMod_derivative (extremal_congMod_W (α := α) ψ hψ0 c hc0 hvanish))
    (congMod_refl (μ + 1) (h ^ (μ + 1)))
  have hS_inv : CongMod (μ + 1) ((1 - Polynomial.X) * S) 1 := ⟨-1, by
    rw [show (1 - Polynomial.X) * S = -((Polynomial.X - 1) * S) by ring, mul_geom_sum]
    ring⟩
  have hgh : CongMod (μ + 1) (g * h) 1 := by
    rw [show g * h = ((1 - Polynomial.X) * S) ^ α * (ψ * invΨ) ^ r by
      simp only [g, h, mul_pow]
      ring]
    simpa using congMod_mul (congMod_pow hS_inv α) (congMod_pow (congMod_mono (by omega) hψ_inv) r)
  have hh0 : (h ^ (μ + 1)).coeff 0 = 1 := by
    have hS0 : S.coeff 0 = 1 := by simp [S, Polynomial.coeff_X_pow]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [h, ← Polynomial.coeff_zero_eq_eval_zero, hS0, hψ0]
  have hexp_r : (m + 1) + (r - 1 - m % r) = r * (μ + 1) := by
    have := Nat.mod_lt m hr
    have : r * μ + m % r = m := Nat.div_add_mod m r
    rw [Nat.mul_succ]
    omega
  have hcoeff := (congMod_iff_coeff (μ + 1) _ _).mp hderiv_eq μ (by omega)
  change (Polynomial.derivative
      (∑ b ∈ range (μ + 1), Polynomial.C (c b) * (Polynomial.X * g) ^ b) *
        h ^ (μ + 1)).coeff μ =
    (Polynomial.derivative
      (invΨ ^ m + Polynomial.C (W.coeff (μ + 1)) * Polynomial.X ^ (μ + 1)) *
        h ^ (μ + 1)).coeff μ at hcoeff
  rw [lagrange_lhs_coeff_zero hgh c, Polynomial.derivative_add, add_mul, Polynomial.coeff_add,
    (congMod_iff_coeff (μ + 1) _ _).mp (congMod_derivative_pInv_pow hm hψ_inv hexp_r) μ (by omega),
    neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
    Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
    mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul'] at hcoeff
  simp only [le_refl, ↓reduceIte, Nat.sub_self, hh0, mul_one, Nat.cast_add, Nat.cast_one] at hcoeff
  have hpos : 0 < (m : ℚ) *
      (Polynomial.derivative ψ * (ψ ^ (r - 1 - m % r) * S ^ (α * (μ + 1)))).coeff μ :=
    mul_pos (Nat.cast_pos.mpr (by omega : 0 < m))
      (extremal_pos_term_pos (Nat.mul_pos hα (Nat.succ_pos μ)) hψ0 hψ_nonneg hψ1)
  exact (mul_pos_iff_of_pos_right (by positivity : (0 : ℚ) < (μ : ℚ) + 1)).mp (by linarith)

/-! ### Mallows–Sloane extremal minimum-weight bounds -/

section MinWeightExtraction

variable {F : Type u} [CommRing F] [Fintype F] [DecidableEq F] {n : ℕ}

private theorem weightCount_eq_zero_of_lt {w : ℕ} (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] (hw0 : w ≠ 0)
    (hmin : ∀ c ∈ C, c ≠ 0 → w < vecHammingWeight c) :
    weightCount C w = 0 := by
  rw [weightCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro c - ⟨hc, hcw⟩
  exact (hmin c hc fun h0 => hw0 (hcw ▸ h0 ▸ (vecHammingWeight_eq_zero_iff 0).mpr rfl)).ne' hcw

private theorem exists_codeword_of_weightCount_pos {w : ℕ} (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] (hw0 : 0 < w) (hpos : 0 < weightCount C w) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c = w := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hc
  exact ⟨c, hc.2.1, fun h0 => hw0.ne' (hc.2.2 ▸ h0 ▸ (vecHammingWeight_eq_zero_iff 0).mpr rfl),
    hc.2.2⟩

end MinWeightExtraction

private noncomputable def homEv : MvPolynomial (Fin 2) ℤ →+* Polynomial (Polynomial ℚ) :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial (Polynomial ℚ)))
    ![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X]

private theorem coeff_C_mul_X_pow_outer (A : Polynomial ℚ) (k m : ℕ) :
    (Polynomial.C A * (Polynomial.X : Polynomial (Polynomial ℚ)) ^ k).coeff m =
      if m = k then A else 0 := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> simp

private theorem coeff_homEv_homWeightEnum {F : Type u} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    (homEv (homWeightEnum C)).coeff n =
      ∑ w ∈ range (n + 1), Polynomial.C (weightCount C w : ℚ) * Polynomial.X ^ w := by
  rw [homWeightEnum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw_le : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  have hterm :
      homEv (MvPolynomial.C (weightCount C w : ℤ) *
          MvPolynomial.X 0 ^ (n - w) * MvPolynomial.X 1 ^ w) =
        Polynomial.C (Polynomial.C (weightCount C w : ℚ) * Polynomial.X ^ w) *
          (Polynomial.X : Polynomial (Polynomial ℚ)) ^ n := by
    conv_rhs =>
      arg 2
      rw [← Nat.sub_add_cancel hw_le]
    simp [homEv, mul_pow, pow_add]
    ring
  rw [hterm, coeff_C_mul_X_pow_outer]
  simp

private theorem homEv_aeval_monomial_coeff {d r s : ℕ} (ψ_mv φ_mv : MvPolynomial (Fin 2) ℤ)
    (ψ_t φ_t : Polynomial ℚ) (v : Fin 2 →₀ ℕ) (a : ℤ) (N : ℕ)
    (hψ_ev : homEv ψ_mv = Polynomial.C (Polynomial.expand ℚ s ψ_t) * Polynomial.X ^ d)
    (hφ_ev : homEv φ_mv = Polynomial.C (Polynomial.expand ℚ s φ_t) * Polynomial.X ^ (d * r)) :
    (homEv ((MvPolynomial.aeval ![ψ_mv, φ_mv]) (MvPolynomial.monomial v a))).coeff N =
      if N = d * v 0 + d * r * v 1 then
        Polynomial.C (a : ℚ) * (Polynomial.expand ℚ s ψ_t) ^ v 0 *
          (Polynomial.expand ℚ s φ_t) ^ v 1
      else 0 := by
  have hgather :
      homEv ((MvPolynomial.aeval ![ψ_mv, φ_mv]) (MvPolynomial.monomial v a)) =
        Polynomial.C (Polynomial.C (a : ℚ) * Polynomial.expand ℚ s ψ_t ^ v 0 *
            Polynomial.expand ℚ s φ_t ^ v 1) *
          Polynomial.X ^ (d * v 0 + d * r * v 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [hψ_ev, hφ_ev, mul_pow, pow_add, pow_mul]
    ring
  rw [hgather, coeff_C_mul_X_pow_outer]

private theorem coeff_homEv_aeval_gleason {d m r s : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (ψ_mv φ_mv P : MvPolynomial (Fin 2) ℤ) (ψ_t φ_t : Polynomial ℚ)
    (hψ_ev : homEv ψ_mv = Polynomial.C (Polynomial.expand ℚ s ψ_t) * Polynomial.X ^ d)
    (hφ_ev : homEv φ_mv = Polynomial.C (Polynomial.expand ℚ s φ_t) * Polynomial.X ^ (d * r)) :
    (homEv (MvPolynomial.aeval ![ψ_mv, φ_mv] P)).coeff (d * m) =
      Polynomial.expand ℚ s
        (∑ b ∈ range (m / r + 1),
          Polynomial.C (P.coeff (Finsupp.equivFunOnFinite.symm ![m - r * b, b]) : ℚ) *
            ψ_t ^ (m - r * b) * φ_t ^ b) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum, map_sum, Polynomial.finsetSum_coeff,
    Finset.sum_congr rfl fun v _ =>
      homEv_aeval_monomial_coeff ψ_mv φ_mv ψ_t φ_t v (P.coeff v) (d * m) hψ_ev hφ_ev,
    ← Finset.sum_filter]
  set idx : ℕ → Fin 2 →₀ ℕ := fun b => Finsupp.equivFunOnFinite.symm ![m - r * b, b]
  rw [map_sum, ← Finset.sum_filter_of_ne (p := fun b => idx b ∈ P.support) fun b _ hne =>
    by_contra fun h => hne (by
      have h0 : P.coeff (Finsupp.equivFunOnFinite.symm ![m - r * b, b]) = 0 :=
        MvPolynomial.notMem_support_iff.mp h
      simp [h0])]
  refine (Finset.sum_bij (fun b _ => idx b) ?_ ?_ ?_ fun _ _ => by
    simp only [map_mul, map_pow, Polynomial.expand_C]
    rfl).symm
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hb_r, hb_s⟩
    have hrb : r * b ≤ m := le_trans
      (Nat.mul_le_mul_left r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb_r))) (Nat.mul_div_le m r)
    refine Finset.mem_filter.mpr ⟨hb_s, ?_⟩
    change d * m = d * (m - r * b) + d * r * b
    rw [mul_assoc d r b, ← Nat.mul_add, Nat.sub_add_cancel hrb]
  · intro _ _ _ _ heq
    simpa [idx] using congrArg (fun v : Fin 2 →₀ ℕ => v 1) heq
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_s, hv_d⟩
    have hm_eq : v 0 + r * v 1 = m := Nat.mul_left_cancel hd (by
      rw [Nat.mul_add, ← mul_assoc, hv_d])
    have hv1_le : v 1 ≤ m / r := (Nat.le_div_iff_mul_le hr).mpr (by
      rw [mul_comm]
      omega)
    have hidx_v : idx (v 1) = v := Finsupp.ext (Fin.forall_fin_two.mpr ⟨by
      change m - r * v 1 = v 0
      omega, rfl⟩)
    exact ⟨v 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hidx_v.symm ▸ hv_s⟩, hidx_v⟩

private theorem minWeight_le_of_gleason {F : Type u} [CommRing F] [Fintype F] [DecidableEq F]
    {n d m r s α : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s) (hα : 1 ≤ α)
    (hn : n = d * m) (hbound : s * (m / r + 1) ≤ n)
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    (ψ_mv φ_mv P : MvPolynomial (Fin 2) ℤ)
    (hP : homWeightEnum C = MvPolynomial.aeval ![ψ_mv, φ_mv] P)
    (ψ_t : Polynomial ℚ) (hψ0 : ψ_t.coeff 0 = 1) (hψ_nonneg : ∀ j, 0 ≤ ψ_t.coeff j)
    (hψ1 : 0 < ψ_t.coeff 1)
    (hψ_ev : homEv ψ_mv = Polynomial.C (Polynomial.expand ℚ s ψ_t) * Polynomial.X ^ d)
    (hφ_ev :
      homEv φ_mv =
        Polynomial.C (Polynomial.expand ℚ s (Polynomial.X * (1 - Polynomial.X) ^ α)) *
          Polynomial.X ^ (d * r)) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ s * (m / r + 1) := by
  set coeffFn : ℕ → ℚ := fun b =>
    (P.coeff (Finsupp.equivFunOnFinite.symm ![m - r * b, b]) : ℚ)
  set W_t : Polynomial ℚ := extremalW m r α ψ_t coeffFn
  have hpoly_eq :
      ∑ w ∈ range (n + 1), Polynomial.C (weightCount C w : ℚ) * Polynomial.X ^ w =
        Polynomial.expand ℚ s W_t := by
    have h1 := congrArg (fun Q => (homEv Q).coeff n) hP
    rw [coeff_homEv_homWeightEnum C] at h1
    rw [h1, hn, coeff_homEv_aeval_gleason hd hr ψ_mv φ_mv P ψ_t _ hψ_ev hφ_ev]
    rfl
  have hWt_coeff (j : ℕ) (hsj : s * j ≤ n) : W_t.coeff j = (weightCount C (s * j) : ℚ) := by
    rw [← Polynomial.coeff_expand_mul' hs W_t j, ← hpoly_eq]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_of_le hsj,
      ↓reduceIte]
  have hc0 : coeffFn 0 = 1 := by
    rw [← extremalW_coeff_zero hψ0 coeffFn, hWt_coeff 0 (by simp), Nat.mul_zero, weightCount_zero C]
    norm_num
  by_contra hex
  have hmin (c) (hcC : c ∈ C) (hc0_ne : c ≠ 0) : s * (m / r + 1) < vecHammingWeight c :=
    lt_of_not_ge fun hle => hex ⟨c, hcC, hc0_ne, hle⟩
  have hvanish : ∀ j ∈ Icc 1 (m / r), W_t.coeff j = 0 := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj_le⟩
    have hsj_lt : s * j < s * (m / r + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hs
    rw [hWt_coeff j (le_trans hsj_lt.le hbound),
      weightCount_eq_zero_of_lt C (Nat.mul_ne_zero (by omega) (by omega))
        fun c hcC hc0_ne => lt_trans hsj_lt (hmin c hcC hc0_ne),
      Nat.cast_zero]
  have hpos_rat := extremal_coeff_pos hm hr hα ψ_t hψ0 hψ_nonneg hψ1 coeffFn hc0 hvanish
  rw [hWt_coeff (m / r + 1) hbound] at hpos_rat
  obtain ⟨c, hcC, hc0_ne, hcw⟩ := exists_codeword_of_weightCount_pos C
    (Nat.mul_pos hs (Nat.succ_pos _)) (Nat.cast_pos.mp hpos_rat)
  exact hex ⟨c, hcC, hc0_ne, hcw.le⟩

private theorem mallows_sloane_from_quad {F : Type u} [CommRing F] [Fintype F] [DecidableEq F]
    {d m r s α : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s) (hα : 1 ≤ α)
    (hbound : s * (m / r + 1) ≤ d * m) (C : Submodule F (Fin (d * m) → F))
    [DecidablePred (· ∈ C)] (ψ_mv φ_mv P : MvPolynomial (Fin 2) ℤ)
    (hP : homWeightEnum C = MvPolynomial.aeval ![ψ_mv, φ_mv] P)
    {a b : ℚ} (ha : 0 < a) (hb : 0 ≤ b)
    (hψ_ev : homEv ψ_mv =
      Polynomial.C (Polynomial.expand ℚ s
          (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2)) *
        Polynomial.X ^ d)
    (hφ_ev : homEv φ_mv =
      Polynomial.C (Polynomial.expand ℚ s (Polynomial.X * (1 - Polynomial.X) ^ α)) *
        Polynomial.X ^ (d * r)) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ s * (d * m / (d * r)) + s := by
  rw [Nat.mul_div_mul_left m r hd, show s * (m / r) + s = s * (m / r + 1) by ring]
  set ψ_t : Polynomial ℚ := 1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
  exact minWeight_le_of_gleason hd hm hr hs hα rfl hbound C ψ_mv φ_mv P hP ψ_t
    (by simp [ψ_t, Polynomial.coeff_X_pow])
    (fun j => by rcases j with _ | _ | _ | j <;> simp [ψ_t, Polynomial.coeff_one, ha.le, hb])
    (by simpa [ψ_t, Polynomial.coeff_one, Polynomial.coeff_X_pow] using ha)
    hψ_ev hφ_ev

/-- Mallows–Sloane extremal minimum-weight bound for Type II codes (Mallows–Sloane 1973): if
`8 ≤ n`, every Type II code has a nonzero codeword of weight at most `4 * (n / 24) + 4`. -/
theorem mallows_sloane_typeII_minWeight_le {n : ℕ} (hn : 8 ≤ n)
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : IsTypeIICode C) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ 4 * (n / 24) + 4 := by
  classical
  obtain ⟨⟨m, rfl⟩, ⟨P, hP, -⟩, -⟩ := gleason_typeII C hC
  refine mallows_sloane_from_quad (d := 8) (r := 3) (s := 4) (α := 4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) C gleasonPsi8 gleasonPhi24
    P hP (a := 14) (b := 1) (by norm_num) (by norm_num) ?_ ?_
  · simp [homEv, gleasonPsi8, map_ofNat]
    ring
  · simp [homEv, gleasonPhi24]
    ring

/-- Mallows–Sloane extremal minimum-weight bound for Type I binary self-dual codes
(Mallows–Sloane 1973): if `2 ≤ n`, every binary self-dual code has a nonzero codeword of weight
at most `2 * (n / 8) + 2`. -/
theorem mallows_sloane_typeI_minWeight_le {n : ℕ} (hn : 2 ≤ n)
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : IsSelfDualCode C) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ 2 * (n / 8) + 2 := by
  classical
  obtain ⟨⟨m, rfl⟩, -, ⟨P, hP, -⟩, -⟩ := gleason_typeI C hC
  refine mallows_sloane_from_quad (d := 2) (r := 4) (s := 2) (α := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) C gleasonPsi2 gleasonPhi8
    P hP (a := 1) (b := 0) (by norm_num) (by norm_num) ?_ ?_
  · simp [homEv, gleasonPsi2]
    ring
  · simp [homEv, gleasonPhi8]
    ring

/-- Mallows–Sloane extremal minimum-weight bound for Type III ternary self-dual codes
(Mallows–Sloane 1973): if `4 ≤ n`, every ternary self-dual code has a nonzero codeword of weight
at most `3 * (n / 12) + 3`. -/
theorem mallows_sloane_typeIII_minWeight_le {n : ℕ} (hn : 4 ≤ n)
    (C : Submodule (ZMod 3) (Fin n → ZMod 3)) (hC : IsSelfDualCode C) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ 3 * (n / 12) + 3 := by
  classical
  obtain ⟨⟨m, rfl⟩, -, ⟨P, hP, -⟩, -⟩ := gleason_typeIII C hC
  refine mallows_sloane_from_quad (d := 4) (r := 3) (s := 3) (α := 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) C gleasonPsi4 gleasonPhi12
    P hP (a := 8) (b := 0) (by norm_num) (by norm_num) ?_ ?_
  · simp [homEv, gleasonPsi4, map_ofNat]
    ring
  · simp [homEv, gleasonPhi12]
    ring

end Cslib.Code.MacWilliamsGleason
