/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate (Mathlib, Lagrange inversion for a fixed point of a polynomial)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lagrange inversion for a fixed point of a polynomial

Let `R` be a commutative algebra over a field `F` of characteristic zero, `J` an ideal of `R`
and `G ∈ R[y]` a polynomial whose coefficients of `1` and `y` lie in `J`. If `f ∈ J` is a fixed
point of `G`, that is `G (f) = f`, then

`f ≡ ∑ m ∈ {1, …, N}, (1 / m) [y ^ (m - 1)] G ^ m   (mod J ^ e)`   whenever `2 e ≤ N`

(`Polynomial.sub_sum_coeff_pow_mem_of_eval_eq`), where `[y ^ j] Q` is the coefficient of `y ^ j`
in `Q`. So the fixed point is given, to any order, by coefficients of powers of `G`. This is the
Lagrange inversion formula in its implicit form ([Stanley1999, Theorem 5.4.2 and
Exercise 5.59]), stated with the `J`-adic error made explicit instead of with power series, and
it is the description of power-series roots that Bhattacharjee, Kumar, Rai, Ramanathan,
Saptharishi and Saraf [BhattacharjeeEtAl2025, Corollary 3.3] derive from a theorem of
Furstenberg.

More generally, for every polynomial `H`
(`Polynomial.sum_coeff_mul_pow_sub_eval_mem`, the Lagrange–Good form):

`H (f) ≡ ∑ n ∈ {0, …, N}, [y ^ n] (H (1 - G') G ^ n)   (mod J ^ e)`.

## Proof

The proof is finite and uses no power series. Write `T (Q) = ∑ n ≤ N, [y ^ n] (Q G ^ n)`.

* *Telescoping* (`sum_coeff_X_sub_mul`): `T ((y - G) K) = - [y ^ N] (K G ^ (N + 1))`.
* *The constant* (`sum_coeff_one_sub_derivative`):
  `T (1 - G') = 1 - [y ^ (N + 1)] G ^ (N + 1)`, because `(n + 1) [y ^ n] (G' G ^ n)` is
  `(n + 1) [y ^ (n + 1)] G ^ (n + 1)`.
* *Weights* (`HasWeight`). Give `c y ^ j` with `c ∈ J ^ a` the weight `2 a + j`, and say that
  `Q` has weight at least `n` if each of its terms has. Weights add under multiplication, `G`
  has weight at least `2`, and the coefficient of `y ^ j` in a polynomial of weight at least `n`
  lies in `J ^ ⌈(n - j) / 2⌉`. So the two error terms above lie in a high power of `J`.
* Since `G (f) = f`, `y - G = (y - f) (1 - D)` for a polynomial `D` of weight at least `1`, and
  so `(y - f) K = (y - G) K (1 + D + ⋯ + D ^ (M - 1)) + (y - f) D ^ M K`. The first part is
  handled by telescoping and the second has large weight. Hence `T ((y - f) K) ≡ 0`, and
  `T (H (1 - G')) ≡ H (f) T (1 - G') ≡ H (f)`.

For `H = y` the sum rearranges to `∑ m, (1 / m) [y ^ (m - 1)] G ^ m` up to one more term of
large weight.

## Main definitions

* `Polynomial.HasWeight`: the weight filtration of `R[y]` attached to an ideal of `R`.

## Main results

* `Polynomial.sum_coeff_mul_pow_sub_eval_mem`: the Lagrange–Good form.
* `Polynomial.sub_sum_coeff_pow_mem_of_eval_eq`: the fixed point as a sum of coefficients of
  powers.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][Stanley1999], Theorem 5.4.2 and
  Exercise 5.59
* [S. Bhattacharjee, M. Kumar, S. Rai, V. Ramanathan, R. Saptharishi, S. Saraf, *Closure under
  factorization from a result of Furstenberg*][BhattacharjeeEtAl2025], Corollary 3.3
  (unrefereed preprint). The finite proof given here is not the proof of either source.
-/

public section

namespace Polynomial

open Finset

variable {F R : Type*} [CommRing R] (J : Ideal R)

/-! ### The weight filtration -/

/-- `Q` has weight at least `n` for the ideal `J`: the coefficient of `y ^ j` lies in
`J ^ ⌈(n - j) / 2⌉`. A term `c y ^ j` with `c ∈ J ^ a` has weight `2 a + j`. -/
@[expose] def HasWeight (n : ℕ) (Q : R[X]) : Prop :=
  ∀ j, Q.coeff j ∈ J ^ ((n - j + 1) / 2)

variable {J}

theorem hasWeight_zero (Q : R[X]) : HasWeight J 0 Q := fun _ => by simp

theorem HasWeight.mul {m n : ℕ} {Q Q' : R[X]} (h : HasWeight J m Q) (h' : HasWeight J n Q') :
    HasWeight J (m + n) (Q * Q') := fun j => by
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x hx => Ideal.pow_le_pow_right
    (by grind [mem_antidiagonal]) (pow_add J _ _ ▸ Ideal.mul_mem_mul (h x.1) (h' x.2))

theorem HasWeight.pow {n : ℕ} {Q : R[X]} (h : HasWeight J n Q) (k : ℕ) :
    HasWeight J (n * k) (Q ^ k) := by
  induction k with
  | zero => exact hasWeight_zero _
  | succ k ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

/-- A polynomial whose coefficients of `1` and `y` lie in `J` has weight at least `2`. -/
theorem hasWeight_two_of_coeff_mem {G : R[X]} (h0 : G.coeff 0 ∈ J) (h1 : G.coeff 1 ∈ J) :
    HasWeight J 2 G := fun
  | 0 => by simpa [HasWeight] using h0
  | 1 => by simpa [HasWeight] using h1
  | j + 2 => by simp [Nat.sub_eq_zero_of_le (Nat.le_add_left 2 j)]

/-- A polynomial whose constant coefficient lies in `J` has weight at least `1`. -/
theorem hasWeight_one_of_coeff_mem {D : R[X]} (h0 : D.coeff 0 ∈ J) : HasWeight J 1 D := fun
  | 0 => by simpa [HasWeight] using h0
  | j + 1 => by simp [Nat.sub_eq_zero_of_le (Nat.le_add_left 1 j)]

/-! ### Telescoping -/

/-- `∑ n ≤ N, [y ^ n] ((y - G) K G ^ n) = - [y ^ N] (K G ^ (N + 1))`. -/
theorem sum_coeff_X_sub_mul (G K : R[X]) (N : ℕ) :
    ∑ n ∈ range (N + 1), ((X - G) * K * G ^ n).coeff n = -(K * G ^ (N + 1)).coeff N := by
  have hterm (n : ℕ) : ((X - G) * K * G ^ n).coeff n =
      (X * (K * G ^ n)).coeff n - (K * G ^ (n + 1)).coeff n := by
    rw [show (X - G) * K * G ^ n = X * (K * G ^ n) - K * G ^ (n + 1) by ring, coeff_sub]
  simp only [hterm, sum_sub_distrib, sum_range_succ' (fun n => (X * (K * G ^ n)).coeff n),
    coeff_X_mul_zero, add_zero, coeff_X_mul, sum_range_succ (fun n => (K * G ^ (n + 1)).coeff n),
    sub_add_cancel_left]

/-! ### The constant -/

/-- `(n + 1) [y ^ j] (G' G ^ n) = (j + 1) [y ^ (j + 1)] G ^ (n + 1)`. -/
private theorem coeff_derivative_mul_pow (G : R[X]) (n j : ℕ) :
    ((n : R) + 1) * (derivative G * G ^ n).coeff j =
      (G ^ (n + 1)).coeff (j + 1) * ((j : R) + 1) := by
  have h := congrArg (fun Q : R[X] => Q.coeff j) (derivative_pow_succ G n)
  simpa only [coeff_derivative, mul_assoc, coeff_C_mul, mul_comm (G ^ n)] using h.symm

/-- `[y ^ j] (G' G ^ n) = ((j + 1) / (n + 1)) • [y ^ (j + 1)] G ^ (n + 1)` over a
characteristic-zero field `F`. -/
private theorem coeff_derivative_mul_pow_eq [Field F] [CharZero F] [Algebra F R]
    (G : R[X]) (n j : ℕ) :
    (derivative G * G ^ n).coeff j =
      (((j : F) + 1) * ((n : F) + 1)⁻¹) • (G ^ (n + 1)).coeff (j + 1) := by
  rw [mul_comm ((j : F) + 1), ← smul_smul, eq_inv_smul_iff₀ (by exact_mod_cast Nat.succ_ne_zero n),
    Algebra.smul_def, Algebra.smul_def, map_add, map_natCast, map_one, map_add, map_natCast,
    map_one, coeff_derivative_mul_pow, mul_comm]

variable (F) in
/-- `∑ n ≤ N, [y ^ n] ((1 - G') G ^ n) = 1 - [y ^ (N + 1)] G ^ (N + 1)`, over an algebra over a
field `F` of characteristic zero. -/
theorem sum_coeff_one_sub_derivative [Field F] [CharZero F] [Algebra F R] (G : R[X]) (N : ℕ) :
    ∑ n ∈ range (N + 1), ((1 - derivative G) * G ^ n).coeff n =
      1 - (G ^ (N + 1)).coeff (N + 1) := by
  have hterm : ∀ n, ((1 - derivative G) * G ^ n).coeff n =
      (G ^ n).coeff n - (G ^ (n + 1)).coeff (n + 1) := fun n => by
    rw [sub_mul, one_mul, coeff_sub, coeff_derivative_mul_pow_eq (F := F) G n n,
      mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), one_smul]
  simp only [hterm, sum_range_sub' (fun n => (G ^ n).coeff n), pow_zero, coeff_one, ↓reduceIte]

/-! ### The fixed point -/

/-- The sum `∑ n ≤ N, [y ^ n] (Q G ^ n)` is small when `Q` has large weight. -/
private theorem sum_coeff_mul_pow_mem {G : R[X]} (hG : HasWeight J 2 G) {M : ℕ} {Q : R[X]}
    (hQ : HasWeight J M Q) (N : ℕ) :
    ∑ n ∈ range (N + 1), (Q * G ^ n).coeff n ∈ J ^ ((M + 1) / 2) :=
  Submodule.sum_mem _ fun n _ =>
    Ideal.pow_le_pow_right (by omega) ((hQ.mul (hG.pow n)) n)

/-- **Lagrange inversion, Lagrange–Good form.** Let `G` be a polynomial whose coefficients of
`1` and `y` lie in the ideal `J`, and `f ∈ J` with `G (f) = f`. Then for every polynomial `H`,
`∑ n ≤ N, [y ^ n] (H (1 - G') G ^ n) ≡ H (f)` modulo `J ^ e`, as soon as `2 e ≤ N`. -/
theorem sum_coeff_mul_pow_sub_eval_mem [Field F] [CharZero F] [Algebra F R] {G : R[X]}
    (h0 : G.coeff 0 ∈ J) (h1 : G.coeff 1 ∈ J) {f : R} (hf : f ∈ J) (hfix : G.eval f = f)
    (H : R[X]) {e N : ℕ} (hN : 2 * e ≤ N) :
    ∑ n ∈ range (N + 1), (H * (1 - derivative G) * G ^ n).coeff n - H.eval f ∈ J ^ e := by
  have hG : HasWeight J 2 G := hasWeight_two_of_coeff_mem h0 h1
  -- `G - f = (y - f) D` with `D` of weight at least one, and `H = H (f) + (y - f) K`
  obtain ⟨D, hD⟩ : X - C f ∣ G - C f := hfix ▸ X_sub_C_dvd_sub_C_eval
  have hDw : HasWeight J 1 D := hasWeight_one_of_coeff_mem <| by
    have h := congrArg (fun Q : R[X] => Q.coeff 1) hD
    simp only [coeff_sub, coeff_C_succ, sub_zero, sub_mul, coeff_X_mul, coeff_C_mul] at h
    convert Ideal.add_mem _ h1 (Ideal.mul_mem_right (D.coeff 1) _ hf) using 1
    linear_combination -h
  obtain ⟨K, hK⟩ : X - C f ∣ H - C (H.eval f) := X_sub_C_dvd_sub_C_eval
  set E := ∑ i ∈ range (2 * e), D ^ i
  have hH : H * (1 - derivative G) = C (H.eval f) * (1 - derivative G) +
      (X - G) * (K * (1 - derivative G) * E) +
      (X - C f) * K * (1 - derivative G) * D ^ (2 * e) := by
    linear_combination (1 - derivative G) * hK + K * (1 - derivative G) * E * hD -
      (X - C f) * K * (1 - derivative G) * mul_neg_geom_sum D (2 * e)
  have hsum : ∑ n ∈ range (N + 1), (H * (1 - derivative G) * G ^ n).coeff n =
      H.eval f * (1 - (G ^ (N + 1)).coeff (N + 1)) +
        -(K * (1 - derivative G) * E * G ^ (N + 1)).coeff N +
        ∑ n ∈ range (N + 1),
          ((X - C f) * K * (1 - derivative G) * D ^ (2 * e) * G ^ n).coeff n := by
    rw [← sum_coeff_one_sub_derivative F G N, ← sum_coeff_X_sub_mul, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by
      rw [hH, add_mul, add_mul, coeff_add, coeff_add, mul_assoc (C _), coeff_C_mul]
  have e1 : (G ^ (N + 1)).coeff (N + 1) ∈ J ^ e :=
    Ideal.pow_le_pow_right (by omega) ((hG.pow (N + 1)) (N + 1))
  have e2 : (K * (1 - derivative G) * E * G ^ (N + 1)).coeff N ∈ J ^ e :=
    Ideal.pow_le_pow_right (by omega)
      (((hasWeight_zero (J := J) (K * (1 - derivative G) * E)).mul (hG.pow (N + 1))) N)
  have e3 : ∑ n ∈ range (N + 1),
      ((X - C f) * K * (1 - derivative G) * D ^ (2 * e) * G ^ n).coeff n ∈ J ^ e :=
    Ideal.pow_le_pow_right (by omega)
      (sum_coeff_mul_pow_mem hG ((hasWeight_zero _).mul (hDw.pow (2 * e))) N)
  convert Ideal.add_mem _ (Ideal.neg_mem_iff _ |>.2 (Ideal.mul_mem_left _ (H.eval f) e1))
    (Ideal.add_mem _ (Ideal.neg_mem_iff _ |>.2 e2) e3) using 1
  rw [hsum]
  ring

/-- **Lagrange inversion for a fixed point.** Let `G` be a polynomial whose coefficients of `1`
and `y` lie in the ideal `J`, and `f ∈ J` with `G (f) = f`. Then
`f ≡ ∑ m ∈ {1, …, N}, (1 / m) [y ^ (m - 1)] G ^ m` modulo `J ^ e`, as soon as `2 e ≤ N`. -/
theorem sub_sum_coeff_pow_mem_of_eval_eq [Field F] [CharZero F] [Algebra F R] {G : R[X]}
    (h0 : G.coeff 0 ∈ J) (h1 : G.coeff 1 ∈ J) {f : R} (hf : f ∈ J) (hfix : G.eval f = f)
    {e N : ℕ} (hN : 2 * e ≤ N) :
    f - ∑ m ∈ range N, ((m : F) + 1)⁻¹ • (G ^ (m + 1)).coeff m ∈ J ^ e := by
  have hmain := sum_coeff_mul_pow_sub_eval_mem (F := F) h0 h1 hf hfix X hN
  rw [eval_X] at hmain
  let t (n : ℕ) : R := ((n : F) * ((n : F) + 1)⁻¹) • (G ^ (n + 1)).coeff n
  -- Split each Lagrange–Good summand into `((m + 1)⁻¹ • [y^m] G^(m+1)) + (t m - t (m + 1))`.
  have hterm (m : ℕ) : (X * (1 - derivative G) * G ^ (m + 1)).coeff (m + 1) =
      ((m : F) + 1)⁻¹ • (G ^ (m + 1)).coeff m + (t m - t (m + 1)) := by
    have hcoeff : (X * (1 - derivative G) * G ^ (m + 1)).coeff (m + 1) =
        (G ^ (m + 1)).coeff m - t (m + 1) := by
      rw [show X * (1 - derivative G) * G ^ (m + 1) =
          X * (G ^ (m + 1) - derivative G * G ^ (m + 1)) by ring,
        coeff_X_mul, coeff_sub, coeff_derivative_mul_pow_eq (F := F)]
      simp only [t, Nat.cast_add, Nat.cast_one, add_assoc]
    have h1 : (((m : F) + 1)⁻¹ + (m : F) * ((m : F) + 1)⁻¹) = 1 := by
      rw [← one_add_mul, add_comm 1 (m : F),
        mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m)]
    rw [hcoeff, ← add_sub_assoc, ← add_smul, h1, one_smul]
  have hsum : ∑ n ∈ range (N + 1), (X * (1 - derivative G) * G ^ n).coeff n =
      ∑ m ∈ range N, ((m : F) + 1)⁻¹ • (G ^ (m + 1)).coeff m - t N := by
    rw [sum_range_succ', mul_assoc, coeff_X_mul_zero, add_zero]
    simp only [hterm, sum_add_distrib, sum_range_sub' t, t, Nat.cast_zero, zero_mul, zero_smul,
      zero_sub, ← sub_eq_add_neg]
  rw [hsum] at hmain
  have htail : t N ∈ J ^ e := Submodule.smul_of_tower_mem _ _ <|
    Ideal.pow_le_pow_right (by omega) (((hasWeight_two_of_coeff_mem h0 h1).pow (N + 1)) N)
  convert Ideal.sub_mem _ (Ideal.neg_mem_iff _ |>.2 hmain) htail using 1
  abel

end Polynomial
