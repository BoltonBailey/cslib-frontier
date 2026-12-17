/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Pless Moment Identities and the All-Alphabet Delsarte LP Bound

This module develops two algebraic consequences of MacWilliams–Krawtchouk theory without importing
`Real`:

1. **Pless binomial and Stirling power moments (`pless_binomial_moment`, `pless_power_moment`):**
   Relates the binomial moments `∑_{w=0}^n A_w(C) C(n - w, r)` and power moments
   `∑_{w=0}^n A_w(C) (n - w)^m` of any linear code `C ≤ Fin n → F` over a finite field `F` to the
   low-weight counts of its orthogonal dual `C^⊥` ([Pless1963]).
2. **All-alphabet Krawtchouk positivity and `ℚ`-Delsarte LP bound
   (`sum_krawtchoukInt_vecHammingDist_nonneg`, `card_code_le_delsarte_rat`):**
   Establishes `0 ≤ ∑_{x, y ∈ C} K_k(d(x, y); n, |α|)` in `ℤ` and the rational Delsarte
   linear-programming upper bound on `|C|` for arbitrary (possibly nonlinear) codes over any
   nonempty finite alphabet `α`, including composite alphabet sizes such as `|α| = 6`
   ([Delsarte1973]).

## Main definitions

* `Cslib.Code.MacWilliamsGleason.stirlingSnd`: Stirling numbers of the second kind `S(m, r)`.

## Main results

* `Cslib.Code.MacWilliamsGleason.pless_binomial_moment`: unconditional Pless binomial-moment
  identity for all `r : ℕ`.
* `Cslib.Code.MacWilliamsGleason.pless_power_moment`: Pless Stirling power-moment identity.
* `Cslib.Code.MacWilliamsGleason.sum_krawtchoukInt_vecHammingDist_nonneg`: all-alphabet Krawtchouk
  sum nonnegativity in `ℤ` for unrestricted codes.
* `Cslib.Code.MacWilliamsGleason.card_code_le_delsarte_rat`: rational `q`-ary Delsarte
  linear-programming bound for unrestricted codes over any nonempty finite alphabet.

## Implementation notes

The Pless binomial moments are extracted directly as the `X^r` coefficient of `W_C(1 + X, 1)` via
the homogeneous MacWilliams identity applied to `C^⊥`. Krawtchouk positivity is proved over `ℤ`
without complex roots of unity by representing `|α|^k K_k(d(x, y); n, |α|)` as an inner product of
explicit `ℤ`-valued coordinate-subset vectors `krawtchoukVec`, turning the double sum into a sum of
integer squares.

## References

* V. Pless, *Power moment identities on weight distributions in error correcting codes*, Inform.
  and Control 6 (1963).
* [P. Delsarte, *An algebraic approach to the association schemes of coding theory*][Delsarte1973].
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977].
-/

assert_not_exists Real

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset

universe u

/-- Computable Stirling numbers of the second kind `S(m, r)`. -/
@[expose] def stirlingSnd : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, r + 1 => stirlingSnd m r + (r + 1) * stirlingSnd m (r + 1)

/-! ### Pless binomial and Stirling power moments -/

private theorem coeff_C_add_X_pow (a : ℤ) (m r : ℕ) :
    ((Polynomial.C a + Polynomial.X) ^ m).coeff r = a ^ (m - r) * (m.choose r : ℤ) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ x : ℕ,
      (Polynomial.X ^ x * Polynomial.C a ^ (m - x) * (m.choose x : Polynomial ℤ)).coeff r =
        if r = x then a ^ (m - x) * (m.choose x : ℤ) else 0 := by
    intro x
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C,
      Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hr : r ≤ m
  · rw [sum_eq_single r]
    · simp
    · intro b _ hbr
      exact ite_eq_right fun hrb => hbr hrb.symm
    · intro hr'
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le hr)) hr'
  · have hlt : m < r := Nat.lt_of_not_ge hr
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    refine sum_eq_zero fun b hb => ?_
    have hbr : r ≠ b := by
      have hbm : b < m + 1 := mem_range.mp hb
      omega
    exact ite_eq_right hbr

private theorem coeff_C_add_X_pow_mul_X_pow (a : ℤ) {n j r : ℕ} (hr : r ≤ n) :
    (((Polynomial.C a + Polynomial.X) ^ (n - j)) * Polynomial.X ^ j).coeff r =
      if j ≤ r then a ^ (n - r) * ((n - j).choose (r - j) : ℤ) else 0 := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs with hj
  · rw [coeff_C_add_X_pow]
    have hsub : n - j - (r - j) = n - r := by omega
    rw [hsub]
  · rfl

private theorem sum_range_ite_le {R : Type*} [AddCommMonoid R] {r n : ℕ} (hr : r ≤ n)
    (f : ℕ → R) :
    ∑ j ∈ range (n + 1), (if j ≤ r then f j else 0) = ∑ j ∈ range (r + 1), f j := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr))]
  · exact Finset.sum_congr rfl fun j hj => ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj))
  · exact fun j _ hnot => ite_eq_right fun hle => hnot (mem_range.mpr (Nat.lt_succ_of_le hle))

section PlessMoments

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

private theorem pless_binomial_moment_of_le {r : ℕ} (hr : r ≤ n)
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] :
    Fintype.card F ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r =
      Fintype.card F ^ Module.finrank F C *
        ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) := by
  classical
  obtain ⟨hdim, hbidual_eq⟩ := finrank_add_finrank_orthoDualCode_and_bidual C
  set q := Fintype.card F
  set d := Module.finrank F (orthoDualCode C)
  -- Apply MacWilliams to `C^⊥`, specialize at `(X, Y) = (1 + T, 1)`, and read off `[T^r]`.
  have hm := macwilliams_homWeightEnum (orthoDualCode C)
  rw [homWeightEnum_congr hbidual_eq] at hm
  let φ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial ℤ := MvPolynomial.aeval ![1 + Polynomial.X, 1]
  let ψ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.aeval
      ![MvPolynomial.X 0 + MvPolynomial.C ((q : ℤ) - 1) * MvPolynomial.X 1,
        MvPolynomial.X 0 - MvPolynomial.X 1]
  have hφ : (φ (MvPolynomial.C ((q ^ d : ℕ) : ℤ) * homWeightEnum C)).coeff r =
      (φ (ψ (homWeightEnum (orthoDualCode C)))).coeff r := congrArg (fun p => (φ p).coeff r) hm
  have hlhs :
      (φ (MvPolynomial.C ((q ^ d : ℕ) : ℤ) * homWeightEnum C)).coeff r =
        ((q ^ d * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r : ℕ) : ℤ) := by
    have hφC : φ (homWeightEnum C) =
        ∑ w ∈ range (n + 1),
          Polynomial.C (weightCount C w : ℤ) * (Polynomial.C 1 + Polynomial.X) ^ (n - w) := by
      unfold homWeightEnum
      rw [map_sum]
      exact sum_congr rfl fun w _ => by simp [φ]
    rw [map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, hφC, Polynomial.coeff_C_mul,
      Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, coeff_C_add_X_pow]
    simp
  have hrhs :
      (φ (ψ (homWeightEnum (orthoDualCode C)))).coeff r =
        ((q ^ (n - r) *
          ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) : ℕ) :
          ℤ) := by
    have hφM : φ (ψ (homWeightEnum (orthoDualCode C))) =
        ∑ j ∈ range (n + 1),
          Polynomial.C (weightCount (orthoDualCode C) j : ℤ) *
            ((Polynomial.C (q : ℤ) + Polynomial.X) ^ (n - j) * Polynomial.X ^ j) := by
      unfold homWeightEnum
      rw [map_sum, map_sum]
      refine sum_congr rfl fun j _ => ?_
      simp [φ, ψ]
      ring
    rw [hφM, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, coeff_C_add_X_pow_mul_X_pow _ hr, mul_ite, mul_zero]
    rw [sum_range_ite_le hr]
    sum_ring [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
  -- Descend from `ℤ` to `ℕ` and cancel `q^{dim C^⊥}` using `dim C + dim C^⊥ = n`.
  rw [hlhs, hrhs] at hφ
  have hnat :
      q ^ d * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r =
        q ^ (n - r) *
          ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) :=
    Nat.cast_injective hφ
  refine Nat.mul_left_cancel (pow_pos (Fintype.card_pos (α := F)) d) ?_
  calc q ^ d * (q ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r)
      = q ^ r * (q ^ (n - r) *
          ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j)) := by
        rw [← hnat]
        ring
    _ = q ^ (Module.finrank F C + d) *
          ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr, hdim]
    _ = q ^ d * (q ^ Module.finrank F C *
          ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j)) := by
        rw [pow_add]
        ring

private theorem pless_binomial_moment_of_lt {r : ℕ} (hr : n < r)
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] :
    Fintype.card F ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r =
      Fintype.card F ^ Module.finrank F C *
        ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) := by
  have hlhs : ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r = 0 :=
    Finset.sum_eq_zero fun w _ => by rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  have hrhs :
      ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjn : j ≤ n
    · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    · rw [weightCount_eq_zero_of_gt (orthoDualCode C) (by omega), zero_mul]
  rw [hlhs, hrhs, mul_zero, mul_zero]

/-- Pless binomial-moment identity (Pless 1963): for every `r : ℕ`,
`q^r ∑_{w=0}^n A_w(C) C(n - w, r) = |C| ∑_{j=0}^r A_j(C^⊥) C(n - j, r - j)`. -/
theorem pless_binomial_moment {r : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] :
    Fintype.card F ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r =
      Fintype.card F ^ Module.finrank F C *
        ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) := by
  rcases le_or_gt r n with hr | hr
  · exact pless_binomial_moment_of_le hr C
  · exact pless_binomial_moment_of_lt hr C

end PlessMoments

private theorem stirlingSnd_eq_zero_of_lt : ∀ {m r : ℕ}, m < r → stirlingSnd m r = 0
  | 0, _ + 1, _ => rfl
  | m + 1, r + 1, h => by
    have hmr : m < r := Nat.lt_of_succ_lt_succ h
    have hmr1 : m < r + 1 := Nat.lt_succ_of_lt hmr
    simp [stirlingSnd, stirlingSnd_eq_zero_of_lt hmr, stirlingSnd_eq_zero_of_lt hmr1]

private theorem mul_choose_eq_succ_choose_add (x r : ℕ) :
    x * x.choose r = (r + 1) * x.choose (r + 1) + r * x.choose r := by
  by_cases hr : r ≤ x
  · have h := Nat.choose_succ_right_eq x r
    calc
      x * x.choose r = ((x - r) + r) * x.choose r := by rw [Nat.sub_add_cancel hr]
      _ = x.choose r * (x - r) + r * x.choose r := by ring
      _ = x.choose (r + 1) * (r + 1) + r * x.choose r := by rw [h]
      _ = (r + 1) * x.choose (r + 1) + r * x.choose r := by ring
  · have hlt : x < r := Nat.lt_of_not_ge hr
    have hlt1 : x < r + 1 := Nat.lt_succ_of_lt hlt
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hlt1]
    ring

private theorem pow_eq_sum_stirlingSnd (x : ℕ) :
    ∀ m : ℕ, x ^ m = ∑ r ∈ range (m + 1), r.factorial * stirlingSnd m r * x.choose r
  | 0 => by simp [stirlingSnd]
  | m + 1 => by
    rw [pow_succ, pow_eq_sum_stirlingSnd x m, sum_mul]
    have hstep :
        ∑ r ∈ range (m + 1), r.factorial * stirlingSnd m r * x.choose r * x =
          (∑ r ∈ range (m + 1), (r + 1).factorial * stirlingSnd m r * x.choose (r + 1)) +
            ∑ r ∈ range (m + 1), r.factorial * (r * stirlingSnd m r) * x.choose r := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      calc
        r.factorial * stirlingSnd m r * x.choose r * x
          = r.factorial * stirlingSnd m r * (x * x.choose r) := by ring
        _ = r.factorial * stirlingSnd m r *
              ((r + 1) * x.choose (r + 1) + r * x.choose r) := by
              rw [mul_choose_eq_succ_choose_add]
        _ = ((r + 1) * r.factorial) * stirlingSnd m r * x.choose (r + 1) +
              r.factorial * (r * stirlingSnd m r) * x.choose r := by ring
        _ = (r + 1).factorial * stirlingSnd m r * x.choose (r + 1) +
              r.factorial * (r * stirlingSnd m r) * x.choose r := by rw [Nat.factorial_succ]
    have hrhs_split :
        ∑ k ∈ range (m + 1),
            (k + 1).factorial * (stirlingSnd m k + (k + 1) * stirlingSnd m (k + 1)) *
              x.choose (k + 1) =
          (∑ k ∈ range (m + 1), (k + 1).factorial * stirlingSnd m k * x.choose (k + 1)) +
            ∑ k ∈ range (m + 1),
              (k + 1).factorial * ((k + 1) * stirlingSnd m (k + 1)) * x.choose (k + 1) := by
      sum_ring
    rw [hstep]
    conv_rhs => rw [sum_range_succ']
    simp only [stirlingSnd, mul_zero, zero_mul, add_zero]
    rw [hrhs_split]
    congr 1
    rw [sum_range_succ']
    simp only [zero_mul, mul_zero, add_zero]
    rw [sum_range_succ (fun k =>
      (k + 1).factorial * ((k + 1) * stirlingSnd m (k + 1)) * x.choose (k + 1)) m]
    rw [stirlingSnd_eq_zero_of_lt (Nat.lt_succ_self m)]
    ring

/-- Pless Stirling power-moment identity (Pless 1963): expresses
`q^m ∑_{w=0}^n A_w(C) (n - w)^m` in terms of `A_0(C^⊥), …, A_{min m n}(C^⊥)`. -/
theorem pless_power_moment {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] (m : ℕ) :
    Fintype.card F ^ m * ∑ w ∈ range (n + 1), weightCount C w * (n - w) ^ m =
      Fintype.card F ^ Module.finrank F C *
        ∑ j ∈ range (min m n + 1), weightCount (orthoDualCode C) j *
          ∑ r ∈ Icc j (min m n),
            r.factorial * stirlingSnd m r * Fintype.card F ^ (m - r) * (n - j).choose (r - j) := by
  set q := Fintype.card F
  set M := min m n
  -- Expand `(n - w)^m` in the binomial basis using Stirling numbers, truncating at `M = min m n`.
  have hpow_trunc (w : ℕ) :
      (n - w) ^ m = ∑ r ∈ range (M + 1), r.factorial * stirlingSnd m r * (n - w).choose r := by
    rw [pow_eq_sum_stirlingSnd (n - w) m]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left m n)))
      fun r hr hnot => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hMr : min m n < r := Nat.not_lt.mp (fun h => hnot (mem_range.mpr h))
    have hlt : n - w < r := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
  -- Swap sums and apply `pless_binomial_moment` termwise for each `r ≤ M`.
  have hlhs :
      q ^ m * ∑ w ∈ range (n + 1), weightCount C w * (n - w) ^ m =
        ∑ r ∈ range (M + 1),
          r.factorial * stirlingSnd m r * q ^ (m - r) *
            (q ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r) := by
    simp_rw [hpow_trunc, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := le_trans (Nat.lt_succ_iff.mp (mem_range.mp hr)) (Nat.min_le_left m n)
    have hqm : q ^ m = q ^ (m - r) * q ^ r := by rw [← pow_add, Nat.sub_add_cancel hrm]
    refine sum_congr rfl fun _ _ => ?_
    rw [hqm]
    ring
  rw [hlhs]
  have hstep :
      ∑ r ∈ range (M + 1),
        r.factorial * stirlingSnd m r * q ^ (m - r) *
          (q ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r) =
      q ^ Module.finrank F C *
        ∑ r ∈ range (M + 1),
          r.factorial * stirlingSnd m r * q ^ (m - r) *
            ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) := by
    sum_ring [q, pless_binomial_moment C]
  rw [hstep]
  congr 1
  -- Interchange the `(r, j)` summation order over the triangle `0 ≤ j ≤ r ≤ M`.
  have hswap :
      (∑ r ∈ range (M + 1),
        r.factorial * stirlingSnd m r * q ^ (m - r) *
          ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j)) =
      ∑ r ∈ range (M + 1), ∑ j ∈ range (M + 1),
        if j ≤ r then
          weightCount (orthoDualCode C) j *
            (r.factorial * stirlingSnd m r * q ^ (m - r) * (n - j).choose (r - j))
        else 0 := by
    refine sum_congr rfl fun r hr => ?_
    rw [sum_range_ite_le (Nat.lt_succ_iff.mp (mem_range.mp hr)), mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hswap, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, ← sum_filter]
  have hfilt : (range (M + 1)).filter (fun r => j ≤ r) = Icc j M := by
    ext r
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [hfilt]

/-! ### All-alphabet Krawtchouk nonnegativity and `ℚ`-Delsarte LP bound -/

section Delsarte

variable {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}

private def krawtchoukVec (x : Fin n → α) (T : Finset (Fin n)) (f : T → α) : ℤ :=
  ∏ i : T, if f i = x i.val then (Fintype.card α : ℤ) - 1 else -1

private theorem sum_krawtchoukVec_coord (u v : α) :
    ∑ a : α,
        (if a = u then (Fintype.card α : ℤ) - 1 else -1) *
          (if a = v then (Fintype.card α : ℤ) - 1 else -1) =
      (Fintype.card α : ℤ) * if u = v then (Fintype.card α : ℤ) - 1 else -1 := by
  set q : ℤ := (Fintype.card α : ℤ)
  have hite : ∀ (a w : α), (if a = w then q - 1 else -1) = (if a = w then q else 0) - 1 := by
    intro a w
    split_ifs <;> ring
  simp_rw [hite]
  have hexp : ∀ a : α,
      ((if a = u then q else 0) - 1) * ((if a = v then q else 0) - 1) =
        (if a = u then if u = v then q * q else 0 else 0) -
          (if a = u then q else 0) - (if a = v then q else 0) + 1 := by
    intro a
    by_cases hau : a = u
    · subst hau
      rcases eq_or_ne a v with rfl | huv
      · simp only [↓reduceIte]
        ring
      · simp only [ite_eq_right huv, ↓reduceIte]
        ring
    · simp only [ite_eq_right hau]
      rcases eq_or_ne a v with rfl | hav
      · simp only [↓reduceIte]
        ring
      · simp only [ite_eq_right hav]
        ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  have h1 : ∑ _a : α, (1 : ℤ) = q := by simp [q]
  rw [h1]
  rcases eq_or_ne u v with rfl | huv
  · simp only [↓reduceIte]
    ring
  · simp only [ite_eq_right huv]
    ring

private theorem sum_krawtchoukVec_mul (x y : Fin n → α) (T : Finset (Fin n)) :
    ∑ f : T → α, krawtchoukVec x T f * krawtchoukVec y T f =
      (Fintype.card α : ℤ) ^ T.card *
        ((-1 : ℤ) ^ (T.filter fun i => x i ≠ y i).card *
          ((Fintype.card α : ℤ) - 1) ^ (T.card - (T.filter fun i => x i ≠ y i).card)) := by
  unfold krawtchoukVec
  simp_rw [← prod_mul_distrib]
  rw [(Fintype.prod_sum fun (i : T) (a : α) =>
    (if a = x i.val then (Fintype.card α : ℤ) - 1 else -1) *
      (if a = y i.val then (Fintype.card α : ℤ) - 1 else -1)).symm]
  simp_rw [sum_krawtchoukVec_coord]
  rw [prod_mul_distrib]
  have hqpow : (∏ _i : T, (Fintype.card α : ℤ)) = (Fintype.card α : ℤ) ^ T.card := by
    simp
  rw [hqpow, prod_coe_sort T (fun i => if x i = y i then (Fintype.card α : ℤ) - 1 else -1),
    prod_ite, prod_const, prod_const]
  have hcard :
      (T.filter fun i => x i = y i).card + (T.filter fun i => ¬ x i = y i).card = T.card :=
    card_filter_add_card_filter_not _
  have hneq : (T.filter fun i => ¬ x i = y i) = T.filter fun i => x i ≠ y i := rfl
  rw [hneq] at hcard ⊢
  have heq : (T.filter fun i => x i = y i).card = T.card - (T.filter fun i => x i ≠ y i).card := by
    omega
  rw [heq]
  ring

/-- Partitioning `univ.powersetCard k` by intersection size with a fixed subset `D : Finset (Fin n)`
splits a sum depending only on `(T ∩ D).card` into a Vandermonde-weighted sum over `j ≤ k`. -/
private theorem sum_powersetCard_inter_card {R : Type*} [CommRing R] (D : Finset (Fin n)) (k : ℕ)
    (g : ℕ → R) :
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard k, g (T ∩ D).card =
      ∑ j ∈ range (k + 1), (D.card.choose j : R) * (Dᶜ.card.choose (k - j) : R) * g j := by
  have hdisj : Disjoint D Dᶜ := disjoint_compl_right
  have hinterD {A B : Finset (Fin n)} (hA : A ⊆ D) (hB : B ⊆ Dᶜ) : (A ∪ B) ∩ D = A := by
    rw [union_inter_distrib_right, inter_eq_left.mpr hA,
      disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hB hdisj.symm), union_empty]
  have hinterC {A B : Finset (Fin n)} (hA : A ⊆ D) (hB : B ⊆ Dᶜ) : (A ∪ B) ∩ Dᶜ = B := by
    rw [union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hA hdisj), empty_union,
      inter_eq_left.mpr hB]
  let S := (range (k + 1)).sigma fun j => D.powersetCard j ×ˢ Dᶜ.powersetCard (k - j)
  have hbij :
      ∑ p ∈ S, g p.fst = ∑ T ∈ (univ : Finset (Fin n)).powersetCard k, g (T ∩ D).card := by
    refine sum_bij (fun p _ => p.snd.fst ∪ p.snd.snd) ?_ ?_ ?_ ?_
    · rintro ⟨j, T₁, T₂⟩ hp
      simp only [S, mem_sigma, mem_range, mem_product, mem_powersetCard] at hp
      rcases hp with ⟨hjk, ⟨hT₁D, hT₁c⟩, ⟨hT₂C, hT₂c⟩⟩
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [card_union_of_disjoint (Disjoint.mono hT₁D hT₂C hdisj), hT₁c, hT₂c]
      omega
    · rintro ⟨j₁, T₁, T₂⟩ hp₁ ⟨j₂, U₁, U₂⟩ hp₂ heq
      simp only [S, mem_sigma, mem_range, mem_product, mem_powersetCard] at hp₁ hp₂
      rcases hp₁ with ⟨_, ⟨hT₁D, hT₁c⟩, ⟨hT₂C, _⟩⟩
      rcases hp₂ with ⟨_, ⟨hU₁D, hU₁c⟩, ⟨hU₂C, _⟩⟩
      have hT₁ : T₁ = U₁ := by rw [← hinterD hT₁D hT₂C, heq, hinterD hU₁D hU₂C]
      have hT₂ : T₂ = U₂ := by rw [← hinterC hT₁D hT₂C, heq, hinterC hU₁D hU₂C]
      have hj : j₁ = j₂ := by rw [← hT₁c, hT₁, hU₁c]
      subst hj hT₁ hT₂
      rfl
    · intro T hT
      have hTcard : T.card = k := (mem_powersetCard.mp hT).right
      refine ⟨⟨(T ∩ D).card, (T ∩ D, T ∩ Dᶜ)⟩, ?_, ?_⟩
      · simp only [S, mem_sigma, mem_range, mem_product, mem_powersetCard]
        have hdisjT : Disjoint (T ∩ D) (T ∩ Dᶜ) :=
          Disjoint.mono inter_subset_right inter_subset_right hdisj
        have hunionT : (T ∩ D) ∪ (T ∩ Dᶜ) = T := by
          rw [← inter_union_distrib_left, union_compl, inter_univ]
        have hsum : (T ∩ D).card + (T ∩ Dᶜ).card = k := by
          rw [← card_union_of_disjoint hdisjT, hunionT, hTcard]
        refine ⟨by omega, ⟨inter_subset_right, trivial⟩, ⟨inter_subset_right, by omega⟩⟩
      · rw [← inter_union_distrib_left, union_compl, inter_univ]
    · rintro ⟨j, T₁, T₂⟩ hp
      simp only [S, mem_sigma, mem_range, mem_product, mem_powersetCard] at hp
      rcases hp with ⟨_, ⟨hT₁D, hT₁c⟩, ⟨hT₂C, _⟩⟩
      rw [hinterD hT₁D hT₂C, hT₁c]
  rw [← hbij]
  simp [S, sum_sigma, nsmul_eq_mul]

private theorem pow_mul_krawtchoukInt_eq_sum_powersetCard (x y : Fin n → α) (k : ℕ) :
    (Fintype.card α : ℤ) ^ k * krawtchoukInt (Fintype.card α) n k (vecHammingDist x y) =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ f : T → α, krawtchoukVec x T f * krawtchoukVec y T f := by
  set q : ℤ := (Fintype.card α : ℤ)
  set D : Finset (Fin n) := univ.filter fun i => x i ≠ y i
  have hDcard : D.card = vecHammingDist x y := rfl
  have hCcard : Dᶜ.card = n - vecHammingDist x y := by
    rw [card_compl, Fintype.card_fin, hDcard]
  have hrhs_step :
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ f : T → α, krawtchoukVec x T f * krawtchoukVec y T f =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        q ^ k * ((-1 : ℤ) ^ (T ∩ D).card * (q - 1) ^ (k - (T ∩ D).card)) := by
    refine sum_congr rfl fun T hT => ?_
    rw [sum_krawtchoukVec_mul, (mem_powersetCard.mp hT).right]
    have hfilt : (T.filter fun i => x i ≠ y i) = T ∩ D := by
      ext i
      simp [D]
    rw [hfilt]
  rw [hrhs_step,
    sum_powersetCard_inter_card D k (fun j => q ^ k * ((-1 : ℤ) ^ j * (q - 1) ^ (k - j))),
    hDcard, hCcard]
  sum_ring [krawtchoukInt]

/-- All-alphabet MacWilliams–Delsarte `ℤ`-positivity [Delsarte1973]: for every finite alphabet
`α`, unrestricted code `C : Finset (Fin n → α)`, and `k : ℕ`,
`0 ≤ ∑_{x, y ∈ C} K_k(d(x, y); n, |α|)`. -/
theorem sum_krawtchoukInt_vecHammingDist_nonneg (C : Finset (Fin n → α)) (k : ℕ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, krawtchoukInt (Fintype.card α) n k (vecHammingDist x y) := by
  by_cases hq : 0 < Fintype.card α
  · have hqpow : (0 : ℤ) < (Fintype.card α : ℤ) ^ k :=
      pow_pos (Nat.cast_pos.mpr hq) k
    have hmul :
        (Fintype.card α : ℤ) ^ k *
            ∑ x ∈ C, ∑ y ∈ C, krawtchoukInt (Fintype.card α) n k (vecHammingDist x y) =
          ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
            ∑ f : T → α, (∑ x ∈ C, krawtchoukVec x T f) ^ 2 := by
      simp_rw [mul_sum, pow_mul_krawtchoukInt_eq_sum_powersetCard]
      sum_ring
    have hsq :
        0 ≤ ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
          ∑ f : T → α, (∑ x ∈ C, krawtchoukVec x T f) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    rw [← hmul] at hsq
    exact nonneg_of_mul_nonneg_right hsq hqpow
  · have hq0 : Fintype.card α = 0 := by omega
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
      have hd0 : vecHammingDist x y = 0 := by
        unfold vecHammingDist
        simp
      rw [hq0, hd0]
      rcases k with _ | k
      · simp [krawtchoukInt]
      · unfold krawtchoukInt
        refine le_of_eq (sum_eq_zero fun j _ => ?_).symm
        rcases j with _ | j <;> simp
    · have hC : C = ∅ := by
        refine eq_empty_of_forall_notMem fun x _ => ?_
        have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x ⟨0, hn⟩⟩
        omega
      rw [hC]
      simp

private theorem krawtchoukInt_zero_right (q n k : ℕ) :
    krawtchoukInt q n k 0 = ((q : ℤ) - 1) ^ k * (n.choose k : ℤ) := by
  unfold krawtchoukInt
  rw [sum_range_succ']
  have htail :
      ∑ j ∈ range k,
        (-1 : ℤ) ^ (j + 1) * ((q : ℤ) - 1) ^ (k - (j + 1)) *
          ((0 : ℕ).choose (j + 1) : ℤ) * ((n - 0).choose (k - (j + 1)) : ℤ) = 0 :=
    sum_eq_zero fun _ _ => by simp
  rw [htail, zero_add]
  simp

private theorem krawtchoukInt_zero_left (q n w : ℕ) : krawtchoukInt q n 0 w = 1 := by
  simp [krawtchoukInt]

/-- Rational `q`-ary Delsarte linear-programming bound [Delsarte1973] for unrestricted codes `C`
over any nonempty finite alphabet `α` (`1 ≤ Fintype.card α`). -/
theorem card_code_le_delsarte_rat {d : ℕ}
    (hq : 1 ≤ Fintype.card α) (C : Finset (Fin n → α))
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ vecHammingDist x y)
    (c : ℕ → ℚ) (hc0 : 0 < c 0) (hck : ∀ k ∈ Icc 1 n, 0 ≤ c k)
    (hfw : ∀ w ∈ Icc d n,
      ∑ k ∈ range (n + 1), c k * (krawtchoukInt (Fintype.card α) n k w : ℚ) ≤ 0) :
    (C.card : ℚ) ≤
      (∑ k ∈ range (n + 1), c k * (krawtchoukInt (Fintype.card α) n k 0 : ℚ)) / c 0 := by
  set q := Fintype.card α
  let f : ℕ → ℚ := fun w => ∑ k ∈ range (n + 1), c k * (krawtchoukInt q n k w : ℚ)
  rw [le_div_iff₀ hc0]
  rcases C.eq_empty_or_nonempty with rfl | hC
  · -- Empty code: the right-hand side is a nonnegative sum since `K_k(0; n, q) ≥ 0`.
    simp only [card_empty, Nat.cast_zero, zero_mul]
    refine sum_nonneg fun k hk => ?_
    have hck_nonneg : 0 ≤ c k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact le_of_lt hc0
      · exact hck k (mem_Icc.mpr ⟨hkpos, Nat.lt_succ_iff.mp (mem_range.mp hk)⟩)
    have hk0_nonneg : (0 : ℚ) ≤ (krawtchoukInt q n k 0 : ℚ) := by
      rw [krawtchoukInt_zero_right]
      exact_mod_cast mul_nonneg (pow_nonneg (by omega : (0 : ℤ) ≤ (q : ℤ) - 1) k)
        (Nat.cast_nonneg _)
    exact mul_nonneg hck_nonneg hk0_nonneg
  · -- Nonempty code: sandwich `∑_{x, y ∈ C} f(d(x, y))` between `|C|^2 c_0` and `|C| f(0)`.
    have hcard_pos : (0 : ℚ) < (C.card : ℚ) := Nat.cast_pos.mpr hC.card_pos
    have hupper : ∑ x ∈ C, ∑ y ∈ C, f (vecHammingDist x y) ≤ (C.card : ℚ) * f 0 := by
      calc
        ∑ x ∈ C, ∑ y ∈ C, f (vecHammingDist x y)
          ≤ ∑ _x ∈ C, f 0 := by
            refine sum_le_sum fun x hx => ?_
            rw [← add_sum_erase C _ hx]
            have hself : vecHammingDist x x = 0 := by simp [vecHammingDist]
            rw [hself]
            have hrest : ∑ y ∈ C.erase x, f (vecHammingDist x y) ≤ 0 := by
              refine sum_nonpos fun y hy => ?_
              have hdn : vecHammingDist x y ≤ n := le_trans (card_filter_le _ _) (by simp)
              exact hfw (vecHammingDist x y)
                (mem_Icc.mpr ⟨hd x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm, hdn⟩)
            linarith
        _ = (C.card : ℚ) * f 0 := by simp [f]
    have hlower :
        (C.card : ℚ) * ((C.card : ℚ) * c 0) ≤ ∑ x ∈ C, ∑ y ∈ C, f (vecHammingDist x y) := by
      have hswap :
          ∑ x ∈ C, ∑ y ∈ C, f (vecHammingDist x y) =
            ∑ k ∈ range (n + 1),
              c k * ((∑ x ∈ C, ∑ y ∈ C, krawtchoukInt q n k (vecHammingDist x y) : ℤ) : ℚ) := by
        sum_ring [f, Int.cast_sum]
      rw [hswap, sum_range_succ']
      have hk0 :
          c 0 * ((∑ x ∈ C, ∑ y ∈ C, krawtchoukInt q n 0 (vecHammingDist x y) : ℤ) : ℚ) =
            (C.card : ℚ) * ((C.card : ℚ) * c 0) := by
        have hconst : (∑ x ∈ C, ∑ y ∈ C, krawtchoukInt q n 0 (vecHammingDist x y) : ℤ) =
            (C.card : ℤ) * (C.card : ℤ) := by
          simp [krawtchoukInt_zero_left]
        rw [hconst]
        push_cast
        ring
      have htail :
          0 ≤ ∑ k ∈ range n,
            c (k + 1) *
              ((∑ x ∈ C, ∑ y ∈ C, krawtchoukInt q n (k + 1) (vecHammingDist x y) : ℤ) : ℚ) := by
        refine sum_nonneg fun k hk => ?_
        have hk_lt := mem_range.mp hk
        refine mul_nonneg (hck (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)) ?_
        exact_mod_cast sum_krawtchoukInt_vecHammingDist_nonneg C (k + 1)
      linarith
    exact le_of_mul_le_mul_left (le_trans hlower hupper) hcard_pos

end Delsarte

end Cslib.Code.MacWilliamsGleason
