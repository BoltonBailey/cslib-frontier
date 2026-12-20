/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.BorderConstantDepthLowerBound
public import Mathlib.Data.Nat.Fib.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# All-field Fibonacci multi-scale word border constant-depth lower bounds

This module proves all-field unrestricted-pole border and exact constant-depth arithmetic circuit
lower bounds with Fibonacci exponents over arbitrary fields `K` (of characteristic `0` or any
prime `p > 0`, including `𝔽₂`). Replacing the single-scale irrationality-`2` word `sqrtTwoWord`
with the computable multi-scale continued-fraction convergent word `fibStepWord t m k d` upgrades
the characteristic-free relative-rank pipeline of [LimayeSrinivasanTavenas2021] and [Forbes2024]
from base `2` / `4` to base `φ ≈ 1.618` / `φ² ≈ 2.618`, while weakening the width requirement from
`k ≥ 10 * d` to sublinear `k ≥ fibQ t m ≤ d ^ ((F_{m+1}-1)/(F_{m+2}-1))`:

* **Semantically set-multilinear border formulas (`Δ ≥ 2`):** exponent
  `1 / (Nat.fib (Δ + 2) - 1)`
  (`SPFormula.IsSemSetMultilinear.two_rpow_fib_le_nodeCount_of_approximates_imm`).
* **Unrestricted-pole nonhomogeneous border formulas and multigraph circuits (`Δ ≥ 1`):**
  exponent `1 / (Nat.fib (2 * Δ + 2) - 1)` (`SPFormula.two_rpow_fib_le_of_approximates_imm`,
  `SPCircuit.two_rpow_fib_le_of_approximates_imm`,
  `SPCircuit.two_rpow_fib_le_of_approximates_imm_wireCount`), together with exact non-border
  versions and quantitative `IMM_{w,w}`, `detFamily K`, and `permFamily K` corollaries using
  the tight `smCost d = 2 ^ O(d log d)` bound to obtain an explicit `log (log w)` denominator
  and exponent `1 / (Nat.fib (2 * Δ + 2) - 2)`.

## Honest comparison with existing repository modules and literature

* **Improvement boundary vs. `BorderConstantDepthLowerBound.lean`:** Compared with the sharp
  `√d / 24` bounds already proved in `BorderConstantDepthLowerBound.lean` at low depth, the
  exponent improvement here begins **strictly at `Δ ≥ 3` for set-multilinear formulas** (`1/4,
  1/7, 1/12` vs. `1/7, 1/15, 1/31`; at `Δ = 2`, `BorderConstantDepthLowerBound` already gives
  the sharper `√d / 24`) and **strictly at `Δ ≥ 2` for unrestricted-pole nonhomogeneous border
  circuits** (`1/7, 1/20, 1/54` vs. `1/15, 1/63, 1/255`, and `1/6, 1/19, 1/53` in the
  quantitative `IMM_{w,w}` / `det` / `perm` corollaries; at `Δ = 1`, `BorderConstantDepthLowerBound`
  already gives the sharper `√d / 24`).
* **Method:** This module works directly on top of `BorderConstantDepthLowerBound`, `Word`,
  `RelativeRankUpper`, and `SetMultilinearize` with a 2-letter `greedyWord` + `relRank` proof
  giving unrestricted-pole border nonhomogeneous Fibonacci bounds for `Δ ≥ 2`.
* **Open factor-of-2 depth gap:** Set-multilinearization via `SPFormula.smPart` doubles
  product-depth (`Δ ↦ 2 * Δ`), giving `F_{2Δ+2}` rather than `F_{Δ+2}` for unrestricted
  nonhomogeneous border circuits; closing `F_{2Δ+2}` vs. `F_{Δ+2}` remains open.

## Main definitions

* `Cslib.Circuits.Arithmetic.fibPQ`: computable convergent pair `(p_s, q_s)` for the multi-scale
  continued fraction with partial quotients `b_1 = t` and `b_s = t * q_{s - 1}`.
* `Cslib.Circuits.Arithmetic.fibP`, `Cslib.Circuits.Arithmetic.fibQ`: numerator and denominator
  projections of `fibPQ`.
* `Cslib.Circuits.Arithmetic.fibStepWord`: computable `k`-unbiased Fibonacci multi-scale word over
  `{r * p_m, -(r * q_m)}` with `r = k / fibQ t m`.

## Main results

* `Cslib.Circuits.Arithmetic.fibQ_le_two_mul_pow`,
  `Cslib.Circuits.Arithmetic.mul_fibQ_le_four_mul_abs_sub`: denominator growth bound and universal
  multi-scale convergent imbalance.
* `Cslib.Circuits.Arithmetic.SPFormula.IsSemSetMultilinear`
  (`two_rpow_fib_le_nodeCount_of_approximates_imm`,
  `two_rpow_fib_le_nodeCount_of_approximates_imm_ceil`):
  all-field unrestricted-pole border set-multilinear lower bounds (`Δ ≥ 2`).
* `Cslib.Circuits.Arithmetic.SPCircuit.two_rpow_fib_le_of_approximates_imm_wireCount`,
  `Cslib.Circuits.Arithmetic.SPCircuit.two_rpow_fib_le_of_approximates_imm_wireCount_ceil`,
  `Cslib.Circuits.Arithmetic.SPCircuit.rpow_fib_le_wireCount_of_approximates_imm_square`,
  `Cslib.Circuits.Arithmetic.SPCircuit.rpow_fib_le_wireCount_of_approximates_detFamily`,
  `Cslib.Circuits.Arithmetic.SPCircuit.rpow_fib_le_wireCount_of_approximates_permFamily`:
  all-field unrestricted-pole nonhomogeneous border circuit lower bounds (`Δ ≥ 1`) and quantitative
  `IMM_{w,w}`, `detFamily`, `permFamily` corollaries with `log (log w)` denominator.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021], ECCC TR21-081 rev. 1
* [M. A. Forbes, *Low-depth algebraic circuit lower bounds over any field*][Forbes2024], Cor. 27
-/

public section

namespace Cslib.Circuits.Arithmetic

universe u

open MvPolynomial
open scoped LaurentSeries

/-! ### Part 1: Fibonacci multi-scale continued-fraction convergents and word -/

section FibWord

/-- Computable convergent pair `(p_s, q_s)` for the multi-scale continued fraction with partial
quotients `b_1 = t` (`(p_2, q_2) = (t, t + 1)`) and `b_s = t * q_{s - 1}` for `s ≥ 2`. -/
@[expose] def fibPQ (t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | 1 => (1, 1)
  | 2 => (t, t + 1)
  | s + 3 =>
    let prev2 := fibPQ t (s + 1)
    let prev1 := fibPQ t (s + 2)
    let b := t * prev2.2
    (b * prev1.1 + prev2.1, b * prev1.2 + prev2.2)

/-- Numerator `p_s` of `fibPQ t s`. -/
@[expose] def fibP (t s : ℕ) : ℕ := (fibPQ t s).1

/-- Denominator `q_s` of `fibPQ t s` (`fibQ t s ≤ (2 * t) ^ (Nat.fib (s + 1) - 1)` for all
`t, s ≥ 1`). -/
@[expose] def fibQ (t s : ℕ) : ℕ := (fibPQ t s).2

/-- Computable `k`-unbiased Fibonacci multi-scale word over `{r * p_m, -(r * q_m)}` with
`r = k / fibQ t m`. -/
@[expose] def fibStepWord (t m k d : ℕ) : Fin d → ℤ :=
  let r := k / fibQ t m
  greedyWord ((r * fibP t m : ℕ) : ℤ) ((r * fibQ t m : ℕ) : ℤ) d

private theorem fibP_succ_succ_succ (t s : ℕ) :
    fibP t (s + 3) = t * fibQ t (s + 1) * fibP t (s + 2) + fibP t (s + 1) := rfl

private theorem fibQ_succ_succ_succ (t s : ℕ) :
    fibQ t (s + 3) = t * fibQ t (s + 1) * fibQ t (s + 2) + fibQ t (s + 1) := rfl

/-- Every convergent denominator `fibQ t s` is strictly positive. -/
theorem fibQ_pos (t : ℕ) : ∀ s, 0 < fibQ t s
  | 0 | 1 => Nat.one_pos
  | 2 => Nat.succ_pos t
  | k + 3 => Nat.add_pos_right _ (fibQ_pos t (k + 1))

/-- Every convergent satisfies `fibP t s ≤ fibQ t s`. -/
theorem fibP_le_fibQ (t : ℕ) : ∀ s, fibP t s ≤ fibQ t s
  | 0 => Nat.zero_le 1
  | 1 => le_rfl
  | 2 => Nat.le_succ t
  | k + 3 => Nat.add_le_add (Nat.mul_le_mul_left _ (fibP_le_fibQ t (k + 2)))
      (fibP_le_fibQ t (k + 1))

/-- For `1 ≤ t` and `1 ≤ s`, `fibQ t s ≤ 2 * fibP t s`. -/
theorem fibQ_le_two_mul_fibP {t : ℕ} (ht : 1 ≤ t) : ∀ {s}, 1 ≤ s → fibQ t s ≤ 2 * fibP t s
  | 0, hs => by omega
  | 1, _ => Nat.le_succ 1
  | 2, _ => by
    change t + 1 ≤ 2 * t
    omega
  | k + 3, _ => by
    have h1 := fibQ_le_two_mul_fibP ht (s := k + 1) (by omega)
    have h2 := fibQ_le_two_mul_fibP ht (s := k + 2) (by omega)
    rw [fibP_succ_succ_succ, fibQ_succ_succ_succ]
    linarith [Nat.mul_le_mul_left (t * fibQ t (k + 1)) h2]

/-- For `1 ≤ t` and `1 ≤ s`, denominators grow strictly: `fibQ t s < fibQ t (s + 1)`. -/
theorem fibQ_lt_succ {t : ℕ} (ht : 1 ≤ t) : ∀ {s}, 1 ≤ s → fibQ t s < fibQ t (s + 1)
  | 0, hs => by omega
  | 1, _ => Nat.lt_succ_of_le ht
  | k + 2, _ => by
    rw [fibQ_succ_succ_succ]
    have hq1 := fibQ_pos t (k + 1)
    have hmul : fibQ t (k + 2) ≤ t * fibQ t (k + 1) * fibQ t (k + 2) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hq1)
    omega

/-- Standard determinant identity `p_{s + 1} * q_s - q_{s + 1} * p_s = (-1) ^ s`. -/
theorem fibP_mul_fibQ_sub (t : ℕ) : ∀ s,
    (fibP t (s + 1) : ℤ) * (fibQ t s : ℤ) - (fibQ t (s + 1) : ℤ) * (fibP t s : ℤ) =
      (-1 : ℤ) ^ s
  | 0 => rfl
  | 1 => by
    change (t : ℤ) * 1 - ((t + 1 : ℕ) : ℤ) * 1 = -1
    push_cast
    ring
  | k + 2 => by
    have ih := fibP_mul_fibQ_sub t (k + 1)
    have hp : (fibP t (k + 3) : ℤ) =
        (t : ℤ) * fibQ t (k + 1) * fibP t (k + 2) + fibP t (k + 1) := by
      exact_mod_cast fibP_succ_succ_succ t k
    have hq : (fibQ t (k + 3) : ℤ) =
        (t : ℤ) * fibQ t (k + 1) * fibQ t (k + 2) + fibQ t (k + 1) := by
      exact_mod_cast fibQ_succ_succ_succ t k
    rw [hp, hq, pow_succ]
    linear_combination -ih

/-- Consecutive numerator and denominator `fibP t s` and `fibQ t s` are coprime. -/
theorem coprime_fibP_fibQ (t s : ℕ) : Nat.Coprime (fibP t s) (fibQ t s) := by
  refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
  have hdvd : (p : ℤ) ∣ (-1 : ℤ) ^ s := by
    rw [← fibP_mul_fibQ_sub t s]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp2) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp1) _)
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp
    (isUnit_iff_dvd_one.mp (isUnit_of_dvd_unit hdvd (isUnit_neg_one.pow s))))

/-- **Fibonacci denominator cap**: for all `1 ≤ t` and `s`,
`fibQ t s ≤ (2 * t) ^ (Nat.fib (s + 1) - 1)`. -/
theorem fibQ_le_two_mul_pow {t : ℕ} (ht : 1 ≤ t) : ∀ s,
    fibQ t s ≤ (2 * t) ^ (Nat.fib (s + 1) - 1)
  | 0 | 1 => le_rfl
  | 2 => by
    change t + 1 ≤ (2 * t) ^ 1
    rw [pow_one]
    omega
  | k + 3 => by
    have h1 := fibQ_le_two_mul_pow ht (k + 1)
    have h2 := fibQ_le_two_mul_pow ht (k + 2)
    have hq2 := fibQ_pos t (k + 2)
    have hfactor : fibQ t (k + 3) ≤ 2 * t * (fibQ t (k + 1) * fibQ t (k + 2)) := by
      rw [fibQ_succ_succ_succ]
      have : 1 ≤ t * fibQ t (k + 2) := Nat.mul_pos (by omega) hq2
      nlinarith
    have hf1 : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
    have hf2 : 1 ≤ Nat.fib (k + 3) := Nat.fib_pos.mpr (by omega)
    have hexp : 1 + ((Nat.fib (k + 2) - 1) + (Nat.fib (k + 3) - 1)) = Nat.fib (k + 4) - 1 := by
      have : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      omega
    calc fibQ t (k + 3) ≤ 2 * t * (fibQ t (k + 1) * fibQ t (k + 2)) := hfactor
      _ ≤ 2 * t * ((2 * t) ^ (Nat.fib (k + 2) - 1) * (2 * t) ^ (Nat.fib (k + 3) - 1)) := by
          gcongr
      _ = (2 * t) ^ (Nat.fib (k + 4) - 1) := by
          rw [← hexp, pow_add, pow_add, pow_one]

/-- Convergent rational value `p_s / q_s` in `ℝ`. -/
private noncomputable def fibFrac (t s : ℕ) : ℝ :=
  (fibP t s : ℝ) / (fibQ t s : ℝ)

private theorem fibFrac_succ_sub (t s : ℕ) :
    fibFrac t (s + 1) - fibFrac t s =
      (-1 : ℝ) ^ s / ((fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ)) := by
  have hqs : (fibQ t s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fibQ_pos t s).ne'
  have hqs1 : (fibQ t (s + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fibQ_pos t (s + 1)).ne'
  have hdet : (fibP t (s + 1) : ℝ) * (fibQ t s : ℝ) - (fibQ t (s + 1) : ℝ) * (fibP t s : ℝ) =
      (-1 : ℝ) ^ s := by
    exact_mod_cast fibP_mul_fibQ_sub t s
  simp only [fibFrac]
  field_simp [hqs, hqs1]
  linarith

/-- Alternating convergent bracket: for `1 ≤ s < m`, `fibFrac t m` lies between `fibFrac t (s + 1)`
and `fibFrac t (s + 2)` (or equals `fibFrac t (s + 1)` when `m = s + 1`), yielding
`1 / (2 * q_{s+1}) < (-1)^s * (q_s * (p_m / q_m) - p_s) ≤ 1 / q_{s+1}`. -/
private theorem fib_convergent_bracket {t m s : ℕ} (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hsm : s < m) :
    let γ : ℝ := (-1 : ℝ) ^ s * ((fibQ t s : ℝ) * fibFrac t m - (fibP t s : ℝ))
    1 / (2 * (fibQ t (s + 1) : ℝ)) < γ ∧ γ ≤ 1 / (fibQ t (s + 1) : ℝ) := by
  let g (r : ℕ) : ℝ :=
    (-1 : ℝ) ^ s * ((fibQ t s : ℝ) * fibFrac t (s + 1 + r) - (fibP t s : ℝ))
  let δ (r : ℕ) : ℝ :=
    (fibQ t s : ℝ) / ((fibQ t (s + 1 + r) : ℝ) * (fibQ t (s + 2 + r) : ℝ))
  have hqs_pos : (0 : ℝ) < fibQ t s := Nat.cast_pos.mpr (fibQ_pos t s)
  have hqs1_pos : (0 : ℝ) < fibQ t (s + 1) := Nat.cast_pos.mpr (fibQ_pos t (s + 1))
  have hsq : (-1 : ℝ) ^ s * (-1 : ℝ) ^ s = 1 := by
    rw [← mul_pow]
    norm_num
  have hg0 : g 0 = 1 / (fibQ t (s + 1) : ℝ) := by
    have hdet : (fibP t (s + 1) : ℝ) * (fibQ t s : ℝ) - (fibQ t (s + 1) : ℝ) * (fibP t s : ℝ) =
        (-1 : ℝ) ^ s := by exact_mod_cast fibP_mul_fibQ_sub t s
    dsimp only [g, fibFrac]
    rw [add_zero]
    field_simp [hqs1_pos.ne']
    linear_combination (-1 : ℝ) ^ s * hdet + hsq
  have hstep (r : ℕ) : g (r + 1) - g r = (-1 : ℝ) ^ (r + 1) * δ r := by
    have hsub : fibFrac t (s + 1 + (r + 1)) - fibFrac t (s + 1 + r) =
        (-1 : ℝ) ^ (s + 1 + r) / ((fibQ t (s + 1 + r) : ℝ) * (fibQ t (s + 2 + r) : ℝ)) := by
      simpa only [show s + 1 + (r + 1) = (s + 1 + r) + 1 by omega,
        show s + 2 + r = (s + 1 + r) + 1 by omega] using fibFrac_succ_sub t (s + 1 + r)
    have hpow : (-1 : ℝ) ^ s * (-1 : ℝ) ^ (s + 1 + r) = (-1 : ℝ) ^ (r + 1) := by
      rw [show s + 1 + r = s + (r + 1) by omega, pow_add, ← mul_assoc, hsq, one_mul]
    calc g (r + 1) - g r
        = (-1 : ℝ) ^ s * (fibQ t s : ℝ) *
            (fibFrac t (s + 1 + (r + 1)) - fibFrac t (s + 1 + r)) := by
          dsimp only [g]
          ring
      _ = ((-1 : ℝ) ^ s * (-1 : ℝ) ^ (s + 1 + r)) * δ r := by
          rw [hsub]
          dsimp only [δ]
          ring
      _ = (-1 : ℝ) ^ (r + 1) * δ r := by rw [hpow]
  have hstep_even (n : ℕ) : g (2 * n + 1) - g (2 * n) = -δ (2 * n) := by
    simpa only [(odd_two_mul_add_one n).neg_one_pow, neg_one_mul] using hstep (2 * n)
  have hstep_odd (n : ℕ) : g (2 * n + 2) - g (2 * n + 1) = δ (2 * n + 1) := by
    simpa only [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, (even_two_mul (n + 1)).neg_one_pow,
      one_mul] using hstep (2 * n + 1)
  have hδ_pos (r : ℕ) : 0 < δ r := by
    have : (0 : ℝ) < fibQ t (s + 1 + r) := Nat.cast_pos.mpr (fibQ_pos t _)
    have : (0 : ℝ) < fibQ t (s + 2 + r) := Nat.cast_pos.mpr (fibQ_pos t _)
    positivity
  have hδ_anti (r : ℕ) : δ (r + 1) ≤ δ r := by
    have : (0 : ℝ) < fibQ t (s + 1 + r) := Nat.cast_pos.mpr (fibQ_pos t _)
    have : (0 : ℝ) < fibQ t (s + 2 + r) := Nat.cast_pos.mpr (fibQ_pos t _)
    have hlt : (fibQ t (s + 1 + r) : ℝ) ≤ fibQ t (s + 2 + (r + 1)) := by
      rw [show s + 2 + (r + 1) = (s + 1 + r) + 2 by omega]
      exact_mod_cast ((fibQ_lt_succ ht (by omega : 1 ≤ s + 1 + r)).trans
        (fibQ_lt_succ ht (by omega : 1 ≤ s + 1 + r + 1))).le
    dsimp only [δ]
    rw [show s + 1 + (r + 1) = s + 2 + r by omega, mul_comm (fibQ t (s + 2 + r) : ℝ)]
    gcongr
  have hbound (n : ℕ) : g 1 ≤ g (2 * n + 1) ∧ g (2 * n + 1) ≤ g (2 * n) ∧ g (2 * n) ≤ g 0 := by
    induction n with
    | zero => exact ⟨le_rfl, by linarith only [hstep_even 0, hδ_pos 0], le_rfl⟩
    | succ n ih =>
      have hc := hstep_even (n + 1)
      rw [show 2 * (n + 1) = 2 * n + 2 by omega] at hc ⊢
      exact ⟨by linarith only [ih.1, hstep_odd n, hc, hδ_anti (2 * n + 1)],
        by linarith only [hc, hδ_pos (2 * n + 2)],
        by linarith only [ih.2.2, hstep_even n, hstep_odd n, hδ_anti (2 * n)]⟩
  have hg1_gt : 1 / (2 * (fibQ t (s + 1) : ℝ)) < g 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hq2_gt : 2 * fibQ t (k + 1) < fibQ t (k + 3) := by
      have hq1 := fibQ_pos t (k + 1)
      have hlt : 2 ≤ fibQ t (k + 2) :=
        Nat.succ_le_of_lt (lt_of_le_of_lt hq1 (fibQ_lt_succ ht (s := k + 1) (by omega)))
      have htq : 2 ≤ t * fibQ t (k + 2) := by nlinarith
      rw [fibQ_succ_succ_succ]
      nlinarith
    have hq2R : 2 * (fibQ t (k + 1) : ℝ) < fibQ t (k + 3) := by exact_mod_cast hq2_gt
    have : (0 : ℝ) < fibQ t (k + 3) := Nat.cast_pos.mpr (fibQ_pos t (k + 3))
    have hδ0 : δ 0 < 1 / (2 * (fibQ t (k + 2) : ℝ)) := by
      dsimp only [δ]
      rw [add_zero, add_zero, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hhalf : 1 / (2 * (fibQ t (k + 2) : ℝ)) + 1 / (2 * (fibQ t (k + 2) : ℝ)) =
        1 / (fibQ t (k + 2) : ℝ) := by ring
    linarith only [hg0, hstep_even 0, hδ0, hhalf]
  have hgr : g 1 ≤ g (m - (s + 1)) ∧ g (m - (s + 1)) ≤ g 0 := by
    rcases Nat.even_or_odd' (m - (s + 1)) with ⟨n, hn | hn⟩
    · rw [hn]
      exact ⟨(hbound n).1.trans (hbound n).2.1, (hbound n).2.2⟩
    · rw [hn]
      exact ⟨(hbound n).1, (hbound n).2.1.trans (hbound n).2.2⟩
  have hgm : g (m - (s + 1)) = (-1 : ℝ) ^ s * ((fibQ t s : ℝ) * fibFrac t m - (fibP t s : ℝ)) := by
    dsimp only [g]
    rw [Nat.add_sub_cancel' (by omega)]
  exact ⟨hg1_gt.trans_le (hgm ▸ hgr.1), (hgm ▸ hgr.2).trans_eq hg0⟩

/-- **Universal multi-scale convergent imbalance**: for all `1 ≤ t`, `1 ≤ s < m`, and `a, b : ℕ`
with `2 * (a + b) ≤ fibQ t (s + 1)`,
`((a + b) * fibQ t m : ℝ) ≤ 4 * fibQ t s * fibQ t (s + 1) * |a * fibP t m - b * fibQ t m|`. -/
theorem mul_fibQ_le_four_mul_abs_sub {t m s a b : ℕ} (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hsm : s < m)
    (hab2 : 2 * (a + b) ≤ fibQ t (s + 1)) :
    (((a + b) * fibQ t m : ℕ) : ℝ) ≤
      4 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ) *
        |(a : ℝ) * (fibP t m : ℝ) - (b : ℝ) * (fibQ t m : ℝ)| := by
  have hqs_pos : (0 : ℝ) < fibQ t s := Nat.cast_pos.mpr (fibQ_pos t s)
  have hqs1_pos : (0 : ℝ) < fibQ t (s + 1) := Nat.cast_pos.mpr (fibQ_pos t (s + 1))
  have hqm_pos : (0 : ℝ) < fibQ t m := Nat.cast_pos.mpr (fibQ_pos t m)
  set β : ℝ := fibFrac t m
  set γ : ℝ := (-1 : ℝ) ^ s * ((fibQ t s : ℝ) * β - (fibP t s : ℝ))
  obtain ⟨hγ_lo, hγ_hi⟩ := fib_convergent_bracket ht hs1 hsm
  have hγ_pos : 0 < γ := (by positivity : (0 : ℝ) < 1 / (2 * fibQ t (s + 1))).trans hγ_lo
  set N : ℤ := (a : ℤ) * (fibP t s : ℤ) - (b : ℤ) * (fibQ t s : ℤ)
  have hsplit : (fibQ t s : ℝ) * ((a : ℝ) * β - (b : ℝ)) =
      (N : ℝ) + (-1 : ℝ) ^ s * (a : ℝ) * γ := by
    have hsq : (-1 : ℝ) ^ s * (-1 : ℝ) ^ s = 1 := by
      rw [← mul_pow]
      norm_num
    dsimp only [N, γ]
    push_cast
    linear_combination -((a : ℝ) * ((fibQ t s : ℝ) * β - (fibP t s : ℝ))) * hsq
  have hab2R : 2 * ((a : ℝ) + (b : ℝ)) ≤ (fibQ t (s + 1) : ℝ) := by exact_mod_cast hab2
  have hcore : ((a : ℝ) + (b : ℝ)) / (4 * (fibQ t (s + 1) : ℝ)) ≤
      (fibQ t s : ℝ) * |(a : ℝ) * β - (b : ℝ)| := by
    rw [← abs_of_pos hqs_pos, ← abs_mul, hsplit]
    by_cases hN0 : N = 0
    · simp only [hN0, Int.cast_zero, zero_add, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, Nat.abs_cast, abs_of_pos hγ_pos]
      have hba : (b : ℝ) ≤ a := by
        have heq : a * fibP t s = b * fibQ t s := by exact_mod_cast sub_eq_zero.mp hN0
        exact_mod_cast Nat.le_of_mul_le_mul_right
          (heq ▸ Nat.mul_le_mul_left a (fibP_le_fibQ t s)) (fibQ_pos t s)
      calc ((a : ℝ) + (b : ℝ)) / (4 * (fibQ t (s + 1) : ℝ))
          ≤ (2 * (a : ℝ)) / (4 * (fibQ t (s + 1) : ℝ)) := by gcongr; linarith
        _ = (a : ℝ) * (1 / (2 * (fibQ t (s + 1) : ℝ))) := by ring
        _ ≤ (a : ℝ) * γ := by gcongr
    · have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN0
      have hterm : |(-1 : ℝ) ^ s * (a : ℝ) * γ| ≤ 1 / 2 := by
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
          abs_of_pos hγ_pos]
        calc (a : ℝ) * γ ≤ (a : ℝ) * (1 / (fibQ t (s + 1) : ℝ)) := by gcongr
          _ ≤ ((a : ℝ) + (b : ℝ)) / (fibQ t (s + 1) : ℝ) := by
              rw [mul_one_div]
              gcongr
              linarith [Nat.cast_nonneg (α := ℝ) b]
          _ ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hqs1_pos two_pos]
              linarith
      have hrev : |(N : ℝ)| - |(-1 : ℝ) ^ s * (a : ℝ) * γ| ≤
          |(N : ℝ) + (-1 : ℝ) ^ s * (a : ℝ) * γ| := by
        simpa only [sub_neg_eq_add, abs_neg] using
          abs_sub_abs_le_abs_sub (N : ℝ) (-((-1 : ℝ) ^ s * (a : ℝ) * γ))
      have hhalf : ((a : ℝ) + (b : ℝ)) / (4 * (fibQ t (s + 1) : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
      linarith only [hN1, hterm, hrev, hhalf]
  have hmul_beta : |(a : ℝ) * (fibP t m : ℝ) - (b : ℝ) * (fibQ t m : ℝ)| =
      |(a : ℝ) * β - (b : ℝ)| * (fibQ t m : ℝ) := by
    conv_rhs => rw [← abs_of_pos hqm_pos]
    rw [← abs_mul]
    congr 1
    dsimp only [β, fibFrac]
    field_simp [hqm_pos.ne']
  rw [hmul_beta]
  have h4 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * fibQ t (s + 1))).mp hcore
  push_cast
  nlinarith

/-- Every letter of `fibStepWord t m k d` is `r * p_m` or `-(r * q_m)` where `r = k / fibQ t m`. -/
theorem fibStepWord_eq_or (t m k d : ℕ) (i : Fin d) :
    fibStepWord t m k d i = ((k / fibQ t m * fibP t m : ℕ) : ℤ) ∨
      fibStepWord t m k d i = -((k / fibQ t m * fibQ t m : ℕ) : ℤ) :=
  greedyWord_eq_or _ _ i

/-- `fibStepWord t m k d` is `k`-unbiased for every `t, m, k, d`. -/
theorem isUnbiased_fibStepWord (t m k d : ℕ) : IsUnbiased (fibStepWord t m k d) k := by
  have hle : ((k / fibQ t m * fibP t m : ℕ) : ℤ) ≤ ((k / fibQ t m * fibQ t m : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left (k / fibQ t m) (fibP_le_fibQ t m)
  have hu := isUnbiased_greedyWord (d := d) (Int.natCast_nonneg _) hle
  intro j hj
  exact (hu j hj).trans (Nat.div_mul_le_self k (fibQ t m))

/-- The total sum of `fibStepWord t m k d` has absolute value at most `k`. -/
theorem natAbs_sum_fibStepWord_le (t m k d : ℕ) :
    (∑ i, fibStepWord t m k d i).natAbs ≤ k := by
  simpa using isUnbiased_fibStepWord t m k d d le_rfl

end FibWord

/-! ### Part 2: Relative-rank induction and all-field Fibonacci border/exact lower bounds -/

section FibLowerBound

/-- Product-depth potential `Φ_δ(M)` for the Fibonacci multi-scale induction. -/
private noncomputable def fibPhi (t : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, M => M
  | δ + 2, M =>
    min (fibPhi t (δ + 1) ((fibQ t (δ + 2) : ℝ) / 2))
        (M / ((fibQ t (δ + 1) : ℝ) * (fibQ t (δ + 2) : ℝ)))

private theorem fibPhi_mono {t : ℕ} : ∀ {δ : ℕ} {M₁ M₂ : ℝ}, M₁ ≤ M₂ →
    fibPhi t δ M₁ ≤ fibPhi t δ M₂
  | 0, _, _, _ => le_rfl
  | 1, _, _, h => h
  | _ + 2, _, _, h => min_le_min_left _ (by gcongr)

private theorem fibPhi_le_self {t : ℕ} : ∀ {δ : ℕ} {M : ℝ}, 0 ≤ M → fibPhi t δ M ≤ M
  | 0, _, hM => hM
  | 1, _, _ => le_rfl
  | δ' + 2, _, hM => (min_le_right _ _).trans (div_le_self hM (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast fibQ_pos t (δ' + 1)) (by exact_mod_cast fibQ_pos t (δ' + 2))))

private theorem min_le_fibPhi {t δ : ℕ} (hδ : 2 ≤ δ) (M : ℝ) :
    min ((t : ℝ) / 2) (M / ((fibQ t (δ - 1) : ℝ) * (fibQ t δ : ℝ))) ≤ fibPhi t δ M := by
  induction δ, hδ using Nat.le_induction generalizing M with
  | base =>
    simp only [fibPhi, Nat.reduceSub]
    refine min_le_min_right _ ?_
    change (t : ℝ) / 2 ≤ ((t + 1 : ℕ) : ℝ) / 2
    push_cast
    linarith
  | succ δ hδ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, δ = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simp only [fibPhi, Nat.add_sub_cancel] at ih ⊢
    refine min_le_min_right _ ((le_min le_rfl ?_).trans (ih ((fibQ t (k + 2) : ℝ) / 2)))
    have hrec : (fibQ t (k + 2) : ℝ) =
        (t : ℝ) * (fibQ t k : ℝ) * (fibQ t (k + 1) : ℝ) + (fibQ t k : ℝ) := by
      cases k with
      | zero => omega
      | succ k' => exact_mod_cast fibQ_succ_succ_succ t k'
    have hqk : (0 : ℝ) < fibQ t k := Nat.cast_pos.mpr (fibQ_pos t k)
    have hqk1 : (0 : ℝ) < fibQ t (k + 1) := Nat.cast_pos.mpr (fibQ_pos t (k + 1))
    rw [div_div, le_div_iff₀ (by positivity), hrec]
    nlinarith

private theorem lt_two_mul_div_mul {k q : ℕ} (hq : 0 < q) (hk : q ≤ k) :
    k < 2 * (k / q * q) := by
  have := Nat.div_add_mod k q
  have := Nat.mod_lt k hq
  have := Nat.div_pos hk hq
  nlinarith

/-- Single-block imbalance for `fibStepWord`: for `1 ≤ t`, `1 ≤ m`, `fibQ t m ≤ k`, and
`T.card ≤ 1`, the relative rank on `T` is at most `2 ^ (-(T.card * (k / 16)))`. -/
private theorem relRank_le_two_rpow_fib_small {σ K : Type*} [Fintype σ] [Field K] {d : ℕ}
    {blk : σ → Fin d} {t m k : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) (hk : fibQ t m ≤ k)
    (hblk : ∀ i, Fintype.card {x : σ // blk x = i} = 2 ^ (fibStepWord t m k d i).natAbs)
    {T : Finset (Fin d)} (hT : T.card ≤ 1) (f : MvPolynomial σ K) :
    relRank blk (wordPos (fibStepWord t m k d) ∩ T) (wordNeg (fibStepWord t m k d) ∩ T) f ≤
      2 ^ (-((T.card : ℝ) * ((k : ℝ) / 16))) := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simpa using relRank_le_one blk _ _ f
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hT hne.card_pos)
    refine (relRank_le_two_rpow_abs_sum (fibStepWord t m k d) hblk {i} f).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul]
    have hkrR : (k : ℝ) < 2 * (((k / fibQ t m : ℕ) : ℝ) * (fibQ t m : ℝ)) := by
      exact_mod_cast lt_two_mul_div_mul (fibQ_pos t m) hk
    have hqp : (fibQ t m : ℝ) ≤ 2 * (fibP t m : ℝ) := by
      exact_mod_cast fibQ_le_two_mul_fibP ht hm
    rcases fibStepWord_eq_or t m k d i with h | h <;> rw [h]
    · rw [Int.cast_natCast, Nat.cast_mul, abs_of_nonneg (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (k / fibQ t m)]
    · rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, abs_neg, abs_of_nonneg (by positivity)]
      linarith

/-- Multi-scale Type-2 relative-rank bound for `fibStepWord`: for `1 ≤ s < m` and
`2 * T.card ≤ fibQ t (s + 1)`, relative rank on `T` is at most
`2 ^ (-(T.card * (k / (16 * fibQ t s * fibQ t (s + 1)))))`. -/
private theorem relRank_le_two_rpow_fib_small_scale {σ K : Type*} [Fintype σ] [Field K] {d : ℕ}
    {blk : σ → Fin d} {t m s k : ℕ} (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hsm : s < m)
    (hk : fibQ t m ≤ k)
    (hblk : ∀ i, Fintype.card {x : σ // blk x = i} = 2 ^ (fibStepWord t m k d i).natAbs)
    {T : Finset (Fin d)} (hT : 2 * T.card ≤ fibQ t (s + 1)) (f : MvPolynomial σ K) :
    relRank blk (wordPos (fibStepWord t m k d) ∩ T) (wordNeg (fibStepWord t m k d) ∩ T) f ≤
      2 ^ (-((T.card : ℝ) * ((k : ℝ) / (16 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ))))) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simpa using relRank_le_one blk _ _ f
  · refine (relRank_le_two_rpow_abs_sum (fibStepWord t m k d) hblk T f).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    set w := fibStepWord t m k d
    set r := k / fibQ t m
    set negVal : ℤ := -((r * fibQ t m : ℕ) : ℤ)
    set b := (T.filter fun i => w i = negVal).card
    set a := (T.filter fun i => ¬ w i = negVal).card
    have hab : b + a = T.card := Finset.card_filter_add_card_filter_not _
    have hsum : ∑ i ∈ T, (w i : ℝ) =
        (r : ℝ) * ((a : ℝ) * (fibP t m : ℝ) - (b : ℝ) * (fibQ t m : ℝ)) := by
      have h1 : ∑ i ∈ T.filter (fun i => w i = negVal), (w i : ℝ) =
          (b : ℝ) * (-((r : ℝ) * (fibQ t m : ℝ))) := by
        calc ∑ i ∈ T.filter (fun i => w i = negVal), (w i : ℝ)
            = ∑ _i ∈ T.filter (fun i => w i = negVal), (-((r : ℝ) * (fibQ t m : ℝ))) :=
              Finset.sum_congr rfl fun i hi => by
                rw [(Finset.mem_filter.mp hi).2]
                dsimp only [negVal]
                push_cast
                ring
          _ = (b : ℝ) * (-((r : ℝ) * (fibQ t m : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ i ∈ T.filter (fun i => ¬ w i = negVal), (w i : ℝ) =
          (a : ℝ) * ((r : ℝ) * (fibP t m : ℝ)) := by
        calc ∑ i ∈ T.filter (fun i => ¬ w i = negVal), (w i : ℝ)
            = ∑ _i ∈ T.filter (fun i => ¬ w i = negVal), ((r : ℝ) * (fibP t m : ℝ)) :=
              Finset.sum_congr rfl fun i hi => by
                have hor : w i = ((r * fibP t m : ℕ) : ℤ) :=
                  (fibStepWord_eq_or t m k d i).resolve_right (Finset.mem_filter.mp hi).2
                rw [hor, Int.cast_natCast, Nat.cast_mul]
          _ = (a : ℝ) * ((r : ℝ) * (fibP t m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not T (fun i => w i = negVal), h1, h2]
      ring
    have hlem : ((a : ℝ) + (b : ℝ)) * (fibQ t m : ℝ) ≤
        4 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ) *
          |(a : ℝ) * (fibP t m : ℝ) - (b : ℝ) * (fibQ t m : ℝ)| := by
      simpa only [Nat.cast_mul, Nat.cast_add] using
        mul_fibQ_le_four_mul_abs_sub (a := a) (b := b) ht hs1 hsm (by omega)
    have hkr : (k : ℝ) ≤ 2 * ((r : ℝ) * (fibQ t m : ℝ)) := by
      exact_mod_cast (lt_two_mul_div_mul (fibQ_pos t m) hk).le
    have : (0 : ℝ) < fibQ t s := Nat.cast_pos.mpr (fibQ_pos t s)
    have : (0 : ℝ) < fibQ t (s + 1) := Nat.cast_pos.mpr (fibQ_pos t (s + 1))
    have hT_eq : (T.card : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast (by omega : T.card = a + b)
    have hbound : (T.card : ℝ) * (k : ℝ) ≤
        8 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ) * |∑ i ∈ T, (w i : ℝ)| := by
      rw [hsum, abs_mul, Nat.abs_cast, hT_eq]
      calc ((a : ℝ) + (b : ℝ)) * (k : ℝ)
          ≤ ((a : ℝ) + (b : ℝ)) * (2 * ((r : ℝ) * (fibQ t m : ℝ))) := by gcongr
        _ = 2 * (r : ℝ) * (((a : ℝ) + (b : ℝ)) * (fibQ t m : ℝ)) := by ring
        _ ≤ 2 * (r : ℝ) * (4 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ) *
              |(a : ℝ) * (fibP t m : ℝ) - (b : ℝ) * (fibQ t m : ℝ)|) := by gcongr
        _ = 8 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ) *
              ((r : ℝ) * |(a : ℝ) * (fibP t m : ℝ) - (b : ℝ) * (fibQ t m : ℝ)|) := by ring
    have hdiv : (T.card : ℝ) * ((k : ℝ) / (16 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ))) ≤
        |∑ i ∈ T, (w i : ℝ)| / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith

/-- **Relative-rank upper bound for syntactically set-multilinear formulas under `fibStepWord`**. -/
private theorem SPFormula.IsSetMultilinear.relRank_polynomial_le_fib
    {K : Type*} [Field K] {n d t m k δ : ℕ} {blk : Fin n → Fin d}
    (ht : 1 ≤ t) (hδ1 : 1 ≤ δ) (hδm : δ ≤ m) (hk : fibQ t m ≤ k)
    (hblk : ∀ i, Fintype.card {x : Fin n // blk x = i} = 2 ^ (fibStepWord t m k d i).natAbs)
    {F : SPFormula K n} {S : Finset (Fin d)} (hF : F.IsSetMultilinear blk S)
    (hFδ : F.productDepth ≤ δ) :
    relRank blk (wordPos (fibStepWord t m k d) ∩ S) (wordNeg (fibStepWord t m k d) ∩ S)
      F.polynomial ≤ F.nodeCount * 2 ^ (-((k : ℝ) / 16 * fibPhi t δ (S.card : ℝ))) := by
  have hm1 : 1 ≤ m := hδ1.trans hδm
  have hnode (G : SPFormula K n) : (1 : ℝ) ≤ G.nodeCount := by
    exact_mod_cast Formula.nodeCount_pos G
  induction δ, hδ1 using Nat.le_induction generalizing F S with
  | base =>
    refine SPFormula.relRank_polynomial_le_nodeCount_mul _ _ 1
      (fun U => 2 ^ (-((k : ℝ) / 16 * (U.card : ℝ))))
      (fun _ => by positivity)
      (fun U hU f => (relRank_le_two_rpow_fib_small ht hm1 hk hblk hU f).trans_eq
        (congrArg ((2 : ℝ) ^ ·) (by ring)))
      (fun arity G T hT hG hG1 => ?_) hF hFδ
    rw [SPFormula.polynomial_mul]
    refine (relRank_prod_le_two_rpow _ _ Finset.univ T _ (hT.set_pairwise _)
      (fun j _ => (hG j).isSetMultilinear_polynomial) ((k : ℝ) / 16) fun j _ => ?_).trans
      ((congrArg ((2 : ℝ) ^ ·) (by ring)).trans_le
        (le_mul_of_one_le_left (by positivity) (hnode _)))
    rcases (hG j).card_le_one_or_polynomial_eq_zero (Nat.lt_one_iff.mp (hG1 j)) with h | h
    · exact relRank_le_two_rpow_fib_small ht hm1 hk hblk h _
    · rw [h, relRank_zero]; positivity
  | succ δ hδ1 ih =>
    refine SPFormula.relRank_polynomial_le_nodeCount_mul _ _ (δ + 1)
      (fun U => 2 ^ (-((k : ℝ) / 16 * fibPhi t (δ + 1) (U.card : ℝ))))
      (fun _ => by positivity) (fun U hU f => ?_) (fun arity G T hT hG hGδ => ?_) hF hFδ
    · refine (relRank_le_two_rpow_fib_small ht hm1 hk hblk hU f).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      have hle := fibPhi_le_self (t := t) (δ := δ + 1) (Nat.cast_nonneg U.card)
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · have hGp := fun j (_ : j ∈ (Finset.univ : Finset (Fin arity))) =>
        (hG j).isSetMultilinear_polynomial
      have hdisj := hT.set_pairwise (↑(Finset.univ : Finset (Fin arity)))
      rw [SPFormula.polynomial_mul]
      by_cases htype : ∃ j, fibQ t (δ + 1) < 2 * (T j).card
      · obtain ⟨j, hj⟩ := htype
        refine (relRank_prod_le_of_mem _ _ T _ hdisj hGp (Finset.mem_univ j)).trans
          ((ih (by omega) (hG j) (Nat.lt_succ_iff.mp (hGδ j))).trans ?_)
        have hhalf : (fibQ t (δ + 1) : ℝ) / 2 ≤ ((T j).card : ℝ) := by
          have : (fibQ t (δ + 1) : ℝ) < 2 * ((T j).card : ℝ) := by exact_mod_cast hj
          linarith
        have hphi : fibPhi t (δ + 1) ((Finset.univ.biUnion T).card : ℝ) ≤
            fibPhi t δ ((T j).card : ℝ) := by
          obtain ⟨δ', rfl⟩ : ∃ δ', δ = δ' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          exact (min_le_left _ _).trans (fibPhi_mono hhalf)
        have hnc : ((G j).nodeCount : ℝ) ≤ (SPFormula.mul G).nodeCount := by
          exact_mod_cast SPFormula.nodeCount_le_nodeCount_mul G j
        exact mul_le_mul hnc
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
          (by positivity) (by positivity)
      · push Not at htype
        refine (relRank_prod_le_two_rpow _ _ Finset.univ T _ hdisj hGp
          ((k : ℝ) / (16 * (fibQ t δ : ℝ) * (fibQ t (δ + 1) : ℝ)))
          fun j _ => relRank_le_two_rpow_fib_small_scale ht hδ1 (by omega) hk hblk
            (htype j) _).trans ?_
        have hphi : fibPhi t (δ + 1) ((Finset.univ.biUnion T).card : ℝ) ≤
            ((Finset.univ.biUnion T).card : ℝ) / ((fibQ t δ : ℝ) * (fibQ t (δ + 1) : ℝ)) := by
          obtain ⟨δ', rfl⟩ : ∃ δ', δ = δ' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          exact min_le_right _ _
        refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans
          (le_mul_of_one_le_left (by positivity) (hnode _))
        have hmul_eq : ((Finset.univ.biUnion T).card : ℝ) *
            ((k : ℝ) / (16 * (fibQ t δ : ℝ) * (fibQ t (δ + 1) : ℝ))) =
            (k : ℝ) / 16 * (((Finset.univ.biUnion T).card : ℝ) /
              ((fibQ t δ : ℝ) * (fibQ t (δ + 1) : ℝ))) := by ring
        rw [hmul_eq]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Lower bound on `fibPhi t m d` when `t = ⌊d ^ (1 / (F_{m+2} - 1)) / 2⌋` and
`2 ^ (F_{m+2} - 1) ≤ d` (`m ≥ 2`). -/
private theorem fibPhi_lower_bound {m d : ℕ} (hm : 2 ≤ m)
    (hd : 2 ^ (Nat.fib (m + 2) - 1) ≤ d) :
    let E := Nat.fib (m + 2) - 1
    let t := Nat.floor ((d : ℝ) ^ (1 / (E : ℝ)) / 2)
    1 ≤ t ∧
      (2 * (t : ℝ)) ≤ (d : ℝ) ^ (1 / (E : ℝ)) ∧
      (d : ℝ) ^ (1 / (E : ℝ)) / 8 ≤ fibPhi t m (d : ℝ) := by
  set E := Nat.fib (m + 2) - 1
  have hf_ge : 3 ≤ Nat.fib (m + 2) := (by decide : 3 ≤ Nat.fib 4).trans (Nat.fib_mono (by omega))
  have hE_pos : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have h2_le_rpow : (2 : ℝ) ≤ (d : ℝ) ^ (1 / (E : ℝ)) := by
    have hpow : ((2 : ℝ) ^ E) ^ (1 / (E : ℝ)) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_one_div_cancel hE_pos.ne',
        Real.rpow_one]
    rw [← hpow]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd) (by positivity)
  set t := Nat.floor ((d : ℝ) ^ (1 / (E : ℝ)) / 2)
  have ht1 : 1 ≤ t := Nat.le_floor (by linarith)
  have h2t_le : 2 * (t : ℝ) ≤ (d : ℝ) ^ (1 / (E : ℝ)) := by
    linarith [Nat.floor_le (a := (d : ℝ) ^ (1 / (E : ℝ)) / 2) (by positivity)]
  have h2t_pow : ((2 * t : ℕ) : ℝ) ^ E ≤ (d : ℝ) := by
    calc ((2 * t : ℕ) : ℝ) ^ E = (2 * (t : ℝ)) ^ (E : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ ((d : ℝ) ^ (1 / (E : ℝ))) ^ (E : ℝ) := by gcongr
      _ = (d : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg d), one_div_mul_cancel hE_pos.ne', Real.rpow_one]
  have hq_prod_nat : 2 * t * (fibQ t (m - 1) * fibQ t m) ≤ (2 * t) ^ E := by
    have h1 := fibQ_le_two_mul_pow ht1 (m - 1)
    have h2 := fibQ_le_two_mul_pow ht1 m
    have hf1 : 1 ≤ Nat.fib m := Nat.fib_pos.mpr (by omega)
    have hf2 : 1 ≤ Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
    have hexp : 1 + ((Nat.fib (m - 1 + 1) - 1) + (Nat.fib (m + 1) - 1)) = E := by
      have : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      rw [show m - 1 + 1 = m by omega]
      omega
    calc 2 * t * (fibQ t (m - 1) * fibQ t m)
        ≤ 2 * t * ((2 * t) ^ (Nat.fib (m - 1 + 1) - 1) * (2 * t) ^ (Nat.fib (m + 1) - 1)) := by
          gcongr
      _ = (2 * t) ^ E := by rw [← hexp, pow_add, pow_add, pow_one]
  have hq_prod_le_d : 2 * (t : ℝ) * ((fibQ t (m - 1) : ℝ) * (fibQ t m : ℝ)) ≤ (d : ℝ) :=
    (by exact_mod_cast hq_prod_nat : _ ≤ ((2 * t : ℕ) : ℝ) ^ E).trans h2t_pow
  have ht_half_le_div : (t : ℝ) / 2 ≤ (d : ℝ) / ((fibQ t (m - 1) : ℝ) * (fibQ t m : ℝ)) := by
    have : (0 : ℝ) < fibQ t (m - 1) := Nat.cast_pos.mpr (fibQ_pos t (m - 1))
    have : (0 : ℝ) < fibQ t m := Nat.cast_pos.mpr (fibQ_pos t m)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hphi_ge : (t : ℝ) / 2 ≤ fibPhi t m (d : ℝ) :=
    (le_min le_rfl ht_half_le_div).trans (min_le_fibPhi hm (d : ℝ))
  have hrpow_lt : (d : ℝ) ^ (1 / (E : ℝ)) / 2 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht1R : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  exact ⟨ht1, h2t_le, by linarith⟩

/-- Clean `Nat.ceil` width bridge: `⌈d ^ ((F_{m+1} - 1) / (F_{m+2} - 1))⌉₊ ≤ k` implies
`fibQ t m ≤ k`. -/
theorem fibQ_le_of_ceil_rpow_le {m d k : ℕ} (hm : 2 ≤ m)
    (hd : 2 ^ (Nat.fib (m + 2) - 1) ≤ d)
    (hk : Nat.ceil ((d : ℝ) ^ (((Nat.fib (m + 1) - 1 : ℕ) : ℝ) /
      ((Nat.fib (m + 2) - 1 : ℕ) : ℝ))) ≤ k) :
    fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (m + 2) - 1 : ℕ) : ℝ)) / 2)) m ≤ k := by
  obtain ⟨ht1, h2t_le, _⟩ := fibPhi_lower_bound hm hd
  set E := Nat.fib (m + 2) - 1
  set t := Nat.floor ((d : ℝ) ^ (1 / (E : ℝ)) / 2)
  have hq : (fibQ t m : ℝ) ≤ (d : ℝ) ^ (((Nat.fib (m + 1) - 1 : ℕ) : ℝ) / (E : ℝ)) := by
    calc (fibQ t m : ℝ) ≤ (2 * (t : ℝ)) ^ ((Nat.fib (m + 1) - 1 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast fibQ_le_two_mul_pow ht1 m
      _ ≤ ((d : ℝ) ^ (1 / (E : ℝ))) ^ ((Nat.fib (m + 1) - 1 : ℕ) : ℝ) := by gcongr
      _ = (d : ℝ) ^ (((Nat.fib (m + 1) - 1 : ℕ) : ℝ) / (E : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg d), one_div_mul_eq_div]
  exact Nat.cast_le.mp ((hq.trans (Nat.le_ceil _)).trans (by exact_mod_cast hk))

private theorem SPFormula.IsSemSetMultilinear.mapScalars {K K' : Type*} [CommSemiring K]
    [CommSemiring K'] (φ : K →+* K') {N d : ℕ} {blk : Fin N → Fin d} {F : SPFormula K N}
    (hF : F.IsSemSetMultilinear blk) :
    (F.mapScalars φ).IsSemSetMultilinear blk := by
  induction F with
  | input i => trivial
  | gate op args ih =>
    rcases hF with ⟨⟨S, hS⟩, hargs⟩
    refine ⟨⟨S, fun m hm => ?_⟩, fun j => ?_⟩
    · change m ∈ (SPFormula.mapScalars (Formula.gate op args) φ).polynomial.support at hm
      rw [SPFormula.polynomial_mapScalars, mem_support_iff, coeff_map] at hm
      exact hS m (mem_support_iff.mpr fun h0 => hm (by rw [h0, map_zero]))
    · cases op with
      | add m c => exact ih j (hargs j)
      | mul m => exact ih j (hargs j)
      | const a => exact Fin.elim0 j

/-- **All-field unrestricted-pole border syntactically set-multilinear lower bound with Fibonacci
exponent `1 / (Nat.fib (Δ + 2) - 1)`** (`Δ ≥ 2`, sublinear width `k ≥ fibQ t Δ`). -/
theorem SPFormula.IsSetMultilinear.two_rpow_fib_le_nodeCount_of_approximates_imm
    {K : Type*} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 2 ≤ Δ)
    (hd : 2 ^ (Nat.fib (Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 2)) Δ ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K⸨X⸩ N}
    (hF : F.IsSetMultilinear (fun v => (e v).1) Finset.univ)
    (hFΔ : F.productDepth ≤ Δ) (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤ F.nodeCount := by
  classical
  set E := Nat.fib (Δ + 2) - 1
  set t := Nat.floor ((d : ℝ) ^ (1 / (E : ℝ)) / 2)
  obtain ⟨ht1, _, hphi⟩ := fibPhi_lower_bound hΔ hd
  set w := fibStepWord t Δ k d
  obtain ⟨G, hG, hGapprox, hGn, hGΔ, hblk⟩ :=
    hF.exists_approximates_wordPoly_of_imm (isUnbiased_fibStepWord t Δ k d) hn e hFP
  have hup := hG.relRank_polynomial_le_fib ht1 (by omega : 1 ≤ Δ) le_rfl hk hblk (hGΔ.trans hFΔ)
  simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hGn] at hup
  have hlow := relRank_le_of_approximates (fun j => ((Fintype.equivFin (WordVar w)).symm j).1)
    (wordPos w) (wordNeg w) hGapprox
  rw [relRank_rename (blk := Sigma.fst) _ (fun _ => by rw [Equiv.symm_apply_apply]),
    relRank_wordPoly (Nat.two_pow_pos _)] at hlow
  refine two_rpow_le_of_relRank_wordPoly (by exact_mod_cast natAbs_sum_fibStepWord_le t Δ k d)
    (hlow.trans (hup.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
      (by positivity))))

/-- **All-field unrestricted-pole border semantically set-multilinear lower bound with Fibonacci
exponent `1 / (Nat.fib (Δ + 2) - 1)`** (`Δ ≥ 2`, sublinear width `k ≥ fibQ t Δ`; strictly improves
on `BorderConstantDepthLowerBound.lean` for all `Δ ≥ 3`). -/
theorem SPFormula.IsSemSetMultilinear.two_rpow_fib_le_nodeCount_of_approximates_imm
    {K : Type*} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 2 ≤ Δ)
    (hd : 2 ^ (Nat.fib (Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 2)) Δ ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K⸨X⸩ N} (hF : F.IsSemSetMultilinear (fun v => (e v).1))
    (hFΔ : F.productDepth ≤ Δ) (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤ F.nodeCount := by
  obtain ⟨G, hGsm, hGp, hGn, hGd⟩ :=
    hF.exists_isSetMultilinear (hF.isSetMultilinear_univ_of_approximates_imm hFP)
  exact (hGsm.two_rpow_fib_le_nodeCount_of_approximates_imm e hΔ hd hk hn (hGd.trans hFΔ)
    (hGp.symm ▸ hFP)).trans (by exact_mod_cast hGn)

/-- Clean `Nat.ceil`-width wrapper for semantically set-multilinear border formulas (`Δ ≥ 2`). -/
theorem SPFormula.IsSemSetMultilinear.two_rpow_fib_le_nodeCount_of_approximates_imm_ceil
    {K : Type*} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 2 ≤ Δ)
    (hd : 2 ^ (Nat.fib (Δ + 2) - 1) ≤ d)
    (hk : Nat.ceil ((d : ℝ) ^ (((Nat.fib (Δ + 1) - 1 : ℕ) : ℝ) /
      ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ))) ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K⸨X⸩ N} (hF : F.IsSemSetMultilinear (fun v => (e v).1))
    (hFΔ : F.productDepth ≤ Δ) (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤ F.nodeCount :=
  hF.two_rpow_fib_le_nodeCount_of_approximates_imm e hΔ hd (fibQ_le_of_ceil_rpow_le hΔ hd hk)
    hn hFΔ hFP

/-- Exact non-border semantically set-multilinear formula lower bound with Fibonacci exponent
(`Δ ≥ 2`, any field `K`). -/
theorem SPFormula.IsSemSetMultilinear.two_rpow_fib_le_nodeCount_of_imm
    {K : Type*} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 2 ≤ Δ)
    (hd : 2 ^ (Nat.fib (Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 2)) Δ ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K N} (hF : F.IsSemSetMultilinear (fun v => (e v).1))
    (hFΔ : F.productDepth ≤ Δ) (hFP : rename e F.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤ F.nodeCount := by
  have happrox : Approximates
      (rename e (F.mapScalars (HahnSeries.C : K →+* K⸨X⸩)).polynomial) (imm K n d) := by
    rw [SPFormula.polynomial_mapScalars, ← map_rename, hFP]
    exact approximates_map_C _
  simpa only [SPFormula.nodeCount_mapScalars] using
    (hF.mapScalars (HahnSeries.C : K →+* K⸨X⸩)).two_rpow_fib_le_nodeCount_of_approximates_imm
      e hΔ hd hk hn (by rwa [SPFormula.productDepth_mapScalars]) happrox

/-- **All-field unrestricted-pole nonhomogeneous border formula lower bound with Fibonacci exponent
`1 / (Nat.fib (2 * Δ + 2) - 1)`** (`Δ ≥ 1`; strictly improves on `BorderConstantDepthLowerBound`
for all `Δ ≥ 2`). -/
theorem SPFormula.two_rpow_fib_le_of_approximates_imm
    {K : Type*} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hd : 2 ^ (Nat.fib (2 * Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 2)) (2 * Δ) ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K⸨X⸩ N} (hFΔ : F.productDepth ≤ Δ)
    (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * F.nodeCount := by
  classical
  have h := (SPFormula.isSetMultilinear_smPart (blk := fun v => (e v).1) Finset.univ
    F).two_rpow_fib_le_nodeCount_of_approximates_imm e (by omega : 2 ≤ 2 * Δ) hd hk hn
    ((SPFormula.productDepth_smPart_le _ F).trans (Nat.mul_le_mul_left 2 hFΔ))
    (SPFormula.approximates_rename_smPart_imm e hFP)
  refine h.trans ?_
  exact_mod_cast (SPFormula.nodeCount_smPart_le _ F).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (SPFormula.one_le_smCost d) hFΔ))

/-- Exact non-border unrestricted formula lower bound with Fibonacci exponent (`Δ ≥ 1`, any
field). -/
theorem SPFormula.two_rpow_fib_le_of_imm
    {K : Type*} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hd : 2 ^ (Nat.fib (2 * Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 2)) (2 * Δ) ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K N} (hFΔ : F.productDepth ≤ Δ)
    (hFP : rename e F.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * F.nodeCount := by
  have happrox : Approximates
      (rename e (F.mapScalars (HahnSeries.C : K →+* K⸨X⸩)).polynomial) (imm K n d) := by
    rw [SPFormula.polynomial_mapScalars, ← map_rename, hFP]
    exact approximates_map_C _
  simpa only [SPFormula.nodeCount_mapScalars] using
    SPFormula.two_rpow_fib_le_of_approximates_imm e hΔ hd hk hn
      (by rwa [SPFormula.productDepth_mapScalars]) happrox

/-- **All-field unrestricted-pole nonhomogeneous border simple-circuit lower bound** (`Δ ≥ 1`,
exponent `1 / (Nat.fib (2 * Δ + 2) - 1)`). -/
theorem SPCircuit.two_rpow_fib_le_of_approximates_imm
    {K : Type u} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hd : 2 ^ (Nat.fib (2 * Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 2)) (2 * Δ) ≤ k)
    (hn : 2 ^ k ≤ n) {C : SPCircuit K⸨X⸩ N} (hC : C.IsSimple) (hCΔ : C.productDepth ≤ Δ)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * (C.size + N + 1 : ℕ) ^ (2 * Δ + 1) := by
  refine (SPFormula.two_rpow_fib_le_of_approximates_imm e hΔ hd hk hn
    ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
    (by rwa [SPCircuit.polynomial_toSPFormula])).trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d ^ Δ)
    ((SPCircuit.nodeCount_toSPFormula_le hC).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

/-- **All-field unrestricted-pole nonhomogeneous border multigraph circuit lower bound with
exponent `1 / (Nat.fib (2 * Δ + 2) - 1)`** (`Δ ≥ 1`, sublinear width `k ≥ fibQ t (2 * Δ)`;
strictly improves on `BorderConstantDepthLowerBound.lean` for all `Δ ≥ 2`). -/
theorem SPCircuit.two_rpow_fib_le_of_approximates_imm_wireCount
    {K : Type u} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hd : 2 ^ (Nat.fib (2 * Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 2)) (2 * Δ) ≤ k)
    (hn : 2 ^ k ≤ n) {C : SPCircuit K⸨X⸩ N} (hCΔ : C.productDepth ≤ Δ)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * (C.wireCount + C.size + N + 1 : ℕ) ^ (2 * Δ + 1) := by
  refine (SPFormula.two_rpow_fib_le_of_approximates_imm e hΔ hd hk hn
    ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
    (by rwa [SPCircuit.polynomial_toSPFormula])).trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d ^ Δ)
    ((SPCircuit.nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

/-- Clean `Nat.ceil`-width wrapper for unrestricted-pole nonhomogeneous border multigraph
circuits (`Δ ≥ 1`). -/
theorem SPCircuit.two_rpow_fib_le_of_approximates_imm_wireCount_ceil
    {K : Type u} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hd : 2 ^ (Nat.fib (2 * Δ + 2) - 1) ≤ d)
    (hk : Nat.ceil ((d : ℝ) ^ (((Nat.fib (2 * Δ + 1) - 1 : ℕ) : ℝ) /
      ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ))) ≤ k)
    (hn : 2 ^ k ≤ n) {C : SPCircuit K⸨X⸩ N} (hCΔ : C.productDepth ≤ Δ)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * (C.wireCount + C.size + N + 1 : ℕ) ^ (2 * Δ + 1) :=
  SPCircuit.two_rpow_fib_le_of_approximates_imm_wireCount e hΔ hd
    (fibQ_le_of_ceil_rpow_le (by omega) hd hk) hn hCΔ hCP

/-- Exact non-border unrestricted multigraph circuit lower bound with Fibonacci exponent
(`Δ ≥ 1`, any field `K`). -/
theorem SPCircuit.two_rpow_fib_le_of_imm_wireCount
    {K : Type u} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hd : 2 ^ (Nat.fib (2 * Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 2)) (2 * Δ) ≤ k)
    (hn : 2 ^ k ≤ n) {C : SPCircuit K N} (hCΔ : C.productDepth ≤ Δ)
    (hCP : rename e C.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * (C.wireCount + C.size + N + 1 : ℕ) ^ (2 * Δ + 1) := by
  refine (SPFormula.two_rpow_fib_le_of_imm e hΔ hd hk hn
    ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
    (by rw [SPCircuit.polynomial_toSPFormula, hCP])).trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d ^ Δ)
    ((SPCircuit.nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

end FibLowerBound

/-! ### Part 3: Quantitative `IMM_{w,w}`, `detFamily`, and `permFamily` corollaries -/

section QuantitativeCorollaries

/-- Helper: `64 ≤ Nat.log 2 w` implies `3 ≤ Real.log w` and `1 ≤ Real.log (Real.log w)`. -/
private theorem log_ge_three_of_log2_ge {w : ℕ} (hw : 64 ≤ Nat.log 2 w) :
    (3 : ℝ) ≤ Real.log w ∧ (1 : ℝ) ≤ Real.log (Real.log w) := by
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0, Nat.log_zero_right] at hw; omega
  have hw_ge_21 : (21 : ℝ) ≤ (w : ℝ) := by
    exact_mod_cast ((by decide : 21 ≤ 2 ^ 64).trans
      ((Nat.pow_le_pow_right two_pos hw).trans (Nat.pow_log_le_self 2 hw_ne)))
  have hlogw_ge : (3 : ℝ) ≤ Real.log w := by
    have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have h1 : Real.exp 3 ≤ 21 := by
      calc Real.exp 3 = Real.exp (1 + 1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [Real.exp_add, Real.exp_add]
        _ ≤ 2.72 * 2.72 * 2.72 := by gcongr
        _ ≤ 21 := by norm_num
    rw [← Real.log_exp 3]
    exact Real.log_le_log (by positivity) (h1.trans hw_ge_21)
  have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log w) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by positivity) (by linarith [Real.exp_one_lt_d9])
  exact ⟨hlogw_ge, hloglog_ge⟩

/-- Tight `2^{O(d log d)}` upper bound on `SPFormula.smCost d` for `1 ≤ d`. -/
theorem smCost_le_two_pow_mul_log {d : ℕ} (hd : 1 ≤ d) :
    SPFormula.smCost d ≤ 2 ^ (8 * d * (Nat.log 2 (d + 1) + 1)) := by
  have hL : 1 ≤ Nat.log 2 (d + 1) + 1 := Nat.succ_pos _
  refine (SPFormula.smCost_le_two_pow (Nat.lt_pow_succ_log_self one_lt_two (d + 1)).le).trans ?_
  exact Nat.pow_le_pow_right two_pos (by nlinarith only [hd, hL])

/-- Helper: when `64 ≤ Nat.log 2 w`, the optimal Fibonacci degree `d = ⌊X ^ (E / E')⌋₊`
satisfies `(d : ℝ) ≤ (Real.log w) ^ 2`. -/
private theorem floor_X_rpow_le_log_sq {w Δ : ℕ} (hΔ : 1 ≤ Δ) (hL64 : 64 ≤ Nat.log 2 w) :
    (Nat.floor ((Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))) ^
      (((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ) / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ))) : ℝ) ≤
      (Real.log w) ^ 2 := by
  set E := Nat.fib (2 * Δ + 2) - 1
  set E' := Nat.fib (2 * Δ + 2) - 2
  set X : ℝ := Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))
  obtain ⟨hlogw_ge, hloglog_ge⟩ := log_ge_three_of_log2_ge hL64
  have hf_ge : 3 ≤ Nat.fib (2 * Δ + 2) :=
    (by decide : 3 ≤ Nat.fib 4).trans (Nat.fib_mono (by omega))
  have hfrac : (E : ℝ) / (E' : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < E'))]
    exact_mod_cast (by omega : E ≤ 2 * E')
  have hX_le : X ≤ Real.log w := by
    have h1 := one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ Δ by exact_mod_cast hΔ) hloglog_ge
    exact div_le_self (by linarith) (by linarith)
  calc (Nat.floor (X ^ ((E : ℝ) / (E' : ℝ))) : ℝ)
      ≤ X ^ ((E : ℝ) / (E' : ℝ)) := Nat.floor_le (by positivity)
    _ ≤ (Real.log w) ^ ((E : ℝ) / (E' : ℝ)) := by gcongr
    _ ≤ (Real.log w) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hfrac
    _ = (Real.log w) ^ 2 := Real.rpow_two _

/-- Core quantitative parameter reduction: given `w`, `n ≤ w`, `k = Nat.log 2 n`, and an
unrestricted-pole border formula `F` approximating `imm K n d` for the optimal Fibonacci degree
`d`, extract `n ^ (X ^ (1 / (F_{2Δ+2} - 2)) / 1024) ≤ F.nodeCount`. -/
private theorem fib_quant_formula_core {K : Type*} [Field K] {w n N Δ : ℕ} [NeZero n]
    (hΔ : 1 ≤ Δ) (hw : 64 ≤ Nat.log 2 w) (hn_lo : (Real.log w) / 4 ≤ (Nat.log 2 n : ℝ))
    (hX_ge : (512 : ℝ) ^ (Nat.fib (2 * Δ + 2) - 2) ≤
      Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w)))
    {d : ℕ}
    (hd_eq : d = Nat.floor ((Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))) ^
      (((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ) / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ))))
    (e : Fin N → Fin d × Fin n × Fin n) {F : SPFormula K⸨X⸩ N} (hFΔ : F.productDepth ≤ Δ)
    (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (n : ℝ) ^ ((Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))) ^
      (1 / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ)) / 1024) ≤ F.nodeCount := by
  set E := Nat.fib (2 * Δ + 2) - 1
  set E' := Nat.fib (2 * Δ + 2) - 2
  have hf_ge : 3 ≤ Nat.fib (2 * Δ + 2) :=
    (by decide : 3 ≤ Nat.fib 4).trans (Nat.fib_mono (by omega))
  have hE_pos : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have hE'_pos : (0 : ℝ) < E' := by exact_mod_cast (by omega : 0 < E')
  have hEE' : (E : ℝ) = (E' : ℝ) + 1 := by exact_mod_cast (by omega : E = E' + 1)
  obtain ⟨hlogw_ge, hloglog_ge⟩ := log_ge_three_of_log2_ge hw
  set X : ℝ := Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hX_pos : 0 < X := by positivity
  have hX_rpow_ge_512 : (512 : ℝ) ≤ X ^ (1 / (E' : ℝ)) := by
    rw [one_div, ← Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ 512) (by omega : E' ≠ 0)]
    gcongr
  have hd_ge_2E : 2 ^ E ≤ d := hd_eq ▸ Nat.le_floor <| by
    have h2 : (2 : ℝ) ≤ X ^ (1 / (E' : ℝ)) := (by norm_num : (2 : ℝ) ≤ 512).trans hX_rpow_ge_512
    simpa only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le,
      one_div_mul_eq_div] using pow_le_pow_left₀ zero_le_two h2 E
  have hd_ge_1 : 1 ≤ d := (Nat.one_le_pow _ _ two_pos).trans hd_ge_2E
  have hd_le_Y : (d : ℝ) ≤ X ^ ((E : ℝ) / (E' : ℝ)) := hd_eq ▸ Nat.floor_le (by positivity)
  set R : ℝ := (d : ℝ) ^ (1 / (E : ℝ))
  have hd_rpow_ge : X ^ (1 / (E' : ℝ)) / 2 ≤ R := by
    have hhalf : X ^ ((E : ℝ) / (E' : ℝ)) / 2 ≤ (d : ℝ) := (div_le_iff₀ two_pos).mpr <| by
      rw [mul_two]
      exact (hd_eq ▸ Nat.lt_floor_add_one _).le.trans
        (add_le_add le_rfl (by exact_mod_cast hd_ge_1))
    have h2rpow : (2 : ℝ) ^ (1 / (E : ℝ)) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ E)) hE_pos.le)).trans_eq
        (Real.rpow_one 2)
    calc X ^ (1 / (E' : ℝ)) / 2
        ≤ X ^ (1 / (E' : ℝ)) / (2 : ℝ) ^ (1 / (E : ℝ)) := by gcongr
      _ = (X ^ ((E : ℝ) / (E' : ℝ)) / 2) ^ (1 / (E : ℝ)) := by
          rw [Real.div_rpow (by positivity) zero_le_two, ← Real.rpow_mul hX_pos.le,
            mul_one_div, div_right_comm, div_self hE_pos.ne']
      _ ≤ (d : ℝ) ^ (1 / (E : ℝ)) := by gcongr
  have hlog2d : ((Nat.log 2 (d + 1) + 1 : ℕ) : ℝ) ≤ 7 * Real.log (Real.log w) := by
    have hlog := Real.log_le_log (by positivity) <|
      show (2 : ℝ) ^ Nat.log 2 (d + 1) ≤ (Real.log w) ^ 3 by
        nlinarith only [show (2 : ℝ) ^ Nat.log 2 (d + 1) ≤ (d : ℝ) + 1 by
          exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero d),
          hd_eq ▸ floor_X_rpow_le_log_sq hΔ hw, hlogw_ge]
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
    push_cast
    nlinarith only [hlog, Real.log_two_gt_d9, hloglog_ge,
      Nat.cast_nonneg (α := ℝ) (Nat.log 2 (d + 1))]
  set k := Nat.log 2 n
  have hd_E'E : (d : ℝ) ^ ((E' : ℝ) / (E : ℝ)) ≤ X :=
    (Real.rpow_le_rpow (Nat.cast_nonneg d) hd_le_Y (by positivity)).trans_eq
      (by rw [← Real.rpow_mul hX_pos.le, div_mul_div_cancel₀ hE'_pos.ne', div_self hE_pos.ne',
        Real.rpow_one])
  have hk_fibQ : fibQ (Nat.floor (R / 2)) (2 * Δ) ≤ k := by
    refine fibQ_le_of_ceil_rpow_le (by omega) hd_ge_2E (Nat.ceil_le.mpr ?_)
    have hF_le : ((Nat.fib (2 * Δ + 1) - 1 : ℕ) : ℝ) / (E : ℝ) ≤ (E' : ℝ) / (E : ℝ) := by
      have : 1 ≤ Nat.fib (2 * Δ) := Nat.fib_pos.mpr (by omega)
      have : Nat.fib (2 * Δ + 2) = Nat.fib (2 * Δ) + Nat.fib (2 * Δ + 1) := Nat.fib_add_two
      gcongr
      exact_mod_cast (by omega : Nat.fib (2 * Δ + 1) - 1 ≤ E')
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd_ge_1) hF_le).trans
      (hd_E'E.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by linarith only [one_le_mul_of_one_le_of_one_le hΔR hloglog_ge])).trans hn_lo))
  have hsm_le : (SPFormula.smCost d : ℝ) ^ Δ ≤ (2 : ℝ) ^ ((k : ℝ) * (R / 512)) := by
    rw [← Nat.cast_pow]
    refine ((Nat.cast_le (α := ℝ)).mpr
      (Nat.pow_le_pow_left (smCost_le_two_pow_mul_log hd_ge_1) Δ)).trans ?_
    rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hd_split : (d : ℝ) = (d : ℝ) ^ ((E' : ℝ) / (E : ℝ)) * R := by
      rw [← Real.rpow_add (by positivity), ← add_div, ← hEE', div_self hE_pos.ne', Real.rpow_one]
    push_cast
    calc 8 * (d : ℝ) * ((Nat.log 2 (d + 1) : ℝ) + 1) * (Δ : ℝ)
        = (4096 * (Δ : ℝ) * (d : ℝ) ^ ((E' : ℝ) / (E : ℝ)) *
            ((Nat.log 2 (d + 1) + 1 : ℕ) : ℝ)) * (R / 512) := by
          conv_lhs => rw [hd_split]
          push_cast
          ring
      _ ≤ (4096 * (Δ : ℝ) * X * (7 * Real.log (Real.log w))) * (R / 512) := by gcongr
      _ = (7 / 32 * Real.log w) * (R / 512) := by
          dsimp only [X]
          field_simp [hΔR]
          ring
      _ ≤ (k : ℝ) * (R / 512) :=
          mul_le_mul_of_nonneg_right (by linarith only [hlogw_ge, hn_lo]) (by positivity)
  have hexp : (k : ℝ) * (2 * (R / 512) + R / 512) ≤ (k : ℝ) * (R / 128 - 1 / 2) := by
    have hR_ge : (256 : ℝ) ≤ R := (by norm_num : (256 : ℝ) ≤ 512 / 2).trans
      ((div_le_div_of_nonneg_right hX_rpow_ge_512 zero_le_two).trans hd_rpow_ge)
    refine mul_le_mul_of_nonneg_left (sub_nonneg.mp ?_) (Nat.cast_nonneg k)
    rw [show R / 128 - 1 / 2 - (2 * (R / 512) + R / 512) = R / 512 - 1 / 2 by ring]
    exact sub_nonneg.mpr ((by norm_num : (1 / 2 : ℝ) = 256 / 512).trans_le
      (div_le_div_of_nonneg_right hR_ge (by norm_num)))
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast NeZero.pos n)
    ((by ring : X ^ (1 / (E' : ℝ)) / 1024 = X ^ (1 / (E' : ℝ)) / 2 / 512).trans_le
      (div_le_div_of_nonneg_right hd_rpow_ge (by norm_num)))).trans
    (rpow_le_of_two_rpow_mul (Nat.lt_pow_succ_log_self one_lt_two n) (by positivity)
      ((Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans
        ((SPFormula.two_rpow_fib_le_of_approximates_imm e hΔ hd_ge_2E hk_fibQ
          (Nat.pow_log_le_self 2 (NeZero.ne n)) hFΔ hFP).trans
          (mul_le_mul_of_nonneg_right hsm_le (by positivity)))))

/-- Explicit threshold helper: for `w ≥ w₀(Δ)`, `64 ≤ Nat.log 2 w`,
`(Real.log w) ^ 2 ≤ 2 ^ (Nat.log 2 w / 2)`, and `X ≥ 512 ^ (F_{2Δ+2} - 2)`. -/
private theorem exists_fib_quant_threshold {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
      64 ≤ Nat.log 2 w ∧
      (512 : ℝ) ^ (Nat.fib (2 * Δ + 2) - 2) ≤
        Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w)) ∧
      (Real.log w) ^ 2 ≤ (2 : ℝ) ^ (Nat.log 2 w / 2) := by
  set E' := Nat.fib (2 * Δ + 2) - 2
  set C : ℕ := Nat.ceil ((2 * 131072 * (Δ : ℝ) * (512 : ℝ) ^ E') ^ 2)
  refine ⟨2 ^ max 64 (2 * (C + 1)), fun w hw => ?_⟩
  have hL_ge : max 64 (2 * (C + 1)) ≤ Nat.log 2 w := Nat.le_log_of_pow_le one_lt_two hw
  have hL64 : 64 ≤ Nat.log 2 w := (le_max_left _ _).trans hL_ge
  have hLB : 2 * (C + 1) ≤ Nat.log 2 w := (le_max_right _ _).trans hL_ge
  have hw_pos : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos _) hw
  have hlogw_ge : (Nat.log 2 w : ℝ) / 2 ≤ Real.log w := by
    have h2L : ((2 ^ Nat.log 2 w : ℕ) : ℝ) ≤ (w : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hw_pos.ne'
    have h1 := Real.log_le_log (by positivity) h2L
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    nlinarith only [h1, Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 w)]
  have hL64R : (64 : ℝ) ≤ Nat.log 2 w := by exact_mod_cast hL64
  have hlogw_pos : 0 < Real.log w := by linarith
  have hlog_sqrt : Real.log (Real.log w) ≤ 2 * √(Real.log w) := by
    have h1 : Real.log (√(Real.log w)) ≤ √(Real.log w) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    calc Real.log (Real.log w) = Real.log ((√(Real.log w)) ^ 2) := by
          rw [Real.sq_sqrt hlogw_pos.le]
      _ = 2 * Real.log (√(Real.log w)) := by rw [Real.log_pow]; ring
      _ ≤ 2 * √(Real.log w) := by linarith
  have hloglog_pos : 0 < Real.log (Real.log w) := Real.log_pos (by linarith)
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hX_ge : (512 : ℝ) ^ E' ≤ Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w)) := by
    have hB_le : (2 * 131072 * (Δ : ℝ) * (512 : ℝ) ^ E') ^ 2 ≤ Real.log w := by
      have hC : (C : ℝ) ≤ (Nat.log 2 w : ℝ) / 2 := by
        have : ((2 * C : ℕ) : ℝ) ≤ Nat.log 2 w := by exact_mod_cast (by omega : 2 * C ≤ Nat.log 2 w)
        push_cast at this
        linarith
      exact (Nat.le_ceil _).trans (hC.trans hlogw_ge)
    have hsqrt_ge : 2 * 131072 * (Δ : ℝ) * (512 : ℝ) ^ E' ≤ √(Real.log w) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * 131072 * (Δ : ℝ) * (512 : ℝ) ^ E')]
      exact Real.sqrt_le_sqrt hB_le
    rw [le_div_iff₀ (by positivity)]
    calc (512 : ℝ) ^ E' * (131072 * (Δ : ℝ) * Real.log (Real.log w))
        ≤ (512 : ℝ) ^ E' * (131072 * (Δ : ℝ) * (2 * √(Real.log w))) := by gcongr
      _ = (2 * 131072 * (Δ : ℝ) * (512 : ℝ) ^ E') * √(Real.log w) := by ring
      _ ≤ √(Real.log w) * √(Real.log w) := by gcongr
      _ = Real.log w := Real.mul_self_sqrt hlogw_pos.le
  have hlogw_sq : (Real.log w) ^ 2 ≤ (2 : ℝ) ^ (Nat.log 2 w / 2) := by
    have hlogw_le : Real.log w ≤ 2 * (Nat.log 2 w : ℝ) := by
      have hw_lt : (w : ℝ) < (2 : ℝ) ^ (Nat.log 2 w + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two w
      have h1 := Real.log_le_log (by positivity) hw_lt.le
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h1
      nlinarith only [h1, Real.log_two_lt_d9, hL64R]
    set k := Nat.log 2 w / 2
    have h1 : 4 * (Nat.log 2 w) ^ 2 ≤ 2 ^ k := by
      have hlin : Nat.log 2 w ≤ 3 * (k - 6) := by omega
      have hsq : 4 * (Nat.log 2 w) ^ 2 ≤ 2 ^ 6 * (k - 6) ^ 2 := by nlinarith
      exact hsq.trans ((Nat.mul_le_mul_left _ (Nat.sq_le_two_pow (by omega))).trans_eq
        (by rw [← pow_add, show 6 + (k - 6) = k by omega]))
    have h1R : 4 * (Nat.log 2 w : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by exact_mod_cast h1
    nlinarith only [hlogw_pos, hlogw_le, h1R]
  exact ⟨hL64, hX_ge, hlogw_sq⟩

private theorem log_div_four_le_natLog2 {m n : ℕ} (hL64 : 64 ≤ Nat.log 2 m)
    (hmn : Nat.log 2 m / 2 ≤ Nat.log 2 n) :
    Real.log m / 4 ≤ (Nat.log 2 n : ℝ) := by
  have hm_pos : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, Nat.log_zero_right] at hL64
    omega
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ (Nat.log 2 m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two m
  have h1 := Real.log_le_log (by positivity) hm_lt.le
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h1
  have hL2 : (Nat.log 2 m : ℝ) ≤ 2 * (Nat.log 2 m / 2 : ℕ) + 1 := by
    exact_mod_cast (by omega : Nat.log 2 m ≤ 2 * (Nat.log 2 m / 2) + 1)
  have hlognR : ((Nat.log 2 m / 2 : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hmn
  have hhalf_ge : (32 : ℝ) ≤ (Nat.log 2 m / 2 : ℕ) := by
    exact_mod_cast (by omega : 32 ≤ Nat.log 2 m / 2)
  nlinarith only [h1, Real.log_two_lt_d9, hL2, hlognR, hhalf_ge]

/-- **Quantitative all-field unrestricted-pole border lower bound for square `IMM_{w,w}`**
with explicit `log (log w)` denominator and Fibonacci exponent `1 / (Nat.fib (2 * Δ + 2) - 2)`
(`1/6, 1/19, 1/53` vs. `1/15, 1/63, 1/255` at `Δ = 2, 3, 4`). -/
theorem SPCircuit.rpow_fib_le_wireCount_of_approximates_imm_square {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ w₀ : ℕ, ∀ (K : Type u) [Field K] {w : ℕ}, w₀ ≤ w → ∀ [NeZero w] {N : ℕ}
      (e : Fin N → Fin w × Fin w × Fin w) (C : SPCircuit K⸨X⸩ N),
      C.productDepth ≤ Δ → Approximates (rename e C.polynomial) (imm K w w) →
      (w : ℝ) ^ ((Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))) ^
        (1 / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ)) / (1024 * (2 * Δ + 1 : ℕ))) ≤
        (C.wireCount + C.size + N + 1 : ℕ) := by
  obtain ⟨w₀, hw₀⟩ := exists_fib_quant_threshold hΔ
  refine ⟨w₀, fun K _ w hw _ N e C hCΔ hCP => ?_⟩
  obtain ⟨hL64, hX_ge, hlogw_sq⟩ := hw₀ w hw
  set d := Nat.floor ((Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))) ^
    (((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ) / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ)))
  have hdw : d ≤ w :=
    (Nat.cast_le (α := ℝ).mp (by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (floor_X_rpow_le_log_sq hΔ hL64).trans hlogw_sq)).trans
    ((Nat.pow_le_pow_right two_pos (Nat.div_le_self _ 2)).trans
      (Nat.pow_log_le_self 2 (NeZero.ne w)))
  obtain ⟨G, hGP, hGnode, hGΔ⟩ :=
    SPFormula.exists_approximates_of_isProjection e (immVarEquiv w d) (F := C.toSPFormula)
      (by simpa only [SPCircuit.polynomial_toSPFormula] using hCP) (isProjection_imm_of_le hdw)
  exact rpow_div_mul_le_of_unfold (c := 1024)
    (fib_quant_formula_core hΔ hL64 (log_div_four_le_natLog2 hL64 (Nat.div_le_self _ 2)) hX_ge rfl
      (immVarEquiv w d) (hGΔ.trans ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)) hGP)
    (hGnode.trans ((SPCircuit.nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))

/-- Shared quantitative matrix-family border lower bound for `detFamily` and `permFamily`. -/
private theorem rpow_fib_le_wireCount_of_approximates_matrix_family
    (P : ∀ (K : Type u) [Field K] (m : ℕ), MvPolynomial (Fin (m * m)) K)
    (hP : ∀ (K : Type u) [Field K] {m d n : ℕ} [NeZero n],
      1 ≤ d → (d - 1) * n + 1 ≤ m → IsProjection (imm K n d) (P K m))
    {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ (m * m),
        C.productDepth ≤ Δ → Approximates C.polynomial (P K m) →
        (m : ℝ) ^ ((Real.log m / (131072 * (Δ : ℝ) * Real.log (Real.log m))) ^
          (1 / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ)) / (3072 * (2 * Δ + 1 : ℕ))) ≤
          (C.wireCount + C.size + m * m + 1 : ℕ) := by
  obtain ⟨m₀, hm₀⟩ := exists_fib_quant_threshold hΔ
  refine ⟨m₀, fun K _ m hm C hCΔ hCP => ?_⟩
  obtain ⟨hL64, hX_ge, hlogm_sq⟩ := hm₀ m hm
  have hm_ne : m ≠ 0 := fun h0 => by rw [h0, Nat.log_zero_right] at hL64; omega
  set E := Nat.fib (2 * Δ + 2) - 1
  set E' := Nat.fib (2 * Δ + 2) - 2
  set X : ℝ := Real.log m / (131072 * (Δ : ℝ) * Real.log (Real.log m))
  set d := Nat.floor (X ^ ((E : ℝ) / (E' : ℝ)))
  have hf_ge : 3 ≤ Nat.fib (2 * Δ + 2) :=
    (by decide : 3 ≤ Nat.fib 4).trans (Nat.fib_mono (by omega))
  have hE'_pos : (0 : ℝ) < E' := by exact_mod_cast (by omega : 0 < E')
  have hd1 : 1 ≤ d := Nat.le_floor <| by
    have hX1 : (1 : ℝ) ≤ X :=
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 512)).trans hX_ge
    simpa only [Nat.cast_one] using Real.one_le_rpow hX1 (by positivity)
  have hd_le_half : d ≤ 2 ^ (Nat.log 2 m / 2) :=
    Nat.cast_le (α := ℝ).mp (by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (floor_X_rpow_le_log_sq hΔ hL64).trans hlogm_sq)
  set n := m / d
  have h2half : 2 ^ (Nat.log 2 m / 2) ≤ n :=
    (Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.mul_le_mul_left _ hd_le_half).trans
      (((pow_add 2 _ _).symm.trans_le (Nat.pow_le_pow_right two_pos (by omega))).trans
        (Nat.pow_log_le_self 2 hm_ne)))
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.one_le_two_pow.trans h2half)⟩
  have hsz : (d - 1) * n + 1 ≤ m := by
    have hmul : d * n ≤ m := Nat.mul_div_le m d
    have hsub : (d - 1 + 1) * n = d * n := by rw [Nat.sub_add_cancel hd1]
    have hn1 : 1 ≤ n := NeZero.pos n
    nlinarith
  have hm_lt_n3 : m < n ^ 3 :=
    (Nat.lt_pow_succ_log_self one_lt_two m).trans_le
      (((Nat.pow_le_pow_right two_pos (by omega : Nat.log 2 m + 1 ≤ 3 * (Nat.log 2 m / 2))).trans_eq
        (pow_mul' 2 3 (Nat.log 2 m / 2))).trans (Nat.pow_le_pow_left h2half 3))
  have hCP_id : Approximates (rename (id : Fin (m * m) → Fin (m * m)) C.toSPFormula.polynomial)
      (P K m) := by
    simpa only [rename_id, AlgHom.id_apply, SPCircuit.polynomial_toSPFormula] using hCP
  obtain ⟨G, hGP, hGnode, hGΔ⟩ :=
    SPFormula.exists_approximates_of_isProjection id (immVarEquiv n d) hCP_id (hP K hd1 hsz)
  have hF := fib_quant_formula_core hΔ hL64
    (log_div_four_le_natLog2 hL64 (Nat.le_log_of_pow_le one_lt_two h2half)) hX_ge rfl
    (immVarEquiv n d) (hGΔ.trans ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)) hGP
  have hm_le_n : (m : ℝ) ^ (X ^ (1 / (E' : ℝ)) / 3072) ≤ (n : ℝ) ^ (X ^ (1 / (E' : ℝ)) / 1024) := by
    have : 0 ≤ X := le_trans (by positivity) hX_ge
    have h1 : (m : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) :=
      (Real.rpow_ofNat n 3).symm ▸ (by exact_mod_cast hm_lt_n3.le)
    refine (Real.rpow_le_rpow (Nat.cast_nonneg m) h1 (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  exact rpow_div_mul_le_of_unfold (c := 3072) (hm_le_n.trans hF)
    (hGnode.trans ((SPCircuit.nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))

/-- **Quantitative all-field unrestricted-pole border lower bound for `detFamily K`** with explicit
`log (log m)` denominator and Fibonacci exponent `1 / (Nat.fib (2 * Δ + 2) - 2)`. -/
theorem SPCircuit.rpow_fib_le_wireCount_of_approximates_detFamily {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((detFamily K).vars m),
        C.productDepth ≤ Δ → Approximates C.polynomial ((detFamily K).poly m) →
        (m : ℝ) ^ ((Real.log m / (131072 * (Δ : ℝ) * Real.log (Real.log m))) ^
          (1 / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ)) / (3072 * (2 * Δ + 1 : ℕ))) ≤
          (C.wireCount + C.size + (detFamily K).vars m + 1 : ℕ) :=
  rpow_fib_le_wireCount_of_approximates_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m)
    (fun K _ _ _ _ _ hd1 hsz => isProjection_det_mono hsz (isProjection_imm_det (K := K) hd1)) hΔ

/-- **Quantitative all-field unrestricted-pole border lower bound for `permFamily K`** with explicit
`log (log m)` denominator and Fibonacci exponent `1 / (Nat.fib (2 * Δ + 2) - 2)` (all fields,
including `char K = 2`). -/
theorem SPCircuit.rpow_fib_le_wireCount_of_approximates_permFamily {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((permFamily K).vars m),
        C.productDepth ≤ Δ → Approximates C.polynomial ((permFamily K).poly m) →
        (m : ℝ) ^ ((Real.log m / (131072 * (Δ : ℝ) * Real.log (Real.log m))) ^
          (1 / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ)) / (3072 * (2 * Δ + 1 : ℕ))) ≤
          (C.wireCount + C.size + (permFamily K).vars m + 1 : ℕ) :=
  rpow_fib_le_wireCount_of_approximates_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m)
    (fun K _ _ _ _ _ hd1 hsz =>
      isProjection_permanent_mono hsz (isProjection_imm_permanent (K := K) hd1)) hΔ

end QuantitativeCorollaries

end Cslib.Circuits.Arithmetic
