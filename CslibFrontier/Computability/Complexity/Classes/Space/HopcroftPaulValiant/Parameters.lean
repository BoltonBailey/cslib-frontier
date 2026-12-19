/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.OuterSearchParameters
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hopcroft–Paul–Valiant pebbling budget, dyadic block parameters, and `t / log₂ t` arithmetic

Pure-integer pebbling budgets, dyadic `T^(2/3)` block parameters, workspace allowances, and
`t / (Nat.log2 t + 1)` arithmetic bounds [HopcroftPaulValiant1977].

## Main definitions

* `Cslib.Complexity.hpvPebbleBudget`: pure integer pebble budget `min N (d(2d+10)N / log₂ N)`.
* `Cslib.Complexity.hpvBlockWidth`, `Cslib.Complexity.hpvHorizon`,
  `Cslib.Complexity.hpvParameters`: dyadic block width `2 ^ (2 * T.size / 3)` and horizon `⌈T / b⌉`.
* `Cslib.Complexity.hpvAllowance`: per-schedule workspace allowance of `hpvEvaluator`.

## Main results

* `Cslib.Complexity.hpvPebbleBudget_le_mul_div`, `Cslib.Complexity.div_log2_le_of_le`,
  `Cslib.Complexity.natLog2_add_one_le_div_log2`, `Cslib.Complexity.div_log2_affine_le`,
  `Cslib.Complexity.hpvBlockWidth_le_div_log2`,
  `Cslib.Complexity.hpvHorizon_add_one_sq_le_div_log2`,
  `Cslib.Complexity.hpvHorizon_div_log2_mul_blockWidth_le`: `O(T / (Nat.log2 T + 1))` bounds.
-/

public section

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Turing.MultiTapePTM.BlockComputation

namespace Cslib.Complexity

/-! ### Binary-size helpers and integer pebbling budget -/

/-- For `0 < n`, the binary bit-length `n.size` equals `Nat.log2 n + 1`. -/
theorem natLog2_add_one_eq_size {n : ℕ} (hn : 0 < n) : Nat.log2 n + 1 = n.size := by
  have := Nat.size_pos.mpr hn
  have := Nat.log2_eq_size_sub_one n
  omega

private theorem two_pow_size_sub_one_le {n : ℕ} (hn : 0 < n) : 2 ^ (n.size - 1) ≤ n := by
  have := Nat.size_pos.mpr hn
  exact Nat.lt_size.mp (by omega)

private theorem le_mul_div_add_of_mul_le {a c n d : ℕ} (hd : 0 < d) (h : a * d ≤ c * n) :
    a ≤ c * (n / d) + c := by
  have hn : n ≤ d * (n / d) + d := by
    have := Nat.div_add_mod n d
    have := Nat.mod_lt n hd
    omega
  exact Nat.le_of_mul_le_mul_right (h.trans ((Nat.mul_le_mul_left c hn).trans_eq (by ring))) hd

/-- Pure integer pebble budget matching Hopcroft–Paul–Valiant's `O(d² N / log₂ N)` bound while
staying capped at `N` (`0` when `N < 2` or `d = 0`). -/
def hpvPebbleBudget (d N : ℕ) : ℕ :=
  min N (d * (2 * d + 10) * N / Nat.log2 N)

/-- Unfolding equation for `hpvPebbleBudget`. -/
theorem hpvPebbleBudget_eq (d N : ℕ) :
    hpvPebbleBudget d N = min N (d * (2 * d + 10) * N / Nat.log2 N) := by rfl

/-- `hpvPebbleBudget d N` never exceeds the vertex count `N`. -/
theorem hpvPebbleBudget_le (d N : ℕ) : hpvPebbleBudget d N ≤ N := by exact Nat.min_le_left _ _

/-- `hpvPebbleBudget d N` never exceeds `d * (2 * d + 10) * N / Nat.log2 N`. -/
theorem hpvPebbleBudget_le_div_log2 (d N : ℕ) :
    hpvPebbleBudget d N ≤ d * (2 * d + 10) * N / Nat.log2 N := by exact Nat.min_le_right _ _

/-- Relating `Nat.log2 N` and `Nat.log2 N + 1`: for every `d` and `N`,
`hpvPebbleBudget d N ≤ 2 * d * (2 * d + 10) * (N / (Nat.log2 N + 1)) + d * (2 * d + 10)`. -/
theorem hpvPebbleBudget_le_mul_div (d N : ℕ) :
    hpvPebbleBudget d N ≤
      2 * d * (2 * d + 10) * (N / (Nat.log2 N + 1)) + d * (2 * d + 10) := by
  rcases lt_or_ge N 2 with hN2 | hN2
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [hpvPebbleBudget_eq]
    · have := hpvPebbleBudget_le d N
      have : 1 ≤ d * (2 * d + 10) := Nat.mul_pos hd (by omega)
      omega
  · have hlog : 1 ≤ Nat.log2 N := Nat.log2_mono_le hN2
    have hN_le : N ≤ (2 * (N / (Nat.log2 N + 1)) + 1) * Nat.log2 N := by
      nlinarith only [(Nat.div_add_mod N (Nat.log2 N + 1)).symm,
        Nat.mod_lt N (Nat.succ_pos (Nat.log2 N)), hlog, Nat.zero_le (N / (Nat.log2 N + 1))]
    exact (hpvPebbleBudget_le_div_log2 d N).trans (Nat.div_le_of_le_mul
      ((Nat.mul_le_mul_left (d * (2 * d + 10)) hN_le).trans_eq (by ring)))

@[local fun_prop]
private theorem natLog2_inSpace :
    ComputableInSpaceWithOutput Nat.log2 encNat encNat (fun n => (encNat n).length) :=
  (budget_natPred natSize).of_enc_eq fun n => by rw [Nat.log2_eq_size_sub_one]

/-- `hpvPebbleBudget d` is natively computable in linear encoded-input space. -/
@[scoped fun_prop]
theorem hpvPebbleBudget_inSpace (d : ℕ) :
    ComputableInSpaceWithOutput (hpvPebbleBudget d) encNat encNat (fun N => (encNat N).length) := by
  space [hpvPebbleBudget]

/-! ### Dyadic block parameters and `t / log₂ t` arithmetic -/

/-- Dyadic block width `2 ^ (2 * T.size / 3)` (`≈ T ^ (2 / 3)`) for Hopcroft–Paul–Valiant
block simulation. -/
def hpvBlockWidth (T : ℕ) : ℕ := 2 ^ (2 * T.size / 3)

/-- Number of time blocks of width `hpvBlockWidth T` needed to cover `T` steps. -/
def hpvHorizon (T : ℕ) : ℕ := T ⌈/⌉ hpvBlockWidth T

/-- Unfolding equation for `hpvBlockWidth`. -/
theorem hpvBlockWidth_eq (T : ℕ) : hpvBlockWidth T = 2 ^ (2 * T.size / 3) := by rfl

/-- Unfolding equation for `hpvHorizon`. -/
theorem hpvHorizon_eq (T : ℕ) : hpvHorizon T = T ⌈/⌉ hpvBlockWidth T := by rfl

/-- The Hopcroft–Paul–Valiant block width is positive even at `T = 0`. -/
theorem hpvBlockWidth_pos (T : ℕ) : 0 < hpvBlockWidth T := by exact Nat.pow_pos (by decide)

/-- The selected horizon covers every step of the time guess `T`. -/
theorem hpvCoverage (T : ℕ) : T ≤ hpvHorizon T * hpvBlockWidth T := by
  simpa only [hpvHorizon_eq, smul_eq_mul, Nat.mul_comm] using
    (le_smul_ceilDiv (α := ℕ) (b := T) (hpvBlockWidth_pos T))

/-- Computing `hpvBlockWidth T` takes space linear in the binary encoding of `T`. -/
theorem hpvBlockWidth_inSpace :
    ComputableInSpaceWithOutput hpvBlockWidth encNat encNat (fun T => (encNat T).length) :=
  (budget_natPow_variable (budget_const 2) (by space : ComputableInSpaceWithOutput
      (fun T : ℕ => 2 * T.size / 3) encNat encNat fun T => (encNat T).length)
    (.of_le_linear 4 4 fun T => by
      have := (Nat.size_le_size (by omega : 2 * T.size / 3 ≤ T.size)).trans (Nat.size_le_self _)
      simp only [show (encNat 2).length = 2 from rfl, length_encNat_eq_size] at this ⊢
      omega)).of_enc_eq fun _ => rfl

/-- Computing `hpvHorizon T` takes space linear in the binary encoding of `T`. -/
theorem hpvHorizon_inSpace :
    ComputableInSpaceWithOutput hpvHorizon encNat encNat (fun T => (encNat T).length) := by
  have _ := hpvBlockWidth_inSpace
  exact (by space : ComputableInSpaceWithOutput
      (fun T => (T + hpvBlockWidth T - 1) / hpvBlockWidth T) encNat encNat
      fun T => (encNat T).length).of_enc_eq fun T => by
        rw [hpvHorizon_eq, Nat.ceilDiv_eq_add_pred_div]

/-- Dyadic `T ^ (2 / 3)` block parameters packaged for `BlockComputation.OuterSearch`. -/
def hpvParameters : OuterSearch.Parameters where
  blockWidth := hpvBlockWidth
  horizon := hpvHorizon
  blockWidth_pos := hpvBlockWidth_pos
  coverage := hpvCoverage
  blockWidth_inSpace := hpvBlockWidth_inSpace
  horizon_inSpace := hpvHorizon_inSpace

/-- Unfolding equation for `hpvParameters.blockWidth`. -/
theorem hpvParameters_blockWidth (T : ℕ) : hpvParameters.blockWidth T = hpvBlockWidth T := by rfl

/-- Unfolding equation for `hpvParameters.horizon`. -/
theorem hpvParameters_horizon (T : ℕ) : hpvParameters.horizon T = hpvHorizon T := by rfl

/-- Per-schedule workspace allowance of `hpvEvaluator`. -/
def hpvAllowance (k K N b q : ℕ) : ℕ :=
  K * ((q + 1) ^ 2 +
    hpvPebbleBudget (k * 3 + 1) (q + 1) * (b + Nat.log2 (q + 1) + 1) +
    b + Nat.log2 N + 1)

/-- Unfolding equation for `hpvAllowance`. -/
theorem hpvAllowance_eq (k K N b q : ℕ) :
    hpvAllowance k K N b q = K * ((q + 1) ^ 2 +
      hpvPebbleBudget (k * 3 + 1) (q + 1) * (b + Nat.log2 (q + 1) + 1) +
      b + Nat.log2 N + 1) := by rfl

/-- Approximate monotonicity of `u / (Nat.log2 u + 1)` up to a factor of `2` and additive `2`. -/
theorem div_log2_le_of_le {u v : ℕ} (huv : u ≤ v) :
    u / (Nat.log2 u + 1) ≤ 2 * (v / (Nat.log2 v + 1)) + 2 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · have hv : 0 < v := lt_of_lt_of_le hu huv
    rw [natLog2_add_one_eq_size hu, natLog2_add_one_eq_size hv]
    refine Nat.div_le_of_le_mul <|
      (le_mul_div_add_of_mul_le (c := 2 * u.size) (Nat.size_pos.mpr hv) ?_).trans_eq (by ring)
    rcases eq_or_lt_of_le (Nat.size_le_size huv) with heq | hlt
    · rw [heq]
      nlinarith only [huv, Nat.zero_le u.size]
    · set k' := v.size - u.size - 1
      have hstep : u.size + k' + 1 ≤ 2 ^ k' * (2 * u.size) := by
        nlinarith only [Nat.size_pos.mpr hu, Nat.one_le_two_pow (n := k'),
          Nat.lt_two_pow_self (n := k')]
      have hpow : 2 ^ u.size * 2 ^ k' = 2 ^ (v.size - 1) := by
        rw [← pow_add, show u.size + k' = v.size - 1 by omega]
      calc u * v.size
        _ ≤ 2 ^ u.size * (u.size + k' + 1) :=
          (show v.size = u.size + k' + 1 by omega) ▸ Nat.mul_le_mul_right _ (Nat.lt_size_self u).le
        _ ≤ 2 ^ u.size * (2 ^ k' * (2 * u.size)) := Nat.mul_le_mul_left _ hstep
        _ = 2 ^ (v.size - 1) * (2 * u.size) := by rw [← Nat.mul_assoc, hpow]
        _ ≤ 2 * u.size * v :=
          (Nat.mul_le_mul_right _ (two_pow_size_sub_one_le hv)).trans_eq (by ring)

/-- Logarithmic overhead `Nat.log2 m + 1` is linearly dominated by `m / (Nat.log2 m + 1) + 1`. -/
theorem natLog2_add_one_le_div_log2 (m : ℕ) :
    Nat.log2 m + 1 ≤ 4 * (m / (Nat.log2 m + 1)) + 4 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [natLog2_add_one_eq_size hm]
    by_cases h4 : m.size ≤ 4
    · omega
    · refine le_mul_div_add_of_mul_le (Nat.size_pos.mpr hm) ?_
      have hsq : m.size * m.size ≤ 2 ^ m.size := by
        rw [← sq]
        exact Nat.sq_le_two_pow (by omega)
      have hpow : 2 ^ m.size = 2 ^ (m.size - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.size_pos.mpr hm)]
      have hm2 := two_pow_size_sub_one_le hm
      omega

/-- Affine scaling bound for `(c * x + d) / (Nat.log2 (c * x + d) + 1)`. -/
theorem div_log2_affine_le (c d x : ℕ) :
    (c * x + d) / (Nat.log2 (c * x + d) + 1) ≤ c * (x / (Nat.log2 x + 1)) + c + d := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simpa using (Nat.div_le_self d _).trans (by omega)
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · simpa using (Nat.div_le_self d _).trans (by omega)
    · have hlog := Nat.succ_le_succ (Nat.log2_mono_le
        ((Nat.le_mul_of_pos_left x hc).trans (Nat.le_add_right _ d)))
      have hx_le : x ≤ (Nat.log2 x + 1) * (x / (Nat.log2 x + 1)) + (Nat.log2 x + 1) := by
        have := Nat.div_add_mod x (Nat.log2 x + 1)
        have := Nat.mod_lt x (by omega : 0 < Nat.log2 x + 1)
        omega
      refine (Nat.div_le_div_left hlog (Nat.succ_pos _)).trans (Nat.div_le_of_le_mul ?_)
      nlinarith only [hx_le, Nat.zero_le c, Nat.zero_le d]

/-- Dyadic block width `hpvBlockWidth T` is `O(T / (Nat.log2 T + 1) + 1)`. -/
theorem hpvBlockWidth_le_div_log2 (T : ℕ) :
    hpvBlockWidth T ≤ 3 * (T / (Nat.log2 T + 1)) + 3 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · decide
  · set u := T.size - 1 - 2 * T.size / 3
    rw [natLog2_add_one_eq_size hT]
    refine le_mul_div_add_of_mul_le (Nat.size_pos.mpr hT) ?_
    have hstep : T.size ≤ 3 * 2 ^ u :=
      (by omega : T.size ≤ 3 * (u + 1)).trans (Nat.mul_le_mul_left 3 Nat.lt_two_pow_self)
    have hpow : 2 ^ (2 * T.size / 3) * (3 * 2 ^ u) = 3 * 2 ^ (T.size - 1) := by
      rw [show T.size - 1 = 2 * T.size / 3 + u by omega, pow_add]
      ring
    exact (Nat.mul_le_mul_left _ hstep).trans
      (hpow ▸ Nat.mul_le_mul_left 3 (two_pow_size_sub_one_le hT))

/-- Squared dyadic block horizon `(hpvHorizon T + 1) ^ 2` is `O(T / (Nat.log2 T + 1) + 1)`. -/
theorem hpvHorizon_add_one_sq_le_div_log2 (T : ℕ) :
    (hpvHorizon T + 1) ^ 2 ≤ 48 * (T / (Nat.log2 T + 1)) + 48 := by
  set b := hpvBlockWidth T
  set m := T.size - 2 * T.size / 3
  have hT_lt : T < b * 2 ^ m := by
    have hpow : 2 ^ T.size = b * 2 ^ m := by
      rw [show T.size = 2 * T.size / 3 + m by omega, pow_add]
      rfl
    exact hpow ▸ Nat.lt_size_self T
  have hhor_le : hpvHorizon T ≤ 2 ^ m := by
    rw [hpvHorizon_eq, Nat.ceilDiv_eq_add_pred_div]
    change (T + b - 1) / b ≤ 2 ^ m
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
      have : 0 < b := hpvBlockWidth_pos T
      rw [Nat.mul_succ]
      omega))
  have hpow : 2 ^ (2 * m) ≤ 4 * b := by
    have : 2 * m ≤ 2 * T.size / 3 + 2 := by omega
    rw [show b = 2 ^ (2 * T.size / 3) from rfl]
    nat_log
  have h2 : (hpvHorizon T + 1) ^ 2 ≤ 4 * 2 ^ (2 * m) := by
    have := Nat.one_le_two_pow (n := m)
    exact (Nat.pow_le_pow_left (by omega : hpvHorizon T + 1 ≤ 2 * 2 ^ m) 2).trans_eq (by ring)
  nlinarith only [h2, hpow, hpvBlockWidth_le_div_log2 T]

/-- Product of the Hopcroft–Paul–Valiant pebble factor `(hpvHorizon T + 1) / (log₂ + 1)` and block
width `hpvBlockWidth T` is bounded by `9 * (T / (Nat.log2 T + 1)) + 9`. -/
theorem hpvHorizon_div_log2_mul_blockWidth_le (T : ℕ) :
    ((hpvHorizon T + 1) / (Nat.log2 (hpvHorizon T + 1) + 1)) * hpvBlockWidth T ≤
      9 * (T / (Nat.log2 T + 1)) + 9 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · decide
  · set b := hpvBlockWidth T
    set q := hpvHorizon T + 1
    set Lq := Nat.log2 q + 1
    set u := T.size - 1 - 2 * T.size / 3
    have hb_le_T : b ≤ T :=
      (Nat.pow_le_pow_right (by decide) (by omega : 2 * T.size / 3 ≤ T.size - 1)).trans
        (two_pow_size_sub_one_le hT)
    have hu_le_hor : 2 ^ u ≤ hpvHorizon T :=
      Nat.le_of_mul_le_mul_right (by
        have hpow : 2 ^ u * b = 2 ^ (T.size - 1) := by
          rw [show b = 2 ^ (2 * T.size / 3) from rfl, ← pow_add,
            show u + 2 * T.size / 3 = T.size - 1 by omega]
        exact (hpow ▸ two_pow_size_sub_one_le hT).trans (hpvCoverage T)) (hpvBlockWidth_pos T)
    have hs_Lq : T.size ≤ 3 * Lq := by
      have : u + 1 ≤ q.size := Nat.lt_size.mpr (hu_le_hor.trans (Nat.le_succ _))
      rw [show Lq = q.size from natLog2_add_one_eq_size (Nat.succ_pos _)]
      omega
    have hqb_le : q * b ≤ 3 * T := by
      rw [show q * b = hpvHorizon T * b + b from Nat.succ_mul _ _, hpvHorizon_eq,
        Nat.ceilDiv_eq_add_pred_div]
      have := Nat.div_mul_le_self (T + b - 1) b
      have := hpvBlockWidth_pos T
      dsimp only [b] at *
      omega
    rw [natLog2_add_one_eq_size hT]
    refine le_mul_div_add_of_mul_le (Nat.size_pos.mpr hT) ?_
    nlinarith only [Nat.mul_le_mul_left ((q / Lq) * b) hs_Lq,
      Nat.mul_le_mul_right b (Nat.div_mul_le_self q Lq), hqb_le]

end Cslib.Complexity
