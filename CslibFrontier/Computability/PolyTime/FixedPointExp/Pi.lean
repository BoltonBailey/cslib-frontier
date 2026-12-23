/-
Copyright (c) 2026 Mayank Rathee, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Logic.Function.Iterate
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fixed-point Machin approximation of `π` and shared rounding bounds

Pure-`ℕ` fixed-point Machin approximation `Cslib.FixedPointExp.piApprox` to `2 ^ qBits * π` using
`Real.four_mul_arctan_inv_5_sub_arctan_inv_239`, together with the floor-division, alternating-sum,
and scaling error lemmas reused by `CslibFrontier.Computability.PolyTime.FixedPointExp`.

## Main definitions

* `Cslib.FixedPointExp.ArctanState`, `Cslib.FixedPointExp.arctanStep`,
  `Cslib.FixedPointExp.arctanInvApprox`: pure-`ℕ` alternating `arctan (1 / d)` series loop.
* `Cslib.FixedPointExp.piGuard`, `Cslib.FixedPointExp.piApprox`: guard-bit choice and fixed-point
  Machin approximation to `2 ^ qBits * π`.

## Main results

* `Cslib.FixedPointExp.cast_div_bounds`,
  `Cslib.FixedPointExp.abs_cast_div_div_sub_le`,
  `Cslib.FixedPointExp.abs_div_sub_le_of_abs_sub_mul_le`,
  `Cslib.FixedPointExp.abs_altStep_real_sub_le`,
  `Cslib.FixedPointExp.abs_altStep_sub_le`,
  `Cslib.FixedPointExp.abs_div_two_pow_round_sub_le`,
  `Cslib.FixedPointExp.abs_div_two_pow_sub_div_add_le`,
  `Cslib.FixedPointExp.div_two_pow_round_le`: shared real-valued fixed-point rounding and
  scaling error bounds.
* `Cslib.FixedPointExp.abs_piApprox_div_sub_pi_le`:
  `|piApprox qBits / 2 ^ qBits - π| ≤ 2 ^ (-qBits)`.
* `Cslib.FixedPointExp.piApprox_le_four_mul`: `piApprox qBits ≤ 4 * 2 ^ qBits`.
-/

public section

namespace Cslib.FixedPointExp

/-! ### 1. Shared fixed-point rounding and alternating-sum bounds -/

/-- Floor division in `ℕ` lies within `1` below the real quotient. -/
theorem cast_div_bounds (a b : ℕ) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hb), mul_comm]
  exact_mod_cast Nat.lt_mul_div_succ a hb

/-- Dividing an absolute error bound `|a - s * b| ≤ e` by a positive scale `s` yields
`|a / s - b| ≤ e / s`. -/
theorem abs_div_sub_le_of_abs_sub_mul_le {a b s e : ℝ} (hs : 0 < s) (h : |a - s * b| ≤ e) :
    |a / s - b| ≤ e / s := by
  rw [← mul_div_cancel_left₀ b hs.ne', ← sub_div, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right h hs.le

/-- Dividing the `ℕ` floor-division error `|(a / b : ℕ) - a / b| ≤ 1` by a positive scale `s`
yields `|((a / b : ℕ) : ℝ) / s - ((a : ℝ) / b) / s| ≤ 1 / s`. -/
theorem abs_cast_div_div_sub_le (a b : ℕ) {s : ℝ} (hs : 0 < s) :
    |((a / b : ℕ) : ℝ) / s - ((a : ℝ) / b) / s| ≤ 1 / s := by
  have h := cast_div_bounds a b
  refine abs_div_sub_le_of_abs_sub_mul_le hs ?_
  rw [mul_div_cancel₀ _ hs.ne', abs_le]
  constructor <;> linarith [h.1, h.2]

/-- One step of a real-valued alternating accumulator: adding (even `n`) or subtracting (odd `n`)
a term within `e'` of `t` moves the accumulator error by at most `e'`. -/
theorem abs_altStep_real_sub_le {acc term A t B e e' : ℝ} {n : ℕ}
    (hB : B = A + (-1) ^ n * t) (ih : |acc - A| ≤ e) (ht : |term - t| ≤ e') :
    |(if n % 2 = 0 then acc + term else acc - term) - B| ≤ e + e' := by
  subst hB
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [ite_eq_left h, (Nat.even_iff.mpr h).neg_one_pow, one_mul,
      show acc + term - (A + t) = (acc - A) + (term - t) by ring]
    exact (abs_add_le _ _).trans (add_le_add ih ht)
  · rw [ite_eq_right (by omega), (Nat.odd_iff.mpr h).neg_one_pow, neg_one_mul,
      show acc - term - (A + -t) = (acc - A) - (term - t) by ring]
    exact (abs_sub _ _).trans (add_le_add ih ht)

/-- One step of an alternating `ℕ` fixed-point accumulator: adding (even `n`) or subtracting
(odd `n`) a term within `e'` of its real value `t` moves the accumulator error by at most `e'`. -/
theorem abs_altStep_sub_le {acc term n : ℕ} {A t B e e' : ℝ}
    (hB : B = A + (-1) ^ n * t) (hle : n % 2 = 1 → term ≤ acc) (ih : |(acc : ℝ) - A| ≤ e)
    (ht : |(term : ℝ) - t| ≤ e') :
    |((if n % 2 = 0 then acc + term else acc - term : ℕ) : ℝ) - B| ≤ e + e' := by
  have hcast : ((if n % 2 = 0 then acc + term else acc - term : ℕ) : ℝ) =
      if n % 2 = 0 then (acc : ℝ) + term else (acc : ℝ) - term := by
    split_ifs with h
    · exact Nat.cast_add acc term
    · exact Nat.cast_sub (hle (by omega))
  rw [hcast]
  exact abs_altStep_real_sub_le hB ih ht

/-- Rounding-to-nearest error of `(raw + 2 ^ (g - 1)) / 2 ^ g` against `raw / 2 ^ g`. -/
theorem abs_div_two_pow_round_sub_le (raw g : ℕ) (hg : 1 ≤ g) :
    |(((raw + 2 ^ (g - 1)) / 2 ^ g : ℕ) : ℝ) - (raw : ℝ) / (2 : ℝ) ^ g| ≤ 1 / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have h := cast_div_bounds (raw + 2 ^ k) (2 ^ (k + 1))
  have hhalf : (2 : ℝ) ^ k / 2 ^ (k + 1) = 1 / 2 := by
    rw [pow_succ]
    field_simp
  push_cast at h
  rw [add_div, hhalf] at h
  rw [Nat.add_sub_cancel, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- Scaling a half-ULP rounding bound `|q - raw / 2 ^ g| ≤ 1 / 2` by `2 ^ prec` yields
`|q / 2 ^ prec - raw / 2 ^ (prec + g)| ≤ (1 / 2) * 2 ^ (-prec)`. -/
theorem abs_div_two_pow_sub_div_add_le {q raw : ℝ} (prec g : ℕ)
    (h : |q - raw / (2 : ℝ) ^ g| ≤ 1 / 2) :
    |q / (2 : ℝ) ^ prec - raw / (2 : ℝ) ^ (prec + g)| ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(prec : ℤ)) := by
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  refine abs_div_sub_le_of_abs_sub_mul_le (by positivity) ?_
  rwa [show (2 : ℝ) ^ prec * (raw / (2 : ℝ) ^ (prec + g)) = raw / (2 : ℝ) ^ g by
    rw [pow_add, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]]

/-- Rounding-to-nearest downshift preserves a power-of-two upper bound: if `raw ≤ 2 ^ (prec + g)`
and `1 ≤ g`, then `(raw + 2 ^ (g - 1)) / 2 ^ g ≤ 2 ^ prec`. -/
theorem div_two_pow_round_le (raw prec g : ℕ) (hg : 1 ≤ g) (hraw : raw ≤ 2 ^ (prec + g)) :
    (raw + 2 ^ (g - 1)) / 2 ^ g ≤ 2 ^ prec := by
  have hpow : 2 ^ (prec + g) = 2 ^ prec * 2 ^ g := pow_add 2 prec g
  have hhalf : 2 ^ (g - 1) < 2 ^ g := Nat.pow_lt_pow_right (by omega) (by omega)
  have hlt : raw + 2 ^ (g - 1) < (2 ^ prec + 1) * 2 ^ g := by
    rw [Nat.add_mul, one_mul]
    omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hlt)

/-! ### 2. Alternating `arctan` remainder bound -/

private theorem arctan_alternating_remainder {x : ℝ} (hx0 : 0 ≤ x) (N : ℕ) :
    |Real.arctan x - ∑ k ∈ Finset.range (2 * N),
        ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℝ))| ≤
      x ^ (4 * N + 1) / (4 * N + 1 : ℝ) := by
  let g : ℝ → ℝ := fun t =>
    Real.arctan t - ∑ k ∈ Finset.range (2 * N), ((-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1 : ℝ))
  have hpow_div (t : ℝ) (m : ℕ) :
      HasDerivAt (fun y : ℝ => y ^ (m + 1) / (m + 1 : ℝ)) (t ^ m) t := by
    have h1 := (hasDerivAt_pow (m + 1) t).div_const (m + 1 : ℝ)
    convert h1 using 1
    have hnz : (m + 1 : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact (mul_div_cancel_left₀ _ hnz).symm
  have hderiv (t : ℝ) : HasDerivAt g (t ^ (4 * N) / (1 + t ^ 2)) t := by
    have hsum : HasDerivAt
        (fun y : ℝ => ∑ k ∈ Finset.range (2 * N),
          ((-1 : ℝ) ^ k * y ^ (2 * k + 1) / (2 * k + 1 : ℝ)))
        (∑ k ∈ Finset.range (2 * N), (-t ^ 2) ^ k) t := by
      have hterm (k : ℕ) :
          HasDerivAt (fun y : ℝ => (-1 : ℝ) ^ k * y ^ (2 * k + 1) / (2 * k + 1 : ℝ))
            ((-t ^ 2) ^ k) t := by
        have hp := (hpow_div t (2 * k)).const_mul ((-1 : ℝ) ^ k)
        convert hp using 1
        · funext y
          rw [mul_div_assoc, Nat.cast_mul, Nat.cast_ofNat]
        · rw [pow_mul, ← mul_pow, neg_one_mul]
      exact HasDerivAt.fun_sum fun k _ => hterm k
    have hdiff := (Real.hasDerivAt_arctan t).sub hsum
    convert hdiff using 1
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hgeom : (∑ k ∈ Finset.range (2 * N), (-t ^ 2) ^ k) * (1 + t ^ 2) =
        1 - (-t ^ 2) ^ (2 * N) := by
      have h := geom_sum_mul (-t ^ 2) (2 * N)
      have hsub : (-t ^ 2 : ℝ) - 1 = -(1 + t ^ 2) := by ring
      rw [hsub] at h
      linarith
    have heven : (-t ^ 2) ^ (2 * N) = t ^ (4 * N) := by
      rw [pow_mul, neg_sq, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [heven] at hgeom
    field_simp
    linarith
  have hnonneg_of_deriv {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
      (hfd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t, 0 ≤ f' t) : 0 ≤ f x := by
    have hmono : MonotoneOn f (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t _ => (hfd t).continuousAt.continuousWithinAt)
        (fun t _ => (hfd t).differentiableAt.differentiableWithinAt)
        fun t _ => by rw [(hfd t).deriv]; exact hnn t
    simpa [hf0] using hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  have hg0 : g 0 = 0 := by simp [g]
  have ht4_nn (t : ℝ) : 0 ≤ t ^ (4 * N) := by
    rw [show 4 * N = 2 * (2 * N) by ring, pow_mul]
    positivity
  have hlo : 0 ≤ g x :=
    hnonneg_of_deriv hg0 hderiv fun t => div_nonneg (ht4_nn t) (by positivity)
  have hhi : g x ≤ x ^ (4 * N + 1) / (4 * N + 1 : ℝ) := by
    let h : ℝ → ℝ := fun t => t ^ (4 * N + 1) / (4 * N + 1 : ℝ) - g t
    have hh_nonneg : 0 ≤ h x := hnonneg_of_deriv (by simp [h, hg0])
      (fun t => by
        have hp : HasDerivAt (fun y : ℝ => y ^ (4 * N + 1) / (4 * N + 1 : ℝ)) (t ^ (4 * N)) t := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hpow_div t (4 * N)
        exact hp.sub (hderiv t))
      (fun t => sub_nonneg.mpr (div_le_self (ht4_nn t) (by nlinarith [sq_nonneg t])))
    dsimp only [h] at hh_nonneg
    linarith
  rw [abs_of_nonneg hlo]
  exact hhi

/-! ### 3. Pure-`ℕ` alternating `arctan (1 / d)` fixed-point loop and `piApprox` -/

/-- State of the fixed-point `arctan(1/d)` series loop: term index `idx`, current power term
`powTerm`, and running accumulator `acc`. -/
structure ArctanState where
  /-- Current series index `k`. -/
  idx : ℕ
  /-- Current fixed-point power term `⌊2^M / d^(2k+1)⌋`. -/
  powTerm : ℕ
  /-- Current alternating partial sum accumulator. -/
  acc : ℕ

/-- One step of fixed-point `arctan(1/d)` series at scale `S`. -/
@[expose] def arctanStep (dSq : ℕ) (st : ArctanState) : ArctanState :=
  let term := st.powTerm / (2 * st.idx + 1)
  let acc' := if st.idx % 2 = 0 then st.acc + term else st.acc - term
  ⟨st.idx + 1, st.powTerm / dSq, acc'⟩

/-- Fixed-point approximation to `2 ^ M * arctan (1 / d)` using `2 * L` terms. -/
@[expose] def arctanInvApprox (d M L : ℕ) : ℕ :=
  ((arctanStep (d * d))^[2 * L] ⟨0, 2 ^ M / d, 0⟩).acc

/-- Iteration index invariant of `arctanStep`. -/
theorem arctanStep_idx (dSq : ℕ) (st : ArctanState) (i : ℕ) :
    ((arctanStep dSq)^[i] st).idx = st.idx + i :=
  Function.Semiconj.iterate_right_add_one (g := ArctanState.idx) (f := arctanStep dSq)
    (fun _ => rfl) i st

/-- Monotonicity and non-underflow invariant for the alternating `arctanStep` loop. -/
theorem arctanStep_inv (d M : ℕ) (i : ℕ) :
    let st := (arctanStep (d * d))^[i] ⟨0, 2 ^ M / d, 0⟩
    let term := st.powTerm / (2 * st.idx + 1)
    st.powTerm ≤ 2 ^ M ∧
      (if i % 2 = 0 then st.acc + term ≤ 2 ^ M else term ≤ st.acc ∧ st.acc ≤ 2 ^ M) := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_mod, ↓reduceIte, zero_add]
    exact ⟨Nat.div_le_self _ _, (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)⟩
  | succ i ih =>
    set st := (arctanStep (d * d))^[i] ⟨0, 2 ^ M / d, 0⟩ with hst_def
    have hidx : st.idx = i := by simpa [hst_def] using arctanStep_idx (d * d) ⟨0, 2 ^ M / d, 0⟩ i
    have hterm_le : (st.powTerm / (d * d)) / (2 * (i + 1) + 1) ≤ st.powTerm / (2 * i + 1) :=
      (Nat.div_le_div_right (Nat.div_le_self _ _)).trans
        (Nat.div_le_div_left (by omega) (by omega))
    have := Nat.div_le_self st.powTerm (d * d)
    rw [Function.iterate_succ_apply']
    dsimp only [arctanStep] at ih ⊢
    rw [← hst_def, hidx] at ⊢
    rw [hidx] at ih
    split_ifs at ih ⊢ <;> omega

private theorem arctanStep_powTerm_error (d M : ℕ) (hd : 5 ≤ d) (i : ℕ) :
    let p := ((arctanStep (d * d))^[i] ⟨0, 2 ^ M / d, 0⟩).powTerm
    (p : ℝ) ≤ (2 : ℝ) ^ M / (d : ℝ) ^ (2 * i + 1) ∧
      (2 : ℝ) ^ M / (d : ℝ) ^ (2 * i + 1) - (p : ℝ) ≤ 2 := by
  have hd2 : (25 : ℝ) ≤ (d : ℝ) ^ 2 := by cast_nlinarith
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, mul_zero, zero_add, pow_one]
    have h := cast_div_bounds (2 ^ M) d
    push_cast at h
    exact ⟨h.1, by linarith [h.2]⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [arctanStep]
    set p := ((arctanStep (d * d))^[i] ⟨0, 2 ^ M / d, 0⟩).powTerm
    have h := cast_div_bounds p (d * d)
    rw [Nat.cast_mul, ← sq (d : ℝ)] at h
    have hpow : (2 : ℝ) ^ M / (d : ℝ) ^ (2 * (i + 1) + 1) =
        ((2 : ℝ) ^ M / (d : ℝ) ^ (2 * i + 1)) / (d : ℝ) ^ 2 := by
      rw [div_div, ← pow_add, show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega]
    rw [hpow]
    refine ⟨h.1.trans (div_le_div_of_nonneg_right ih.1 (by positivity)), ?_⟩
    have hstep : (2 : ℝ) ^ M / (d : ℝ) ^ (2 * i + 1) / (d : ℝ) ^ 2 - (p : ℝ) / (d : ℝ) ^ 2 ≤
        2 / 25 := by
      rw [← sub_div]
      exact (div_le_div_of_nonneg_right ih.2 (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2)
    linarith [h.2]

private theorem arctanInvApprox_series_error (d M L : ℕ) (hd : 5 ≤ d) :
    |((arctanInvApprox d M L : ℝ)) -
        (2 : ℝ) ^ M * ∑ k ∈ Finset.range (2 * L),
          ((-1 : ℝ) ^ k * (1 / (d : ℝ)) ^ (2 * k + 1) / (2 * k + 1 : ℝ))| ≤
      6 * (L : ℝ) := by
  have hgen : ∀ n : ℕ,
      |(((arctanStep (d * d))^[n] ⟨0, 2 ^ M / d, 0⟩).acc : ℝ) -
          (2 : ℝ) ^ M * ∑ k ∈ Finset.range n,
            ((-1 : ℝ) ^ k * (1 / (d : ℝ)) ^ (2 * k + 1) / (2 * k + 1 : ℝ))| ≤
        3 * (n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hinv := arctanStep_inv d M n
      have hp := arctanStep_powTerm_error d M hd n
      set st := (arctanStep (d * d))^[n] ⟨0, 2 ^ M / d, 0⟩
      have hidx : st.idx = n := by simpa [st] using arctanStep_idx (d * d) ⟨0, 2 ^ M / d, 0⟩ n
      dsimp only at hinv hp
      rw [hidx] at hinv
      have h := cast_div_bounds st.powTerm (2 * n + 1)
      set term : ℕ := st.powTerm / (2 * n + 1)
      push_cast at h
      have hterm_err :
          |(term : ℝ) - (2 : ℝ) ^ M * ((1 / (d : ℝ)) ^ (2 * n + 1) / (2 * n + 1 : ℝ))| ≤ 3 := by
        rw [one_div_pow, mul_div_assoc', mul_one_div]
        have h1 : ((2 : ℝ) ^ M / (d : ℝ) ^ (2 * n + 1)) / (2 * n + 1 : ℝ) -
            (st.powTerm : ℝ) / (2 * n + 1 : ℝ) ≤ 2 := by
          rw [← sub_div]
          exact (div_le_self (by linarith [hp.1])
            (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans hp.2
        have h2 : (st.powTerm : ℝ) / (2 * n + 1 : ℝ) ≤
            ((2 : ℝ) ^ M / (d : ℝ) ^ (2 * n + 1)) / (2 * n + 1 : ℝ) :=
          div_le_div_of_nonneg_right hp.1 (by positivity)
        rw [abs_le]
        constructor <;> linarith [h.1, h.2]
      have hle : n % 2 = 1 → term ≤ st.acc := fun h => by
        rw [ite_eq_right (by omega)] at hinv
        exact hinv.2.1
      rw [Function.iterate_succ_apply', Finset.sum_range_succ]
      dsimp only [arctanStep]
      rw [hidx]
      exact (abs_altStep_sub_le (by ring) hle ih hterm_err).trans_eq (by push_cast; ring)
  simpa only [arctanInvApprox, Nat.cast_mul, Nat.cast_ofNat,
    show (3 : ℝ) * (2 * (L : ℝ)) = 6 * (L : ℝ) by ring]
    using hgen (2 * L)

/-- Guard bits for `piApprox qBits` ensuring total Machin rounding and truncation error
is strictly below `2 ^ (-qBits)`. -/
@[expose] def piGuard (qBits : ℕ) : ℕ := Nat.clog 2 (qBits + 8) + 10

/-- Pure-`ℕ` fixed-point Machin approximation to `2 ^ qBits * π` with round-to-nearest downshift. -/
@[expose] def piApprox (qBits : ℕ) : ℕ :=
  let g := piGuard qBits
  let M := qBits + g
  let L := qBits + 4
  let raw := 16 * arctanInvApprox 5 M L - 4 * arctanInvApprox 239 M L
  (raw + 2 ^ (g - 1)) / 2 ^ g

/-- Fixed-point `π` approximation error is at most `2 ^ (-qBits)`. -/
theorem abs_piApprox_div_sub_pi_le (qBits : ℕ) :
    |(piApprox qBits : ℝ) / (2 : ℝ) ^ qBits - Real.pi| ≤ (2 : ℝ) ^ (-(qBits : ℤ)) := by
  set g := piGuard qBits
  set M := qBits + g
  set L := qBits + 4
  have hg10 : 10 ≤ g := Nat.le_add_left 10 _
  have h2g : 1024 * (qBits + 8) ≤ 2 ^ g := by
    have hclog := Nat.le_pow_clog (by omega : 1 < 2) (qBits + 8)
    have hpow : (2 : ℕ) ^ g = 2 ^ Nat.clog 2 (qBits + 8) * 1024 := by
      rw [show g = Nat.clog 2 (qBits + 8) + 10 from rfl, pow_add]
      norm_num
    omega
  have h2M : (2 : ℝ) ^ M = (2 : ℝ) ^ qBits * (2 : ℝ) ^ g := pow_add 2 qBits g
  have hterm_full (d : ℕ) (hd : 5 ≤ d) :
      |(arctanInvApprox d M L : ℝ) / (2 : ℝ) ^ M - Real.arctan (1 / (d : ℝ))| ≤
        6 * (L : ℝ) / (2 : ℝ) ^ M + (1 / (d : ℝ)) ^ (4 * L + 1) / (4 * L + 1 : ℝ) :=
    (abs_sub_le _ _ _).trans (add_le_add
      (abs_div_sub_le_of_abs_sub_mul_le (by positivity) (arctanInvApprox_series_error d M L hd))
      (by
        rw [abs_sub_comm]
        exact arctan_alternating_remainder (by positivity) L))
  have h5_pow : (1 / 5 : ℝ) ^ (4 * L + 1) ≤ (1 / 625 : ℝ) * (2 : ℝ) ^ (-(qBits : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← one_div, ← one_div_pow]
    calc
      (1 / 5 : ℝ) ^ (4 * L + 1) ≤ (1 / 5 : ℝ) ^ (qBits + 4) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (1 / 625 : ℝ) * (1 / 5 : ℝ) ^ qBits := by ring
      _ ≤ (1 / 625 : ℝ) * (1 / 2 : ℝ) ^ qBits :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
  have hround_small : 120 * (L : ℝ) / (2 : ℝ) ^ M ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(qBits : ℤ)) := by
    rw [h2M, zpow_neg, zpow_natCast, ← one_div, div_mul_eq_div_div, mul_one_div, div_right_comm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    dsimp only [L]
    cast_linarith
  have hraw_real :
      |(16 * (arctanInvApprox 5 M L : ℝ) - 4 * (arctanInvApprox 239 M L : ℝ)) / (2 : ℝ) ^ M -
          Real.pi| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(qBits : ℤ)) := by
    have hpi := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
    rw [← one_div, ← one_div] at hpi
    have h5 := abs_le.mp (by simpa only [Nat.cast_ofNat] using hterm_full 5 (by omega))
    have h239 := abs_le.mp (by simpa only [Nat.cast_ofNat] using hterm_full 239 (by omega))
    have hden1 : (1 : ℝ) ≤ (4 * L + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have htail5 := (div_le_self (by positivity) hden1).trans h5_pow
    have htail239 : (1 / 239 : ℝ) ^ (4 * L + 1) / (4 * L + 1 : ℝ) ≤
        (1 / 625 : ℝ) * (2 : ℝ) ^ (-(qBits : ℤ)) :=
      (div_le_self (by positivity) hden1).trans
        ((pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans h5_pow)
    have hzpos : (0 : ℝ) < (2 : ℝ) ^ (-(qBits : ℤ)) := by positivity
    have hcomb : 16 * (6 * (L : ℝ) / (2 : ℝ) ^ M) + 4 * (6 * (L : ℝ) / (2 : ℝ) ^ M) =
        120 * (L : ℝ) / (2 : ℝ) ^ M := by ring
    rw [abs_le, sub_div, mul_div_assoc, mul_div_assoc]
    constructor <;> linarith [h5.1, h5.2, h239.1, h239.2]
  have hge : 4 * arctanInvApprox 239 M L ≤ 16 * arctanInvApprox 5 M L := by
    have hz1 : (2 : ℝ) ^ (-(qBits : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hpos : (0 : ℝ) < (16 * (arctanInvApprox 5 M L : ℝ) -
        4 * (arctanInvApprox 239 M L : ℝ)) / (2 : ℝ) ^ M := by
      linarith [(abs_le.mp hraw_real).1, Real.pi_gt_three]
    exact_mod_cast (sub_pos.mp ((div_pos_iff_of_pos_right (by positivity)).mp hpos)).le
  set raw : ℕ := 16 * arctanInvApprox 5 M L - 4 * arctanInvApprox 239 M L
  rw [show 16 * (arctanInvApprox 5 M L : ℝ) - 4 * (arctanInvApprox 239 M L : ℝ) = (raw : ℝ) by
    simp only [raw, Nat.cast_sub hge, Nat.cast_mul, Nat.cast_ofNat]] at hraw_real
  have hshift_scaled :
      |(piApprox qBits : ℝ) / (2 : ℝ) ^ qBits - (raw : ℝ) / (2 : ℝ) ^ M| ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(qBits : ℤ)) :=
    abs_div_two_pow_sub_div_add_le qBits g (abs_div_two_pow_round_sub_le raw g (by omega))
  exact ((abs_sub_le _ _ _).trans (add_le_add hshift_scaled hraw_real)).trans_eq (by ring)

/-- The fixed-point `π` approximation is at most `4 * 2 ^ qBits` for every `qBits`. -/
theorem piApprox_le_four_mul (qBits : ℕ) : piApprox qBits ≤ 4 * 2 ^ qBits := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ qBits := by positivity
  have h := abs_piApprox_div_sub_pi_le qBits
  rw [zpow_neg, zpow_natCast, ← one_div] at h
  have hdiv : (piApprox qBits : ℝ) / (2 : ℝ) ^ qBits < 4 + 1 / (2 : ℝ) ^ qBits := by
    linarith [(abs_le.mp h).2, Real.pi_lt_d2]
  rw [div_lt_iff₀ h2, add_mul, one_div_mul_cancel h2.ne'] at hdiv
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hdiv)

end Cslib.FixedPointExp
