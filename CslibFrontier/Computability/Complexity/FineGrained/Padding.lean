/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.PowerTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealLog

/-!
# Exponential time by padding

A decision procedure that runs in polynomial time on padded inputs `(a, 2 ^ ν a)`, with the
padding in unary, gives a decision procedure for the original instances within time
`2 ^ (δ μ a)` times a polynomial, for an exponent `ν ≤ μ` computable in unary in polynomial time
(`Cslib.Complexity.DecidableInExpTime.of_computableInPolyTime_pad`). The machine writes the padding
and runs the polynomial-time procedure
(`Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pad`). The constant `δ` comes from
the degree of the polynomial bound, and is not explicit.

This is how a dynamic program over `2 ^ k` states, polynomial-time in the number of its states, is
stated as an exponential-time or fpt algorithm in the parameter `k` on multi-tape machines.
A padding length can also majorize a sublinear power exponential times a polynomial while
remaining computable in a sublinear power exponential time bound. This lets a randomized
algorithm allocate a common seed length given a bound on the seed lengths of all its calls.

## Main results

* `Cslib.Complexity.DecidableInExpTime.of_computableInPolyTime_pad`: polynomial time on inputs
  padded by `2 ^ ν a` gives `DecidableInExpTime` in any `μ ≥ ν`.
* `Cslib.Complexity.exists_computableInPowerExpTime_unary_majorant`: compute a unary length
  that dominates a power-exponential bound at a slightly larger power below one.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- **Exponential time by padding.** If `Ψ` is polynomial-time on pairs `(a, N)` with `N` in unary,
and `A` is decided by `Ψ` on the padded inputs `(a, 2 ^ ν a)`, for a unary exponent `ν ≤ μ`
computable in polynomial time, then `A` is decidable within time `2 ^ (δ μ a)` times a polynomial,
for some `δ`. -/
theorem DecidableInExpTime.of_computableInPolyTime_pad {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {μ ν : α → ℕ} {Ψ : α × ℕ → Bool}
    (hΨ : ComputableInPolyTime Ψ (encProd enc encUnary) encBool)
    (hν : ComputableInPolyTime ν enc encUnary) (hνμ : ∀ a, ν a ≤ μ a)
    (hA : ∀ a, a ∈ A ↔ Ψ (a, 2 ^ ν a) = true) :
    ∃ δ : ℝ, DecidableInExpTime A enc μ δ := by
  obtain ⟨C, D, h⟩ := hΨ.exists_computableInO_pad hν
  refine ⟨D, DecidableInExpTime.of_computableInO h hA C D fun a => ?_⟩
  push_cast
  rw [mul_assoc, ← Real.rpow_natCast (2 : ℝ) (D * ν a)]
  push_cast
  gcongr
  · norm_num
  · exact hνμ a

/-- Given a polynomial-time unary parameter, a sublinear power-exponential bound times an
input-length polynomial has a unary majorant computable in time of the same form at some power
strictly between the original power and one. The majorant uses integer powers of fixed bases
and the ceiling logarithm of the parameter. -/
theorem exists_computableInPowerExpTime_unary_majorant {α : Type} {enc : α ↪ List Bool}
    {μ : α → ℕ} (hμ : ComputableInPolyTime μ enc encUnary) {p : ℝ} (hp : p < 1)
    (A e : ℕ) :
    ∃ (q : ℝ) (pad : α → ℕ), p < q ∧ 0 < q ∧ q < 1 ∧
      ComputableInPowerExpTime pad enc encUnary μ q ∧
      ∀ a, (2 : ℝ) ^ (A * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e ≤ pad a := by
  obtain ⟨d, hd⟩ := exists_nat_gt (max 0 (p / (1 - p)))
  have hd₀ : (0 : ℝ) < d := (le_max_left _ _).trans_lt hd
  let base : ℕ := 2 ^ (d + 1)
  let step : ℕ := 2 ^ d
  let q : ℝ := d / (d + 1)
  have hbase : 1 < base := Nat.one_lt_pow (by omega) (by decide)
  have hstep : 1 ≤ step := Nat.one_le_two_pow
  have hlog : Real.logb (base : ℝ) (step : ℝ) = q := by
    real_log [base, step, q, Real.logb, Real.log_pos one_lt_two]
  have hpq : p < q := (lt_div_iff₀ (by positivity)).mpr <| by
    nlinarith [(div_lt_iff₀ (sub_pos.mpr hp)).mp ((le_max_right _ _).trans_lt hd)]
  let exponent (a : α) := A * step * step ^ Nat.clog base (μ a + 1)
  let pad (a : α) := 2 ^ exponent a * ((enc a).length + 1) ^ e
  refine ⟨q, pad, hpq, by positivity, (div_lt_one (by positivity)).mpr (by linarith), ?_, ?_⟩
  · have hexp : ComputableInPolyTime exponent enc encUnary := by polytime [exponent]
    obtain ⟨C, D, hpad⟩ := (by polytime : ComputableInPolyTime
      (fun a : α × ℕ => a.2 * ((enc a.1).length + 1) ^ e)
      (encProd enc encUnary) encUnary).exists_computableInO_pad hexp
    refine ⟨D * (A * step * step), D,
      (ComputableInTimeO.of_computableInO hpad (T := fun a =>
        C * ((2 : ℝ) ^ (((D * (A * step * step) : ℕ) : ℝ) * (μ a + 1 : ℝ) ^ q) *
          ((enc a).length + 1) ^ D)) fun a => ?_).mono C
        (fun _ => le_add_of_nonneg_right C.cast_nonneg) (fun _ => by positivity)⟩
    have hup := Nat.pow_clog_le_mul_rpow_logb hbase hstep (Nat.succ_ne_zero (μ a))
    rw [hlog, Nat.cast_succ] at hup
    push_cast [exponent] at hup ⊢
    rw [mul_assoc, ← Real.rpow_natCast (2 : ℝ)]
    push_cast
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by nlinarith [hup, show (0 : ℝ) ≤ (D : ℝ) * A * step by positivity]))
      (by positivity)) (by positivity)
  · intro a
    have hlo := Nat.rpow_logb_le_mul_pow_log hbase hstep (μ a + 1)
    rw [hlog, Nat.cast_succ] at hlo
    push_cast [pad]
    rw [← Real.rpow_natCast (2 : ℝ)]
    push_cast [exponent]
    rw [mul_assoc]
    gcongr
    · norm_num
    · refine (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) (μ a)])
        hpq.le).trans (hlo.trans ?_)
      gcongr
      · exact_mod_cast hstep
      · exact Nat.log_le_clog _ _

end Cslib.Complexity
