/-
Copyright (c) 2026 Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math (DedekindZetaZeroFree contributors), Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib.Analysis.Complex.PhragmenLindelof`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phragmén–Lindelöf strip bounds under quadratic-exponential and polynomial growth

This module bridges quadratic-exponential strip growth bounds and polynomial boundary estimates to
Mathlib's vertical-strip Phragmén–Lindelöf principle (`PhragmenLindelof.vertical_strip`).

## Main results

* `Cslib.ForMathlib.Complex.isBigO_exp_exp_of_quadratic_exp_growth`: converts a strip bound
  `‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2)` into the double-exponential `IsBigO` hypothesis
  with exponent `c < Real.pi / (b - a)` required by `PhragmenLindelof.vertical_strip`.
* `Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_quadratic_exp_growth`: extends a constant
  vertical-edge bound `‖f s‖ ≤ C` across the closed strip `a ≤ s.re ≤ b` under
  quadratic-exponential growth.
* `Cslib.ForMathlib.Complex.add_re_le_norm_add_ofReal`: lower bound `a + Q ≤ ‖s + Q‖` for
  `a ≤ s.re`.
* `Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_norm_add_pow_le`: extends a shifted
  power boundary bound `‖f s‖ ≤ H * ‖s + Q‖ ^ k` (`0 < a + Q`, `k : ℕ`) across `a ≤ s.re ≤ b`
  with no constant loss.
* `Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_polynomial_boundary`: extends a boundary
  bound `‖f s‖ ≤ H * (r + |s.im|) ^ k` (`0 < r`, `k : ℕ`) across `a ≤ s.re ≤ b` with factor
  `(2 * (1 + (b - a) / r)) ^ k`.

## References

* [Rademacher1959], §2–§3, Theorem 1 (pp. 192–194, eqs. (2.1)–(2.33)) and Theorem 2 (p. 195,
  eqs. (3.1)–(3.4)), prove the general Phragmén–Lindelöf strip convexity interpolation for
  unequal exponents `α ≥ β` (`|f(a + it)| ≤ A |Q + a + it|^α`, `|f(b + it)| ≤ B |Q + b + it|^β`,
  `Q + a > 0`) under growth `|f(s)| < C exp(|t|^c)`, using an auxiliary analytic function
  `φ(s; Q)` that reduces to `(Q + s)^γ` when `γ = δ` (p. 193). Here
  `norm_le_on_closed_strip_of_norm_add_pow_le` proves that equal-exponent integer-power (`k : ℕ`)
  case directly from `PhragmenLindelof.vertical_strip` under quadratic-exponential growth by
  dividing by `(s + Q) ^ k` (without unequal-exponent convexity interpolation), and
  `norm_le_on_closed_strip_of_polynomial_boundary` deduces the `(r + |s.im|) ^ k` estimate.
* Ported and adapted from `QuadraticGrowthStripBounds.lean` and `PolynomialBoundaryBounds.lean` in
  [`AxiomMath/DedekindZetaZeroFree`](https://github.com/AxiomMath/DedekindZetaZeroFree/tree/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/Analysis/PhragmenLindelof)
  (Apache-2.0, commit `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`), generalized from `ℂ → ℂ` on
  `[-δ, 1 + δ]` (`δ ≤ 1 / 10`, factor `6 ^ k`) to arbitrary normed `ℂ`-vector-space maps on
  `[a, b]` (`a < b`) with shift `Q = r - a` (`0 < r`).
-/

public section

namespace Cslib.ForMathlib.Complex

open Filter
open scoped Asymptotics Topology

/-- Quadratic growth `B * (1 + t) ^ 2` is dominated by `D * Real.exp (c * t)` for any `c > 0`
and `D = (2 * max B 0 / c ^ 2) * Real.exp c`. -/
private theorem mul_one_add_sq_le_exp {B c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    B * (1 + t) ^ 2 ≤ ((2 * max B 0 / c ^ 2) * Real.exp c) * Real.exp (c * t) := by
  have hct : 0 ≤ c * (1 + t) := mul_nonneg hc.le (by linarith)
  have hquad : (c * (1 + t)) ^ 2 / 2 ≤ Real.exp (c * (1 + t)) := by
    linarith [Real.quadratic_le_exp_of_nonneg hct]
  have hsq : (1 + t) ^ 2 ≤ 2 * Real.exp (c * (1 + t)) / c ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hc)]
    linarith [show (c * (1 + t)) ^ 2 = (1 + t) ^ 2 * c ^ 2 by ring]
  calc
    B * (1 + t) ^ 2 ≤ max B 0 * (1 + t) ^ 2 := by
      gcongr
      exact le_max_left B 0
    _ ≤ max B 0 * (2 * Real.exp (c * (1 + t)) / c ^ 2) := by gcongr
    _ = ((2 * max B 0 / c ^ 2) * Real.exp c) * Real.exp (c * t) := by
      rw [mul_add, mul_one, Real.exp_add]
      ring

/-- Quadratic-exponential growth `‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2)` on an open
vertical strip `{s | a < s.re ∧ s.re < b}` implies the double-exponential `IsBigO` bound with
`c < Real.pi / (b - a)` needed by `PhragmenLindelof.vertical_strip`. -/
theorem isBigO_exp_exp_of_quadratic_exp_growth {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) {f : ℂ → E}
    (hgrowth : ∃ M B : ℝ, ∀ s : ℂ, a < s.re ∧ s.re < b →
      ‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2)) :
    ∃ c : ℝ, c < Real.pi / (b - a) ∧ ∃ D : ℝ,
      f =O[comap (fun s : ℂ => |s.im|) atTop ⊓
        𝓟 {s : ℂ | a < s.re ∧ s.re < b}]
        (fun s : ℂ => Real.exp (D * Real.exp (c * |s.im|))) := by
  obtain ⟨M, B, hg⟩ := hgrowth
  have hM : 0 ≤ M := by
    have hs₀ := hg (((a + b) / 2 : ℝ) : ℂ)
      ⟨by simp only [Complex.ofReal_re]; linarith, by simp only [Complex.ofReal_re]; linarith⟩
    exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp ((norm_nonneg _).trans hs₀)
  let c : ℝ := Real.pi / (b - a) / 2
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, by dsimp [c]; linarith [div_pos Real.pi_pos hsub],
    (2 * max B 0 / c ^ 2) * Real.exp c, Asymptotics.IsBigO.of_bound M ?_⟩
  filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun _ hs => hs)] with s hs
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    (hg s hs).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_one_add_sq_le_exp hc (abs_nonneg _))) hM)

/-- Vertical-strip Phragmén–Lindelöf bound under quadratic-exponential growth: if `f` is
holomorphic on `a < s.re < b`, continuous on `a ≤ s.re ≤ b`, satisfies a quadratic-exponential
bound on the open strip, and satisfies `‖f s‖ ≤ C` on both vertical edges `s.re = a` and
`s.re = b`, then `‖f s‖ ≤ C` on the entire closed strip `a ≤ s.re ≤ b`. -/
theorem norm_le_on_closed_strip_of_quadratic_exp_growth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b C : ℝ} (hab : a < b) {f : ℂ → E}
    (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b})
    (hgrowth : ∃ M B : ℝ, ∀ s : ℂ, a < s.re ∧ s.re < b →
      ‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2))
    (hleft : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ C)
    (hright : ∀ s : ℂ, s.re = b → ‖f s‖ ≤ C) :
    ∀ s : ℂ, a ≤ s.re ∧ s.re ≤ b → ‖f s‖ ≤ C :=
  fun _ hs => PhragmenLindelof.vertical_strip hhol
    (isBigO_exp_exp_of_quadratic_exp_growth hab hgrowth) hleft hright hs.1 hs.2

/-- Lower bound `a + Q ≤ ‖s + (Q : ℂ)‖` on the half-plane `a ≤ s.re`. -/
theorem add_re_le_norm_add_ofReal {a Q : ℝ} {s : ℂ} (hs : a ≤ s.re) :
    a + Q ≤ ‖s + (Q : ℂ)‖ := by
  have hre : a + Q ≤ (s + (Q : ℂ)).re := by simp [hs]
  exact hre.trans (Complex.re_le_norm _)

/-- Holomorphicity on the open strip and continuity on its closure for `((s + Q) ^ k)⁻¹ • f s`
when `0 < a + Q`. -/
private theorem diffContOnCl_inv_add_pow_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b Q : ℝ} {k : ℕ} {f : ℂ → E} (hQ : 0 < a + Q)
    (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b}) :
    DiffContOnCl ℂ (fun s : ℂ => ((s + (Q : ℂ)) ^ k)⁻¹ • f s)
      {s : ℂ | a < s.re ∧ s.re < b} := by
  have hne : ∀ s : ℂ, a ≤ s.re → (s + (Q : ℂ)) ^ k ≠ 0 := fun s hs =>
    pow_ne_zero k (norm_pos_iff.mp (hQ.trans_le (add_re_le_norm_add_ofReal hs)))
  have hcl : closure {s : ℂ | a < s.re ∧ s.re < b} ⊆ {s : ℂ | a ≤ s.re} :=
    closure_minimal (fun _ hs => hs.1.le) (isClosed_Ici.preimage Complex.continuous_re)
  exact (((differentiable_id.add_const (Q : ℂ)).pow k).diffContOnCl.inv
    fun s hs => hne s (hcl hs)).smul hhol

/-- Equal-exponent strip convexity bound in the shifted norm `‖s + Q‖ ^ k`: if `0 < a + Q`, `f`
satisfies quadratic-exponential growth on `a < s.re < b`, and `‖f s‖ ≤ H * ‖s + Q‖ ^ k` on both
vertical lines `s.re = a` and `s.re = b`, then `‖f s‖ ≤ H * ‖s + Q‖ ^ k` throughout
`a ≤ s.re ≤ b` (cf. [Rademacher1959], Theorem 2, p. 195, eqs. (3.1)–(3.4) in the equal-exponent
case `α = β = k`). -/
theorem norm_le_on_closed_strip_of_norm_add_pow_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b Q H : ℝ} {k : ℕ} {f : ℂ → E}
    (hab : a < b) (hQ : 0 < a + Q)
    (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b})
    (hgrowth : ∃ M B : ℝ, ∀ s : ℂ, a < s.re ∧ s.re < b →
      ‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2))
    (hleft : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ H * ‖s + (Q : ℂ)‖ ^ k)
    (hright : ∀ s : ℂ, s.re = b → ‖f s‖ ≤ H * ‖s + (Q : ℂ)‖ ^ k) :
    ∀ s : ℂ, a ≤ s.re ∧ s.re ≤ b → ‖f s‖ ≤ H * ‖s + (Q : ℂ)‖ ^ k := by
  let g : ℂ → E := fun s => ((s + (Q : ℂ)) ^ k)⁻¹ • f s
  have hgrowth_g : ∃ M B : ℝ, ∀ s : ℂ, a < s.re ∧ s.re < b →
      ‖g s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2) := by
    obtain ⟨M, B, hg⟩ := hgrowth
    refine ⟨M / (a + Q) ^ k, B, fun s hs => ?_⟩
    have hpow : (a + Q) ^ k ≤ ‖s + (Q : ℂ)‖ ^ k :=
      pow_le_pow_left₀ hQ.le (add_re_le_norm_add_ofReal hs.1.le) k
    have hnorm : ‖g s‖ ≤ ((a + Q) ^ k)⁻¹ * ‖f s‖ := by
      simp only [g, norm_smul, norm_inv, norm_pow]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hQ k) hpow) (norm_nonneg _)
    simpa [div_eq_inv_mul, mul_assoc] using
      hnorm.trans (mul_le_mul_of_nonneg_left (hg s hs) (by positivity))
  have hbound_g : ∀ s : ℂ, a ≤ s.re → ‖f s‖ ≤ H * ‖s + (Q : ℂ)‖ ^ k → ‖g s‖ ≤ H := by
    intro s hs hfs
    have hpos : 0 < ‖s + (Q : ℂ)‖ ^ k :=
      pow_pos (hQ.trans_le (add_re_le_norm_add_ofReal hs)) k
    simp only [g, norm_smul, norm_inv, norm_pow]
    calc
      (‖s + (Q : ℂ)‖ ^ k)⁻¹ * ‖f s‖
          ≤ (‖s + (Q : ℂ)‖ ^ k)⁻¹ * (H * ‖s + (Q : ℂ)‖ ^ k) :=
        mul_le_mul_of_nonneg_left hfs (by positivity)
      _ = H := by rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]
  have hstrip := norm_le_on_closed_strip_of_quadratic_exp_growth hab
    (diffContOnCl_inv_add_pow_smul hQ hhol) hgrowth_g
    (fun s hs => hbound_g s hs.symm.le (hleft s hs))
    (fun s hs => hbound_g s (hs ▸ hab.le) (hright s hs))
  intro s hs
  have hne : (s + (Q : ℂ)) ^ k ≠ 0 :=
    pow_ne_zero k (norm_pos_iff.mp (hQ.trans_le (add_re_le_norm_add_ofReal hs.1)))
  calc
    ‖f s‖ = ‖(s + (Q : ℂ)) ^ k • g s‖ := by simp [g, smul_smul, mul_inv_cancel₀ hne]
    _ = ‖g s‖ * ‖s + (Q : ℂ)‖ ^ k := by rw [norm_smul, norm_pow, mul_comm]
    _ ≤ H * ‖s + (Q : ℂ)‖ ^ k := mul_le_mul_of_nonneg_right (hstrip s hs) (by positivity)

/-- Polynomial-boundary Phragmén–Lindelöf strip bound: if `f` is holomorphic on `a < s.re < b`,
continuous on `a ≤ s.re ≤ b`, satisfies quadratic-exponential growth on the open strip, and
satisfies `‖f s‖ ≤ H * (r + |s.im|) ^ k` (`0 < r`) on both vertical edges `s.re = a` and
`s.re = b`, then `‖f s‖ ≤ (2 * (1 + (b - a) / r)) ^ k * H * (r + |s.im|) ^ k` throughout
`a ≤ s.re ≤ b`. -/
theorem norm_le_on_closed_strip_of_polynomial_boundary {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b r H : ℝ} {k : ℕ} {f : ℂ → E}
    (hab : a < b) (hr : 0 < r)
    (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b})
    (hgrowth : ∃ M B : ℝ, ∀ s : ℂ, a < s.re ∧ s.re < b →
      ‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2))
    (hleft : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ H * (r + |s.im|) ^ k)
    (hright : ∀ s : ℂ, s.re = b → ‖f s‖ ≤ H * (r + |s.im|) ^ k) :
    ∀ s : ℂ, a ≤ s.re ∧ s.re ≤ b →
      ‖f s‖ ≤ (2 * (1 + (b - a) / r)) ^ k * H * (r + |s.im|) ^ k := by
  have hH : 0 ≤ H := by
    have h0 := hleft (a : ℂ) (by simp)
    simp only [Complex.ofReal_im, abs_zero, add_zero] at h0
    exact (mul_nonneg_iff_of_pos_right (pow_pos hr k)).mp ((norm_nonneg _).trans h0)
  let Q : ℝ := r - a
  have hQ : 0 < a + Q := by dsimp [Q]; linarith
  have hbound : ∀ s : ℂ, a ≤ s.re → ‖f s‖ ≤ H * (r + |s.im|) ^ k →
      ‖f s‖ ≤ (2 ^ k * H) * ‖s + (Q : ℂ)‖ ^ k := by
    intro s hs hfs
    have hr_le : r ≤ ‖s + (Q : ℂ)‖ := by
      simpa [Q] using add_re_le_norm_add_ofReal (Q := Q) hs
    have him_le : |s.im| ≤ ‖s + (Q : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (s + (Q : ℂ))
    calc
      ‖f s‖ ≤ H * (r + |s.im|) ^ k := hfs
      _ ≤ H * (2 * ‖s + (Q : ℂ)‖) ^ k := by
        gcongr
        linarith
      _ = (2 ^ k * H) * ‖s + (Q : ℂ)‖ ^ k := by rw [mul_pow]; ring
  have hstrip := norm_le_on_closed_strip_of_norm_add_pow_le hab hQ hhol hgrowth
    (fun s hs => hbound s hs.symm.le (hleft s hs))
    (fun s hs => hbound s (hs ▸ hab.le) (hright s hs))
  intro s hs
  have hnorm_le : ‖s + (Q : ℂ)‖ ≤ (1 + (b - a) / r) * (r + |s.im|) := by
    have hle := Complex.norm_le_abs_re_add_abs_im (s + (Q : ℂ))
    have hre : (s + (Q : ℂ)).re = s.re + Q := by simp
    have him : (s + (Q : ℂ)).im = s.im := by simp
    have hnonneg : 0 ≤ s.re + Q := by dsimp [Q]; linarith [hs.1]
    rw [hre, him, abs_of_nonneg hnonneg] at hle
    have hlin : s.re + Q + |s.im| ≤ r + (b - a) + |s.im| := by dsimp [Q]; linarith [hs.2]
    have hmul : 0 ≤ ((b - a) / r) * |s.im| :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hab.le) hr.le) (abs_nonneg _)
    have hexp : (1 + (b - a) / r) * (r + |s.im|) =
        r + (b - a) + |s.im| + ((b - a) / r) * |s.im| := by
      rw [add_mul, one_mul, mul_add, div_mul_cancel₀ _ hr.ne']
      ring
    linarith [hle, hlin, hmul, hexp]
  calc
    ‖f s‖ ≤ (2 ^ k * H) * ‖s + (Q : ℂ)‖ ^ k := hstrip s hs
    _ ≤ (2 ^ k * H) * ((1 + (b - a) / r) * (r + |s.im|)) ^ k := by gcongr
    _ = (2 * (1 + (b - a) / r)) ^ k * H * (r + |s.im|) ^ k := by
      rw [mul_pow, mul_pow]; ring

/-! ### Checked boundary and polynomial examples -/

/-- Non-trivial polynomial witness on `[0, 1]` with `r = 1`, `k = 2`. -/
private example : ∀ s : ℂ, 0 ≤ s.re ∧ s.re ≤ 1 →
    ‖s ^ 2‖ ≤ 16 * (1 + |s.im|) ^ 2 := by
  have h := norm_le_on_closed_strip_of_polynomial_boundary (a := 0) (b := 1) (r := 1) (H := 1)
    (k := 2) (f := fun s : ℂ => s ^ 2) zero_lt_one one_pos
    (differentiable_id.pow 2).diffContOnCl
    ⟨1, 1, fun s hs => by
      have hre : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩
      have hle : ‖s‖ ≤ 1 + |s.im| := by linarith [Complex.norm_le_abs_re_add_abs_im s, hre]
      calc
        ‖s ^ 2‖ = ‖s‖ ^ 2 := norm_pow s 2
        _ ≤ (1 + |s.im|) ^ 2 := by gcongr
        _ ≤ 1 * Real.exp (1 * (1 + |s.im|) ^ 2) := by
          simpa using (Real.add_one_le_exp ((1 + |s.im|) ^ 2)).trans' (by linarith)⟩
    (fun s hs => by
      have hle := Complex.norm_le_abs_re_add_abs_im s
      simp only [hs, abs_zero, zero_add] at hle
      rw [norm_pow, le_antisymm hle (Complex.abs_im_le_norm s), one_mul]
      gcongr
      linarith)
    (fun s hs => by
      have hle : ‖s‖ ≤ 1 + |s.im| := by simpa [hs] using Complex.norm_le_abs_re_add_abs_im s
      rw [norm_pow, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2)
  intro s hs
  simpa using (h s hs).trans_eq (by norm_num)

/-- Counterexample witness showing `hr : 0 < r` cannot be dropped in
`norm_le_on_closed_strip_of_polynomial_boundary` (`f s = s * (s - 1) / (s + 1)` on `[0, 1]`
satisfies `‖f s‖ ≤ |s.im|` on `s.re = 0` and `s.re = 1`, yet `‖f (1 / 2)‖ = 1 / 6 > 0`). -/
private example : ∃ f : ℂ → ℂ,
    DiffContOnCl ℂ f {s : ℂ | 0 < s.re ∧ s.re < 1} ∧
    (∃ M B : ℝ, ∀ s : ℂ, 0 < s.re ∧ s.re < 1 →
      ‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2)) ∧
    (∀ s : ℂ, s.re = 0 → ‖f s‖ ≤ 1 * (0 + |s.im|) ^ 1) ∧
    (∀ s : ℂ, s.re = 1 → ‖f s‖ ≤ 1 * (0 + |s.im|) ^ 1) ∧
    ∀ C : ℝ, ¬ (∀ s : ℂ, 0 ≤ s.re ∧ s.re ≤ 1 → ‖f s‖ ≤ C * 1 * (0 + |s.im|) ^ 1) := by
  let f : ℂ → ℂ := fun s => s * (s - 1) / (s + 1)
  have hne : ∀ s : ℂ, 0 ≤ s.re → s + 1 ≠ 0 := fun s hs h => by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hcl : closure {s : ℂ | (0 : ℝ) < s.re ∧ s.re < 1} ⊆ {s : ℂ | 0 ≤ s.re} :=
    closure_minimal (fun _ hs => hs.1.le) (isClosed_Ici.preimage Complex.continuous_re)
  refine ⟨f, ⟨DifferentiableOn.div (differentiableOn_id.mul (differentiableOn_id.sub_const 1))
      (differentiableOn_id.add_const 1) (fun s hs => hne s hs.1.le),
    ContinuousOn.div ((continuous_id.mul (continuous_id.sub continuous_const)).continuousOn)
      ((continuous_id.add continuous_const).continuousOn) (fun s hs => hne s (hcl hs))⟩,
    ⟨1, 1, fun s hs => ?_⟩, fun s hs => ?_, fun s hs => ?_, fun C hC => ?_⟩
  · have hden : 1 ≤ ‖s + 1‖ := by
      have : 1 ≤ (s + 1).re := by simp [hs.1.le]
      exact this.trans (Complex.re_le_norm _)
    have h1 : ‖s‖ ≤ 1 + |s.im| :=
      by linarith [Complex.norm_le_abs_re_add_abs_im s, abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩]
    have h2 : ‖s - 1‖ ≤ 1 + |s.im| := by
      have hre : |(s - 1).re| ≤ 1 := abs_le.mpr
        ⟨by simp only [Complex.sub_re, Complex.one_re]; linarith [hs.1],
         by simp only [Complex.sub_re, Complex.one_re]; linarith [hs.2]⟩
      have h := Complex.norm_le_abs_re_add_abs_im (s - 1)
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at h
      linarith
    have hdiv : ‖f s‖ ≤ ‖s‖ * ‖s - 1‖ := by
      simpa [f, norm_div, norm_mul] using div_le_self (by positivity) hden
    have hsq : ‖f s‖ ≤ (1 + |s.im|) ^ 2 :=
      hdiv.trans (by nlinarith [norm_nonneg s, norm_nonneg (s - 1)])
    simpa using hsq.trans ((Real.add_one_le_exp ((1 + |s.im|) ^ 2)).trans' (by linarith))
  · have hn : ‖s‖ = |s.im| := le_antisymm
      (by simpa [hs] using Complex.norm_le_abs_re_add_abs_im s) (Complex.abs_im_le_norm s)
    have hdiv : ‖s - 1‖ / ‖s + 1‖ ≤ 1 := div_le_one_of_le₀
      (by rw [Complex.norm_def, Complex.norm_def,
        show Complex.normSq (s - 1) = Complex.normSq (s + 1) by simp [Complex.normSq_apply, hs]])
      (norm_nonneg _)
    simpa [f, mul_div_assoc, hn] using mul_le_mul_of_nonneg_left hdiv (abs_nonneg s.im)
  · have hn : ‖s - 1‖ = |s.im| := le_antisymm
      (by simpa [hs] using Complex.norm_le_abs_re_add_abs_im (s - 1))
      (by simpa using Complex.abs_im_le_norm (s - 1))
    have hdiv : ‖s‖ / ‖s + 1‖ ≤ 1 := div_le_one_of_le₀ (by
      rw [Complex.norm_def, Complex.norm_def]
      exact Real.sqrt_le_sqrt
        (by simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
          Complex.one_im, hs]; norm_num)) (norm_nonneg _)
    simpa [f, div_mul_eq_mul_div, hn] using mul_le_mul_of_nonneg_right hdiv (abs_nonneg s.im)
  · have hhalf := hC (1 / 2 : ℂ) ⟨by norm_num, by norm_num⟩
    have hval : f (1 / 2 : ℂ) = -(1 / 6 : ℂ) := by dsimp [f]; norm_num
    have him : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [hval, norm_neg, him] at hhalf; norm_num at hhalf

/-- Counterexample witness showing `hQ : 0 < a + Q` cannot be dropped in
`norm_le_on_closed_strip_of_norm_add_pow_le` (`f s = 1` on `[-1, 1]` with `Q = 0, k = 1`). -/
private example : ∃ f : ℂ → ℂ,
    DiffContOnCl ℂ f {s : ℂ | (-1 : ℝ) < s.re ∧ s.re < 1} ∧
    (∃ M B : ℝ, ∀ s : ℂ, (-1 : ℝ) < s.re ∧ s.re < 1 →
      ‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2)) ∧
    (∀ s : ℂ, s.re = -1 → ‖f s‖ ≤ 1 * ‖s + (0 : ℂ)‖ ^ 1) ∧
    (∀ s : ℂ, s.re = 1 → ‖f s‖ ≤ 1 * ‖s + (0 : ℂ)‖ ^ 1) ∧
    ¬ (∀ s : ℂ, (-1 : ℝ) ≤ s.re ∧ s.re ≤ 1 → ‖f s‖ ≤ 1 * ‖s + (0 : ℂ)‖ ^ 1) := by
  refine ⟨fun _ => 1, differentiable_const (1 : ℂ) |>.diffContOnCl,
    ⟨1, 0, fun s _ => by simp⟩, fun s hs => ?_, fun s hs => ?_, fun h => ?_⟩
  · simpa [hs] using Complex.abs_re_le_norm s
  · simpa [hs] using Complex.abs_re_le_norm s
  · have := h 0 ⟨by norm_num, by norm_num⟩
    norm_num at this

end Cslib.ForMathlib.Complex
