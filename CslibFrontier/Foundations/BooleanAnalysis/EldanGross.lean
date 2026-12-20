/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.CoordinateOperators
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Holder
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Eldan–Gross sensitivity–influence inequality and Talagrand's sensitivity bounds

This module proves three sharp sensitivity–variance–influence inequalities on the discrete Boolean
hypercube `ι → Bool` for arbitrary finite decidable coordinate types `ι`, in terms of the existing
`Cslib.BitString` API (`signVal`, `derivative`, `influence`, `noiseOp`, `Finset.expect`):

1. **Pointwise quadratic noise-gradient tensorization** (`BitString.one_sub_noiseOp_sq_le`): for
   `-1 ≤ ρ ≤ 1` and any real-valued function `f : (ι → Bool) → ℝ`,
   `1 - (T_ρ f x)² ≤ T_ρ (√((1 - f²)² + 2 (1 - ρ²) ∑ᵢ (Dᵢ f)²)) x`.
   Averaging over the cube for `F x = signVal (f x)` gives the noise-semigroup variance-decay
   bound `Var[F] - Var[T_ρ F] ≤ √(2 (1 - ρ²)) 𝔼[√(sens_f)]`
   (`BitString.expect_sub_expect_sq_sub_noiseOp_le`), and at `ρ = 0` immediately yields
   **Talagrand's undirected sensitivity inequality** `Var[F] ≤ √2 𝔼[√(sens_f)]`
   (`BitString.expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity`)
   [Talagrand1993].
2. **Coordinate-exposure martingale hypercontractivity**
   (`BitString.expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow`): for `-1 ≤ ρ ≤ 1` and
   `F x = signVal (f x)`,
   `Var[T_ρ F] ≤ (∑ᵢ Infᵢ[F]²)^((1 - ρ²)/(1 + ρ²)) Var[F]^(2 ρ² / (1 + ρ²))`,
   proved by decomposing `F - 𝔼 F` into coordinate-exposure martingale differences and combining
   `(1 + ρ², 2)`-hypercontractivity (`BitString.lpNorm_two_noiseOp_le`) with `L¹`–`L²` log-convexity
   (`Fintype.expect_rpow_le_rpow_mul_rpow`) and weighted finite Hölder's inequality
   (`Finset.sum_rpow_mul_rpow_le`).
3. **Talagrand's small-variance sensitivity inequality**
   (`BitString.talagrand_small_variance_sensitivity`) [Talagrand1993] and the **Eldan–Gross
   sensitivity–influence inequality** (`BitString.eldan_gross_sensitivity`) [EldanGross2022]: for
   every nonconstant Boolean function `f : (ι → Bool) → Bool` with sign version `F = (-1)^f`,
   - `(1 / (3 √3)) Var[F] √(log (e / Var[F])) ≤ 𝔼[√(sens_f)]`, and
   - `(1 / 16) Var[F] √(log (2 + e / ∑ᵢ Infᵢ[F]²)) ≤ 𝔼[√(sens_f)]`.

Note that `Var[F] = 4 Var_{0,1}(f)`, so the explicit constant `1 / 16` in the `±1`-valued form
corresponds to `1 / 4` in the `{0, 1}`-valued form. Unlike the continuous-time stochastic-calculus
proof of [EldanGross2022], the proof here is elementary and purely discrete, combining quadratic
noise-gradient tensorization with coordinate-exposure martingale hypercontractivity.

## Main results

* `Cslib.BitString.one_sub_noiseOp_sq_le`: pointwise quadratic noise-gradient inequality for any
  real-valued function on `ι → Bool`.
* `Cslib.BitString.expect_sub_expect_sq_sub_noiseOp_le`: semigroup variance-decay bound in terms of
  expected square-root sensitivity.
* `Cslib.BitString.expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity`:
  Talagrand's undirected sensitivity inequality `Var[F] ≤ √2 𝔼[√(sens_f)]`.
* `Cslib.BitString.expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow`: coordinate-exposure
  martingale hypercontractivity for `Var[T_ρ F]`.
* `Cslib.BitString.talagrand_small_variance_sensitivity`: Talagrand's small-variance sensitivity
  bound.
* `Cslib.BitString.eldan_gross_sensitivity`: the Eldan–Gross sensitivity–influence inequality,
  resolving Talagrand's 1997 conjecture.

## References

* [R. Eldan and R. Gross, *Concentration on the Boolean hypercube via pathwise stochastic
  analysis*, Invent. Math. 230 (2022), 935–994; arXiv:1909.12067][EldanGross2022]
* [M. Talagrand, *Isoperimetry, logarithmic Sobolev inequalities on the discrete cube, and
  Margulis' graph connectivity theorem*][Talagrand1993]
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

/-! ### Pointwise quadratic noise-gradient tensorization and variance decay -/

section QuadraticTensorization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two-point algebraic inequality underlying quadratic noise-gradient tensorization. -/
private theorem two_point_one_sub_sq_le {a b p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) :
    1 - (p * a + q * b) ^ 2 ≤
      √((p * (1 - a ^ 2) + q * (1 - b ^ 2)) ^ 2 + 2 * p * q * (a - b) ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hnn : 0 ≤ p * q * (a - b) ^ 2 * (p * q * (a - b) ^ 2 + 2 * (p * a + q * b) ^ 2) := by
    positivity
  linarith [show (p * (1 - a ^ 2) + q * (1 - b ^ 2)) ^ 2 + 2 * p * q * (a - b) ^ 2 -
      (1 - (p * a + q * b) ^ 2) ^ 2 =
      p * q * (a - b) ^ 2 * (p * q * (a - b) ^ 2 + 2 * (p * a + q * b) ^ 2) by
    rw [show q = 1 - p by linarith]
    ring]

/-- Monotonicity of `noiseOp ρ` for `|ρ| ≤ 1`. -/
private theorem noiseOp_mono {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) {f g : (ι → Bool) → ℝ}
    (hfg : ∀ x, f x ≤ g x) (x : ι → Bool) : noiseOp ρ f x ≤ noiseOp ρ g x :=
  bernoulliAverage_mono (by linarith) (by linarith) fun _ => hfg _

/-- Absolute value bound `|T_ρ f x| ≤ T_ρ |f| x` for `|ρ| ≤ 1`. -/
private theorem abs_noiseOp_le {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) : |noiseOp ρ f x| ≤ noiseOp ρ (fun y => |f y|) x := by
  refine abs_le.mpr ⟨?_, noiseOp_mono hρ0 hρ1 (fun y => le_abs_self (f y)) x⟩
  have h := noiseOp_mono hρ0 hρ1 (fun y => neg_abs_le (f y)) x
  rw [show (fun y => -|f y|) = fun y => (-1 : ℝ) * |f y| from funext fun y => neg_eq_neg_one_mul _,
    noiseOp_const_mul] at h
  linarith

/-- Euclidean Minkowski inequality for the probability averaging operator `T_ρ` (`|ρ| ≤ 1`). -/
private theorem sqrt_sq_add_sq_noiseOp_le {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (u v : (ι → Bool) → ℝ) (x : ι → Bool) :
    √(noiseOp ρ u x ^ 2 + noiseOp ρ v x ^ 2) ≤ noiseOp ρ (fun y => √(u y ^ 2 + v y ^ 2)) x := by
  let w : (ι → Bool) → ℝ := bernoulliWeight ((1 - ρ) / 2)
  have hw : ∀ P, 0 ≤ w P := fun P => prod_nonneg fun _ _ => by split_ifs <;> linarith
  refine Real.sqrt_le_iff.mpr ⟨sum_nonneg fun P _ => mul_nonneg (hw P) (Real.sqrt_nonneg _), ?_⟩
  change (∑ P, w P * u (x + P)) ^ 2 + (∑ P, w P * v (x + P)) ^ 2 ≤
    (∑ P, w P * √(u (x + P) ^ 2 + v (x + P) ^ 2)) ^ 2
  rw [sq, sq, sq]
  simp_rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun P _ => sum_le_sum fun Q _ => ?_
  have hcs : u (x + P) * u (x + Q) + v (x + P) * v (x + Q) ≤
      √(u (x + P) ^ 2 + v (x + P) ^ 2) * √(u (x + Q) ^ 2 + v (x + Q) ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by
      nlinarith [sq_nonneg (u (x + P) * v (x + Q) - v (x + P) * u (x + Q))])
  linarith [mul_le_mul_of_nonneg_left hcs (mul_nonneg (hw P) (hw Q))]

/-- Conditioning `noiseOp ρ` on the first coordinate of `Fin (n + 1)`. -/
private theorem noiseOp_cons {n : ℕ} (ρ : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) (b : Bool)
    (x : Fin n → Bool) :
    noiseOp ρ f (Fin.cons b x) =
      ((1 + ρ) / 2) * noiseOp ρ (fun y => f (Fin.cons b y)) x +
        ((1 - ρ) / 2) * noiseOp ρ (fun y => f (Fin.cons (!b) y)) x := by
  rw [noiseOp, bernoulliAverage_cons]
  simp_rw [show ∀ c P, (Fin.cons b x : Fin (n + 1) → Bool) + Fin.cons c P = Fin.cons (b + c) (x + P)
      from fun _ _ => funext fun j => Fin.cases rfl (fun _ => rfl) j,
    show (1 : ℝ) - (1 - ρ) / 2 = (1 + ρ) / 2 by ring,
    show b + false = b from add_zero b,
    show b + true = !b by cases b <;> rfl]
  rfl

/-- Jensen's inequality for `noiseOp ρ`: `(T_ρ f x)² ≤ T_ρ (f²) x` for `|ρ| ≤ 1`. -/
private theorem noiseOp_sq_le {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) : noiseOp ρ f x ^ 2 ≤ noiseOp ρ (fun y => f y ^ 2) x := by
  have hvar := bernoulliAverage_mono (by linarith : 0 ≤ (1 - ρ) / 2) (by linarith)
    (fun P => sq_nonneg (f (x + P) - bernoulliAverage ((1 - ρ) / 2) fun Q => f (x + Q)))
  rw [bernoulliAverage_const, bernoulliAverage_sub_bernoulliAverage_sq] at hvar
  unfold noiseOp
  linarith

/-- Derivative of a slice `y ↦ f (Fin.cons b y)` in coordinate `k` agrees with the derivative of
`f` in coordinate `k.succ`. -/
private theorem derivative_cons_succ {n : ℕ} (b : Bool) (f : (Fin (n + 1) → Bool) → ℝ) (k : Fin n)
    (y : Fin n → Bool) :
    derivative k (fun w => f (Fin.cons b w)) y = derivative k.succ f (Fin.cons b y) := by
  simp only [derivative, Fin.cons_update]

/-- Half-difference between the two head-bit slices has absolute value `|D₀ f|`. -/
private theorem abs_sub_cons_not_div_two {n : ℕ} (b c : Bool)
    (f : (Fin (n + 1) → Bool) → ℝ) (y : Fin n → Bool) :
    |(f (Fin.cons b y) - f (Fin.cons (!b) y)) / 2| = |derivative 0 f (Fin.cons c y)| := by
  rw [derivative, Fin.update_cons_zero, Fin.update_cons_zero]
  cases b
  · rfl
  · simp only [Bool.not_true, abs_div, abs_sub_comm]

/-- Pointwise quadratic noise-gradient inequality on `Fin n`, proved by induction on `n`. -/
private theorem one_sub_noiseOp_sq_le_fin {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∀ {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool),
      1 - noiseOp ρ f x ^ 2 ≤
        noiseOp ρ (fun y => √((1 - f y ^ 2) ^ 2 +
          2 * (1 - ρ ^ 2) * ∑ i : Fin n, derivative i f y ^ 2)) x
  | 0, f, x => by
    simp only [noiseOp_of_isEmpty, Finset.univ_eq_empty, sum_empty, mul_zero, add_zero,
      Real.sqrt_sq_eq_abs]
    exact le_abs_self _
  | n + 1, f, x => by
    set b : Bool := x 0
    set x' : Fin n → Bool := Fin.tail x
    let fb (d : Bool) : (Fin n → Bool) → ℝ := fun y => f (Fin.cons d y)
    have hx_eq : x = Fin.cons b x' := (Fin.cons_self_tail x).symm
    have hp : 0 ≤ (1 + ρ) / 2 := by linarith
    have hq : 0 ≤ (1 - ρ) / 2 := by linarith
    have h1mρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    set U : (Fin (n + 1) → Bool) → ℝ := fun y =>
      √((1 - f y ^ 2) ^ 2 + 2 * (1 - ρ ^ 2) * ∑ k : Fin n, derivative k.succ f y ^ 2)
    set V : (Fin (n + 1) → Bool) → ℝ := fun y => √(2 * (1 - ρ ^ 2)) * |derivative 0 f y|
    have hih (d : Bool) : |1 - noiseOp ρ (fb d) x' ^ 2| ≤
        noiseOp ρ (fun y => U (Fin.cons d y)) x' := by
      refine abs_le.mpr ⟨?_, by
        simpa only [U, fb, derivative_cons_succ] using one_sub_noiseOp_sq_le_fin hρ0 hρ1 (fb d) x'⟩
      have hsub : noiseOp ρ (fun y => fb d y ^ 2 - 1) x' ≤
          noiseOp ρ (fun y => U (Fin.cons d y)) x' :=
        noiseOp_mono hρ0 hρ1 (fun y => Real.le_sqrt_of_sq_le (by
          linarith [show (0 : ℝ) ≤ 2 * (1 - ρ ^ 2) * ∑ k : Fin n,
              derivative k.succ f (Fin.cons d y) ^ 2 by positivity,
            show (fb d y ^ 2 - 1) ^ 2 = (1 - fb d y ^ 2) ^ 2 by ring])) x'
      rw [noiseOp_sub, noiseOp_const] at hsub
      linarith [noiseOp_sq_le hρ0 hρ1 (fb d) x']
    have hU_sq : ((1 + ρ) / 2 * (1 - noiseOp ρ (fb b) x' ^ 2) +
        (1 - ρ) / 2 * (1 - noiseOp ρ (fb (!b)) x' ^ 2)) ^ 2 ≤ noiseOp ρ U x ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans ?_) 2
      rw [hx_eq, noiseOp_cons, abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
      exact add_le_add (mul_le_mul_of_nonneg_left (hih b) hp)
        (mul_le_mul_of_nonneg_left (hih (!b)) hq)
    have hV_sq : 2 * ((1 + ρ) / 2) * ((1 - ρ) / 2) *
        (noiseOp ρ (fb b) x' - noiseOp ρ (fb (!b)) x') ^ 2 ≤ noiseOp ρ V x ^ 2 := by
      have hac : |(noiseOp ρ (fb b) x' - noiseOp ρ (fb (!b)) x') / 2| ≤
          noiseOp ρ (fun y => |derivative 0 f y|) x := by
        have hfl (d : Bool) : (fun y => |derivative 0 f (Fin.cons d y)|) =
            fun y => |(fb b y - fb (!b) y) / 2| :=
          funext fun y => (abs_sub_cons_not_div_two b d f y).symm
        rw [show (noiseOp ρ (fb b) x' - noiseOp ρ (fb (!b)) x') / 2 =
              noiseOp ρ (fun y => (fb b y - fb (!b) y) / 2) x' by
            simp only [div_eq_inv_mul, noiseOp_const_mul, noiseOp_sub],
          hx_eq, noiseOp_cons, hfl b, hfl (!b), ← add_mul,
          show (1 + ρ) / 2 + (1 - ρ) / 2 = 1 by ring, one_mul]
        exact abs_noiseOp_le hρ0 hρ1 _ x'
      rw [noiseOp_const_mul, mul_pow, Real.sq_sqrt (by linarith),
        show 2 * ((1 + ρ) / 2) * ((1 - ρ) / 2) *
          (noiseOp ρ (fb b) x' - noiseOp ρ (fb (!b)) x') ^ 2 =
          2 * (1 - ρ ^ 2) * |(noiseOp ρ (fb b) x' - noiseOp ρ (fb (!b)) x') / 2| ^ 2 by
          rw [sq_abs]
          ring]
      gcongr
    refine ((hx_eq ▸ noiseOp_cons ρ f b x' ▸ two_point_one_sub_sq_le hp hq (by ring)).trans
      (Real.sqrt_le_sqrt (add_le_add hU_sq hV_sq))).trans
      ((sqrt_sq_add_sq_noiseOp_le hρ0 hρ1 U V x).trans_eq ?_)
    refine congrFun (congrArg (noiseOp ρ) (funext fun y => congrArg Real.sqrt ?_)) x
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by linarith), sq_abs,
      Fin.sum_univ_succ]
    ring

/-- **Pointwise quadratic noise-gradient inequality**: for every finite decidable coordinate type
`ι`, correlation `-1 ≤ ρ ≤ 1`, function `f : (ι → Bool) → ℝ`, and input `x`,
`1 - (T_ρ f x)² ≤ T_ρ (√((1 - f²)² + 2 (1 - ρ²) ∑ᵢ (Dᵢ f)²)) x`. -/
theorem one_sub_noiseOp_sq_le {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    1 - noiseOp ρ f x ^ 2 ≤
      noiseOp ρ (fun y => √((1 - f y ^ 2) ^ 2 +
        2 * (1 - ρ ^ 2) * ∑ i : ι, derivative i f y ^ 2)) x := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hx' : (fun j => x (e (e.symm j))) = x :=
    funext fun j => by simp only [Equiv.apply_symm_apply]
  have hfin := one_sub_noiseOp_sq_le_fin hρ0 hρ1
    (fun z => f fun j => z (e.symm j)) (fun k => x (e k))
  have hsum (z : Fin (Fintype.card ι) → Bool) :
      (∑ k : Fin (Fintype.card ι), derivative k (fun w => f fun j => w (e.symm j)) z ^ 2) =
        ∑ i : ι, derivative i f (fun j => z (e.symm j)) ^ 2 := by
    simp_rw [derivative_comp_arrowCongr e]
    exact e.sum_comp (fun i => derivative i f (fun j => z (e.symm j)) ^ 2)
  simp_rw [hsum] at hfin
  rwa [noiseOp_comp_arrowCongr e, noiseOp_comp_arrowCongr e ρ
    (fun y => √((1 - f y ^ 2) ^ 2 + 2 * (1 - ρ ^ 2) * ∑ i : ι, derivative i f y ^ 2)), hx'] at hfin

/-- **Noise-semigroup variance-decay inequality**: for `-1 ≤ ρ ≤ 1` and a Boolean function
`f : (ι → Bool) → Bool` read as signs `F = (-1)^f`,
`Var[F] - Var[T_ρ F] ≤ √(2 (1 - ρ²)) 𝔼[√(sens_f)]`. -/
theorem expect_sub_expect_sq_sub_noiseOp_le {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (ι → Bool) → Bool) :
    (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) -
        (𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
          𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2) ≤
      √(2 * (1 - ρ ^ 2)) * 𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by
  let F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hdiff : (𝔼 x, (F x - 𝔼 y, F y) ^ 2) -
      (𝔼 x, (noiseOp ρ F x - 𝔼 y, noiseOp ρ F y) ^ 2) = 𝔼 x, (1 - noiseOp ρ F x ^ 2) := by
    rw [expect_sub_expect_sq_signVal, Fintype.expect_sub_expect_sq, expect_noiseOp,
      expect_sub_distrib, Fintype.expect_const]
    ring
  rw [hdiff]
  refine ((expect_le_expect fun x _ => one_sub_noiseOp_sq_le hρ0 hρ1 F x).trans_eq
    (expect_noiseOp ρ _)).trans_eq ?_
  rw [mul_expect]
  exact expect_congr rfl fun y _ => by
    rw [show F y ^ 2 = 1 by rw [sq, signVal_mul_self], sub_self, zero_pow two_ne_zero, zero_add,
      show (∑ i : ι, derivative i F y ^ 2) = (#{i | f (Function.update y i (!y i)) ≠ f y} : ℝ) from
        sum_gradient_signVal_sq f y,
      Real.sqrt_mul (by nlinarith : 0 ≤ 2 * (1 - ρ ^ 2))]

/-- **Talagrand's undirected sensitivity inequality** [Talagrand1993]: for every Boolean function
`f : (ι → Bool) → Bool` read as signs `F = (-1)^f`,
`Var[F] ≤ √2 𝔼[√(sens_f)]`. -/
theorem expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity
    (f : (ι → Bool) → Bool) :
    𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 ≤
      √2 * 𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by
  simpa [noiseOp_zero] using
    expect_sub_expect_sq_sub_noiseOp_le (ρ := 0) (by norm_num) zero_le_one f

end QuadraticTensorization

/-! ### Coordinate-exposure martingale hypercontractivity -/

section MartingaleHypercontractivity

/-- Hypercontractive `L^1`–`L^2` interpolation for `‖T_ρ u‖₂²` when `0 < ρ < 1`. -/
private theorem lpNorm_two_noiseOp_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (u : (ι → Bool) → ℝ) :
    lpNorm 2 (noiseOp ρ u) ^ 2 ≤
      lpNorm 1 u ^ (2 * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) *
        (𝔼 x, u x ^ 2) ^ (2 * ρ ^ 2 / (1 + ρ ^ 2)) := by
  let r : ℝ := 1 + ρ ^ 2
  have hr1 : 1 < r := lt_add_of_pos_right 1 (sq_pos_of_pos hρ0)
  have hr2 : r < 2 := by nlinarith
  have hbon := lpNorm_two_noiseOp_le hr1.le hr2.le hρ0.le
    (by simp only [r, add_sub_cancel_left, Real.sqrt_sq hρ0.le, le_rfl]) u
  have hlog := Fintype.expect_rpow_le_rpow_mul_rpow (f := fun x => |u x|) (fun _ => abs_nonneg _)
    (θ := 2 - r) (p := 1) (q := 2) (by linarith) (by linarith) zero_le_one zero_le_two
  simp_rw [show (2 - r) * 1 + (1 - (2 - r)) * 2 = r by ring, show 1 - (2 - r) = r - 1 by ring,
    Real.rpow_one, Real.rpow_two, sq_abs] at hlog
  refine (pow_le_pow_left₀ (lpNorm_nonneg 2 _) hbon 2).trans ?_
  rw [lpNorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (expect_abs_rpow_nonneg r u),
    show r⁻¹ * ((2 : ℕ) : ℝ) = 2 / r by
      push_cast
      ring]
  refine (Real.rpow_le_rpow (expect_abs_rpow_nonneg r u) hlog (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (expect_nonneg fun _ _ => abs_nonneg _) _)
      (Real.rpow_nonneg (expect_nonneg fun _ _ => sq_nonneg _) _),
    ← Real.rpow_mul (expect_nonneg fun _ _ => abs_nonneg _),
    ← Real.rpow_mul (expect_nonneg fun _ _ => sq_nonneg _), lpNorm_one,
    show (2 - r) * (2 / r) = 2 * ((1 - ρ ^ 2) / (1 + ρ ^ 2)) by ring,
    show (r - 1) * (2 / r) = 2 * ρ ^ 2 / (1 + ρ ^ 2) by ring]

private theorem lpNorm_one_coordExpect_le {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    lpNorm 1 (coordExpect i f) ≤ lpNorm 1 f := by
  rw [lpNorm_one, lpNorm_one, ← expect_coordExpect i (fun x => |f x|)]
  refine expect_le_expect fun x _ => ?_
  rw [coordExpect, coordExpect, abs_div, abs_two]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two

/-- Fourier projection of `f` onto subsets supported on `{j : Fin n | k ≤ j.val}`. -/
private noncomputable def suffixProj {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  ∑ S : Finset (Fin n), (if ∀ j ∈ S, k ≤ j.val then fourierCoeff f S else 0) * chi ℝ S x

private theorem fourierCoeff_suffixProj {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (suffixProj k f) S = if ∀ j ∈ S, k ≤ j.val then fourierCoeff f S else 0 :=
  fourierCoeff_sum_mul_chi _ S

private theorem suffixProj_zero {n : ℕ} (f : (Fin n → Bool) → ℝ) : suffixProj 0 f = f := by
  funext x
  simp only [suffixProj, Nat.zero_le, implies_true, ↓reduceIte, sum_fourierCoeff_mul_chi]

private theorem suffixProj_self {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    suffixProj n f = fun _ => 𝔼 y, f y := funext fun _ => by
  rw [suffixProj, sum_eq_single ∅]
  · simp [fourierCoeff_empty]
  · intro S _ hS
    obtain ⟨j, hj⟩ := ne_empty_iff_nonempty.mp hS
    rw [ite_eq_right fun h => not_le_of_gt j.isLt (h j hj), zero_mul]
  · simp

private theorem coordExpect_suffixProj {n k : ℕ} (hk : k < n) (f : (Fin n → Bool) → ℝ) :
    coordExpect ⟨k, hk⟩ (suffixProj k f) = suffixProj (k + 1) f := by
  refine fourierCoeff_injective (funext fun S => ?_)
  rw [fourierCoeff_coordExpect, fourierCoeff_suffixProj, fourierCoeff_suffixProj]
  by_cases hmem : (⟨k, hk⟩ : Fin n) ∈ S
  · rw [ite_eq_left hmem, ite_eq_right fun h => Nat.not_succ_le_self k (h ⟨k, hk⟩ hmem)]
  · have hiff : (∀ j ∈ S, k ≤ j.val) ↔ (∀ j ∈ S, k + 1 ≤ j.val) :=
      ⟨fun h j hj => lt_of_le_of_ne (h j hj) fun heq =>
        hmem ((show j = ⟨k, hk⟩ from Fin.ext heq.symm) ▸ hj),
       fun h j hj => Nat.le_of_succ_le (h j hj)⟩
    rw [ite_eq_right hmem, if_congr hiff rfl rfl]

private theorem lpNorm_one_suffixProj_le {n : ℕ} :
    ∀ (k : ℕ), k ≤ n → ∀ (f : (Fin n → Bool) → ℝ), lpNorm 1 (suffixProj k f) ≤ lpNorm 1 f
  | 0, _, f => by rw [suffixProj_zero]
  | k + 1, hk, f => by
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    rw [← coordExpect_suffixProj hk_lt]
    exact (lpNorm_one_coordExpect_le ⟨k, hk_lt⟩ _).trans (lpNorm_one_suffixProj_le k hk_lt.le f)

private theorem noiseOp_suffixProj {n : ℕ} (ρ : ℝ) (k : ℕ) (f : (Fin n → Bool) → ℝ) :
    noiseOp ρ (suffixProj k f) = suffixProj k (noiseOp ρ f) := by
  refine fourierCoeff_injective (funext fun S => ?_)
  simp only [fourierCoeff_noiseOp, fourierCoeff_suffixProj]
  split_ifs <;> ring

private theorem suffixProj_diff_eq {n : ℕ} (j : Fin n) (f : (Fin n → Bool) → ℝ) :
    (fun x => suffixProj j.val f x - suffixProj (j.val + 1) f x) =
      suffixProj j.val (coordLaplacian j f) := by
  refine fourierCoeff_injective (funext fun S => ?_)
  rw [fourierCoeff_sub, fourierCoeff_suffixProj, fourierCoeff_suffixProj, fourierCoeff_suffixProj,
    fourierCoeff_coordLaplacian]
  have hiff : (∀ m ∈ S, j.val + 1 ≤ m.val) ↔ (∀ m ∈ S, j.val ≤ m.val) ∧ j ∉ S :=
    ⟨fun h => ⟨fun m hm => Nat.le_of_succ_le (h m hm),
        fun hj => Nat.not_succ_le_self j.val (h j hj)⟩,
     fun ⟨h1, hj⟩ m hm => Nat.succ_le_of_lt
        (lt_of_le_of_ne (h1 m hm) fun heq => hj (Fin.ext heq.symm ▸ hm))⟩
  simp only [hiff]
  split_ifs <;> grind

private theorem sum_expect_suffixProj_diff_sq {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    (∑ j : Fin n, 𝔼 x, (suffixProj j.val h x - suffixProj (j.val + 1) h x) ^ 2) =
      𝔼 x, (h x - 𝔼 y, h y) ^ 2 := by
  have hstep (k : ℕ) :
      𝔼 x, (suffixProj k h x - suffixProj (k + 1) h x) ^ 2 =
        (𝔼 x, suffixProj k h x ^ 2) - 𝔼 x, suffixProj (k + 1) h x ^ 2 := by
    simp only [expect_sq_eq_sum_fourierCoeff_sq, fourierCoeff_sub, fourierCoeff_suffixProj,
      ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    split_ifs with h1 h2 h2
    · ring
    · ring
    · exact absurd (fun m hm => Nat.le_of_succ_le (h2 m hm)) h1
    · ring
  simp_rw [hstep, Fin.sum_univ_eq_sum_range (fun k =>
    (𝔼 x, suffixProj k h x ^ 2) - 𝔼 x, suffixProj (k + 1) h x ^ 2), sum_range_sub',
    suffixProj_zero, suffixProj_self, Fintype.expect_const, Fintype.expect_sub_expect_sq]

/-- Coordinate-exposure martingale hypercontractivity on `Fin n` (`0 < ρ < 1`). -/
private theorem expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow_fin {n : ℕ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (f : (Fin n → Bool) → Bool) :
    𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
        𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2 ≤
      (∑ i : Fin n, influence i (fun z => signVal (f z)) ^ 2) ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2)) *
        (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) ^ (2 * ρ ^ 2 / (1 + ρ ^ 2)) := by
  let F : (Fin n → Bool) → ℝ := fun x => signVal (f x)
  let θ : ℝ := (1 - ρ ^ 2) / (1 + ρ ^ 2)
  have hθ0 : 0 < θ := div_pos (by nlinarith) (by positivity)
  have h1mθ : 1 - θ = 2 * ρ ^ 2 / (1 + ρ ^ 2) := by
    dsimp only [θ]
    field_simp
    ring
  let d : Fin n → (Fin n → Bool) → ℝ := fun j x =>
    suffixProj j.val F x - suffixProj (j.val + 1) F x
  have hvar_noise : 𝔼 x, (noiseOp ρ F x - 𝔼 y, noiseOp ρ F y) ^ 2 =
      ∑ j : Fin n, lpNorm 2 (noiseOp ρ (d j)) ^ 2 := by
    rw [← sum_expect_suffixProj_diff_sq (noiseOp ρ F)]
    exact sum_congr rfl fun j _ => by
      rw [lpNorm_two_sq]
      exact expect_congr rfl fun x _ => by simp only [d, noiseOp_sub, noiseOp_suffixProj]
  have hd_l1 (j : Fin n) : lpNorm 1 (d j) ≤ influence j F := by
    rw [show d j = suffixProj j.val (coordLaplacian j F) from suffixProj_diff_eq j F]
    refine (lpNorm_one_suffixProj_le j.val j.isLt.le _).trans_eq ?_
    rw [lpNorm_one, influence]
    exact expect_congr rfl fun x _ => by
      rw [coordLaplacian_eq_chi_mul_derivative, abs_mul, chi_singleton, abs_signVal, one_mul,
        ← sq_derivative_signVal f j x]
  rw [hvar_noise, ← h1mθ]
  refine (sum_le_sum (g := fun j => (influence j F ^ 2) ^ θ * (𝔼 x, d j x ^ 2) ^ (1 - θ))
    fun j _ => (lpNorm_two_noiseOp_sq_le hρ0 hρ1 (d j)).trans ?_).trans ?_
  · rw [← h1mθ]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (expect_nonneg fun _ _ => sq_nonneg _) _)
    rw [← Real.rpow_natCast (influence j F) 2, ← Real.rpow_mul (influence_nonneg j F),
      Nat.cast_ofNat]
    exact Real.rpow_le_rpow (lpNorm_nonneg 1 _) (hd_l1 j) (by positivity)
  · exact (Finset.sum_rpow_mul_rpow_le univ (fun _ _ => sq_nonneg _)
      (fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) hθ0
      (h1mθ.symm ▸ by positivity) (add_sub_cancel θ 1)).trans_eq
      (by rw [sum_expect_suffixProj_diff_sq F])

/-- Reindexing coordinates by an equivalence preserves variance. -/
private theorem expect_sub_expect_sq_comp_arrowCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (h : (β → Bool) → ℝ) :
    (𝔼 x : α → Bool, (h (fun j => x (e.symm j)) - 𝔼 y : α → Bool, h (fun j => y (e.symm j))) ^ 2) =
      𝔼 x : β → Bool, (h x - 𝔼 y : β → Bool, h y) ^ 2 := by
  rw [Fintype.expect_comp_arrowCongr e h]
  exact Fintype.expect_comp_arrowCongr e (fun y => (h y - 𝔼 z, h z) ^ 2)

/-- **Coordinate-exposure martingale hypercontractivity**: for every finite decidable coordinate
type `ι`, `-1 ≤ ρ ≤ 1`, and Boolean function `f : (ι → Bool) → Bool` with sign version `F = (-1)^f`,
`Var[T_ρ F] ≤ (∑ᵢ Infᵢ[F]²)^((1 - ρ²)/(1 + ρ²)) Var[F]^(2 ρ² / (1 + ρ²))`. -/
theorem expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (f : (ι → Bool) → Bool) :
    𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
        𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2 ≤
      (∑ i : ι, influence i (fun z => signVal (f z)) ^ 2) ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2)) *
        (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) ^ (2 * ρ ^ 2 / (1 + ρ ^ 2)) := by
  rcases eq_or_ne ρ 0 with rfl | hρne0
  · simp only [noiseOp_zero, sub_self, zero_pow two_ne_zero, Fintype.expect_const]
    exact mul_nonneg (Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _)
      (Real.rpow_nonneg (expect_nonneg fun _ _ => sq_nonneg _) _)
  rcases eq_or_lt_of_le (abs_le.mpr ⟨hρ0, hρ1⟩) with habs1 | habs_lt1
  · rw [← sq_abs ρ, habs1, one_pow, sub_self, zero_div, Real.rpow_zero, one_mul,
      show (2 : ℝ) * 1 / (1 + 1) = 1 by norm_num, Real.rpow_one]
    exact expect_sub_expect_sq_noiseOp_le (abs_le.mpr ⟨hρ0, hρ1⟩) _
  have hvar_abs :
      (𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
          𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2) =
        𝔼 x, (noiseOp |ρ| (fun z => signVal (f z)) x -
          𝔼 y, noiseOp |ρ| (fun z => signVal (f z)) y) ^ 2 := by
    rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
    exact sum_congr rfl fun S _ => by
      rw [fourierCoeff_noiseOp, fourierCoeff_noiseOp, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        mul_comm (#S) 2, pow_mul, pow_mul, sq_abs]
  rw [hvar_abs, ← sq_abs ρ]
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hfin := expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow_fin
    (abs_pos.mpr hρne0) habs_lt1 (fun z => f fun j => z (e.symm j))
  simp_rw [noiseOp_comp_arrowCongr e |ρ| (fun y => signVal (f y)),
    influence_comp_arrowCongr e _ (fun y => signVal (f y))] at hfin
  rwa [expect_sub_expect_sq_comp_arrowCongr e (noiseOp |ρ| fun y => signVal (f y)),
    expect_sub_expect_sq_comp_arrowCongr e (fun y => signVal (f y)),
    e.sum_comp (fun i => influence i (fun z => signVal (f z)) ^ 2)] at hfin

end MartingaleHypercontractivity

/-! ### Talagrand's small-variance bound and the Eldan–Gross sensitivity–influence inequality -/

section EldanGross

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a `±1`-valued function `F = (-1)^f`, `‖F - 𝔼 F‖₁ = Var[F]`. -/
private theorem lpNorm_one_sub_expect_signVal (f : (ι → Bool) → Bool) :
    lpNorm 1 (fun x => signVal (f x) - 𝔼 y, signVal (f y)) =
      𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 := by
  let μ : ℝ := 𝔼 y, signVal (f y)
  have hμ : |μ| ≤ 1 := (Finset.abs_expect_le univ _).trans <|
    (expect_le_expect fun y _ => (abs_signVal (f y)).le).trans_eq (Fintype.expect_const _)
  have hpt (x : ι → Bool) : |signVal (f x) - μ| = 1 - μ * signVal (f x) := by
    cases f x
    · rw [signVal_false, mul_one, abs_of_nonneg (by linarith [(abs_le.mp hμ).2])]
    · rw [signVal_true, mul_neg_one, sub_neg_eq_add, abs_of_nonpos (by linarith [(abs_le.mp hμ).1])]
      ring
  rw [lpNorm_one, expect_sub_expect_sq_signVal, expect_congr rfl fun x _ => hpt x,
    expect_sub_distrib, Fintype.expect_const, ← mul_expect]
  ring

/-- Hypercontractive variance contraction `Var[T_ρ F] ≤ Var[F]^(1 + (1 - ρ²)/(1 + ρ²))`. -/
private theorem expect_sub_expect_sq_noiseOp_le_rpow {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (f : (ι → Bool) → Bool) :
    𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
        𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2 ≤
      (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) ^ (1 + (1 - ρ ^ 2) / (1 + ρ ^ 2)) := by
  let u : (ι → Bool) → ℝ := fun x => signVal (f x) - 𝔼 y, signVal (f y)
  have hvar_eq : 𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
      𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2 = lpNorm 2 (noiseOp ρ u) ^ 2 := by
    rw [lpNorm_two_sq, expect_noiseOp]
    exact expect_congr rfl fun x _ => by simp only [u, noiseOp_sub, noiseOp_const]
  rw [hvar_eq]
  refine (lpNorm_two_noiseOp_sq_le hρ0 hρ1 u).trans_eq ?_
  have hexp : 2 * ((1 - ρ ^ 2) / (1 + ρ ^ 2)) + 2 * ρ ^ 2 / (1 + ρ ^ 2) =
      1 + (1 - ρ ^ 2) / (1 + ρ ^ 2) := by
    field_simp
    ring
  have hpos : 0 < 1 + (1 - ρ ^ 2) / (1 + ρ ^ 2) := by
    have : 0 < 1 - ρ ^ 2 := by nlinarith
    positivity
  rw [lpNorm_one_sub_expect_signVal f,
    ← Real.rpow_add' (expect_nonneg fun _ _ => sq_nonneg _) (hexp ▸ hpos.ne'), hexp]

private theorem exp_neg_half_le_two_thirds : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hinv : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]

/-- Shared noise-selection step: if `Var[T_ρ F] ≤ Var[F] * r^((1 - ρ²)/(1 + ρ²))` with
`log r ≤ -L ≤ -2`, choosing `ρ = √(1 - 1 / L)` yields `(1 / 3) Var[F] ≤ √(2 / L) 𝔼[√(sens_f)]`. -/
private theorem one_third_variance_le_sqrt_two_div_mul_sensitivity
    (f : (ι → Bool) → Bool) {L r : ℝ} (hL : 2 ≤ L) (hr0 : 0 < r) (hr : Real.log r ≤ -L)
    (hvar : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 →
      (𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
          𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2) ≤
        (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) *
          r ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2))) :
    (1 / 3 : ℝ) * (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) ≤
      √(2 / L) * 𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by
  let ρ : ℝ := √(1 - 1 / L)
  have h1L0 : 0 < 1 / L := div_pos zero_lt_one (by linarith)
  have h1L : 1 / L ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hL
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ2 : ρ ^ 2 = 1 - 1 / L := Real.sq_sqrt (by linarith)
  have hρ1 : ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hrθ_le : r ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2)) ≤ 2 / 3 := by
    have hθL : 1 / 2 ≤ (1 - ρ ^ 2) / (1 + ρ ^ 2) * L := by
      rw [hρ2, sub_sub_cancel, div_mul_eq_mul_div, one_div_mul_cancel (by linarith)]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hθ0 : 0 ≤ (1 - ρ ^ 2) / (1 + ρ ^ 2) := div_nonneg (by nlinarith) (by positivity)
    rw [Real.rpow_def_of_pos hr0]
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans exp_neg_half_le_two_thirds
  have hvar_t := (hvar hρ0 hρ1).trans
    (mul_le_mul_of_nonneg_left hrθ_le (expect_nonneg fun _ _ => sq_nonneg _))
  have hdecay := expect_sub_expect_sq_sub_noiseOp_le (by linarith) hρ1.le f
  rw [show 2 * (1 - ρ ^ 2) = 2 / L by
    rw [hρ2]
    ring] at hdecay
  linarith

/-- **Talagrand's small-variance sensitivity inequality** [Talagrand1993]: for every finite
decidable coordinate type `ι` and every nonconstant Boolean function `f : (ι → Bool) → Bool`
with sign version `F = (-1)^f`,
`(1 / (3 √3)) Var[F] √(log (e / Var[F])) ≤ 𝔼[√(sens_f)]`. -/
theorem talagrand_small_variance_sensitivity (f : (ι → Bool) → Bool)
    (hV : 0 < 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) :
    (1 / (3 * √3)) * (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) *
        √(Real.log (Real.exp 1 / 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2)) ≤
      𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by
  set V : ℝ := 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2
  set S : ℝ := 𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ)
  have hS_nn : 0 ≤ S := expect_nonneg fun _ _ => Real.sqrt_nonneg _
  rcases lt_or_ge (Real.exp (-2)) V with hlarge | hsmall
  · have hlog_lt : Real.log (Real.exp 1 / V) < 3 := by
      rw [Real.log_div (Real.exp_pos 1).ne' hV.ne', Real.log_exp]
      linarith [Real.log_lt_log (Real.exp_pos _) hlarge, Real.log_exp (-2)]
    calc (1 / (3 * √3)) * V * √(Real.log (Real.exp 1 / V))
        ≤ (1 / (3 * √3)) * (√2 * S) * √3 := by
          have := expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity f
          gcongr
      _ ≤ S := by
          have hconst : (1 / (3 * √3)) * √2 * √3 ≤ 1 := by
            rw [show (1 / (3 * √3)) * √2 * √3 = √2 / 3 by field_simp]
            linarith [(Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ : √2 ≤ 3)]
          nlinarith
  · set L : ℝ := -Real.log V
    have hL_ge2 : 2 ≤ L := by linarith [Real.log_le_log hV hsmall, Real.log_exp (-2)]
    have hL_pos : 0 < L := by linarith
    have hthird : (1 / 3 : ℝ) * V ≤ √(2 / L) * S :=
      one_third_variance_le_sqrt_two_div_mul_sensitivity f hL_ge2 hV (by linarith)
        fun {ρ} hρ0 hρ1 => by
          have h := expect_sub_expect_sq_noiseOp_le_rpow hρ0 hρ1 f
          rwa [Real.rpow_add hV, Real.rpow_one] at h
    have hlog_le : Real.log (Real.exp 1 / V) ≤ (3 / 2) * L := by
      rw [Real.log_div (Real.exp_pos 1).ne' hV.ne', Real.log_exp]
      linarith
    calc (1 / (3 * √3)) * V * √(Real.log (Real.exp 1 / V))
        ≤ (1 / √3) * ((1 / 3) * V) * √((3 / 2) * L) := by
          rw [show (1 / (3 * √3)) * V = (1 / √3) * ((1 / 3) * V) by ring]
          gcongr
      _ ≤ (1 / √3) * (√(2 / L) * S) * √((3 / 2) * L) := by gcongr
      _ = S := by nlinarith [show (1 / √3) * √(2 / L) * √((3 / 2) * L) = 1 by real_log]

/-- A nonconstant Boolean function has positive sum of squared influences. -/
private theorem sum_influence_sq_pos_of_variance_pos (f : (ι → Bool) → Bool)
    (hV : 0 < 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) :
    0 < ∑ i : ι, influence i (fun z => signVal (f z)) ^ 2 := by
  have htot := hV.trans_le (expect_sub_expect_sq_le_totalInfluence (fun z => signVal (f z)))
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero htot.ne'
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, hi, sq_pos_of_ne_zero hne⟩

private theorem log_two_add_exp_div_le_eight {W : ℝ} (hW : Real.exp (-6) ≤ W) :
    Real.log (2 + Real.exp 1 / W) ≤ 8 := by
  have hW_pos : 0 < W := (Real.exp_pos (-6)).trans_le hW
  have hdiv_le : Real.exp 1 / W ≤ Real.exp 7 := by real_log [hW]
  have he8 : Real.exp 8 = Real.exp 7 * Real.exp 1 := by real_log
  simpa only [Real.log_exp] using Real.log_le_log (by positivity)
    (by nlinarith [Real.add_one_le_exp (7 : ℝ), Real.exp_one_gt_d9] :
      2 + Real.exp 1 / W ≤ Real.exp 8)

private theorem log_two_add_exp_div_le_four_thirds {W : ℝ} (hW0 : 0 < W)
    (hW : W < Real.exp (-6)) :
    Real.log (2 + Real.exp 1 / W) ≤ (4 / 3) * (-Real.log W) := by
  have hlogW : Real.log W < -6 := by linarith [Real.log_lt_log hW0 hW, Real.log_exp (-6)]
  have hW_lt1 : W < 1 := hW.trans_le (Real.exp_le_one_iff.mpr (by norm_num))
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by real_log
  have harg_le : 2 + Real.exp 1 / W ≤ Real.exp 2 / W := by
    rw [le_div_iff₀ hW0, add_mul, div_mul_cancel₀ _ hW0.ne']
    nlinarith [Real.exp_one_gt_d9]
  have hle := Real.log_le_log (by positivity) harg_le
  rw [Real.log_div (Real.exp_pos 2).ne' hW0.ne', Real.log_exp] at hle
  linarith

/-- **The Eldan–Gross sensitivity–influence inequality** [EldanGross2022]: for every finite
decidable coordinate type `ι` and every nonconstant Boolean function `f : (ι → Bool) → Bool` with
sign version `F = (-1)^f`,
`(1 / 16) Var[F] √(log (2 + e / ∑ᵢ Infᵢ[F]²)) ≤ 𝔼[√(sens_f)]`. -/
theorem eldan_gross_sensitivity (f : (ι → Bool) → Bool)
    (hV : 0 < 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) :
    (1 / 16 : ℝ) * (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) *
        √(Real.log (2 + Real.exp 1 / ∑ i : ι, influence i (fun z => signVal (f z)) ^ 2)) ≤
      𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by
  set V : ℝ := 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2
  set W : ℝ := ∑ i : ι, influence i (fun z => signVal (f z)) ^ 2
  set S : ℝ := 𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ)
  have hW_pos : 0 < W := sum_influence_sq_pos_of_variance_pos f hV
  have hS_nn : 0 ≤ S := expect_nonneg fun _ _ => Real.sqrt_nonneg _
  rcases le_or_gt (Real.exp (-6)) W with hW_large | hW_small
  · calc (1 / 16 : ℝ) * V * √(Real.log (2 + Real.exp 1 / W))
        ≤ (1 / 16 : ℝ) * (√2 * S) * √8 := by
          have := expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity f
          have := log_two_add_exp_div_le_eight hW_large
          gcongr
      _ ≤ S := by nlinarith [show (1 / 16 : ℝ) * √2 * √8 ≤ 1 by real_log]
  · have hlogW : Real.log W < -6 := by linarith [Real.log_lt_log hW_pos hW_small, Real.log_exp (-6)]
    have hlog_bound := log_two_add_exp_div_le_four_thirds hW_pos hW_small
    rcases le_or_gt V √W with hV_small | hV_big
    · have hlog_V : Real.log (2 + Real.exp 1 / W) ≤ 3 * Real.log (Real.exp 1 / V) := by
        rw [Real.log_div (Real.exp_pos 1).ne' hV.ne', Real.log_exp]
        linarith [Real.log_le_log hV hV_small, Real.log_sqrt hW_pos.le]
      calc (1 / 16 : ℝ) * V * √(Real.log (2 + Real.exp 1 / W))
          ≤ (1 / 16 : ℝ) * V * √(3 * Real.log (Real.exp 1 / V)) := by gcongr
        _ ≤ (1 / (3 * √3)) * V * √(Real.log (Real.exp 1 / V)) := by
            rw [Real.sqrt_mul (by norm_num)]
            have hconst : (1 / 16 : ℝ) * √3 ≤ 1 / (3 * √3) := by
              rw [le_div_iff₀ (by positivity)]
              nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
            nlinarith [mul_nonneg hV.le (Real.sqrt_nonneg (Real.log (Real.exp 1 / V)))]
        _ ≤ S := talagrand_small_variance_sensitivity f hV
    · set L : ℝ := Real.log (V / W)
      have hL_eq : L = Real.log V - Real.log W := Real.log_div hV.ne' hW_pos.ne'
      have hL_gt : (1 / 2) * (-Real.log W) < L := by
        linarith [Real.log_lt_log (Real.sqrt_pos.mpr hW_pos) hV_big, Real.log_sqrt hW_pos.le]
      have hL_pos : 0 < L := by linarith
      have hthird : (1 / 3 : ℝ) * V ≤ √(2 / L) * S :=
        one_third_variance_le_sqrt_two_div_mul_sensitivity f (by linarith) (div_pos hW_pos hV)
          (by
            rw [Real.log_div hW_pos.ne' hV.ne']
            linarith)
          fun {ρ} hρ0 hρ1 => (expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow
            (by linarith) hρ1.le f).trans_eq (by
              have hρ_den : (0 : ℝ) < 1 + ρ ^ 2 := by positivity
              real_log)
      have hconst : (3 / 16 : ℝ) * √(2 / L) * √(3 * L) ≤ 1 := by
        rw [mul_assoc, show √(2 / L) * √(3 * L) = √6 by real_log]
        linarith [(Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ : √6 ≤ 16 / 3)]
      calc (1 / 16 : ℝ) * V * √(Real.log (2 + Real.exp 1 / W))
          ≤ (3 / 16 : ℝ) * ((1 / 3 : ℝ) * V) * √(3 * L) := by
            rw [show (1 / 16 : ℝ) * V = (3 / 16 : ℝ) * ((1 / 3 : ℝ) * V) by ring]
            gcongr
            linarith
        _ ≤ (3 / 16 : ℝ) * (√(2 / L) * S) * √(3 * L) := by gcongr
        _ ≤ S := by nlinarith

end EldanGross

end Cslib.BitString
