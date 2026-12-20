/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Eventual inequalities from big-O and little-o bounds

Small zero-meta combinators for translating between `Asymptotics.IsBigO` / `Asymptotics.IsLittleO`,
eventual real inequalities along a filter, and finite-prefix absorption on `ℕ → ℝ` without
repeating `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Nat.abs_cast`, `le_abs_self`, and
ceiling-threshold arithmetic across asymptotic proofs. For natural-valued functions over an
arbitrary filter, the floor-quotient bound handles both scaling and casting.

## Main results

* `Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul`: `f =o[atTop] (n : ℝ)` yields
  `∀ᶠ n, f n ≤ ε * n`.
* `Cslib.ForMathlib.Asymptotics.IsBigO.of_eventually_le_mul`,
  `Cslib.ForMathlib.Asymptotics.IsBigO.of_eventually_le`: construct `f =O[l] g` from an eventual
  nonnegative bound `f x ≤ C * g x` or `f x ≤ g x`.
* `Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul_of_nonneg`,
  `Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_mul_le_of_nonneg`: extract
  `∀ᶠ x, f x ≤ ε * g x` and `∀ᶠ x, C * f x ≤ ε * g x` from `f =o[l] g` when `g` is eventually
  nonnegative.
* `Cslib.ForMathlib.Asymptotics.IsLittleO.of_forall_eventually_le`,
  `Cslib.ForMathlib.Asymptotics.isLittleO_natCast_of_forall_exists_add_mul`: construct `=o` from
  eventual `ε`-multiple or affine bounds on an eventually nonnegative function.
* `Asymptotics.IsLittleO.eventually_nat_mul_le_div`: a fixed positive divisor preserves
  eventual natural-number domination.
* `Asymptotics.IsLittleO.logb`: changing from `Real.log` to `Real.logb b` preserves `=o`.
* `Asymptotics.IsLittleO.of_eventually_le`: a nonnegative sequence eventually dominated by a `=o`
  sequence is `=o`.
* `Cslib.ForMathlib.Asymptotics.IsLittleO.comp_nat_linear`: linear rescaling `n ↦ c * n + d`
  preserves `o(n)`.
* `Asymptotics.eventually_const_le_mul`,
  `Cslib.ForMathlib.Asymptotics.eventually_const_lt_mul`: every real constant `c` eventually
  satisfies `c ≤ δ * n` and `c < δ * n`.
* `Cslib.ForMathlib.Asymptotics.exists_nat_mul_le_of_eventually`: upgrade an eventual bound
  `f n ≤ C * g n` to a global bound `f n ≤ K * g n` when `0 < g n` everywhere.
* `Asymptotics.isLittleO_sqrt_natCast`: `√n = o(n)` as `n → ∞`.
-/

public section

open Filter Asymptotics

namespace Cslib.ForMathlib.Asymptotics

/-- An eventually nonnegative real function eventually bounded by `C * g` is `=O` of `g`. -/
theorem IsBigO.of_eventually_le_mul {α : Type*} {l : Filter α} {f g : α → ℝ} (C : ℝ)
    (hf : ∀ᶠ x in l, 0 ≤ f x) (hle : ∀ᶠ x in l, f x ≤ C * g x) : f =O[l] g := by
  refine IsBigO.of_bound |C| ?_
  filter_upwards [hf, hle] with x hfx hle
  rw [Real.norm_of_nonneg hfx, Real.norm_eq_abs, ← abs_mul]
  exact hle.trans (le_abs_self _)

/-- An eventually nonnegative real function eventually bounded above by `g` is `=O` of `g`. -/
theorem IsBigO.of_eventually_le {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : ∀ᶠ x in l, 0 ≤ f x) (hfg : ∀ᶠ x in l, f x ≤ g x) : f =O[l] g :=
  IsBigO.of_eventually_le_mul 1 hf (by simpa only [one_mul] using hfg)

/-- If `f =o[l] g`, `g` is eventually nonnegative, and `0 < ε`, then eventually
`f x ≤ ε * g x`. -/
theorem IsLittleO.eventually_le_mul_of_nonneg {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : f =o[l] g) (hg : ∀ᶠ x in l, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, f x ≤ ε * g x := by
  filter_upwards [hf.bound hε, hg] with x hx hgx
  rw [Real.norm_of_nonneg hgx] at hx
  exact (Real.le_norm_self _).trans hx

/-- If `f =o[l] g`, `g` is eventually nonnegative, and `0 < ε`, then for any real constant `C`,
eventually `C * f x ≤ ε * g x`. -/
theorem IsLittleO.eventually_mul_le_of_nonneg {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : f =o[l] g) (hg : ∀ᶠ x in l, 0 ≤ g x) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, C * f x ≤ ε * g x :=
  IsLittleO.eventually_le_mul_of_nonneg (hf.const_mul_left C) hg hε

/-- An eventually nonnegative real function `f` that eventually satisfies `f x ≤ ε * g x` for
every `ε > 0` is `o(g)`. -/
theorem IsLittleO.of_forall_eventually_le {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : ∀ᶠ x in l, 0 ≤ f x) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, f x ≤ ε * g x) :
    f =o[l] g := by
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [hf, h ε hε] with x hfx hle
  rw [Real.norm_of_nonneg hfx]
  exact hle.trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hε.le)

end Cslib.ForMathlib.Asymptotics

namespace Asymptotics

/-- A fixed positive divisor preserves eventual domination by a little-o upper clock. -/
theorem IsLittleO.eventually_nat_mul_le_div {α : Type*} {l : Filter α} {small clock : α → ℕ}
    (h : (fun n => (small n : ℝ)) =o[l] (fun n => (clock n : ℝ)))
    (factor divisor : ℕ) (hdivisor : 0 < divisor) :
    ∀ᶠ n in l, factor * small n ≤ clock n / divisor := by
  filter_upwards [Asymptotics.isLittleO_iff_nat_mul_le.mp h (factor * divisor)] with n hn
  rw [Nat.le_div_iff_mul_le hdivisor]
  simpa only [Real.norm_natCast, ← Nat.cast_mul, Nat.cast_le, Nat.mul_right_comm] using hn

/-- Changing from the natural logarithm to base `b` preserves `=o`. -/
theorem IsLittleO.logb {α : Type*} {l : Filter α} {f g : α → ℝ}
    (h : (fun x => Real.log (f x)) =o[l] g) (b : ℝ) :
    (fun x => Real.logb b (f x)) =o[l] g :=
  (h.const_mul_left (Real.log b)⁻¹).congr_left fun _ => by rw [Real.logb, div_eq_inv_mul]

/-- A nonnegative real sequence eventually bounded above by a `=o` sequence is `=o`. -/
theorem IsLittleO.of_eventually_le {α : Type*} {l : Filter α} {f g h : α → ℝ}
    (hgh : g =o[l] h) (hf0 : ∀ᶠ x in l, 0 ≤ f x) (hfg : ∀ᶠ x in l, f x ≤ g x) :
    f =o[l] h :=
  (Cslib.ForMathlib.Asymptotics.IsBigO.of_eventually_le hf0 hfg).trans_isLittleO hgh

/-- Every real constant `c` eventually satisfies `c ≤ δ * n` for any `δ > 0`. -/
theorem eventually_const_le_mul (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, c ≤ δ * n :=
  Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul_of_nonneg
    ((isLittleO_const_id_atTop c).natCast_atTop)
    (Eventually.of_forall fun _ => Nat.cast_nonneg _) hδ

/-- `√n = o(n)` as `n → ∞`. -/
theorem isLittleO_sqrt_natCast :
    (fun n : ℕ => √(n : ℝ)) =o[atTop] fun n => (n : ℝ) :=
  Cslib.ForMathlib.Asymptotics.IsLittleO.of_forall_eventually_le
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) fun ε hε => by
      filter_upwards [eventually_const_le_mul 1 (sq_pos_of_pos hε)] with n hn
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, sq (n : ℝ), ← mul_assoc]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- The integer square root of a sequence eventually bounded by its index is sublinear. -/
theorem isLittleO_nat_sqrt_of_eventually_le {f : ℕ → ℕ} (hf : ∀ᶠ n in atTop, f n ≤ n) :
    (fun n ↦ (Nat.sqrt (f n) : ℝ)) =o[atTop] fun n ↦ (n : ℝ) :=
  isLittleO_sqrt_natCast.of_eventually_le (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) <|
    hf.mono fun _ hn ↦ Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (by exact_mod_cast hn))

end Asymptotics

namespace Cslib.ForMathlib.Asymptotics

/-- If `f =o[atTop] (fun n : ℕ => (n : ℝ))` and `0 < ε`, then eventually `f n ≤ ε * n`. -/
theorem IsLittleO.eventually_le_mul {f : ℕ → ℝ} (hf : f =o[atTop] fun n => (n : ℝ)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, f n ≤ ε * n :=
  IsLittleO.eventually_le_mul_of_nonneg hf (Eventually.of_forall fun _ => Nat.cast_nonneg _) hε

/-- Every real constant `c` eventually satisfies `c < δ * n` for any `δ > 0`. -/
theorem eventually_const_lt_mul (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, c < δ * n :=
  (eventually_const_le_mul (c + 1) hδ).mono fun _ h => by linarith

/-- An eventually nonnegative sequence bounded for every `ε > 0` by an affine bound `L + ε * n`
is `o(n)`. -/
theorem isLittleO_natCast_of_forall_exists_add_mul {s : ℕ → ℝ}
    (hnn : ∀ᶠ n in atTop, 0 ≤ s n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ᶠ n : ℕ in atTop, s n ≤ L + ε * n) :
    s =o[atTop] fun n : ℕ => (n : ℝ) :=
  IsLittleO.of_forall_eventually_le hnn fun ε hε => by
    obtain ⟨L, hL⟩ := h (ε / 2) (half_pos hε)
    filter_upwards [hL, eventually_const_le_mul L (half_pos hε)] with n hLn hLε
    linarith

/-- Linear rescaling `n ↦ c * n + d` preserves `o(n)` on `ℕ → ℝ`. -/
theorem IsLittleO.comp_nat_linear {s : ℕ → ℝ}
    (hs : s =o[atTop] fun n : ℕ => (n : ℝ)) (c d : ℕ) :
    (fun n : ℕ => s (c * n + d)) =o[atTop] fun n : ℕ => (n : ℝ) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [zero_mul, zero_add]
    exact (isLittleO_const_id_atTop (s d)).natCast_atTop
  · refine (hs.comp_tendsto (tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_left n hc).trans
      (Nat.le_add_right _ d)) tendsto_id)).trans_isBigO <|
      IsBigO.of_eventually_le_mul ((c + d : ℕ) : ℝ)
        (Eventually.of_forall fun _ => Nat.cast_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_apply]
    exact_mod_cast (by nlinarith : c * n + d ≤ (c + d) * n)

/-- Finite-prefix absorption: if `0 < g n` for every `n : ℕ` and eventually `f n ≤ C * g n`,
then some natural constant `K` satisfies `f n ≤ K * g n` for every `n : ℕ`. -/
theorem exists_nat_mul_le_of_eventually {f g : ℕ → ℝ} {C : ℝ}
    (hg : ∀ n, 0 < g n) (h : ∀ᶠ n in atTop, f n ≤ C * g n) :
    ∃ K : ℕ, ∀ n, f n ≤ (K : ℝ) * g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨max ⌈C⌉₊ ((Finset.range N).sup fun k => ⌈f k / g k⌉₊), fun n => ?_⟩
  by_cases hn : n < N
  · exact (div_le_iff₀ (hg n)).mp <| (Nat.le_ceil _).trans <| Nat.cast_le.mpr <|
      (Finset.le_sup (f := fun k => ⌈f k / g k⌉₊) (Finset.mem_range.mpr hn)).trans
        (le_max_right _ _)
  · exact (hN n (not_lt.mp hn)).trans <|
      mul_le_mul_of_nonneg_right ((Nat.le_ceil C).trans (Nat.cast_le.mpr (le_max_left _ _)))
        (hg n).le

end Cslib.ForMathlib.Asymptotics
