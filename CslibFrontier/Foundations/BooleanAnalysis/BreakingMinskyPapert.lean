/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness
public import CslibFrontier.Computability.Circuit.Boolean.Sipser.DepthHierarchy
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.BooleanAnalysis.ThresholdDegree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound
import CslibFrontier.Foundations.BooleanAnalysis.Tribes
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Breaking the Minsky–Papert barrier for constant-depth circuits

This module formalizes Alexander Sherstov's breakthrough breaking the Minsky–Papert
`Ω(n ^ (1 / 3))` threshold-degree barrier for constant-depth circuits [Sherstov2018Breaking],
combining Sherstov's dual-pair hardness amplification from one-sided approximate degree with the
`Ω((n / log n) ^ (2 / 3))` one-sided approximate degree lower bound for element distinctness
(`elementDistinctness`) [AaronsonShi2004], [Kutin2005], [BunThaler2015].

## Overview

1. **One-sided approximate degree, strong LP duality, and Sherstov's dual pairs**:
   * A real polynomial `p ∈ lowDegree ℝ (Fin n) d` is a one-sided `ε`-approximator of `f`
     (`IsOneSidedApprox d ε f p`) if `1 ≤ p x` whenever `f x = true` and `|p x| ≤ ε` whenever
     `f x = false`.
   * Strong LP duality (`not_hasOneSidedApprox_iff_exists_isOneSidedDual`) via Farkas' lemma
     (`Matrix.not_exists_mulVec_le_iff`) characterizes `¬ HasOneSidedApprox d ε f` for every
     `0 ≤ ε` by a one-sided dual `ψ` orthogonal to degree `≤ d`, normalized to `∑ |ψ| = 1`,
     nonnegative on `f⁻¹(true)`, with `ε * ∑_{f = false} |ψ| < ∑_{f = true} ψ`.
   * A Sherstov `(d₀, d₁)`-dual pair (`IsDualPair d₀ d₁ f ψ₀ ψ₁`) consists of `ψ₀ ⊥ deg < d₀` and
     `ψ₁ ⊥ deg < d₁` with `0 ≤ ψ₁ x`, `|ψ₀ x| ≤ ψ₁ x` on `f⁻¹(true)` and `ψ₀ x = max (ψ₁ x) 0` on
     `f⁻¹(false)`. Every one-sided `ε`-dual (`1 / 3 ≤ ε`) gives a `(1, d + 1)`-dual pair
     (`exists_isDualPair_of_isOneSidedDual`).
   * **Log-free hardness amplification (`exists_hasSignDual_norComp`,
     `not_isPTF_orComp_of_not_hasOneSidedApprox`)**: given `IsDualPair d₀ d₁ f ψ₀ ψ₁`, the explicit
     three-term tensor witness `(μ₁^⊗m - μ₀^⊗m) - ψ₀^⊗m` is a `Cslib.BooleanAnalysis.HasSignDual`
     certificate for `norComp m f` of pure high degree `≥ min (m * d₀) d₁`. In particular, if
     `¬ HasOneSidedApprox d (1 / 3) f`, then `¬ IsPTF (min m (d + 1) - 1) (orComp m f)`.
2. **One-sided approximate degree of `elementDistinctness`**:
   * Because all injective inputs `Fin K ↪ Fin N` lie in a single `S_K × S_N`-orbit, orbit-averaging
     converts any one-sided `ε`-approximator (`ε ≤ 7 / 17`) of `elementDistinctness (8 * t) b`
     (`8 * t ^ 2 ≤ 2 ^ b`) into a bounded `[0, 1]`-valued block-degree-`d` polynomial equal to `1`
     on injective inputs and `≤ 7 / 12` on non-injective inputs.
   * Birthday-paradox subset averaging over `K`-element subsets of `Fin N` (`K = 8 t`, `N = 8 t²`)
     produces a `[0, 1]`-valued degree-`d` indicator polynomial distinguishing `1`-to-`1` from
     `2`-to-`1` functions on `Fin N`, where `Cslib.Quantum.collision_isIndPoly_lower_bound`
     (`CollisionLowerBound.lean`) forces `t ^ 2 ≤ 1200 * d ^ 3`
     (`le_mul_cube_of_hasOneSidedApprox_elementDistinctness`).
3. **Depth-3 `AC⁰` threshold-degree lower bound beating Minsky–Papert**:
   * Setting `m = r ^ 2 + 1`, `K = 320 * r ^ 3`, `b = Nat.clog 2 (12800 * r ^ 6)` yields an
     explicit depth-3 `OR ∘ AND ∘ OR` function `bmpFunc r` on `Θ(r ^ 5 * log r)` bits with
     `¬ IsPTF (r ^ 2) (bmpFunc r)` (`not_isPTF_bmpFunc`), packaged as `bmpLang ∈ AC0Depth 3`
     (`bmpLang_mem_AC0Depth_three`, `bmpLang_mem_AC0GateDepth_four`).
   * For every exponent `α < 2 / 5` (in particular `α = 1 / 3`, strictly breaking Minsky–Papert's
     `Ω(n ^ (1 / 3))` barrier [MinskyPapert1969]), no `O(n ^ α)`-degree PTF family computes
     `bmpLang` (`not_forall_isPTF_bmpLang_of_lt_two_fifths`, `not_forall_isPTF_bmpLang_one_third`).
4. **Pattern-matrix discrepancy, `PP^{cc}`, and randomized communication lifting**:
   * Lifting `bmpFunc r` gives discrepancy `≤ 2 ^ (-(r ^ 2 + 1))` =
     `2 ^ (-Ω((N / log N) ^ (2 / 5)))`, exponential `PP^{cc}` lower bounds, and
     `Ω((N / log N) ^ (2 / 5))` bounded-error public- and private-coin randomized communication
     lower bounds (`exists_discrepancy_le_bmpPattern`, `two_mul_pow_le_of_solves_bmpPattern`,
     `publicCoin_ecomplexity_bmpPattern_ge`, `privateCoin_ecomplexity_bmpPattern_ge`).

## Main definitions

* `Cslib.BitString.IsOneSidedApprox`, `Cslib.BitString.HasOneSidedApprox`: one-sided
  `ε`-approximating low-degree real polynomials for a Boolean function.
* `Cslib.BitString.IsOneSidedDual`, `Cslib.BitString.IsDualPair`: dual witnesses for one-sided
  approximate degree and Sherstov `(d₀, d₁)`-dual pairs (exact threshold duals reuse
  `Cslib.BooleanAnalysis.HasSignDual`).
* `Cslib.BitString.orComp`, `Cslib.BitString.norComp`: block `OR` and `NOR` compositions.
* `Cslib.BitString.bmpBlocks`, `Cslib.BitString.bmpBitWidth`, `Cslib.BitString.bmpOuterFanIn`,
  `Cslib.BitString.bmpInputLen`, `Cslib.BitString.bmpFunc`, `Cslib.BitString.bmpLang`: explicit
  polynomial-size depth-3 `OR ∘ ED` variant (not read-once; achieving `Ω((n / log n) ^ (2 / 5))`,
  see `## Scope`) and its language.

## Main results

* `Cslib.BitString.not_hasOneSidedApprox_iff_exists_isOneSidedDual`: strong LP duality for
  one-sided approximate degree (`0 ≤ ε`).
* `Cslib.BitString.exists_isDualPair_of_isOneSidedDual`,
  `Cslib.BitString.exists_hasSignDual_norComp`,
  `Cslib.BitString.not_isPTF_orComp_of_not_hasOneSidedApprox`: Sherstov's log-free hardness
  amplification from one-sided approximate degree to exact threshold degree.
* `Cslib.BitString.le_mul_cube_of_hasOneSidedApprox_elementDistinctness`: `Ω((n / log n) ^ (2 / 3))`
  one-sided approximate degree lower bound for `Cslib.Circuits.Boolean.elementDistinctness`.
* `Cslib.BitString.exists_depth_three_circuit_bmpFunc`,
  `Cslib.BitString.bmpLang_mem_AC0Depth_three`, `Cslib.BitString.bmpLang_mem_AC0GateDepth_four`:
  depth-3 `OR ∘ AND ∘ OR` polynomial-size `AC⁰` membership.
* `Cslib.BitString.not_isPTF_bmpFunc`, `Cslib.BitString.not_forall_isPTF_bmpLang_of_lt_two_fifths`,
  `Cslib.BitString.not_forall_isPTF_bmpLang_one_third`: `Ω((n / log n) ^ (2 / 5))` threshold-degree
  lower bound shattering Minsky–Papert's `Ω(n ^ (1 / 3))` barrier.
* `Cslib.BitString.exists_discrepancy_le_bmpPattern`,
  `Cslib.BitString.two_mul_pow_le_of_solves_bmpPattern`,
  `Cslib.BitString.publicCoin_ecomplexity_bmpPattern_ge`,
  `Cslib.BitString.privateCoin_ecomplexity_bmpPattern_ge`: pattern-matrix discrepancy
  `2 ^ (-Ω((N / log N) ^ (2 / 5)))`, `PP^{cc}`, and randomized communication lower bounds.

## Scope

This module formalizes Sherstov's log-free one-sided-to-threshold hardness amplification, the
`Ω((n / log n) ^ (2 / 3))` one-sided approximate degree lower bound for canonical
`elementDistinctness`, the resulting depth-3 `AC⁰` `Ω((n / log n) ^ (2 / 5))` threshold-degree
lower bound breaking the Minsky–Papert `Ω(n ^ (1 / 3))` barrier, and its pattern-matrix
discrepancy (`2 ^ (-Ω((N / log N) ^ (2 / 5)))`), `PP^{cc}`, and bounded-error randomized
communication consequences. Sherstov's iterative depth-`k` read-once `NOR` tree hierarchy
(`Ω(n ^ ((k - 1) / (2 k - 1)))` approaching `n ^ (1 / 2)`) and subsequent smooth-dual sign-rank /
`UPP^{cc}` extensions beyond `2 ^ Ω(n ^ (1 / 3))` are outside this module's scope. The primary
journal text of [Sherstov2018Breaking] was not directly consulted for theorem-level locators;
statements below follow this library's exact models.

## References

* [A. A. Sherstov, *Breaking the Minsky–Papert Barrier for Constant-Depth
  Circuits*][Sherstov2018Breaking]
* [M. Minsky, S. Papert, *Perceptrons*][MinskyPapert1969]
* [S. Aaronson, Y. Shi, *Quantum Lower Bounds for the Collision and the Element Distinctness
  Problems*][AaronsonShi2004]
* [S. Kutin, *Quantum Lower Bound for the Collision Problem with Small Range*][Kutin2005]
* [M. Bun, J. Thaler, *Dual Lower Bounds for Approximate Degree and Markov–Bernstein
  Inequalities*][BunThaler2015]
* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BitString

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Communication Finset
open scoped BigOperators Matrix

/-! ### Part 1: One-sided approximate degree, strong LP duality, and Sherstov dual pairs -/

/-- A real polynomial `p` of degree at most `d` is a *one-sided `ε`-approximator* of
`f : BooleanFunction n` when `1 ≤ p x` on `f⁻¹(true)` and `|p x| ≤ ε` on `f⁻¹(false)`
[Sherstov2018Breaking], [BunThaler2015]. -/
@[expose] def IsOneSidedApprox {n : ℕ} (d : ℕ) (ε : ℝ) (f : BooleanFunction n)
    (p : BitString n → ℝ) : Prop :=
  p ∈ lowDegree ℝ (Fin n) d ∧
    (∀ x, f x = true → 1 ≤ p x) ∧
    (∀ x, f x = false → |p x| ≤ ε)

/-- `f : BooleanFunction n` admits a one-sided `ε`-approximating polynomial of degree at most
`d`. -/
@[expose] def HasOneSidedApprox {n : ℕ} (d : ℕ) (ε : ℝ) (f : BooleanFunction n) : Prop :=
  ∃ p : BitString n → ℝ, IsOneSidedApprox d ε f p

/-- A *one-sided `ε`-dual witness* for `f : BooleanFunction n` at degree `d`: `ψ` is orthogonal to
all characters of size `≤ d`, has `ℓ¹`-norm `1`, is nonnegative on `f⁻¹(true)`, and satisfies the
strict separation `ε * ∑_{f = false} |ψ| < ∑_{f = true} ψ` [Sherstov2018Breaking]. -/
@[expose] def IsOneSidedDual {n : ℕ} (d : ℕ) (ε : ℝ) (f : BooleanFunction n)
    (ψ : BitString n → ℝ) : Prop :=
  (∀ S : Finset (Fin n), #S ≤ d → fourierCoeff ψ S = 0) ∧
    (∑ x : BitString n, |ψ x| = 1) ∧
    (∀ x : BitString n, f x = true → 0 ≤ ψ x) ∧
    (ε * ∑ x : BitString n, (if f x = false then |ψ x| else 0) <
      ∑ x : BitString n, (if f x = true then ψ x else 0))

/-- **Strong LP duality for one-sided approximate degree** [Sherstov2018Breaking]: for every
`0 ≤ ε`, `f : BooleanFunction n` admits no one-sided `ε`-approximating polynomial of degree at most
`d` if and only if `f` admits a one-sided `ε`-dual witness `ψ` (`IsOneSidedDual d ε f ψ`). -/
theorem not_hasOneSidedApprox_iff_exists_isOneSidedDual {n d : ℕ} {ε : ℝ} {f : BooleanFunction n}
    (hε : 0 ≤ ε) :
    ¬ HasOneSidedApprox d ε f ↔ ∃ ψ : BitString n → ℝ, IsOneSidedDual d ε f ψ := by
  classical
  constructor
  · intro hnot
    let κ := {S : Finset (Fin n) // #S ≤ d}
    let A : Matrix (BitString n ⊕ BitString n) κ ℝ := Sum.elim
      (fun x S => if f x then -chi ℝ S.val x else chi ℝ S.val x)
      (fun x S => if f x then 0 else -chi ℝ S.val x)
    let b : BitString n ⊕ BitString n → ℝ := Sum.elim
      (fun x => if f x then -1 else ε) (fun x => if f x then 0 else ε)
    have hinf : ¬ ∃ c : κ → ℝ, A *ᵥ c ≤ b := by
      rintro ⟨c, hc⟩
      let p : BitString n → ℝ := ∑ S : κ, c S • chi ℝ S.val
      have hp (x : BitString n) : p x = ∑ S : κ, chi ℝ S.val x * c S := by
        simp [p, Finset.sum_apply, smul_eq_mul, mul_comm]
      refine hnot ⟨p, Submodule.sum_mem _ fun S _ =>
        Submodule.smul_mem _ (c S) (lowDegree_mono S.property (chi_mem_lowDegree S.val)),
        fun x hx => by
          simpa only [A, b, Sum.elim_inl, Matrix.mulVec, dotProduct, hx, ↓reduceIte, neg_mul,
            sum_neg_distrib, ← hp, neg_le_neg_iff] using hc (.inl x),
        fun x hx => abs_le.2
          ⟨neg_le.1 (by simpa only [A, b, Sum.elim_inr, Matrix.mulVec, dotProduct, hx,
              Bool.false_eq_true, ↓reduceIte, neg_mul, sum_neg_distrib, ← hp] using hc (.inr x)),
            by simpa only [A, b, Sum.elim_inl, Matrix.mulVec, dotProduct, hx,
              Bool.false_eq_true, ↓reduceIte, ← hp] using hc (.inl x)⟩⟩
    obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).1 hinf
    let w : BitString n → ℝ := fun x => if f x then y (.inl x) else y (.inr x) - y (.inl x)
    have hw_orth (S : Finset (Fin n)) (hS : #S ≤ d) : fourierCoeff w S = 0 := by
      have h0 := congrFun hyA ⟨S, hS⟩
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply, A,
        Sum.elim_inl, Sum.elim_inr, ← sum_add_distrib] at h0
      have hneg : -(∑ x : BitString n, w x * chi ℝ S x) = 0 := by
        rw [← sum_neg_distrib, ← h0]
        exact sum_congr rfl fun x _ => by
          cases hfx : f x <;> simp only [w, hfx, Bool.false_eq_true, ↓reduceIte] <;> ring
      rw [fourierCoeff_eq_sum, neg_eq_zero.1 hneg, zero_div]
    have hw_ineq : ε * ∑ x : BitString n, (if f x = false then |w x| else 0) <
        ∑ x : BitString n, (if f x = true then w x else 0) := sub_lt_zero.1 <|
      (show ε * (∑ x : BitString n, if f x = false then |w x| else 0) -
          (∑ x : BitString n, if f x = true then w x else 0) ≤ y ⬝ᵥ b by
        rw [dotProduct, Fintype.sum_sum_type, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_le_sum fun x _ => ?_
        cases hfx : f x
        · simp only [w, b, Sum.elim_inl, Sum.elim_inr, hfx, Bool.false_eq_true, ↓reduceIte,
            sub_zero]
          nlinarith [abs_sub (y (.inr x)) (y (.inl x)),
            abs_of_nonneg (hy0 (.inl x)), abs_of_nonneg (hy0 (.inr x))]
        · simp [w, b, hfx]).trans_lt hyb
    have hZ_pos : 0 < ∑ x : BitString n, |w x| :=
      ((mul_nonneg hε (sum_nonneg fun _ _ => by split_ifs <;> positivity)).trans_lt
        hw_ineq).trans_le
        (sum_le_sum fun x _ => by split_ifs <;> simp [le_abs_self])
    have hZinv : 0 < (∑ x : BitString n, |w x|)⁻¹ := inv_pos.2 hZ_pos
    refine ⟨fun x => (∑ y, |w y|)⁻¹ * w x,
      fun S hS => by rw [fourierCoeff_const_mul, hw_orth S hS, mul_zero], ?_,
      fun x hx => mul_nonneg hZinv.le ((by simp [w, hx] : w x = y (.inl x)) ▸ hy0 (.inl x)), ?_⟩
    · simp_rw [abs_mul, abs_of_pos hZinv, ← mul_sum]
      exact inv_mul_cancel₀ hZ_pos.ne'
    · have hmul := mul_lt_mul_of_pos_left hw_ineq hZinv
      rw [mul_left_comm] at hmul
      simpa only [abs_mul, abs_of_pos hZinv, mul_sum, mul_ite, mul_zero] using hmul
  · rintro ⟨ψ, horth, _, htrue, hcorr⟩ ⟨p, hp_deg, hp_t, hp_f⟩
    have hzero :=
      (Cslib.BooleanAnalysis.hasPureHighDegree_iff.2 horth).sum_mul_eq_zero_of_mem_lowDegree hp_deg
    have hle : (∑ x : BitString n, if f x = true then ψ x else 0) -
        ε * (∑ x : BitString n, if f x = false then |ψ x| else 0) ≤
          ∑ x : BitString n, ψ x * p x := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun x _ => ?_
      cases hfx : f x
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub]
        linarith [(abs_le.1 ((abs_mul (ψ x) (p x)).trans_le
          (mul_le_mul_of_nonneg_left (hp_f x hfx) (abs_nonneg _)))).1]
      · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, sub_zero]
        nlinarith [htrue x hfx, hp_t x hfx]
    linarith

/-- A Sherstov `(d₀, d₁)`-dual pair `(ψ₀, ψ₁)` for `f : BooleanFunction n`
[Sherstov2018Breaking]: `ψ₀` is orthogonal to degree `< d₀`, `ψ₁` is orthogonal to degree `< d₁`,
on `f⁻¹(true)` we have `0 ≤ ψ₁ x` and `|ψ₀ x| ≤ ψ₁ x`, on `f⁻¹(false)` we have
`ψ₀ x = max (ψ₁ x) 0`, and `0 < ∑_{f = true} ψ₁`. -/
@[expose] def IsDualPair {n : ℕ} (d₀ d₁ : ℕ) (f : BooleanFunction n)
    (ψ₀ ψ₁ : BitString n → ℝ) : Prop :=
  (∀ S : Finset (Fin n), #S < d₀ → fourierCoeff ψ₀ S = 0) ∧
    (∀ S : Finset (Fin n), #S < d₁ → fourierCoeff ψ₁ S = 0) ∧
    (∀ x : BitString n, f x = true → 0 ≤ ψ₁ x ∧ |ψ₀ x| ≤ ψ₁ x) ∧
    (∀ x : BitString n, f x = false → ψ₀ x = max (ψ₁ x) 0) ∧
    (0 < ∑ x : BitString n, (if f x = true then ψ₁ x else 0))

/-- **Sherstov's base dual-pair lemma** [Sherstov2018Breaking]: every one-sided `ε`-dual witness
`ψ₁` (`IsOneSidedDual d ε f ψ₁`) with `1 / 3 ≤ ε` yields a `(1, d + 1)`-dual pair `(ψ₀, ψ₁)` for
`f`. -/
theorem exists_isDualPair_of_isOneSidedDual {n d : ℕ} {ε : ℝ} {f : BooleanFunction n}
    {ψ₁ : BitString n → ℝ} (hε : 1 / 3 ≤ ε) (hψ : IsOneSidedDual d ε f ψ₁) :
    ∃ ψ₀ : BitString n → ℝ, IsDualPair 1 (d + 1) f ψ₀ ψ₁ := by
  obtain ⟨horth, hl1, htrue, hcorr⟩ := hψ
  set s : ℝ := ∑ x : BitString n, (if f x = true then ψ₁ x else 0)
  set η : ℝ := ∑ x : BitString n, (if f x = false then max (ψ₁ x) 0 else 0)
  have hs_ge : 1 / 4 < s := by
    have hl1_split : s + ∑ x : BitString n, (if f x = false then |ψ₁ x| else 0) = 1 := by
      rw [← hl1, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by cases hfx : f x <;> simp [abs_of_nonneg, htrue, hfx]
    nlinarith [mul_le_mul_of_nonneg_right hε
      (sum_nonneg fun (x : BitString n) _ => by split_ifs <;> positivity :
        0 ≤ ∑ x : BitString n, if f x = false then |ψ₁ x| else 0)]
  have hs_pos : 0 < s := by linarith
  have hpos_sum : 2 * (s + η) = 1 := by
    rw [← add_zero (1 : ℝ), ← hl1,
      ← (Cslib.BooleanAnalysis.hasPureHighDegree_iff.2 horth).sum_eq_zero,
      ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    cases hfx : f x
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, abs_eq_max_neg, max_def]
      split_ifs <;> linarith
    · simp [abs_of_nonneg (htrue x hfx), two_mul]
  have hη_nn : 0 ≤ η := sum_nonneg fun x _ => by split_ifs <;> simp
  let ψ₀ : BitString n → ℝ := fun x => if f x then -(η / s) * ψ₁ x else max (ψ₁ x) 0
  refine ⟨ψ₀, ?_, fun S hS => horth S (by omega), fun x hx => ⟨htrue x hx, ?_⟩,
    fun x hx => by simp [ψ₀, hx], hs_pos⟩
  · intro S hS
    rw [card_eq_zero.1 (show #S = 0 by omega), fourierCoeff_empty, Fintype.expect_eq_sum_div_card,
      show ∑ x : BitString n, ψ₀ x = -(η / s) * s + η from by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by cases hfx : f x <;> simp [ψ₀, hfx],
      neg_mul, div_mul_cancel₀ _ hs_pos.ne', neg_add_cancel, zero_div]
  · simp only [ψ₀, hx, ↓reduceIte, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hη_nn hs_pos.le),
      abs_of_nonneg (htrue x hx)]
    nlinarith [(div_le_one hs_pos).2 (by linarith : η ≤ s), htrue x hx]

/-! ### Block-composed `OR_m ∘ f` and `NOR_m ∘ f`, and log-free hardness amplification -/

/-- The `m`-fold block disjunction `OR_m ∘ f` on `m * n` bits: `true` iff at least one of the `m`
disjoint `n`-bit blocks evaluates to `true` under `f`. -/
@[expose] def orComp (m : ℕ) {n : ℕ} (f : BooleanFunction n) : BooleanFunction (m * n) :=
  fun x => decide (∃ i : Fin m, f (fun j => x (finProdFinEquiv (i, j))) = true)

/-- The `m`-fold block joint denial `NOR_m ∘ f = ¬ (OR_m ∘ f)` on `m * n` bits: `true` iff every
one of the `m` disjoint `n`-bit blocks evaluates to `false` under `f`. -/
@[expose] def norComp (m : ℕ) {n : ℕ} (f : BooleanFunction n) : BooleanFunction (m * n) :=
  fun x => !orComp m f x

private theorem norComp_eq_true_iff {m n : ℕ} {f : BooleanFunction n} {x : BitString (m * n)} :
    norComp m f x = true ↔ ∀ i : Fin m, f (block x i) = false := by
  simp only [norComp, orComp, Bool.not_eq_true', decide_eq_false_iff_not, not_exists]
  exact forall_congr' fun i => by change ¬ f (block x i) = true ↔ _; cases f (block x i) <;> decide

/-- Fourier coefficients of a tensor product of block functions factor over the `m` blocks via
`tribePart` and `expect_prod_tribe`. -/
private theorem fourierCoeff_prod_block {m n : ℕ} (g : Fin m → BitString n → ℝ)
    (S : Finset (Fin (m * n))) :
    fourierCoeff (fun x : BitString (m * n) => ∏ i : Fin m, g i (block x i)) S =
      ∏ i : Fin m, fourierCoeff (g i) (tribePart S i) := by
  have hchi (x : BitString (m * n)) :
      chi ℝ S x = ∏ i : Fin m, chi ℝ (tribePart S i) (block x i) := by
    simp only [chi_eq_prod_univ, ← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by simp [mem_tribePart, block]
  simp only [fourierCoeff, hchi, ← prod_mul_distrib]
  exact expect_prod_tribe fun i z => g i z * chi ℝ (tribePart S i) z

/-- If `a - b` is orthogonal to degree `< d₁`, then `a^⊗m - b^⊗m` is orthogonal to degree `< d₁`
on `BitString (m * n)`. -/
private theorem fourierCoeff_prod_sub_prod_eq_zero {m n d₁ : ℕ} {a b : BitString n → ℝ}
    (hab : ∀ S : Finset (Fin n), #S < d₁ → fourierCoeff (fun y => a y - b y) S = 0)
    (S : Finset (Fin (m * n))) (hS : #S < d₁) :
    fourierCoeff
      (fun x : BitString (m * n) => (∏ i : Fin m, a (block x i)) - ∏ i : Fin m, b (block x i))
      S = 0 := by
  rw [fourierCoeff_sub, fourierCoeff_prod_block, fourierCoeff_prod_block]
  refine sub_eq_zero.2 (prod_congr rfl fun i _ => sub_eq_zero.1 ?_)
  have hle := (single_le_sum (f := fun j : Fin m => #(tribePart S j))
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (card_eq_sum_card_tribePart S).symm
  simpa only [fourierCoeff_sub] using hab (tribePart S i) (hle.trans_lt hS)

/-- If `σ` is orthogonal to degree `< d₀`, then `σ^⊗m` is orthogonal to degree `< m * d₀`. -/
private theorem fourierCoeff_prod_eq_zero_of_orth {m n d₀ : ℕ} {σ : BitString n → ℝ}
    (hσ : ∀ S : Finset (Fin n), #S < d₀ → fourierCoeff σ S = 0)
    (S : Finset (Fin (m * n))) (hS : #S < m * d₀) :
    fourierCoeff (fun x : BitString (m * n) => ∏ i : Fin m, σ (block x i)) S = 0 := by
  obtain ⟨i₀, _, hi₀⟩ := exists_lt_of_sum_lt (s := univ) (f := fun i : Fin m => #(tribePart S i))
    (g := fun _ => d₀) (by simpa [← card_eq_sum_card_tribePart] using hS)
  exact (fourierCoeff_prod_block ..).trans (prod_eq_zero (mem_univ i₀) (hσ _ hi₀))

/-- **Sherstov's explicit three-term sign dual for `NOR_m ∘ f`** [Sherstov2018Breaking]:
given any `(d₀, d₁)`-dual pair `(ψ₀, ψ₁)` for `f` with `1 ≤ d₀` and `1 ≤ d₁`, for every `m ≥ 1`
the explicit three-term tensor polynomial `(μ₁^⊗m - μ₀^⊗m) - ψ₀^⊗m` is a
`Cslib.BooleanAnalysis.HasSignDual` certificate for `norComp m f` of pure high degree
`≥ min (m * d₀) d₁` (i.e. orthogonal to all monomials of degree `≤ min (m * d₀) d₁ - 1`). -/
theorem exists_hasSignDual_norComp {m n d₀ d₁ : ℕ} (hm : 1 ≤ m) (hd₀ : 1 ≤ d₀) (hd₁ : 1 ≤ d₁)
    {f : BooleanFunction n} {ψ₀ ψ₁ : BitString n → ℝ} (hdp : IsDualPair d₀ d₁ f ψ₀ ψ₁) :
    ∃ Φ : BitString (m * n) → ℝ,
      Cslib.BooleanAnalysis.HasSignDual (min (m * d₀) d₁ - 1) (norComp m f) Φ := by
  obtain ⟨h0_orth, h1_orth, htrue, hfalse, hpos⟩ := hdp
  set μ₀ : BitString n → ℝ := fun y => max (-ψ₁ y) 0
  set μ₁ : BitString n → ℝ := fun y => max (ψ₁ y) 0
  have hμ_sub (y : BitString n) : μ₁ y - μ₀ y = ψ₁ y := by
    simp only [μ₀, μ₁, max_def]
    split_ifs <;> linarith
  have hσ_abs_le (y : BitString n) : |ψ₀ y| ≤ μ₁ y := by
    cases hfy : f y
    · rw [hfalse y hfy, abs_of_nonneg (le_max_right _ _)]
    · simpa only [μ₁, max_eq_left (htrue y hfy).1] using (htrue y hfy).2
  have hμ₀_sum_pos : 0 < ∑ y : BitString n, μ₀ y := by
    have hdiff : ∑ y : BitString n, μ₁ y - ∑ y : BitString n, μ₀ y = 0 := by
      rw [← sum_sub_distrib]
      simpa only [hμ_sub] using
        (Cslib.BooleanAnalysis.hasPureHighDegree_iff (d := 0).2 fun S _ =>
          h1_orth S (by omega)).sum_eq_zero
    linarith [sum_le_sum (s := univ) fun (y : BitString n) _ =>
      show (if f y = true then ψ₁ y else 0) ≤ μ₁ y by cases f y <;> simp [μ₁]]
  let Ψ : BitString (m * n) → ℝ := fun x =>
    ((∏ i : Fin m, μ₁ (block x i)) - (∏ i : Fin m, μ₀ (block x i))) - ∏ i : Fin m, ψ₀ (block x i)
  have hnor_false {x : BitString (m * n)} (hx : norComp m f x = false) :
      ∏ i : Fin m, μ₀ (block x i) = 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, f (block x i) = true :=
      decide_eq_true_iff.1 ((Bool.not_eq_false' _).mp hx)
    exact prod_eq_zero (mem_univ i₀) (max_eq_right (neg_nonpos.2 (htrue _ hi₀).1))
  have hnor_true {x : BitString (m * n)} (hx : norComp m f x = true) :
      Ψ x = -(∏ i : Fin m, μ₀ (block x i)) := by
    simp only [Ψ, μ₁, prod_congr rfl fun i _ => hfalse _ (norComp_eq_true_iff.1 hx i),
      sub_right_comm, sub_self, zero_sub]
  refine ⟨Ψ, Cslib.BooleanAnalysis.hasSignDual_iff_exists_pos.2
    ⟨Cslib.BooleanAnalysis.hasPureHighDegree_iff.2 fun S hS => ?_, fun x => ?_, ?_⟩⟩
  · have hmd1 : 1 ≤ m * d₀ := Nat.mul_pos hm hd₀
    dsimp only [Ψ]
    rw [fourierCoeff_sub,
      fourierCoeff_prod_sub_prod_eq_zero (d₁ := d₁)
        (fun T hT => by simpa only [funext hμ_sub] using h1_orth T hT) S (by omega),
      fourierCoeff_prod_eq_zero_of_orth h0_orth S (by omega), sub_self]
  · cases hFx : norComp m f x
    · rw [signVal_false, one_mul]
      have hprod_le := (le_abs_self (∏ i : Fin m, ψ₀ (block x i))).trans <|
        (abs_prod _ _).trans_le <| prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hσ_abs_le _
      dsimp only [Ψ]
      rw [hnor_false hFx]
      linarith
    · rw [signVal_true, hnor_true hFx, neg_one_mul, neg_neg]
      exact prod_nonneg fun _ _ => le_max_right _ _
  · obtain ⟨y₀, _, hy₀⟩ :=
      exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ)) (by simpa using hμ₀_sum_pos)
    have hfy₀ : f y₀ = false := Bool.eq_false_iff.2 fun h =>
      (max_eq_right (neg_nonpos.2 (htrue y₀ h).1)).symm.not_lt hy₀
    refine ⟨blocksEquiv.symm fun _ => y₀, ?_⟩
    have hx₀ : norComp m f (blocksEquiv.symm fun _ => y₀) = true :=
      norComp_eq_true_iff.2 fun _ => by simpa using hfy₀
    rw [hx₀, signVal_true, hnor_true hx₀, neg_one_mul, neg_neg]
    exact prod_pos fun _ _ => by simpa using hy₀

/-- **Sherstov's log-free hardness amplification from one-sided approximate degree to threshold
degree** [Sherstov2018Breaking]: if `f` has no one-sided `1 / 3`-approximating polynomial of degree
at most `d`, then for every `m ≥ 1`, `norComp m f` admits a `Cslib.BooleanAnalysis.HasSignDual`
certificate of pure high degree `≥ min m (d + 1)`. -/
theorem exists_hasSignDual_norComp_of_not_hasOneSidedApprox {m n d : ℕ} (hm : 1 ≤ m)
    {f : BooleanFunction n} (hnot : ¬ HasOneSidedApprox d (1 / 3) f) :
    ∃ Φ : BitString (m * n) → ℝ,
      Cslib.BooleanAnalysis.HasSignDual (min m (d + 1) - 1) (norComp m f) Φ := by
  obtain ⟨ψ₁, hψ₁⟩ := (not_hasOneSidedApprox_iff_exists_isOneSidedDual (by norm_num)).1 hnot
  obtain ⟨ψ₀, hdp⟩ := exists_isDualPair_of_isOneSidedDual le_rfl hψ₁
  simpa only [mul_one] using exists_hasSignDual_norComp hm le_rfl (Nat.succ_pos d) hdp

/-- **Sherstov's log-free hardness amplification for `OR_m ∘ f`** [Sherstov2018Breaking]: if `f`
has no one-sided `1 / 3`-approximating polynomial of degree at most `d`, then for every `m ≥ 1`,
no polynomial threshold function of degree `min m (d + 1) - 1` computes `orComp m f`. -/
theorem not_isPTF_orComp_of_not_hasOneSidedApprox {m n d : ℕ} (hm : 1 ≤ m)
    {f : BooleanFunction n} (hnot : ¬ HasOneSidedApprox d (1 / 3) f) :
    ¬ IsPTF (min m (d + 1) - 1) (orComp m f) := fun hptf =>
  let ⟨_, hΦ⟩ := exists_hasSignDual_norComp_of_not_hasOneSidedApprox hm hnot
  hΦ.not_isPTF (IsPTFOn.not hptf)

/-! ### Part 2: One-sided approximate degree lower bound for `elementDistinctness` -/

/-- Binary encoding of a table `f : Fin K → Fin N` into `K` blocks of `b` bits via `Nat.testBit`,
matching `Cslib.BitString.block` and `Cslib.Circuits.Boolean.elementDistinctness`. -/
private def embedFinVec {K N b : ℕ} (f : Fin K → Fin N) : BitString (K * b) :=
  fun p => (f (finProdFinEquiv.symm p).1).val.testBit (finProdFinEquiv.symm p).2.val

/-- Whenever `N ≤ 2 ^ b`, `elementDistinctness K b` accepts `embedFinVec f` iff `f` is injective.
-/
private theorem elementDistinctness_embedFinVec_iff {K N b : ℕ} (hNb : N ≤ 2 ^ b)
    (f : Fin K → Fin N) :
    Cslib.Circuits.Boolean.elementDistinctness K b (embedFinVec f) = true ↔
      Function.Injective f := by
  have hbits_inj : Function.Injective (fun y : Fin N => fun l : Fin b => y.val.testBit l.val) := by
    intro y₁ y₂ h
    refine Fin.ext (Nat.eq_of_testBit_eq fun t => ?_)
    by_cases ht : t < b
    · exact congrFun h ⟨t, ht⟩
    · have hbt := hNb.trans (Nat.pow_le_pow_right (by decide) (by omega : b ≤ t))
      rw [Nat.testBit_eq_false_of_lt (y₁.isLt.trans_le hbt),
        Nat.testBit_eq_false_of_lt (y₂.isLt.trans_le hbt)]
  have hblock : block (embedFinVec f) =
      (fun y : Fin N => fun l : Fin b => y.val.testBit l.val) ∘ f :=
    funext fun i => funext fun l => by simp [block, embedFinVec]
  rw [Cslib.Circuits.Boolean.elementDistinctness, decide_eq_true_iff, hblock, hbits_inj.of_comp_iff]

/-- Pulling back a Boolean polynomial `p ∈ lowDegree ℝ (Fin (K * b)) d` (`0 < K`) along
`embedFinVec` yields a degree-`d` indicator-product polynomial on `Fin K → Fin N`. -/
private theorem isIndPolyMap_of_mem_lowDegree_embedFinVec {K N b d : ℕ} (hK : 0 < K)
    {p : BitString (K * b) → ℝ} (hp : p ∈ lowDegree ℝ (Fin (K * b)) d) :
    Cslib.Quantum.IsIndPolyMap d (fun f : Fin K → Fin N => p (embedFinVec f)) := by
  classical
  refine Submodule.span_induction ?_ (Cslib.Quantum.IsIndPolyMap.const hK 0)
    (fun _ _ _ _ h₁ h₂ => h₁.add h₂) (fun a _ _ h => h.smul a) hp
  rintro _ ⟨S, hS : #S ≤ d, rfl⟩
  let eS : Fin #S ≃ {q : Fin (K * b) // q ∈ S} := (Fintype.equivFinOfCardEq (by simp)).symm
  let xs : Fin d → Fin K := fun j =>
    if hj : j.val < #S then (finProdFinEquiv.symm (eS ⟨j.val, hj⟩).val).1 else ⟨0, hK⟩
  let α : Fin d → Fin N → ℝ := fun j y =>
    if hj : j.val < #S then
      bitVal ℝ (y.val.testBit (finProdFinEquiv.symm (eS ⟨j.val, hj⟩).val).2.val)
    else 1
  refine ⟨fun u => if u.1 = xs then ∏ j : Fin d, α j (u.2 j) else 0, fun f => ?_⟩
  have hmon : monomial ℝ S (embedFinVec f) = ∏ j : Fin d, α j (f (xs j)) := by
    rw [monomial, ← prod_coe_sort S, ← Fintype.prod_equiv eS _ _ fun _ => rfl,
      ← prod_subset (subset_univ (univ.image (Fin.castLE hS))) fun j _ hj => by
        simp [α, show ¬ j.val < #S from fun h => hj (mem_image.2 ⟨⟨j.val, h⟩, mem_univ _, rfl⟩)],
      prod_image fun _ _ _ _ h => Fin.castLE_injective hS h]
    exact prod_congr rfl fun j _ => by simp [α, xs, embedFinVec, j.isLt]
  dsimp only
  rw [hmon, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ↓reduceIte,
    ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun j y => α j y * (if f (xs j) = y then (1 : ℝ) else 0)]
  exact prod_congr rfl fun j _ => by simp

/-- Birthday-paradox collision-avoidance probability bound: for `t ≥ 2`, `K = 8 * t`,
`N = 8 * t ^ 2`, and a `2`-to-`1` function `g : Fin N → Fin N`, at most `1 / 5` of all
permutations `τ : Equiv.Perm (Fin N)` make `i ↦ g (τ (Fin.castLE _ i))` injective on `Fin K`. -/
private theorem card_perm_injective_comp_twoToOne_div_le {t : ℕ} (ht : 2 ≤ t)
    {g : Fin (8 * t ^ 2) → Fin (8 * t ^ 2)} (hg : Cslib.Quantum.IsTwoToOne g) :
    ((Finset.univ.filter fun τ : Equiv.Perm (Fin (8 * t ^ 2)) =>
        Function.Injective (fun i : Fin (8 * t) =>
          g (τ (Fin.castLE (by nlinarith : 8 * t ≤ 8 * t ^ 2) i)))).card : ℝ) /
      ((8 * t ^ 2).factorial : ℝ) ≤ 1 / 5 := by
  classical
  let K : ℕ := 8 * t
  let N : ℕ := 8 * t ^ 2
  have h2KN : 2 * K ≤ N := show 2 * (8 * t) ≤ 8 * t ^ 2 from by nlinarith
  have hKN : K ≤ N := by omega
  let f₀ : Fin K ↪ Fin N := ⟨Fin.castLE hKN, Fin.castLE_injective hKN⟩
  let A : Finset (Equiv.Perm (Fin N)) :=
    univ.filter fun τ => Function.Injective (fun i : Fin K => g (τ (f₀ i)))
  let E_inj : Finset (Fin K ↪ Fin N) := univ.filter fun e => Function.Injective (g ∘ e)
  have hA_card : A.card = E_inj.card * (N - K).factorial := by
    rw [card_eq_sum_card_fiberwise (s := A)
      (f := fun τ : Equiv.Perm (Fin N) => f₀.trans τ.toEmbedding)
      (t := E_inj) (fun _ hτ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hτ).2⟩),
      sum_congr rfl fun e he => show (A.filter fun τ => f₀.trans τ.toEmbedding = e).card =
        (N - K).factorial from by
          convert Equiv.Perm.card_filter_forall_embedding_eq f₀ e using 1
          · congr 1
            ext τ
            simp only [A, mem_filter, mem_univ, true_and, Function.Embedding.ext_iff,
              Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
            exact ⟨And.right, fun h => ⟨fun _ _ hab =>
              (mem_filter.1 he).2 (by simpa only [Function.comp_apply, h] using hab), h⟩⟩
          · simp [Fintype.card_fin],
      sum_const, smul_eq_mul]
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  calc (A.card : ℝ) / (N.factorial : ℝ)
      = ∏ j ∈ range K, (((N - 2 * j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)) := by
          rw [hA_card, hg.card_injective_comp, ← Nat.factorial_mul_descFactorial hKN,
            mul_comm (N - K).factorial, Nat.cast_mul, Nat.cast_mul,
            mul_div_mul_right _ _ (by exact_mod_cast (Nat.factorial_pos (N - K)).ne'),
            Nat.descFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_prod, prod_div_distrib]
    _ ≤ ∏ j ∈ range K, Real.exp (-((j : ℝ) / N)) :=
        prod_le_prod₀ (fun _ _ => by positivity) fun j hj =>
          le_trans (by
            have hjK : j < K := mem_range.1 hj
            rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < N - j)),
              Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            field_simp
            push_cast
            nlinarith [sq_nonneg (j : ℝ)]) (Real.add_one_le_exp _)
    _ = Real.exp (-((∑ j ∈ range K, (j : ℝ)) / N)) := by
        rw [← Real.exp_sum, sum_neg_distrib, ← sum_div]
    _ ≤ Real.exp (-3) := Real.exp_le_exp.2 <| by
        rw [neg_le_neg_iff, le_div_iff₀ hN, ← Nat.cast_sum]
        have := Finset.sum_range_id_mul_two K
        have : K - 1 + 1 = K := Nat.sub_add_cancel (by omega)
        have : 3 * N ≤ ∑ j ∈ range K, j := by
          dsimp only [K, N] at *
          nlinarith
        cast_linarith
    _ ≤ 1 / 5 := by
        rw [Real.exp_neg, ← one_div, one_div_le (Real.exp_pos _) (by norm_num)]
        linarith [show (1 + 1 : ℝ) ^ 3 ≤ Real.exp 3 by
          simpa [← Real.exp_natCast_mul] using
            pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1 : ℝ)) 3]

/-- **Parameterized birthday-paradox reduction from Element Distinctness to Collision**
[AaronsonShi2004], [Kutin2005], [BunThaler2015]: for `t ≥ 2`, `K = 8 * t`, `N = 8 * t ^ 2`, if a
degree-`d` indicator-product polynomial `qED : (Fin K → Fin N) → ℝ` takes value `1` on all
injective maps and lies in `[0, c]` on all non-injective maps with `c ≤ 7 / 12`, then
birthday-paradox subset averaging produces a `[0, 1]`-valued collision distinguisher forcing
`t ^ 2 ≤ 1200 * d ^ 3`. -/
private theorem le_mul_cube_of_isIndPolyMap_elementDistinctness {t d : ℕ} {c : ℝ}
    (ht : 2 ≤ t) (hc : c ≤ 7 / 12) {qED : (Fin (8 * t) → Fin (8 * t ^ 2)) → ℝ}
    (hq_poly : Cslib.Quantum.IsIndPolyMap d qED)
    (hq_inj : ∀ f, Function.Injective f → qED f = 1)
    (hq_noninj : ∀ f, ¬ Function.Injective f → qED f ∈ Set.Icc (0 : ℝ) c) :
    t ^ 2 ≤ 1200 * d ^ 3 := by
  classical
  let K : ℕ := 8 * t
  let N : ℕ := 8 * t ^ 2
  have hKN : K ≤ N := show 8 * t ≤ 8 * t ^ 2 from by nlinarith
  let f₀ : Fin K → Fin N := Fin.castLE hKN
  have hqED_Icc (f : Fin K → Fin N) : qED f ∈ Set.Icc (0 : ℝ) 1 :=
    if hf : Function.Injective f then by simp [hq_inj f hf]
    else ⟨(hq_noninj f hf).1, by linarith [(hq_noninj f hf).2]⟩
  let Pcol : (Fin N → Fin N) → ℝ := fun g =>
    1 - 𝔼 τ : Equiv.Perm (Fin N), qED (fun i : Fin K => g (τ (f₀ i)))
  have hPcol_poly : Cslib.Quantum.IsIndPolyMap d Pcol := by
    convert (Cslib.Quantum.IsIndPolyMap.const (by omega) 1).add
      ((Cslib.Quantum.IsIndPolyMap.expect _ fun τ : Equiv.Perm (Fin N) =>
        hq_poly.comp id fun i => τ (f₀ i)).smul (-1)) using 1
    funext g
    simp only [Pcol, neg_one_mul, ← sub_eq_add_neg]
    rfl
  have hPcol_Icc (g : Fin N → Fin N) : Pcol g ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 <| (expect_le_expect fun _ _ => (hqED_Icc _).2).trans_eq (Fintype.expect_const _),
      sub_le_self 1 (expect_nonneg fun _ _ => (hqED_Icc _).1)⟩
  have hPcol_inj (g : Fin N → Fin N) (hg : Function.Injective g) : Pcol g ≤ 0 := by
    rw [show Pcol g = 1 - 𝔼 _τ : Equiv.Perm (Fin N), (1 : ℝ) from congrArg (1 - ·)
        (expect_congr rfl fun τ _ =>
          hq_inj _ (hg.comp (τ.injective.comp (Fin.castLE_injective hKN)))),
      Fintype.expect_const, sub_self]
  have hPcol_two (g : Fin N → Fin N) (hg : Cslib.Quantum.IsTwoToOne g) :
      (4 / 5 : ℝ) * (1 - c) ≤ Pcol g := by
    let A : Finset (Equiv.Perm (Fin N)) :=
      univ.filter fun τ => Function.Injective (fun i : Fin K => g (τ (f₀ i)))
    have hE_le : (𝔼 τ : Equiv.Perm (Fin N), qED (fun i => g (τ (f₀ i)))) ≤
        c + (1 - c) * ((A.card : ℝ) / (N.factorial : ℝ)) :=
      (expect_le_expect (g := fun τ => c + if τ ∈ A then 1 - c else 0) fun τ _ => by
        by_cases hτ : τ ∈ A
        · rw [ite_eq_left hτ, hq_inj _ (mem_filter.1 hτ).2, add_sub_cancel]
        · simpa [hτ] using (hq_noninj _ (by simpa [A] using hτ)).2).trans_eq <| by
          rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
            sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
          ring
    dsimp only [Pcol]
    nlinarith [card_perm_injective_comp_twoToOne_div_le ht hg]
  have hN_le := Cslib.Quantum.collision_isIndPoly_lower_bound
    ⟨4 * t ^ 2, show 8 * t ^ 2 = 4 * t ^ 2 + 4 * t ^ 2 from by ring⟩
    hPcol_poly hPcol_Icc (a := 0) (b := (4 / 5 : ℝ) * (1 - c)) (by linarith) hPcol_inj hPcol_two
  omega

/-- **Orbit-average one-sided degree reduction for `elementDistinctness`**: for `t ≥ 2`,
`K = 8 * t`, `N = 8 * t ^ 2 ≤ 2 ^ b`, and `0 ≤ ε ≤ 7 / 17`, any `p ∈ lowDegree ℝ (Fin (K * b)) d`
whose `S_K × S_N`-orbit average on injective tables is at least `1` while `|p y| ≤ ε` on all
`false` inputs of `elementDistinctness K b` satisfies `t ^ 2 ≤ 1200 * d ^ 3`. -/
private theorem le_mul_cube_of_orbitAvg_elementDistinctness {t b d : ℕ} {ε : ℝ}
    (ht : 2 ≤ t) (hNb : 8 * t ^ 2 ≤ 2 ^ b) (hε0 : 0 ≤ ε) (hε : ε ≤ 7 / 17)
    {p : BitString (8 * t * b) → ℝ} (hp_deg : p ∈ lowDegree ℝ (Fin (8 * t * b)) d)
    (hp_avg : 1 ≤ 𝔼 π : Equiv.Perm (Fin (8 * t)), 𝔼 σ : Equiv.Perm (Fin (8 * t ^ 2)),
      p (embedFinVec (σ ∘ Fin.castLE (by nlinarith : 8 * t ≤ 8 * t ^ 2) ∘ π)))
    (hp_false : ∀ y, Cslib.Circuits.Boolean.elementDistinctness (8 * t) b y = false → |p y| ≤ ε) :
    t ^ 2 ≤ 1200 * d ^ 3 := by
  classical
  let K : ℕ := 8 * t
  let N : ℕ := 8 * t ^ 2
  have hK_pos : 0 < K := by omega
  have hKN : K ≤ N := show 8 * t ≤ 8 * t ^ 2 from by nlinarith
  let pBar : (Fin K → Fin N) → ℝ := fun f =>
    𝔼 π : Equiv.Perm (Fin K), 𝔼 σ : Equiv.Perm (Fin N), p (embedFinVec (σ ∘ f ∘ π))
  have hpBar_perm (f : Fin K → Fin N) (σ₀ : Equiv.Perm (Fin N)) : pBar (σ₀ ∘ f) = pBar f :=
    expect_congr rfl fun π _ =>
      (Fintype.expect_equiv (Equiv.mulRight σ₀⁻¹) _ _ fun _ => rfl).symm.trans <|
        expect_congr rfl fun σ _ => congrArg (fun g => p (embedFinVec g)) (funext fun i => by simp)
  let f₀ : Fin K → Fin N := Fin.castLE hKN
  set C : ℝ := pBar f₀
  have hC_pos : 0 < C := by linarith
  have hpBar_inj (f : Fin K → Fin N) (hf : Function.Injective f) : pBar f = C := by
    obtain ⟨σ₀, hσ₀⟩ := card_pos.1
      ((Equiv.Perm.card_filter_forall_embedding_eq ⟨f₀, Fin.castLE_injective hKN⟩ ⟨f, hf⟩) ▸
        Nat.factorial_pos _)
    simp only [mem_filter, mem_univ, true_and] at hσ₀
    rw [← show σ₀ ∘ f₀ = f from funext hσ₀, hpBar_perm]
  have hpBar_noninj (f : Fin K → Fin N) (hf : ¬ Function.Injective f) : |pBar f| ≤ ε :=
    (abs_expect_le _ _).trans <| (expect_le_expect fun π _ =>
      (abs_expect_le _ _).trans <| (expect_le_expect fun σ _ => hp_false _ <|
        Bool.eq_false_iff.2 fun hv => hf fun a b hab => π.symm.injective <|
          (elementDistinctness_embedFinVec_iff hNb _).1 hv (by simp [hab])).trans_eq
        (Fintype.expect_const _)).trans_eq (Fintype.expect_const _)
  have h1ε_pos : 0 < 1 + ε := by linarith
  let qED : (Fin K → Fin N) → ℝ := fun f => (1 + ε)⁻¹ * (C⁻¹ * pBar f) + (1 + ε)⁻¹ * ε
  have hqED_poly : Cslib.Quantum.IsIndPolyMap d qED := by
    convert (((Cslib.Quantum.IsIndPolyMap.expect _ fun π : Equiv.Perm (Fin K) =>
      Cslib.Quantum.IsIndPolyMap.expect _ fun σ : Equiv.Perm (Fin N) =>
        (isIndPolyMap_of_mem_lowDegree_embedFinVec hK_pos hp_deg).comp σ π).smul C⁻¹).smul
      (1 + ε)⁻¹).add (Cslib.Quantum.IsIndPolyMap.const hK_pos ((1 + ε)⁻¹ * ε)) using 1
  have hqED_inj (f : Fin K → Fin N) (hf : Function.Injective f) : qED f = 1 := by
    simp only [qED, hpBar_inj f hf, inv_mul_cancel₀ hC_pos.ne', ← mul_add,
      inv_mul_cancel₀ h1ε_pos.ne']
  have hqED_noninj (f : Fin K → Fin N) (hf : ¬ Function.Injective f) :
      qED f ∈ Set.Icc (0 : ℝ) (2 * ε / (1 + ε)) := by
    have hdiv : |C⁻¹ * pBar f| ≤ ε :=
      (by rw [abs_mul, abs_inv, abs_of_pos hC_pos, inv_mul_eq_div] :
          |C⁻¹ * pBar f| = |pBar f| / C).trans_le <|
        (div_le_self (abs_nonneg _) hp_avg).trans (hpBar_noninj f hf)
    simp only [qED, Set.mem_Icc, div_eq_mul_inv]
    exact ⟨by nlinarith [(abs_le.1 hdiv).1, inv_nonneg.2 h1ε_pos.le],
      by nlinarith [(abs_le.1 hdiv).2, inv_nonneg.2 h1ε_pos.le]⟩
  exact le_mul_cube_of_isIndPolyMap_elementDistinctness ht
    ((div_le_iff₀ h1ε_pos).2 (by linarith)) hqED_poly hqED_inj hqED_noninj

/-- **One-sided approximate degree lower bound for `elementDistinctness`** [AaronsonShi2004],
[Kutin2005], [BunThaler2015]: for every `t, b, d : ℕ` with `8 * t ^ 2 ≤ 2 ^ b` and every
`ε ≤ 7 / 17`, any one-sided `ε`-approximating polynomial of degree `d` for
`elementDistinctness (8 * t) b` satisfies `t ^ 2 ≤ 1200 * d ^ 3` (i.e.
`d = Ω(t ^ (2 / 3)) = Ω((n / log n) ^ (2 / 3))`). -/
theorem le_mul_cube_of_hasOneSidedApprox_elementDistinctness {t b d : ℕ} {ε : ℝ}
    (hNb : 8 * t ^ 2 ≤ 2 ^ b) (hε : ε ≤ 7 / 17)
    (h : HasOneSidedApprox d ε (Cslib.Circuits.Boolean.elementDistinctness (8 * t) b)) :
    t ^ 2 ≤ 1200 * d ^ 3 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  obtain ⟨p, hp_deg, hp_true, hp_false⟩ := h
  have hfalse0 : Cslib.Circuits.Boolean.elementDistinctness (8 * t) b (fun _ => false) = false :=
    decide_eq_false fun hinj =>
      absurd (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) rfl) (by simp)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hp_false _ hfalse0)
  by_cases ht2 : 2 ≤ t
  · have hKN : 8 * t ≤ 8 * t ^ 2 := by nlinarith
    exact le_mul_cube_of_orbitAvg_elementDistinctness ht2 hNb hε0 hε hp_deg
      ((Fintype.expect_const (1 : ℝ)).symm.trans_le <| expect_le_expect fun π _ =>
        (Fintype.expect_const (1 : ℝ)).symm.trans_le <| expect_le_expect fun σ _ =>
          hp_true _ ((elementDistinctness_embedFinVec_iff hNb _).2
            (σ.injective.comp ((Fin.castLE_injective hKN).comp π.injective))))
      hp_false
  · obtain rfl : t = 1 := by omega
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hconst : ∀ x y, p x = p y :=
        Submodule.span_induction (fun _ ⟨S, hS, h⟩ _ _ => by
            simp [← h, card_eq_zero.1 (Nat.le_zero.1 hS)])
          (fun _ _ => rfl) (fun _ _ _ _ h₁ h₂ x y => by simp [h₁ x y, h₂ x y])
          (fun _ _ _ h x y => by simp [h x y]) hp_deg
      linarith [hp_true _
          ((elementDistinctness_embedFinVec_iff (by simpa using hNb) id).2 Function.injective_id),
        (abs_le.1 (hp_false _ hfalse0)).2,
        hconst (embedFinVec (id : Fin (8 * 1) → Fin (8 * 1))) (fun _ => false)]
    · exact (Nat.one_le_pow 3 d hd).trans (Nat.le_mul_of_pos_left _ (by decide))

/-- Cube-parameterized `elementDistinctness` one-sided approximate degree lower bound:
for every `r ≥ 1`, `elementDistinctness (320 * r ^ 3) (Nat.clog 2 (12800 * r ^ 6))` has no
one-sided `1 / 3`-approximating polynomial of degree `r ^ 2`. -/
private theorem not_hasOneSidedApprox_elementDistinctness_cube {r : ℕ} (hr : 1 ≤ r) :
    ¬ HasOneSidedApprox (r ^ 2) (1 / 3)
      (Cslib.Circuits.Boolean.elementDistinctness
        (320 * r ^ 3) (Nat.clog 2 (12800 * r ^ 6))) := fun h => by
  have hle := le_mul_cube_of_hasOneSidedApprox_elementDistinctness (t := 40 * r ^ 3)
    (b := Nat.clog 2 (12800 * r ^ 6)) (d := r ^ 2) (ε := 1 / 3)
    ((show 8 * (40 * r ^ 3) ^ 2 = 12800 * r ^ 6 by ring) ▸ Nat.le_pow_clog (by decide) _)
    (by norm_num) ((show 8 * (40 * r ^ 3) = 320 * r ^ 3 by ring).symm ▸ h)
  have : 1 ≤ r ^ 6 := Nat.one_le_pow 6 r hr
  ring_nf at hle
  omega

/-! ### Part 3: Breaking the Minsky–Papert barrier for depth-3 `AC⁰` -/

/-- Number of inner blocks (`320 * r ^ 3`) in each element-distinctness instance of `bmpFunc r`. -/
@[expose] def bmpBlocks (r : ℕ) : ℕ := 320 * r ^ 3

/-- Bit width (`⌈log₂ (12800 * r ^ 6)⌉`) of each block in `bmpFunc r`. -/
@[expose] def bmpBitWidth (r : ℕ) : ℕ := Nat.clog 2 (12800 * r ^ 6)

/-- Outer `OR` fan-in (`r ^ 2 + 1`) of `bmpFunc r`. -/
@[expose] def bmpOuterFanIn (r : ℕ) : ℕ := r ^ 2 + 1

/-- Total input bit length `(r ^ 2 + 1) * (320 * r ^ 3 * ⌈log₂ (12800 * r ^ 6)⌉)` of `bmpFunc r`,
growing as `Θ(r ^ 5 * log r)`. -/
@[expose] def bmpInputLen (r : ℕ) : ℕ := bmpOuterFanIn r * (bmpBlocks r * bmpBitWidth r)

/-- Explicit polynomial-size depth-3 `AC⁰` variant
`OR_{r^2 + 1} ∘ ED_{320 r^3, ⌈log₂(12800 r^6)⌉}` (not read-once) on `Θ(r ^ 5 * log r)` bits,
achieving threshold degree `Ω((n / log n) ^ (2 / 5))` and breaking Minsky–Papert's
`Ω(n ^ (1 / 3))` barrier via Sherstov's hardness amplification [Sherstov2018Breaking] (this is
the polynomial-size `OR ∘ ED` variant rather than the paper's iterative depth-`k` size-`n`
read-once `NOR`-tree headline `Ω(n ^ ((k - 1) / (2 k - 1)))`; see `## Scope`). -/
@[expose] def bmpFunc (r : ℕ) : BooleanFunction (bmpInputLen r) :=
  orComp (bmpOuterFanIn r)
    (Cslib.Circuits.Boolean.elementDistinctness (bmpBlocks r) (bmpBitWidth r))

/-- Bit-encoded slice function for `bmpLang`: equals `bmpFunc r` at length `bmpInputLen r`
(`r ≥ 1`) and `false` at all other lengths. -/
private noncomputable def bmpSlice (n : ℕ) : BitString n → Bool :=
  open Classical in
  if h : ∃ r : ℕ, 1 ≤ r ∧ bmpInputLen r = n then
    fun x => bmpFunc (Nat.find h) (fun i => x (Fin.cast (Nat.find_spec h).2 i))
  else fun _ => false

/-- The explicit depth-3 `AC⁰` language whose slices at lengths `bmpInputLen r` (`r ≥ 1`) are
`bmpFunc r`. -/
noncomputable def bmpLang : Language Bool :=
  Language.ofSlices bmpSlice

private theorem bmpBitWidth_pos {r : ℕ} (hr : 1 ≤ r) : 1 ≤ bmpBitWidth r := by
  have := Nat.one_le_pow 6 r hr
  exact (Nat.lt_clog_iff_pow_lt (by decide)).2 (by omega)

/-- `bmpInputLen` is strictly increasing on positive parameters `r ≥ 1`. -/
private theorem bmpInputLen_strictMono_of_pos {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (h : r₁ < r₂) :
    bmpInputLen r₁ < bmpInputLen r₂ :=
  lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (show r₁ ^ 2 + 1 < r₂ ^ 2 + 1 from by nlinarith)
      (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hr₁)) (bmpBitWidth_pos hr₁)))
    (Nat.mul_le_mul_left _ <| Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le 3))
      (Nat.clog_mono_right 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le 6))))

/-- At every positive parameter `r ≥ 1`, `bmpLang.slice (bmpInputLen r)` equals `bmpFunc r`. -/
theorem bmpLang_slice_eq {r : ℕ} (hr : 1 ≤ r) :
    bmpLang.slice (bmpInputLen r) = bmpFunc r := by
  classical
  have hex : ∃ r' : ℕ, 1 ≤ r' ∧ bmpInputLen r' = bmpInputLen r := ⟨r, hr, rfl⟩
  have hspec := Nat.find_spec hex
  have hreq : Nat.find hex = r := le_antisymm (Nat.find_min' hex ⟨hr, rfl⟩) <| not_lt.1 fun hlt =>
    (bmpInputLen_strictMono_of_pos hspec.1 hlt).ne hspec.2
  rw [bmpLang, Language.slice_ofSlices, bmpSlice, dite_eq_left hex]
  have hcast : ∀ (r' : ℕ) (hc : bmpInputLen r' = bmpInputLen r), r' = r →
      (fun x : BitString (bmpInputLen r) => bmpFunc r' fun i => x (Fin.cast hc i)) = bmpFunc r
    | _, _, rfl => rfl
  exact hcast (Nat.find hex) hspec.2 hreq

/-- Exact sign-degree dual certificate (`Cslib.BooleanAnalysis.HasSignDual`) for `bmpFunc r` at
degree `r ^ 2` (`r ≥ 1`). -/
theorem exists_hasSignDual_bmpFunc {r : ℕ} (hr : 1 ≤ r) :
    ∃ Φ : BitString (bmpInputLen r) → ℝ,
      Cslib.BooleanAnalysis.HasSignDual (r ^ 2) (bmpFunc r) Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_hasSignDual_norComp_of_not_hasOneSidedApprox
    (show 1 ≤ bmpOuterFanIn r from Nat.succ_pos _)
    (not_hasOneSidedApprox_elementDistinctness_cube hr)
  have hterm (x : BitString (bmpInputLen r)) :
      signVal (bmpFunc r x) * (-Φ x) = signVal (!(bmpFunc r x)) * Φ x := by
    rw [signVal_not, neg_mul, mul_neg]
  exact ⟨fun x => -Φ x, Cslib.BooleanAnalysis.hasSignDual_iff.2
    ⟨(show min (bmpOuterFanIn r) (r ^ 2 + 1) - 1 = r ^ 2 by simp [bmpOuterFanIn]) ▸
        hΦ.pureHighDegree.neg,
      fun x => (hterm x).symm ▸ hΦ.nonneg x, (sum_congr rfl fun x _ => hterm x).symm ▸ hΦ.sum_pos⟩⟩

/-- **Threshold-degree lower bound for `bmpFunc r`**
[Sherstov2018Breaking]: for every `r ≥ 1`, no polynomial threshold
function of degree at most `r ^ 2` computes `bmpFunc r` (on `Θ(r ^ 5 * log r)` bits, giving
`deg_±(bmpFunc r) > r ^ 2 = Ω((n / log n) ^ (2 / 5))`). -/
theorem not_isPTF_bmpFunc {r : ℕ} (hr : 1 ≤ r) : ¬ IsPTF (r ^ 2) (bmpFunc r) :=
  let ⟨_, hΦ⟩ := exists_hasSignDual_bmpFunc hr
  hΦ.not_isPTF

/-- Positive (`pos = true`) or negated (`pos = false`) input literal circuit over
`Cslib.Circuits.Boolean.Unbounded.signature`. -/
private def litCircuit {n : ℕ} (idx : Fin n) (pos : Bool) :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1 :=
  if pos then Cslib.Circuits.Circuit.wiring _ (fun _ => idx)
  else Cslib.Circuits.Circuit.oneGate (σ := Cslib.Circuits.Boolean.Unbounded.signature) .not
    (fun _ => idx)

private theorem eval_litCircuit {n : ℕ} (idx : Fin n) (pos : Bool) (z : BitString n) :
    (litCircuit idx pos).eval Cslib.Circuits.Boolean.Unbounded.interpretation z 0 =
      decide (z idx = pos) := by
  cases pos <;> cases h : z idx <;> simp [litCircuit, h]

private theorem depthWith_litCircuit_le {n : ℕ} (idx : Fin n) (pos : Bool) :
    (litCircuit idx pos).depthWith Cslib.Circuits.Boolean.Unbounded.andOrCost ≤ 0 := by
  cases pos <;> circuit_bound [litCircuit, Cslib.Circuits.Boolean.Unbounded.andOrCost_not]

private theorem depth_litCircuit_le {n : ℕ} (idx : Fin n) (pos : Bool) :
    (litCircuit idx pos).depth ≤ 1 := by
  cases pos <;> circuit_bound [litCircuit]

private theorem size_litCircuit_le {n : ℕ} (idx : Fin n) (pos : Bool) :
    (litCircuit idx pos).size ≤ 1 := by
  cases pos <;> circuit_bound [litCircuit]

/-- Depth, AND/OR depth, and size bounds for composing a single unbounded-fan-in gate `op` over a
parallel tuple `Circuit.pi cs` of single-output subcircuits. -/
private theorem oneGate_comp_pi_bounds {n D₁ D₂ B : ℕ}
    (op : Cslib.Circuits.Boolean.Unbounded.Op)
    (cs : Fin op.arity → Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1)
    (h1 : ∀ j, (cs j).depthWith Cslib.Circuits.Boolean.Unbounded.andOrCost ≤ D₁)
    (h2 : ∀ j, (cs j).depth ≤ D₂) (h3 : ∀ j, (cs j).size ≤ B) :
    let G := (Cslib.Circuits.Circuit.oneGate (σ := Cslib.Circuits.Boolean.Unbounded.signature) op
      id).comp (Cslib.Circuits.Circuit.pi cs)
    G.depthWith Cslib.Circuits.Boolean.Unbounded.andOrCost ≤
        Cslib.Circuits.Boolean.Unbounded.andOrCost op + D₁ ∧
      G.depth ≤ 1 + D₂ ∧
      G.size ≤ op.arity * B + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> circuit_bound

/-- Depth-2 `AND ∘ OR` unbounded fan-in circuit for `elementDistinctness K b` read through an
arbitrary wire map `wire : Fin K → Fin b → Fin n`, of size at most
`K ^ 2 * 2 ^ b * (2 * b + 1) + 1`. -/
private theorem exists_depth_two_circuit_elementDistinctness {n K b : ℕ}
    (wire : Fin K → Fin b → Fin n) :
    ∃ C : Circuit Unbounded.signature n 1,
      (∀ x : BitString n, C.eval Unbounded.interpretation x 0 = true ↔
        elementDistinctness K b
          (fun p => x (wire (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)) = true) ∧
      C.depthWith Unbounded.andOrCost ≤ 2 ∧ C.depth ≤ 3 ∧
      C.size ≤ K ^ 2 * 2 ^ b * (2 * b + 1) + 1 := by
  classical
  let clauseLits (i j : Fin K) (v : BitString b) (t : Fin (b + b)) :
      Circuit Unbounded.signature n 1 :=
    litCircuit (Sum.elim (wire i) (wire j) ((finSumFinEquiv (m := b) (n := b)).symm t))
      (!(v (Sum.elim id id ((finSumFinEquiv (m := b) (n := b)).symm t))))
  let clauseC (i j : Fin K) (v : BitString b) :=
    (Circuit.oneGate (σ := Unbounded.signature) (.or (b + b)) id).comp
      (Circuit.pi (clauseLits i j v))
  let PairIdx := {p : Fin K × Fin K // p.1 ≠ p.2} × BitString b
  set midCard := Fintype.card PairIdx
  let eMid : Fin midCard ≃ PairIdx := (Fintype.equivFin PairIdx).symm
  let edC := (Circuit.oneGate (σ := Unbounded.signature) (.and midCard) id).comp
    (Circuit.pi fun t => clauseC (eMid t).1.val.1 (eMid t).1.val.2 (eMid t).2)
  have hclause_eval (i j : Fin K) (v : BitString b) (x : BitString n) :
      (clauseC i j v).eval Unbounded.interpretation x 0 = true ↔
        (∃ l : Fin b, x (wire i l) ≠ v l) ∨ (∃ l : Fin b, x (wire j l) ≠ v l) := by
    simp only [clauseC, circuit_simps, Unbounded.interpretation_or, id, decide_eq_true_eq]
    rw [(finSumFinEquiv (m := b) (n := b)).surjective.exists, Sum.exists]
    simp only [clauseLits, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, id_eq,
      eval_litCircuit, decide_eq_true_eq, Bool.eq_not]
  have hclause_b (i j v) := oneGate_comp_pi_bounds (.or (b + b)) (clauseLits i j v)
    (fun _ => depthWith_litCircuit_le _ _) (fun _ => depth_litCircuit_le _ _)
    (fun _ => size_litCircuit_le _ _)
  have hmid_le : midCard ≤ K ^ 2 * 2 ^ b := by
    simpa only [midCard, PairIdx, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, sq] using
      Nat.mul_le_mul_right (2 ^ b) (Fintype.card_subtype_le fun p : Fin K × Fin K => p.1 ≠ p.2)
  have hed_b := oneGate_comp_pi_bounds (.and midCard)
    (fun t => clauseC (eMid t).1.val.1 (eMid t).1.val.2 (eMid t).2)
    (fun t => (hclause_b _ _ _).1) (fun t => (hclause_b _ _ _).2.1) (fun t => (hclause_b _ _ _).2.2)
  refine ⟨edC, fun x => ?_,
    hed_b.1.trans (by simp [Unbounded.andOrCost_and, Unbounded.andOrCost_or]), hed_b.2.1,
    hed_b.2.2.trans (Nat.add_le_add_right
      (Nat.mul_le_mul hmid_le (show (b + b) * 1 + 1 ≤ 2 * b + 1 from by omega)) 1)⟩
  simp only [edC, circuit_simps, Unbounded.interpretation_and, id, decide_eq_true_eq, hclause_eval,
    elementDistinctness, eMid.forall_congr_left, Equiv.apply_symm_apply, PairIdx, Prod.forall,
    Subtype.forall]
  refine ⟨fun hall i j hij => by_contra fun hne => ?_, fun hinj i j hne v => by_contra fun h => ?_⟩
  · exact (hall i j hne fun l => x (wire i l)).elim (fun ⟨_, hl⟩ => hl rfl) fun ⟨l, hl⟩ =>
      hl (by simpa only [block, Equiv.symm_apply_apply] using (congrFun hij l).symm)
  · push Not at h
    exact hne (hinj (funext fun l => by simp only [block, Equiv.symm_apply_apply, h.1 l, h.2 l]))

/-- Constant Boolean functions are computed within the `bmpFunc` depth-3 circuit resource bounds. -/
private theorem exists_depth_three_circuit_const {n : ℕ} (b : Bool) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single fun _ => b) ∧
      C.depthWith Unbounded.andOrCost ≤ 3 ∧ C.depth ≤ 4 ∧ C.size ≤ 4 * n ^ 4 + 1 :=
  ⟨Unbounded.constCircuit (Signature.Hom.id _) b,
    fun x => funext fun o => Unbounded.eval_constCircuit (φ := Signature.Hom.id _) b x o,
    by cases b <;> simp [Unbounded.constCircuit],
    (Unbounded.depth_constCircuit_le (φ := Signature.Hom.id _) b).trans (by omega),
    (Unbounded.size_constCircuit (φ := Signature.Hom.id _) b).le.trans (Nat.le_add_left 1 _)⟩

/-- **Explicit polynomial-size depth-3 `OR ∘ AND ∘ OR` circuit for `bmpFunc r`**:
for every `r : ℕ`, `bmpFunc r` is computed by an unbounded fan-in circuit over
`Cslib.Circuits.Boolean.Unbounded.signature` of AND/OR depth at most `3`, total gate depth
(counting negations) at most `4`, and size at most `4 * (bmpInputLen r) ^ 4 + 1`. -/
theorem exists_depth_three_circuit_bmpFunc (r : ℕ) :
    ∃ C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (bmpInputLen r) 1,
      C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
        (Cslib.Circuits.single (bmpFunc r)) ∧
      C.depthWith Cslib.Circuits.Boolean.Unbounded.andOrCost ≤ 3 ∧
      C.depth ≤ 4 ∧
      C.size ≤ 4 * (bmpInputLen r) ^ 4 + 1 := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact (show bmpFunc 0 = fun _ => true from funext fun _ =>
      decide_eq_true ⟨⟨0, by simp [bmpOuterFanIn]⟩,
        decide_eq_true fun i => Fin.elim0 (by simpa [bmpBlocks] using i)⟩).symm ▸
      exists_depth_three_circuit_const true
  let m := bmpOuterFanIn r
  let K := bmpBlocks r
  let b := bmpBitWidth r
  set n := bmpInputLen r
  have hb_pos : 1 ≤ b := bmpBitWidth_pos hr
  choose edC hed_eval hed_dw hed_d hed_sz using fun a : Fin m =>
    exists_depth_two_circuit_elementDistinctness (n := n) (K := K) (b := b)
      fun i l => finProdFinEquiv (a, finProdFinEquiv (i, l))
  have h2b_le : 2 ^ b ≤ K ^ 2 := by
    have hpred : 2 ^ (b - 1) < 12800 * r ^ 6 :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).1 (Nat.sub_lt hb_pos one_pos)
    have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb_pos]
    have hKsq : K ^ 2 = 102400 * r ^ 6 := show (320 * r ^ 3) ^ 2 = _ from by ring
    omega
  have hC_b := oneGate_comp_pi_bounds (.or m) edC hed_dw hed_d hed_sz
  let C := (Circuit.oneGate (σ := Unbounded.signature) (.or m) id).comp (Circuit.pi edC)
  refine ⟨C, fun x => funext fun o => ?_,
    hC_b.1.trans (by simp [Unbounded.andOrCost_or]), hC_b.2.1, ?_⟩
  · rw [Subsingleton.elim o 0, single_apply, Bool.eq_iff_iff]
    simp only [C, circuit_simps, Unbounded.interpretation_or, id, decide_eq_true_eq, hed_eval,
      bmpFunc, orComp, Prod.mk.eta, Equiv.apply_symm_apply, K, b]
    rfl
  · have hK_le : K ≤ n :=
      (Nat.le_mul_of_pos_right K (Nat.mul_pos (show 0 < m from Nat.succ_pos _) hb_pos)).trans_eq
        (show K * (m * b) = m * (K * b) from by ring)
    have hm_le : m ≤ n ^ 4 :=
      (Nat.le_mul_of_pos_right m (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow 3 r hr))
        hb_pos)).trans (Nat.le_self_pow (by decide) n)
    have hterm : m * (K ^ 2 * 2 ^ b * (2 * b + 1)) ≤ 3 * n ^ 4 :=
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2b_le) (by omega))).trans_eq
        (show m * (K ^ 2 * K ^ 2 * (3 * b)) = 3 * n * K ^ 3 from
          show _ = 3 * (m * (K * b)) * K ^ 3 from by ring)).trans <|
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK_le 3)).trans_eq (by ring)
    exact (show C.size ≤ m * (K ^ 2 * 2 ^ b * (2 * b + 1)) + m + 1 by
      simpa only [mul_add, mul_one] using hC_b.2.2).trans (show _ ≤ 4 * n ^ 4 + 1 from by omega)

private theorem exists_depth_three_circuit_bmpFunc_cast {r n : ℕ} (hlen : bmpInputLen r = n) :
    ∃ C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1,
      C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
        (Cslib.Circuits.single fun x => bmpFunc r (fun i => x (Fin.cast hlen i))) ∧
      C.depthWith Cslib.Circuits.Boolean.Unbounded.andOrCost ≤ 3 ∧
      C.depth ≤ 4 ∧
      C.size ≤ 4 * n ^ 4 + 1 := by
  subst hlen
  exact exists_depth_three_circuit_bmpFunc r

private theorem exists_depth_three_circuit_bmpSlice (n : ℕ) :
    ∃ C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1,
      C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
        (Cslib.Circuits.single (bmpLang.slice n)) ∧
      C.depthWith Cslib.Circuits.Boolean.Unbounded.andOrCost ≤ 3 ∧
      C.depth ≤ 4 ∧
      C.size ≤ 4 * n ^ 4 + 1 := by
  classical
  rw [bmpLang, Language.slice_ofSlices, bmpSlice]
  split_ifs with h
  · exact exists_depth_three_circuit_bmpFunc_cast (Nat.find_spec h).2
  · exact exists_depth_three_circuit_const false

/-- `bmpLang` is decided by polynomial-size unbounded fan-in circuits of AND/OR depth at most `3`
(`bmpLang ∈ AC0Depth 3`). -/
theorem bmpLang_mem_AC0Depth_three : bmpLang ∈ Cslib.Circuits.Boolean.AC0Depth 3 :=
  ⟨fun n => 4 * n ^ 4 + 1, by fun_prop, fun n =>
    let ⟨C, hcomp, hdw, _, hsz⟩ := exists_depth_three_circuit_bmpSlice n
    ⟨C, hcomp, hdw, hsz⟩⟩

/-- `bmpLang` is decided by polynomial-size unbounded fan-in circuits of gate depth at most `4`
(counting input negations, `bmpLang ∈ AC0GateDepth 4`). -/
theorem bmpLang_mem_AC0GateDepth_four : bmpLang ∈ Cslib.Circuits.Boolean.AC0GateDepth 4 :=
  ⟨fun n => 4 * n ^ 4 + 1, by fun_prop, fun n =>
    let ⟨C, hcomp, _, hd, hsz⟩ := exists_depth_three_circuit_bmpSlice n
    ⟨C, hcomp, hd, hsz⟩⟩

private theorem not_forall_isPTF_bmpLang {D : ℕ → ℕ}
    (hD : ∃ r : ℕ, 1 ≤ r ∧ D (bmpInputLen r) ≤ r ^ 2) :
    ¬ ∀ n, IsPTF (D n) (bmpLang.slice n) := fun hall =>
  let ⟨r, hr, hDr⟩ := hD
  not_isPTF_bmpFunc hr ((bmpLang_slice_eq hr ▸ hall (bmpInputLen r)).mono hDr)

private theorem le_bmpInputLen {r : ℕ} (hr : 1 ≤ r) : r ≤ bmpInputLen r :=
  (show r ≤ r ^ 2 + 1 from by nlinarith).trans <|
    Nat.le_mul_of_pos_right _ <|
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hr)) (bmpBitWidth_pos hr)

/-- **Breaking every `O(n ^ α)` threshold-degree bound for `α < 2 / 5`**
[Sherstov2018Breaking]: for every exponent `α < 2 / 5` and constant `C : ℝ`, no polynomial
threshold function family of degree `D n ≤ C * n ^ α` (for all large `n`) computes the depth-3
`AC⁰` language `bmpLang ∈ AC0Depth 3`. -/
theorem not_forall_isPTF_bmpLang_of_lt_two_fifths {α C : ℝ} (hα : α < 2 / 5)
    {D : ℕ → ℕ} (hD : ∃ N : ℕ, ∀ n ≥ N, (D n : ℝ) ≤ C * (n : ℝ) ^ α) :
    ¬ ∀ n, IsPTF (D n) (bmpLang.slice n) := by
  obtain ⟨N, hN⟩ := hD
  set β : ℝ := max α 0
  set C' : ℝ := max C 1
  set b : ℝ := (2 : ℝ) ^ (2 - 5 * β)
  have hb : 1 < b := Real.one_lt_rpow (by norm_num)
    (by linarith [max_lt hα (by norm_num : (0 : ℝ) < 2 / 5)])
  obtain ⟨k, hkN, hk_lt⟩ := ((Filter.eventually_ge_atTop (max N 1)).and
    (((tendsto_pow_const_div_const_pow_of_one_lt 1 hb).const_mul (C' * 12800)).eventually
      (mul_zero (C' * 12800) ▸ (Iio_mem_nhds one_pos : ∀ᶠ y : ℝ in nhds 0, y < 1)))).exists
  have hk1 : 1 ≤ k := (le_max_right N 1).trans hkN
  set r : ℕ := 2 ^ k
  have hr : 1 ≤ r := Nat.one_le_two_pow
  have hlen_le : bmpInputLen r ≤ 12800 * k * 2 ^ (5 * k) :=
    (Nat.mul_le_mul ((Nat.add_le_add_left (Nat.one_le_pow 2 r hr) _).trans_eq (two_mul _).symm)
      (Nat.mul_le_mul_left _ <| show bmpBitWidth r ≤ 20 * k from
        (Nat.clog_le_iff_le_pow (by decide)).2 <|
          (Nat.mul_le_mul_right _ (by decide : 12800 ≤ 2 ^ 14)).trans <| by
            rw [← pow_mul, mul_comm k 6, ← pow_add]
            exact Nat.pow_le_pow_right (by decide) (by omega))).trans_eq <| by
      rw [show 2 * r ^ 2 * (bmpBlocks r * (20 * k)) = 12800 * k * r ^ 5 from
        show 2 * r ^ 2 * (320 * r ^ 3 * (20 * k)) = _ from by ring, ← pow_mul, mul_comm k 5]
  have hpow : ((2 : ℝ) ^ (5 * k)) ^ β * b ^ k = ((r ^ 2 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast 2 (5 * k), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast b k, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    simp only [r, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast 2]
    congr 1
    push_cast
    ring
  have hk_mul : C' * (12800 * (k : ℝ)) ≤ b ^ k :=
    ((div_lt_one (by positivity)).1 <| by
      simpa only [pow_one, ← mul_div_assoc, mul_assoc] using hk_lt).le
  have hDr_le : (D (bmpInputLen r) : ℝ) ≤ ((r ^ 2 : ℕ) : ℝ) :=
    calc (D (bmpInputLen r) : ℝ)
        ≤ C' * ((bmpInputLen r : ℕ) : ℝ) ^ β :=
          (hN _ (((le_max_left N 1).trans hkN).trans
            (Nat.lt_two_pow_self.le.trans (le_bmpInputLen hr)))).trans <|
            mul_le_mul (le_max_left C 1)
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hr.trans (le_bmpInputLen hr)))
                (le_max_left α 0))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ ≤ C' * ((12800 * (k : ℝ)) * (2 : ℝ) ^ (5 * k)) ^ β :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hlen_le) (le_max_right α 0))
            (by positivity)
      _ ≤ C' * (12800 * (k : ℝ)) * ((2 : ℝ) ^ (5 * k)) ^ β := by
          rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 12800 * k))
            (max_le (by linarith) (by norm_num))).trans_eq (Real.rpow_one _)
      _ ≤ b ^ k * ((2 : ℝ) ^ (5 * k)) ^ β := mul_le_mul_of_nonneg_right hk_mul (by positivity)
      _ = ((r ^ 2 : ℕ) : ℝ) := by rw [mul_comm, hpow]
  exact not_forall_isPTF_bmpLang ⟨r, hr, by exact_mod_cast hDr_le⟩

/-- **Shattering the Minsky–Papert `Ω(n ^ (1 / 3))` barrier for constant-depth circuits**
[Sherstov2018Breaking]: no degree-`O(n ^ (1 / 3))` polynomial threshold
function family computes the depth-3 `AC⁰` language `bmpLang ∈ AC0Depth 3`. -/
theorem not_forall_isPTF_bmpLang_one_third {C : ℝ} {D : ℕ → ℕ}
    (hD : ∃ N : ℕ, ∀ n ≥ N, (D n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    ¬ ∀ n, IsPTF (D n) (bmpLang.slice n) :=
  not_forall_isPTF_bmpLang_of_lt_two_fifths (by norm_num) hD

/-! ### Part 4: Pattern-matrix discrepancy, `PP^{cc}`, and randomized communication lifting -/

/-- **Exponentially small `2 ^ (-Ω((N / log N) ^ (2 / 5)))` discrepancy for `bmpFunc r`**
[Sherstov2018Breaking]: for every `r ≥ 1`, there exists a hard
distribution `ν` under which the `(bmpInputLen r, 4)`-pattern communication problem of `bmpFunc r`
has discrepancy at most `1 / 2 ^ (r ^ 2 + 1)`. -/
theorem exists_discrepancy_le_bmpPattern {r : ℕ} (hr : 1 ≤ r) :
    ∃ ν : PMF ((Fin (bmpInputLen r) → Fin 4 → Bool) ×
        ((Fin (bmpInputLen r) → Fin 4) × (Fin (bmpInputLen r) → Bool))),
      Cslib.Communication.discrepancy ν
        (Cslib.Communication.patternFun (bmpInputLen r) 4 (bmpFunc r)) ≤
        1 / (2 : ℝ) ^ (r ^ 2 + 1) :=
  Cslib.Communication.exists_discrepancy_patternFun_four_le_of_not_isPTF (not_isPTF_bmpFunc hr)

/-- **Weakly unbounded-error (`PP^{cc}`) lower bound for `bmpFunc r`**
[Sherstov2018Breaking]: any public-coin randomized protocol of depth `c`
computing `patternFun (bmpInputLen r) 4 (bmpFunc r)` with error at most `1 / 2 - γ` satisfies
`2 * γ * 2 ^ (r ^ 2 + 1) ≤ 2 ^ c`. -/
theorem two_mul_pow_le_of_solves_bmpPattern {r c : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    {μ : Cslib.Communication.PublicCoin (Fin (bmpInputLen r) → Fin 4 → Bool)
      ((Fin (bmpInputLen r) → Fin 4) × (Fin (bmpInputLen r) → Bool)) Bool}
    (hμ : μ.Solves (1 / 2 - γ)
      (fun x y b => Cslib.Communication.patternFun (bmpInputLen r) 4 (bmpFunc r) x y = b)
      Set.univ Set.univ)
    (hc : μ.depth ≤ c) :
    2 * γ * (2 : ℝ) ^ (r ^ 2 + 1) ≤ (2 : ℝ) ^ c :=
  Cslib.Communication.PublicCoin.two_mul_pow_le_of_discrepancy_le_inv_two_pow
    (exists_discrepancy_le_bmpPattern hr) hμ hc

/-- **Public-coin bounded-error randomized communication complexity `Ω((N / log N) ^ (2 / 5))` for
`bmpFunc r`** [Sherstov2018Breaking] (surpassing
`PatternMatrix.patternFun_tribes_publicCoin_lower_bound`'s `Ω(N ^ (1 / 3))` bound). -/
theorem publicCoin_ecomplexity_bmpPattern_ge (r : ℕ) :
    ((r ^ 2 : ℕ) : ℕ∞) ≤
      Cslib.Communication.PublicCoin.ecomplexityFun (1 / 3)
        (Cslib.Communication.patternFun (bmpInputLen r) 4 (bmpFunc r)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · exact Cslib.Communication.PublicCoin.le_ecomplexityFun_of_discrepancy_le_inv_two_pow
      (exists_discrepancy_le_bmpPattern hr)

/-- **Private-coin bounded-error randomized communication complexity `Ω((N / log N) ^ (2 / 5))`
for `bmpFunc r`** [Sherstov2018Breaking]. -/
theorem privateCoin_ecomplexity_bmpPattern_ge (r : ℕ) :
    ((r ^ 2 : ℕ) : ℕ∞) ≤
      Cslib.Communication.PrivateCoin.ecomplexityFun (1 / 3)
        (Cslib.Communication.patternFun (bmpInputLen r) 4 (bmpFunc r)) :=
  (publicCoin_ecomplexity_bmpPattern_ge r).trans
    (Cslib.Communication.PublicCoin.ecomplexity_le_privateCoin ..)

end Cslib.BitString

end
