/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.Negligible
import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Negligible.InversePolynomial -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold

/-! # Tests for `negligible` tactic and square-root closure -/

set_option linter.privateModule false

section NegligibleTacticTests

open Cslib Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal ENNReal

variable {ε δ : ℕ → ℝ≥0} {Q R : ℕ → ℕ}

/-! ### Direct `negligible` closure: dyadic, polynomial, birthday, shifts, square roots, sums -/

example : Negligible (fun n => ((2 : ℝ≥0) ^ n)⁻¹) := by
  negligible

example : Negligible (fun n => (1 : ℝ≥0) / 2 ^ n) := by
  negligible

example : Negligible (fun n => (1 : ℝ≥0) / 2 ^ (2 * n + 1)) := by
  negligible

example (hQ : PolynomiallyBounded Q) (hε : Negligible ε) :
    Negligible (fun n => (Q n : ℝ≥0) * ε n + ε n * (Q n + 3 : ℝ≥0)) := by
  negligible

example (hQ : PolynomiallyBounded Q) :
    Negligible (fun n => (Q n : ℝ≥0) ^ 2 / 2 ^ n + (Q n : ℝ≥0) ^ 2 / (2 * (2 : ℝ≥0) ^ n)) := by
  negligible

example (hQ : PolynomiallyBounded Q) :
    Negligible (fun n =>
      ((Q n).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ + ((Q n).choose 2 : ℝ≥0) / 2 ^ n) := by
  negligible

example (hε : Negligible ε) :
    Negligible (fun n =>
      (5 : ℝ≥0) * ε (n + 1) + ε (1 + n) / 3 + ε (2 * n) + ε (n / 2)) := by
  negligible

example (hQ : PolynomiallyBounded Q) (hε : Negligible ε) :
    Negligible (fun n => NNReal.sqrt ((Q n + 1 : ℝ≥0) * ε n) + (3 / 4 : ℝ≥0) ^ n) := by
  negligible

example (hQ : PolynomiallyBounded Q) (hε : Negligible ε) :
    Negligible (fun n => ∑ _i ∈ Finset.range (Q n), ε n) := by
  negligible

private noncomputable def testHidingError (out src : ℕ) : ℝ≥0 :=
  NNReal.sqrt ((2 : ℝ≥0) ^ out / 2 ^ src)

example {f : ℕ → ℝ≥0} {out src : ℕ → ℕ} (h : Bool → Negligible ε)
    (hmargin : ∀ᶠ n in Filter.atTop, out n + 2 * n ≤ src n)
    (hle : ∀ n, f n ≤ ε n + (Q n : ℝ≥0) * testHidingError (out n) (src n))
    (hQ : PolynomiallyBounded Q) :
    Negligible f := by
  have _ := h
  have := negligible_sqrt_pow_two_div_pow_two hmargin
  negligible [testHidingError] using hle

example {g : Bool → ℕ → ℝ≥0} {f : ℕ → ℝ≥0} (h : ∀ b, Negligible (g b))
    (hle : ∀ n, f n ≤ g false n + g true n) :
    Negligible f := by
  negligible using hle

/-- A polynomial bound on `f + g` rewrites outside, but not inside, the negligible leaf
`((f n + g n + 2 ^ n : ℕ) : ℝ≥0)⁻¹`. -/
example {f g : ℕ → ℕ} (hp : PolynomiallyBounded (fun n => f n + g n))
    (hinv : Negligible fun n => ((f n + g n + 2 ^ n : ℕ) : ℝ≥0)⁻¹) :
    Negligible fun n =>
      ((f n + g n : ℕ) : ℝ≥0) * ((f n + g n + 2 ^ n : ℕ) : ℝ≥0)⁻¹ := by
  negligible

/-- Pointwise maxima of negligible bounds (including composite game leaves) close directly and
through `negligible using`. -/
example {g₁ g₂ : ℕ → Game} {f : ℕ → ℝ≥0}
    (hadv : Negligible fun n => Game.advantage (g₁ n) (g₂ n)) (hδ : Negligible δ)
    (hle : ∀ n, f n ≤ max (Game.advantage (g₁ n) (g₂ n)) (δ n)) :
    Negligible (fun n => max (Game.advantage (g₁ n) (g₂ n)) (δ n)) ∧ Negligible f :=
  ⟨by negligible, by negligible using hle⟩

/-- Local `let` polynomial hypotheses match inside truncated subtraction `-` and `Nat.choose`. -/
example {base : ℕ → ℕ} {f : ℕ → ℝ≥0} (hε : Negligible ε) (hQ : PolynomiallyBounded base)
    (hle : ∀ n, f n ≤ (((base n + (base n - 1)).choose 2 : ℕ) : ℝ≥0) * ε n) : Negligible f := by
  let budget := base
  have _ : PolynomiallyBounded budget := hQ
  have hle' : ∀ n, f n ≤ (((budget n + (budget n - 1)).choose 2 : ℕ) : ℝ≥0) * ε n := hle
  negligible using hle'

/-! ### Local `let` definitions and unary `ComputableInPolyTime` certificates -/

example (c d : ℕ) (hε : Negligible ε) :
    let Q := fun n => c * (n + 2) ^ d
    Negligible (fun n => (Q n : ℝ≥0) ^ 2 / (2 * (2 : ℝ≥0) ^ n) + (Q n : ℝ≥0) * ε n) := by
  intro Q
  negligible

private abbrev UnaryCert (f : ℕ → ℕ) : Prop :=
  ComputableInPolyTime f encUnary encUnary

private abbrev UnaryCertPair (f g : ℕ → ℕ) : Prop :=
  UnaryCert f ∧ ComputableInPolyTime g encUnary encUnary

example (hQ : ComputableInPolyTime Q encUnary encUnary) (hε : Negligible ε) :
    Negligible (fun n => (2 * Q n : ℝ≥0) / 2 ^ n + (Q n : ℝ≥0) * ε n) := by
  negligible

example {P : ℕ → ℕ} (hQ : UnaryCert Q) (hPR : UnaryCertPair P R) (hε : Negligible ε) :
    Negligible (fun n => (2 * Q n + P n : ℝ≥0) / 2 ^ n + (R n : ℝ≥0) * ε n) := by
  negligible

/-! ### Pointwise upper bounds (`negligible using hle`) in `ℝ≥0` and `ℝ` -/

example {f : ℕ → ℝ≥0} (hQ : PolynomiallyBounded Q) (hε : Negligible ε)
    (hle : ∀ n, f n ≤ (Q n : ℝ≥0) * ε n + (1 : ℝ≥0) / 2 ^ n) :
    Negligible f := by
  negligible using hle

example {g₁ g₂ : ℕ → Game} (hQ : PolynomiallyBounded Q) (hε : Negligible ε)
    (hle : ∀ n, (Game.advantage (g₁ n) (g₂ n) : ℝ) ≤
      (Q n : ℝ) * (ε n : ℝ) + 1 / (2 : ℝ) ^ n) :
    Negligible (fun n => Game.advantage (g₁ n) (g₂ n)) := by
  negligible using hle

example {g : ℕ → Game} (hQ : PolynomiallyBounded Q) (hR : PolynomiallyBounded R)
    (hε : Negligible ε) (hδ : Negligible δ)
    (hle : ∀ n, (g n true).toReal ≤
      (Q n : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) + ((2 : ℝ) ^ n)⁻¹ +
        Real.sqrt (((R n + 1 : ℕ) : ℝ) * (ε n : ℝ)) + (δ n : ℝ)) :
    Negligible (fun n => Game.succProbability (g n)) := by
  negligible using hle

/-! ### Multiple `def` game-advantage leaves (no deep `whnf` unfolding across distinct games) -/

private noncomputable def testBindGameA (D : ℕ → Bool × Bool → PMF Bool) (bit : Bool) (n : ℕ) :
    Game :=
  (PMF.pure false).bind fun x =>
    (PMF.pure true).bind fun y =>
      (PMF.pure bit).bind fun z =>
        D n (x ^^ bit, y ^^ z)

private noncomputable def testBindGameB (D : ℕ → Bool × Bool → PMF Bool) (bit : Bool) (n : ℕ) :
    Game :=
  (PMF.pure true).bind fun x =>
    (PMF.pure false).bind fun y =>
      D n (x, y ^^ bit)

set_option maxHeartbeats 25000 in
-- Verify `negligible` matches game leaves at `.instances` transparency without unfolding `def`s.
example (D₁ D₂ : Bool → ℕ → Bool × Bool → PMF Bool) {target : Bool → ℕ → Game}
    (h₀ : Negligible fun n =>
      Game.advantage (testBindGameA (fun m p => D₁ false m p) false n)
        (testBindGameB (fun m p => D₁ false m p) false n))
    (h₁ : Negligible fun n =>
      Game.advantage (testBindGameA (fun m p => D₂ false m p) false n)
        (testBindGameB (fun m p => D₂ false m p) false n))
    (h₂ : Negligible fun n =>
      Game.advantage (testBindGameA (fun m p => D₂ true m p) true n)
        (testBindGameB (fun m p => D₂ true m p) true n))
    (h₃ : Negligible fun n =>
      Game.advantage (testBindGameA (fun m p => D₁ true m p) true n)
        (testBindGameB (fun m p => D₁ true m p) true n))
    (hle : ∀ n, Game.advantage (target false n) (target true n) ≤
      Game.advantage (testBindGameA (D₁ false) false n) (testBindGameB (D₁ false) false n) +
      Game.advantage (testBindGameA (D₂ false) false n) (testBindGameB (D₂ false) false n) +
      Game.advantage (testBindGameA (D₂ true) true n) (testBindGameB (D₂ true) true n) +
      Game.advantage (testBindGameA (D₁ true) true n) (testBindGameB (D₁ true) true n)) :
    Negligible (fun n => Game.advantage (target false n) (target true n)) := by
  negligible using hle

/-! ### Eventual upper bounds (`negligible eventually hle`) in `ℝ≥0` and `ℝ` -/

example {f : ℕ → ℝ≥0} (hQ : PolynomiallyBounded Q) (hε : Negligible ε)
    (hle : ∀ᶠ n in Filter.atTop, f n ≤ ((Q n).choose 2 : ℝ≥0) / 2 ^ n + ε n) :
    Negligible f := by
  negligible eventually hle

example {g₁ g₂ : ℕ → Game} (hQ : PolynomiallyBounded Q) (hε : Negligible ε)
    (hle : ∀ᶠ n in Filter.atTop, (Game.advantage (g₁ n) (g₂ n) : ℝ) ≤
      ((Q n : ℝ) ^ 2) / (2 * (2 : ℝ) ^ n) + ((2 : ℝ) ^ n)⁻¹ + (ε n : ℝ)) :
    Negligible (fun n => Game.advantage (g₁ n) (g₂ n)) := by
  negligible eventually (by
    filter_upwards [hle] with n hn
    exact hn)

/-! ### Sibling goals stay untouched -/

set_option linter.style.multiGoal false in
example : Negligible (fun n => ((2 : ℝ≥0) ^ n)⁻¹) ∧ Nonempty ℕ := by
  constructor
  negligible
  exact ⟨0⟩

/-! ### Negative controls and diagnostics -/

example : True := by
  fail_if_success have : Negligible (fun _ => (1 : ℝ≥0)) := by negligible
  fail_if_success have : Negligible (fun n => 1 / (n + 1 : ℝ≥0)) := by negligible
  fail_if_success have : Negligible (fun n => NNReal.sqrt ((2 : ℝ≥0) ^ n / 2 ^ n)) := by negligible
  trivial

/--
error: negligible: expected a goal `Cslib.Crypto.Negligible f`, got:
  1 ≤ 2
-/
#guard_msgs in
example : 1 ≤ 2 := by
  negligible

/--
error: negligible: could not apply pointwise (`∀ n, …`) upper bound `h` to goal:
  Negligible f
Expected a bound in `ℝ≥0` (`f n ≤ B n`) or `ℝ` (`(f n : ℝ) ≤ B n`).
Application type mismatch: The argument
  h
has type
  True
but is expected to have type
  ∀ (n : ℕ), ↑(f n) ≤ ?m.3 n
in the application
  negligible_of_coe_le ?m.4 h
-/
#guard_msgs in
example {f : ℕ → ℝ≥0} (h : True) : Negligible f := by
  negligible using h

/--
error: negligible: could not apply eventually (`∀ᶠ n in Filter.atTop, …`) upper bound `h` to goal:
  Negligible f
Expected a bound in `ℝ≥0` (`f n ≤ B n`) or `ℝ` (`(f n : ℝ) ≤ B n`).
Application type mismatch: The argument
  h
has type
  True
but is expected to have type
  ∀ᶠ (n : ℕ) in Filter.atTop, ↑(f n) ≤ ?m.3 n
in the application
  negligible_of_eventually_coe_le ?m.4 h
-/
#guard_msgs in
example {f : ℕ → ℝ≥0} (h : True) : Negligible f := by
  negligible eventually h

/--
error: negligible: `fun_prop` could not close the normalized goal:
  Negligible fun n => 1
Supply missing `Negligible` or `PolynomiallyBounded` hypotheses in context, or pass an explicit upper bound with `negligible using hle` / `negligible eventually hle`.
`fun_prop` was unable to prove `Negligible fun n => 1`

Issues:
  No theorems found for `OfNat.ofNat` in order to prove `Negligible fun n => 1`
-/
#guard_msgs in
example : Negligible (fun n => (1 : ℝ≥0)) := by
  negligible

/--
error: negligible: `fun_prop` could not close the normalized goal:
  Negligible fun n => NNReal.sqrt (2 ^ n * 2⁻¹ ^ n)
Supply missing `Negligible` or `PolynomiallyBounded` hypotheses in context, or pass an explicit upper bound with `negligible using hle` / `negligible eventually hle`.
`fun_prop` was unable to prove `Negligible fun n => NNReal.sqrt (2 ^ n * 2⁻¹ ^ n)`

Issues:
  No theorems found for `HPow.hPow` in order to prove `PolynomiallyBoundedNNReal fun a => 2 ^ a`
  Failed to prove necessary assumption `2 < 1` when applying theorem `Cslib.Crypto.negligible_geometric`.
-/
#guard_msgs in
example : Negligible (fun n => testHidingError n n) := by
  negligible [testHidingError]

/-! ### Normalization fast-path and local-context completeness regressions -/

private abbrev testPow3 (n : ℕ) : ℝ≥0 := (3 : ℝ≥0) ^ n
private noncomputable abbrev testDiv (a b : ℝ≥0) : ℝ≥0 := a / b
private abbrev testPiSq (f : ℕ → ℝ≥0) : ℕ → ℝ≥0 := f ^ 2
private abbrev testOneNN : ℝ≥0 := 1

example (hε : Negligible ε) : Negligible (ε ^ 2) := by
  negligible

example (hε : Negligible ε) :
    let f : ℕ → ℝ≥0 := fun n => ε n
    Negligible (f ^ 2) := by
  intro f
  negligible

example {g : ℕ → ℝ≥0} (h1 : Negligible (fun n => ((g ^ 2) n)⁻¹)) :
    Negligible (fun n => 2 * (g n)⁻¹ ^ 2) := by
  negligible

example : Negligible (fun n => (testPow3 n)⁻¹) := by
  negligible

example : Negligible (fun n => testDiv 1 ((3 : ℝ≥0) ^ n)) := by
  negligible

example (hε : Negligible ε) : Negligible (testPiSq ε) := by
  negligible

example {g : ℕ → ℝ≥0} (h1 : Negligible (fun n => testOneNN * g n)) :
    Negligible (fun n => 2 * g n) := by
  negligible

example {g : ℕ → ℝ≥0} (h1 : Negligible (fun n => ((fun x : ℝ≥0 => x) 1) * g n)) :
    Negligible (fun n => 2 * g n) := by
  negligible

example {P : ℕ → ℕ} (hPR : UnaryCert P ∧ UnaryCert R) (hε : Negligible ε) :
    Negligible (fun n => (P n + R n : ℝ≥0) * ε n) := by
  negligible

example {P : ℕ → ℕ} (hP : UnaryCert P ∧ True) (hε : Negligible ε) :
    Negligible (fun n => (P n : ℝ≥0) * ε n) := by
  negligible

example {g h : ℕ → ℝ≥0} (hf0 : ∀ f : ℕ → ℝ≥0, (f = fun n => g n + h n) → Negligible f) :
    let f : ℕ → ℝ≥0 := fun n => g n + h n
    let _hf : Negligible f := hf0 f rfl
    Negligible (fun n => 2 * f n) := by
  intro f _hf
  negligible

example {P : ℕ → ℕ} (hp0 : ∀ p : ℕ → ℕ, (p = fun n => P n) → PolynomiallyBounded p)
    (hε : Negligible ε) :
    let p : ℕ → ℕ := fun n => P n
    let _hp : PolynomiallyBounded p := hp0 p rfl
    Negligible (fun n => (p n : ℝ≥0) * ε n) := by
  intro p _hp
  negligible

example (F : (∀ (α : Type) [Add α], α → α) → ℕ → ℝ≥0)
    (hF : Negligible (F (fun _ _ x => x + x))) :
    Negligible (F (fun _ _ x => x + x)) := by
  negligible

/-! ### Constant-left scaling heartbeat budget (`const_mul` / `mul_const`) -/

set_option maxHeartbeats 5000 in
-- Regression budget guard: constant-left scaling must stay far below the former >25k hb cliff.
example (hε : Negligible ε) (k : ℝ≥0) : Negligible fun n => k * ε n := by
  negligible

set_option maxHeartbeats 5000 in
-- Regression budget guard: direct `fun_prop` on constant-left scaling must avoid the >100k hb cliff.
example (hε : Negligible ε) (k : ℝ≥0) : Negligible fun n => k * ε n := by
  fun_prop

set_option maxHeartbeats 5000 in
-- Regression budget guard: direct `fun_prop` on `k * NNReal.sqrt (ε n)` must stay under 5k hb.
example (hε : Negligible ε) (k : ℝ≥0) : Negligible fun n => k * NNReal.sqrt (ε n) := by
  fun_prop

set_option maxHeartbeats 5000 in
-- Regression budget guard: polynomial-times-constant-times-sqrt must stay under 5k hb.
example (hQ : PolynomiallyBounded Q) (hε : Negligible ε) (k : ℝ≥0) :
    Negligible fun n => (Q n : ℝ≥0) * k * NNReal.sqrt (ε n) := by
  negligible

/-! ### Nonnegative real-exponent power (`Real.rpow`) lifting -/

example {f : ℕ → ℝ≥0} {γ : ℕ → ℝ} (hγ : Negligible fun n => (2 : ℝ≥0) ^ (-γ n))
    (hle : ∀ n, (f n : ℝ) ≤ (2 : ℝ) ^ (-γ n)) :
    Negligible f := by
  negligible using hle

example {f : ℕ → ℝ≥0} (hQ : PolynomiallyBounded Q)
    (hle : ∀ n, (f n : ℝ) ≤
      (Q n : ℝ) * (2 : ℝ) ^ (-Real.sqrt (n : ℝ)) +
        1 / (2 : ℝ) ^ Real.sqrt (n : ℝ) +
        Real.rpow (n : ℝ) (-Real.log (n : ℝ))) :
    Negligible f := by
  negligible using hle

example {f : ℕ → ℝ≥0} {c : ℝ} {e : ℕ → ℝ} (hc : 0 ≤ c)
    (hpow : Negligible fun n => c.toNNReal ^ (e n))
    (hle : ∀ᶠ n in Filter.atTop, (f n : ℝ) ≤ Real.rpow c (e n)) :
    Negligible f := by
  negligible eventually hle

example {f : ℕ → ℝ≥0} (hε : Negligible ε)
    (hle : ∀ n, (f n : ℝ) ≤ (0 : ℝ) ^ (0 : ℝ) * (ε n : ℝ)) :
    Negligible f := by
  negligible using hle

/-- Negative bases must not lift through `Real.toNNReal` inside real-exponent powers. -/
example (_hle : ∀ _n : ℕ, ((1 : ℝ≥0) : ℝ) ≤ (-1 : ℝ) ^ (2 : ℝ)) : True := by
  fail_if_success
    have : Negligible (fun _ => (1 : ℝ≥0)) := by negligible using _hle
  trivial

end NegligibleTacticTests

namespace CslibFrontierTests.NegligibleSqrt

open Cslib.Crypto
open scoped NNReal

example {ε : ℕ → ℝ≥0} (hε : Negligible ε) :
    Negligible (fun n => NNReal.sqrt (ε n)) := by
  fail_if_success (clear hε; fun_prop)
  fun_prop

example {ε δ : ℕ → ℝ≥0} (hε : Negligible ε) (hδ : Negligible δ) :
    Negligible (fun n => NNReal.sqrt (ε n + δ n)) := by fun_prop

example : Negligible (fun n => NNReal.sqrt ((1 / 4 : ℝ≥0) ^ n)) :=
  (negligible_geometric (by norm_num : (1 / 4 : ℝ≥0) < 1)).sqrt

example {ε : ℕ → ℝ≥0} (hle : ∀ n, ε n ≤ (1 / 4 : ℝ≥0) ^ n) :
    Negligible (fun n => NNReal.sqrt (ε n)) :=
  negligible_of_le (negligible_geometric (by norm_num : (1 / 4 : ℝ≥0) < 1)).sqrt
    (fun n => NNReal.sqrt_le_sqrt.mpr (hle n))

example : ∀ᶠ n : ℕ in Filter.atTop,
    (NNReal.sqrt ((1 / 4 : ℝ≥0) ^ n) : ℝ) ≤ 1 / (n + 1 : ℝ) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (negligible_geometric (by norm_num : (1 / 4 : ℝ≥0) < 1)).sqrt.eventually_le_inv_polynomial
      (p := fun n => n + 1) (by fun_prop) (by intro n; lia)

end CslibFrontierTests.NegligibleSqrt
