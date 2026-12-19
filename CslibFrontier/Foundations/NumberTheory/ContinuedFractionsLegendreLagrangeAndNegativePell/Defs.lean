/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Rat.Floor

/-!
# Core Definitions for Rational Continued Fractions, Continuants, and Periodic `√D` Expansions

Strictly zero-`Real`, zero-`Complex`, computable (`0` `noncomputable` public declarations)
definitions for rational continued fractions, continuants, Euclid's algorithm step counter, and
periodic Gauss–Lagrange `√D` continued fractions.

## Main definitions

* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.ratCFTail`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.ratCF`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.evalCFTail`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.evalCF`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.IsCanonicalCFTail`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.cfConvState`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.cfConvNum`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.cfConvDen`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.euclidSteps`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.quadCFStep`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.sqrtCFState`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.sqrtCFQuot`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.sqrtCFPeriodLoop`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.sqrtCFPeriod`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.sqrtCFConvState`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.sqrtCFConvNum`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.sqrtCFConvDen`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.ContinuedFractionsAndNegPell

/-! ### Rational continued fractions, continuants, and Euclid step counter -/

/-- Computable Euclidean tail expansion of a proper fraction `0 ≤ p < q` into positive partial
quotients ending in `≥ 2` whenever nonempty. -/
@[expose] def ratCFTail (p q : ℕ) : List ℕ :=
  if _h : p = 0 then []
  else (q / p) :: ratCFTail (q % p) p
termination_by p
decreasing_by exact Nat.mod_lt q (Nat.pos_of_ne_zero _h)

/-- Computable canonical simple continued fraction `[a₀; a₁, …, a_L]` of `r : ℚ`. -/
@[expose] def ratCF (r : ℚ) : ℤ × List ℕ :=
  let a₀ : ℤ := ⌊r⌋
  let f : ℚ := r - (a₀ : ℚ)
  (a₀, ratCFTail f.num.natAbs f.den)

/-- Computable evaluation of a continued-fraction tail `[a₁, …, a_L]` to `1 / (a₁ + 1 / …)`. -/
@[expose] def evalCFTail : List ℕ → ℚ
  | [] => 0
  | a :: as => ((a : ℚ) + evalCFTail as)⁻¹

/-- Computable evaluation `evalCF a₀ [a₁, …, a_L] = a₀ + 1 / (a₁ + …)` in `ℚ`. -/
@[expose] def evalCF (a₀ : ℤ) (as : List ℕ) : ℚ :=
  (a₀ : ℚ) + evalCFTail as

/-- Canonical tail predicate: all partial quotients are `≥ 1` and the final entry (if any) is
`≥ 2` (eliminating the `[…, a, 1] = […, a + 1]` ambiguity). -/
@[expose] def IsCanonicalCFTail (as : List ℕ) : Prop :=
  (∀ a ∈ as, 1 ≤ a) ∧ ∀ h : as ≠ [], 2 ≤ as.getLast h

/-- Computable continuant state `((p_{k - 1}, q_{k - 1}), (p_k, q_k))` after processing the first
`k` tail partial quotients of `[a₀; as]`. -/
@[expose] def cfConvState (a₀ : ℤ) (as : List ℕ) : ℕ → (ℤ × ℕ) × (ℤ × ℕ)
  | 0 => ((1, 0), (a₀, 1))
  | k + 1 =>
      let ((pPrev, qPrev), (pCur, qCur)) := cfConvState a₀ as k
      match as.drop k with
      | [] => ((pPrev, qPrev), (pCur, qCur))
      | a :: _ =>
          ((pCur, qCur), ((a : ℤ) * pCur + pPrev, a * qCur + qPrev))

/-- `k`-th convergent numerator `p_k : ℤ` of `[a₀; as]`. -/
@[expose] def cfConvNum (a₀ : ℤ) (as : List ℕ) (k : ℕ) : ℤ :=
  let (_, (p, _)) := cfConvState a₀ as k
  p

/-- `k`-th convergent denominator `q_k : ℕ` of `[a₀; as]`. -/
@[expose] def cfConvDen (a₀ : ℤ) (as : List ℕ) (k : ℕ) : ℕ :=
  let (_, (_, q)) := cfConvState a₀ as k
  q

/-- Computable division-step count of Euclid's algorithm on `(a, b)`. -/
@[expose] def euclidSteps (a b : ℕ) : ℕ :=
  if _h : b = 0 then 0 else 1 + euclidSteps b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _h)

/-! ### Periodic Gauss–Lagrange `√D` continued-fraction definitions -/

/-- Computable Gauss–Lagrange quadratic-irrational step on `(P_k + √D) / Q_k`, returning
`(a_k, P_{k + 1}, Q_{k + 1})`. -/
@[expose] def quadCFStep (D P Q : ℕ) : ℕ × ℕ × ℕ :=
  let a := (P + Nat.sqrt D) / Q
  let P' := a * Q - P
  (a, P', (D - P' ^ 2) / Q)

/-- `k`-th Gauss–Lagrange state `(P_k, Q_k)` of `√D`, starting at `(P_0, Q_0) = (0, 1)`. -/
@[expose] def sqrtCFState (D : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
      let (P, Q) := sqrtCFState D k
      let (_, P', Q') := quadCFStep D P Q
      (P', Q')

/-- `k`-th partial quotient `a_k = (P_k + ⌊√D⌋) / Q_k` of `√D` (`a_0 = ⌊√D⌋`). -/
@[expose] def sqrtCFQuot (D k : ℕ) : ℕ :=
  let s := sqrtCFState D k
  (s.fst + Nat.sqrt D) / s.snd

/-- Bounded fuel helper finding the least `k ≥ 1` with `Q_k = 1` (provably `≤ 2 * D`). -/
@[expose] def sqrtCFPeriodLoop (D P Q k : ℕ) : ℕ → ℕ
  | 0 => k
  | fuel + 1 =>
      let (_, P', Q') := quadCFStep D P Q
      if Q' = 1 then k + 1
      else sqrtCFPeriodLoop D P' Q' (k + 1) fuel

/-- Computable minimal period `ℓ = sqrtCFPeriod D` of the continued fraction of `√D`. -/
@[expose] def sqrtCFPeriod (D : ℕ) : ℕ :=
  sqrtCFPeriodLoop D 0 1 0 (2 * D)

/-- Computable `k`-th convergent `(p_k, q_k)` of `√D`. -/
@[expose] def sqrtCFConvState (D : ℕ) : ℕ → (ℤ × ℕ) × (ℤ × ℕ)
  | 0 => ((1, 0), ((Nat.sqrt D : ℤ), 1))
  | k + 1 =>
      let ((pPrev, qPrev), (pCur, qCur)) := sqrtCFConvState D k
      let a := sqrtCFQuot D (k + 1)
      ((pCur, qCur), ((a : ℤ) * pCur + pPrev, a * qCur + qPrev))

/-- `k`-th convergent numerator `p_k : ℤ` of `√D`. -/
@[expose] def sqrtCFConvNum (D k : ℕ) : ℤ :=
  let (_, (p, _)) := sqrtCFConvState D k
  p

/-- `k`-th convergent denominator `q_k : ℕ` of `√D`. -/
@[expose] def sqrtCFConvDen (D k : ℕ) : ℕ :=
  let (_, (_, q)) := sqrtCFConvState D k
  q

end Cslib.NumberTheory.ContinuedFractionsAndNegPell
