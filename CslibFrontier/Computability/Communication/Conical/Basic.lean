/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic

/-!
# Single-coordinate hypotheses for conical lifting

In this original argument the gadget takes Boolean values and the associated sign is
positive on true. All expectations are uniform. The finite factorization below has a
free part and two parts that fix a bit. Their squared norms are charged together.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators
noncomputable section

variable {X Y : Type}

/-- The sign convention for a gadget output. -/
@[expose] def sign (e : Bool) : ℝ := if e then 1 else -1

/-- Signed column averages with a row weight. -/
@[expose] def bias [Fintype X] (G : X → Y → Bool) (p : X → ℝ) (y : Y) : ℝ :=
  𝔼 x, p x * sign (G x y)

variable [Fintype X] [Fintype Y]

/-- Balance and the squared operator norm bound in the two orientations. -/
structure Mixing (G : X → Y → Bool) (m : ℝ) : Prop where
  /-- Row balance. -/
  row : ∀ x, (𝔼 y, sign (G x y)) = 0
  /-- Column balance. -/
  col : ∀ y, (𝔼 x, sign (G x y)) = 0
  /-- The operator from row weights to columns. -/
  left : ∀ p : X → ℝ, (𝔼 y, bias G p y ^ 2) ≤ (𝔼 x, p x ^ 2) / m ^ 4
  /-- The transposed operator. -/
  right : ∀ q : Y → ℝ, (𝔼 x, bias (flip G) q x ^ 2) ≤ (𝔼 y, q y ^ 2) / m ^ 4

/-- Data of one density and its signed averages for the local construction. -/
structure Side (p : X → ℝ) (a : Y → ℝ) (P m : ℝ) : Prop where
  /-- Nonnegative deviation. -/
  dev : 0 ≤ P
  /-- Parameter range. -/
  size : 10 ≤ m
  /-- Positivity of the density. -/
  nonneg : ∀ x, 0 ≤ p x
  /-- Normalization. -/
  mean : (𝔼 x, p x) = 1
  /-- The deviation computes the second moment. -/
  second : (𝔼 x, p x ^ 2) = 1 + P ^ 2
  /-- Absolute bias bound. -/
  bound : ∀ y, |a y| ≤ 1
  /-- Spectral bound on the bias. -/
  energy : (𝔼 y, a y ^ 2) ≤ P ^ 2 / m ^ 4

/-- A simultaneous finite factorization for both signs on every pair of lists of
nonnegative functions. A tag of 'none' is free and a fixed sign costs a factor of L. -/
@[expose] def HasSplit (G : X → Y → Bool) (L : ℝ) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (p : I → X → ℝ) (q : J → Y → ℝ),
    (∀ i x, 0 ≤ p i x) → (∀ j y, 0 ≤ q j y) →
    ∃ (Ω : Type) (_ : Fintype Ω) (tag : Ω → Option Bool) (A : Ω → I → ℝ) (B : Ω → J → ℝ),
      (∀ o i, 0 ≤ A o i) ∧ (∀ o j, 0 ≤ B o j) ∧
      (∀ i j e, (𝔼 x, 𝔼 y, (if G x y = e then (2 : ℝ) else 0) * p i x * q j y) =
        ∑ o, (if tag o = none ∨ tag o = some e then (1 : ℝ) else 0) * A o i * B o j) ∧
      (∀ i, (∑ o, (if tag o = none then (1 : ℝ) else L) * A o i ^ 2) ≤ 𝔼 x, p i x ^ 2) ∧
      (∀ j, (∑ o, (if tag o = none then (1 : ℝ) else L) * B o j ^ 2) ≤ 𝔼 y, q j y ^ 2)

end

end Cslib.Communication.Conical
