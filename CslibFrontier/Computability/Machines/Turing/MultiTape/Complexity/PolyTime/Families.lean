/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Polynomially bounded families under polynomial-time maps

A polynomial-time function on encoded pairs preserves polynomially bounded encoded lengths of
input families. The families themselves need not be computable. This is useful when transporting
witnesses or nonuniform advice through deterministic reductions.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.polynomiallyBounded_length_prod`: map two
  polynomially bounded input families through a polynomial-time function.
* `Turing.MultiTapeTM.ComputableInPolyTime.polynomiallyBounded_length_unary`: a sequence
  computable in polynomial time from `1ⁿ` has polynomially bounded encoded length.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

open Cslib

universe u

/-- A polynomial-time function of a pair preserves polynomial bounds on the encoded lengths of
both input families, without requiring the families themselves to be computable. -/
theorem polynomiallyBounded_length_prod {α β : Type u} {γ : Type*} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {g : α × β → γ}
    (hg : ComputableInPolyTime g (encProd encA encB) encC)
    {a : ℕ → α} {b : ℕ → β} (ha : PolynomiallyBounded fun n => (encA (a n)).length)
    (hb : PolynomiallyBounded fun n => (encB (b n)).length) :
    PolynomiallyBounded fun n => (encC (g (a n, b n))).length := by
  have hin : PolyBounded id fun n => (encProd encA encB (a n, b n)).length := by growth_poly
  exact (hg.polyBounded_length.comp hin).polynomiallyBounded

/-- A sequence computable in polynomial time from `1ⁿ` has polynomially bounded encoded length. -/
theorem polynomiallyBounded_length_unary {α : Type*} {enc : α ↪ List Bool}
    {f : ℕ → α} (h : ComputableInPolyTime f encUnary enc) :
    PolynomiallyBounded fun n => (enc (f n)).length :=
  PolyBounded.polynomiallyBounded
    (by simpa [encUnary_apply] using h.polyBounded_length : PolyBounded (fun n : ℕ => n) _)

end Turing.MultiTapeTM.ComputableInPolyTime
