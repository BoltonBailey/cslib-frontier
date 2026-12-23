/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, `Mathlib/FieldTheory/Finiteness.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic

/-!
# The size of a module over `ZMod p` with a finite basis

A basis `Fin b → E` over `ZMod p` identifies `E` with `Fin b → ZMod p`, so `E` has `p ^ b`
elements. For a prime `p ≥ 2`, the basis therefore has at most `⌈log₂ |E|⌉` vectors, which bounds
a basis size by a field width.

## Main results

* `Cslib.ForMathlib.Module.Basis.natCard_eq_pow`: `Nat.card E = p ^ b`.
* `Cslib.ForMathlib.Module.Basis.le_clog_two_natCard`: `b ≤ ⌈log₂ (Nat.card E)⌉` for a prime `p`.

## References

* Mathlib's `Module.natCard_eq_pow_finrank`, the same count through the rank.
-/

public section

namespace Cslib.ForMathlib.Module.Basis

variable {p b : ℕ} {E : Type*} [AddCommGroup E] [Module (ZMod p) E]

/-- A module over `ZMod p` with a basis of `b` vectors has `p ^ b` elements. -/
theorem natCard_eq_pow (V : Module.Basis (Fin b) (ZMod p) E) : Nat.card E = p ^ b := by
  rw [Nat.card_congr V.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- Over a prime field, a basis has at most `⌈log₂ (Nat.card E)⌉` vectors, since
`2 ^ b ≤ p ^ b = Nat.card E`. -/
theorem le_clog_two_natCard [Fact p.Prime] (V : Module.Basis (Fin b) (ZMod p) E) :
    b ≤ Nat.clog 2 (Nat.card E) :=
  (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp <| (Nat.pow_le_pow_left
    (Fact.out : p.Prime).two_le b).trans <| (natCard_eq_pow V).ge.trans
      (Nat.le_pow_clog Nat.one_lt_two _)

end Cslib.ForMathlib.Module.Basis
