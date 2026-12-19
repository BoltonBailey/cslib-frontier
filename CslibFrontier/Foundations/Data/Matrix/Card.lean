/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic

/-!
# Cardinality of finite matrices

Proves `Cslib.Matrix.card_eq_pow`: the number of `α × β` matrices over a finite type `R` is
`Fintype.card R ^ (Fintype.card α * Fintype.card β)`.
-/

public section

namespace Cslib.Matrix

/-- The number of `α × β` matrices over a finite type `R` is `|R| ^ (|α| * |β|)`. -/
theorem card_eq_pow {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype R] :
    Fintype.card (Matrix α β R) = Fintype.card R ^ (Fintype.card α * Fintype.card β) := by
  change Fintype.card (α → β → R) = _
  rw [Fintype.card_fun, Fintype.card_fun, ← pow_mul, mul_comm]

end Cslib.Matrix
