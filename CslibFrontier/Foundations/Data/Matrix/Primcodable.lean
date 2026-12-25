/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/Primrec/List.lean`)

public import CslibFrontier.Init
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Matrix.Basic

/-!
# Encoding finite matrices

Matrices indexed by `Fin m` and `Fin n` over a `Primcodable` scalar type are `Primcodable`,
encoded via the underlying function type `Fin m → Fin n → α`.

## Main results

* `Cslib.ForMathlib.Matrix.instPrimcodable`: `Primcodable` instance for `Matrix (Fin m) (Fin n) α`.
-/

public section

namespace Cslib.ForMathlib.Matrix

/-- Matrices over an encodable type, encoded as functions of the row and the column. -/
instance instPrimcodable {m n : ℕ} {α : Type*} [Primcodable α] :
    Primcodable (_root_.Matrix (Fin m) (Fin n) α) :=
  inferInstanceAs (Primcodable (Fin m → Fin n → α))

end Cslib.ForMathlib.Matrix
