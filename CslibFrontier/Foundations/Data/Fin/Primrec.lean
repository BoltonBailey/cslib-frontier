/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/Primrec/List.lean`)

public import CslibFrontier.Init
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fin.VecNotation

/-!
# Primitive recursiveness of finite-tuple operations

## Main results

* `Cslib.ForMathlib.Primrec.vecCons`: prepending an entry to a `Fin n`-indexed tuple via
  `Matrix.vecCons` is primitive recursive.
-/

public section

namespace Cslib.ForMathlib.Primrec

/-- Prepending an entry to a `Fin n`-indexed tuple (`Matrix.vecCons`) is primitive recursive. -/
theorem vecCons {n : ℕ} {α : Type*} [Primcodable α] : Primrec₂ (@Matrix.vecCons α n) := by
  let idx : Fin (n + 1) → Option (Fin n) := Fin.cases none some
  have hg : Primrec₂ fun (p : (α × (Fin n → α)) × Fin (n + 1)) (j : Fin n) => p.1.2 j :=
    _root_.Primrec.fin_app.comp (_root_.Primrec.snd.comp (_root_.Primrec.fst.comp .fst)) .snd
  refine _root_.Primrec.fin_curry.mpr
    ((_root_.Primrec.option_casesOn ((_root_.Primrec.dom_finite idx).comp .snd)
      (_root_.Primrec.fst.comp .fst) hg).of_eq fun ⟨⟨h, t⟩, i⟩ => ?_)
  cases i using Fin.cases <;> rfl

end Cslib.ForMathlib.Primrec
