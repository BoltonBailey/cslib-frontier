/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/BigOperators/Fin.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Congruence for the lexicographic numbering of pairs

Mathlib's `finSigmaFinEquiv : (Σ i : Fin m, Fin (c i)) ≃ Fin (∑ i, c i)` numbers the pairs
lexicographically. The number of a pair depends only on the number of blocks, the block sizes
and the two coordinates as natural numbers, so pairs over equal but not syntactically equal
counts get the same number.

## Main results

* `Cslib.ForMathlib.finSigmaFinEquiv_congr`: pairs whose counts and coordinates agree as
  natural numbers have the same lexicographic number.
-/

public section

namespace Cslib.ForMathlib

/-- The lexicographic number of a pair depends only on the counts and the numbers. -/
theorem finSigmaFinEquiv_congr {m m' : ℕ} (h : m = m') {c : Fin m → ℕ} {c' : Fin m' → ℕ}
    (hc : ∀ (i : ℕ) (hi : i < m), c ⟨i, hi⟩ = c' ⟨i, h ▸ hi⟩) (i : Fin m) (j : Fin (c i))
    (i' : Fin m') (j' : Fin (c' i')) (hi : (i : ℕ) = i') (hj : (j : ℕ) = j') :
    (finSigmaFinEquiv ⟨i, j⟩ : ℕ) = finSigmaFinEquiv ⟨i', j'⟩ := by
  subst h
  obtain rfl : c = c' := funext fun i => hc i.val i.isLt
  obtain rfl : i = i' := Fin.ext hi
  obtain rfl : j = j' := Fin.ext hj
  rfl

end Cslib.ForMathlib
