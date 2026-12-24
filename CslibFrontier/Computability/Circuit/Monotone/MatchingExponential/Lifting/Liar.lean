/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Finset

/-!
# The liar

A liar claims to know an assignment `V → A` that violates none of some constraints. We may ask for
the value at any node, but
we can hold only `w` answers at a time, and the liar may change an answer that we have forgotten.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset

variable {V A Constraint : Type}

/-- The subcube that fixes the nodes in `T` to their values in `z`. -/
def cube (T : Finset V) (z : V → A) : Set (V → A) := {z' | ∀ u ∈ T, z' u = z u}

theorem self_mem_cube (T : Finset V) (z : V → A) : z ∈ cube T z := fun _ _ => rfl

/-- A strategy with which the liar is never caught while we hold at most `w` answers. -/
structure Liar (Violates : (V → A) → Constraint → Prop) (w : ℕ) where
  /-- The liar lets us hold the answers `z u` for `u ∈ T`. This is the paper's family `ℋ`. -/
  Allows : Finset V → (V → A) → Prop
  /-- At the start we hold no answers. -/
  start : ∀ z, Allows ∅ z
  /-- We may forget answers. -/
  forget : ∀ {T z T' z'}, Allows T z → T' ⊆ T → z' ∈ cube T' z → Allows T' z'
  /-- The liar answers further questions, as long as we hold at most `w` answers. -/
  answer : ∀ {T z} T', Allows T z → T ⊆ T' → #T' ≤ w → ∃ z' ∈ cube T z, Allows T' z'
  /-- The answers that we hold never show that a constraint is violated. -/
  not_caught : ∀ {T z} c, Allows T z → #T ≤ w → ∃ z' ∈ cube T z, ¬Violates z' c

end MonotoneMatching

end Cslib.CryptoNotes
