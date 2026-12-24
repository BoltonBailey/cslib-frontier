/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, Mathlib/Data/List/Infix.lean)

public import CslibFrontier.Init

/-!
# A list occurring from a position

`l₀ <+: l.drop n` says that `l₀` occurs in `l` from position `n` on. A preorder token list of a
tree with a node `t` and children `l₁`, `l₂` has the form `t :: (l₁ ++ l₂)`, and an evaluator that
reads such a list from position `n` jumps to the node's children by this lemma.

## Main results

* `Cslib.ForMathlib.List.prefix_drop_cons_append`: if `t :: (l₁ ++ l₂)` occurs in `l` from
  position `n`, then `l[n]? = some t`, `l₁` occurs from `n + 1` and `l₂` from `n + 1 + l₁.length`.
-/

public section

namespace Cslib.ForMathlib.List

/-- If `t :: (l₁ ++ l₂)` occurs in `l` from position `n`, then `t` is the entry of `l` at `n`, `l₁`
occurs in `l` from `n + 1` and `l₂` from `n + 1 + l₁.length`. -/
theorem prefix_drop_cons_append {α : Type*} {l l₁ l₂ : List α} {t : α} {n : ℕ}
    (h : t :: (l₁ ++ l₂) <+: l.drop n) :
    l[n]? = some t ∧ l₁ <+: l.drop (n + 1) ∧ l₂ <+: l.drop (n + 1 + l₁.length) := by
  obtain ⟨rest, h⟩ := h
  refine ⟨?_, ⟨l₂ ++ rest, ?_⟩, ⟨rest, ?_⟩⟩
  · rw [← Nat.add_zero n, ← List.getElem?_drop, ← h]
    simp
  · rw [← List.drop_drop, ← h]
    simp
  · rw [← List.drop_drop, ← List.drop_drop, ← h]
    simp

end Cslib.ForMathlib.List
