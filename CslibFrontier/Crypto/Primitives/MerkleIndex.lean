/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Binary Merkle tree indexing helpers

Low-fan-out index arithmetic shared by binary Merkle tree constructions (`MerkleTree`, `LMS`, and
`XMSS`): sibling position (`Cslib.Crypto.merkleSibling`), level-width bounds
(`Cslib.Crypto.merkleSibling_lt`, `Cslib.Crypto.div_two_pow_lt`,
`Cslib.Crypto.two_mul_lt_pow_sub`), and the parity/sibling ordering step
(`Cslib.Crypto.merkle_parity_step`).
-/

public section

namespace Cslib.Crypto

/-- The position of the sibling of node `p` within its level. -/
@[expose] def merkleSibling (p : ℕ) : ℕ :=
  if p % 2 = 0 then p + 1 else p - 1

/-- Sibling horizontal index remains strictly below `2 ^ (h - l)` whenever `l < h`. -/
theorem merkleSibling_lt {h l pos : ℕ} (hl : l < h) (hpos : pos < 2 ^ (h - l)) :
    merkleSibling pos < 2 ^ (h - l) := by
  have hsub : h - l = (h - l - 1) + 1 := by omega
  have heven : 2 ^ (h - l) = 2 * 2 ^ (h - l - 1) := by
    conv_lhs => rw [hsub]
    rw [Nat.pow_succ, Nat.mul_comm]
  by_cases hp : pos % 2 = 0 <;> simp only [merkleSibling, hp, ↓reduceIte] <;> omega

/-- Dividing a leaf index `q < 2 ^ h` by `2 ^ l` yields an index `< 2 ^ (h - l)`. -/
theorem div_two_pow_lt {h l q : ℕ} (hq : q < 2 ^ h) : q / 2 ^ l < 2 ^ (h - l) := by
  by_cases hl : l ≤ h
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l)]
    rw [← Nat.pow_add, Nat.sub_add_cancel hl]
    exact hq
  · have h0 : h - l = 0 := by omega
    rw [h0, Nat.pow_zero, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l), Nat.one_mul]
    exact Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide) (by omega))

/-- Right child index `2 * pos + 1` at level `l` stays below `2 ^ (h - l)`. -/
theorem two_mul_lt_pow_sub {h l pos : ℕ} (hl : l + 1 ≤ h)
    (hpos : pos < 2 ^ (h - (l + 1))) : 2 * pos + 1 < 2 ^ (h - l) := by
  have hsub : h - l = (h - (l + 1)) + 1 := by omega
  rw [hsub, Nat.pow_succ]
  omega

/-- Binary-Merkle parity/sibling step: combining the node at `idx / 2 ^ l` and its sibling
`merkleSibling (idx / 2 ^ l)` in parity order passes `(2 * (idx / 2 ^ (l + 1)),
2 * (idx / 2 ^ (l + 1)) + 1)` to `combine`. -/
theorem merkle_parity_step {α : Type*} {h l : ℕ} (hl : l < h) {idx : ℕ} (hidx : idx < 2 ^ h)
    (node : (pos : ℕ) → pos < 2 ^ (h - l) → α) (combine : α → α → α) :
    (if (idx / 2 ^ l) % 2 = 0 then
      combine (node (idx / 2 ^ l) (div_two_pow_lt hidx))
        (node (merkleSibling (idx / 2 ^ l)) (merkleSibling_lt hl (div_two_pow_lt hidx)))
    else
      combine (node (merkleSibling (idx / 2 ^ l)) (merkleSibling_lt hl (div_two_pow_lt hidx)))
        (node (idx / 2 ^ l) (div_two_pow_lt hidx))) =
    combine (node (2 * (idx / 2 ^ (l + 1))) (by
        have := two_mul_lt_pow_sub (h := h) (l := l) (by omega) (div_two_pow_lt hidx); omega))
      (node (2 * (idx / 2 ^ (l + 1)) + 1)
        (two_mul_lt_pow_sub (h := h) (l := l) (by omega) (div_two_pow_lt hidx))) := by
  have hdiv : idx / 2 ^ l / 2 = idx / 2 ^ (l + 1) := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  have hcongr : ∀ {p₁ p₂ : ℕ} (hp : p₁ = p₂) (h₁ : p₁ < 2 ^ (h - l)) (h₂ : p₂ < 2 ^ (h - l)),
      node p₁ h₁ = node p₂ h₂ := fun hp _ _ => by subst hp; rfl
  by_cases heven : (idx / 2 ^ l) % 2 = 0
  · have hlEq : idx / 2 ^ l = 2 * (idx / 2 ^ (l + 1)) := by omega
    have hrEq : merkleSibling (idx / 2 ^ l) = 2 * (idx / 2 ^ (l + 1)) + 1 := by
      simp only [merkleSibling, heven, ↓reduceIte]; omega
    simp only [heven, ↓reduceIte]
    rw [hcongr hlEq, hcongr hrEq]
  · have hlEq : merkleSibling (idx / 2 ^ l) = 2 * (idx / 2 ^ (l + 1)) := by
      simp only [merkleSibling, heven, ↓reduceIte]; omega
    have hrEq : idx / 2 ^ l = 2 * (idx / 2 ^ (l + 1)) + 1 := by omega
    simp only [heven, ↓reduceIte]
    rw [hcongr hlEq, hcongr hrEq]

end Cslib.Crypto
