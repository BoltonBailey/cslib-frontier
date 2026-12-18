/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridExpansion
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyLayoutScore

/-!
# Legal eight-word payload rows for shrinking

A machine that guesses a motif payload writes it as eight words, one payload length per supply
wire in the column order `supplyOrder`. The row is legal when every word lies in the public
rectangle and the announced widths pass the energy test. The test is stated over the natural
numbers: the rational slope is a difference of two natural numerators over a positive
denominator, and both sides of the rational inequality are cleared of denominators. Legal rows
are then exactly the admitted payloads of the shrinking grid.

## Main definitions

* `demandScore`: the demand energy `3 * old .ab ^ 2 + old .cd ^ 2` as a natural number.
* `energyCheck`: the energy test for the slope `(pos - neg) / den`, cross-multiplied to natural
  numbers.
* `announcedWidth`: the supply widths that an eight-word row announces, including the selector
  header.
* `LegalPayload`: the words lie in the public rectangle and their widths pass `energyCheck`.
* `payloadWordsEquiv`: admitted payloads are in bijection with legal rows.

## Main results

* `energyCheck_eq_admitsWidths`: for a positive denominator, `energyCheck` equals the rational test
  `admitsWidths`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout

/-- The demand energy `3 * old .ab ^ 2 + old .cd ^ 2` as a natural number. -/
def demandScore (old : Demand → ℕ) : ℕ := 3 * (old .ab) ^ 2 + (old .cd) ^ 2

/-- The energy test for the slope `(pos - neg) / den` and allowance `A`, cross-multiplied by
`80 * den` so that both sides are natural numbers. -/
def energyCheck (pos neg den A : ℕ) (old : Demand → ℕ) (w : Supply → ℕ) : Bool :=
  decide (31 * den * (layoutScore true w + layoutScore false w) + 80 * neg * demandScore old ≤
    80 * pos * demandScore old + 80 * den * A)

private theorem supplyScore_eq (w : Supply → ℕ) :
    (∑ e, (w e : ℚ) ^ 2 / supplyMass e) =
      (31 / 80 : ℚ) * (layoutScore true w + layoutScore false w : ℕ) := by
  rw [sum_supply]
  norm_num [layoutScore, groupScore, supplyMass]
  ring

/-- For a positive denominator, the integer test agrees with the rational admission test at the
slope `(pos - neg) / den`. -/
theorem energyCheck_eq_admitsWidths {pos neg den A : ℕ} (hd : 0 < den) (old : Demand → ℕ)
    (w : Supply → ℕ) :
    energyCheck pos neg den A old w = admitsWidths (((pos : ℚ) - neg) / den) A old w := by
  have hd' : (0 : ℚ) < den := by exact_mod_cast hd
  have normalize (D : ℚ) :
      ((pos : ℚ) - neg) / den * D + A = (((pos : ℚ) - neg) * D + A * den) / den := by
    field_simp
  unfold energyCheck admitsWidths
  rw [supplyScore_eq, decide_eq_decide, ← Nat.cast_le (α := ℚ), normalize, le_div_iff₀ hd']
  push_cast [demandScore]
  constructor <;> intro h <;> linarith only [h]

/-- The supply widths announced by an eight-word payload row: each word is preceded by a
selector header of width `u * power`. -/
def announcedWidth (u power : ℕ) (words : Fin 8 → ℕ) (e : Supply) : ℕ :=
  u * power + words (supplyOrder.symm e)

/-- An eight-word payload row is legal when every word is at most `u * bound` and the announced
widths pass the energy test. -/
def LegalPayload (pos neg den A u power bound : ℕ) (old : Demand → ℕ) (words : Fin 8 → ℕ) : Prop :=
  (∀ j, words j ≤ u * bound) ∧ energyCheck pos neg den A old (announcedWidth u power words) = true

/-- Admitted payloads and legal eight-word rows are in bijection by reading the payload in the
column order `supplyOrder`. -/
def payloadWordsEquiv (pos neg den A u power bound : ℕ) (hd : 0 < den) (old : Demand → ℕ) :
    AdmittedPayload old (((pos : ℚ) - neg) / den) A u power bound ≃
      {words : Fin 8 → ℕ // LegalPayload pos neg den A u power bound old words} where
  toFun p := ⟨fun j => (p.val (supplyOrder j)).val, fun j =>
    Nat.le_of_lt_succ (p.val (supplyOrder j)).isLt, by
      rw [energyCheck_eq_admitsWidths hd]
      unfold announcedWidth
      simpa only [Equiv.apply_symm_apply] using p.property⟩
  invFun s := ⟨fun e => ⟨s.val (supplyOrder.symm e),
    Nat.lt_succ_of_le (s.property.1 _)⟩, by
    rw [← energyCheck_eq_admitsWidths hd]
    exact s.property.2⟩
  left_inv p := by
    apply Subtype.ext
    funext e
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
  right_inv s := Subtype.ext <| funext fun j => congrArg s.val (Equiv.symm_apply_apply _ j)

end Cslib.Circuits.Frontier.ShrinkPacking
