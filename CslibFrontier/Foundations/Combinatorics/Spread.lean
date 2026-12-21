/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

/-!
# Spread Families of Finite Sets

A family `F` of finite sets is *`κ`-spread* (`Cslib.IsSpread`) if every subset `T` is contained in
at most `κ ^ (-#T) · #F` members of `F`, stated division-free as
`κ ^ #T * #(F.filter (T ⊆ ·)) ≤ #F` ([AlweissLovettWuZhang2021], Section 1 / arXiv:1908.08483
Definition 1.10, omitting the `|F| ≥ κ ^ w` size side condition as in [Rao2020]). Unlike
`Cslib.Probability.Spread.IsSpread` (which uses Talagrand's small-parameter `q`-spread convention
on real mass functions over a `[Fintype ι]` ground set), `Cslib.IsSpread` uses the large-parameter
`κ ≥ 1` division-free convention on finite families `F : Finset (Finset α)` over an arbitrary
ground type `α`.

## Main definitions

* `Cslib.IsSpread`: `κ`-spreadness of a finite set family ([AlweissLovettWuZhang2021], Section 1 /
  arXiv:1908.08483 Definition 1.10, omitting `|F| ≥ κ ^ w` as in [Rao2020]).

## Main results

* `Cslib.IsSpread.mono`: antitonicity of `κ`-spreadness in `κ` for `0 ≤ κ₁ ≤ κ₂`.
* `Cslib.IsSpread.card_filter_le`: negative-exponent form `|F_T| ≤ κ ^ (-|T|) * |F|` for `0 < κ`.

## References

* [R. Alweiss, S. Lovett, K. Wu, J. Zhang, *Improved Bounds for the Sunflower
  Lemma*][AlweissLovettWuZhang2021], Section 1 (arXiv:1908.08483, Definition 1.10)
* [A. Rao, *Coding for Sunflowers*][Rao2020]
-/

public section

open Finset

namespace Cslib

variable {α : Type*} [DecidableEq α]

/-- A family `F` of finite sets is **`κ`-spread** if every subset `T` is contained in at most
`κ ^ (-#T) · #F` members of `F`, stated division-free as
`κ ^ #T * #(F.filter (T ⊆ ·)) ≤ #F` ([AlweissLovettWuZhang2021], Section 1 / arXiv:1908.08483
Definition 1.10, omitting the `|F| ≥ κ ^ w` size side condition as in [Rao2020]). -/
@[expose] def IsSpread (κ : ℝ) (F : Finset (Finset α)) : Prop :=
  ∀ T : Finset α, κ ^ T.card * (F.filter fun S => T ⊆ S).card ≤ F.card

/-- Spreadness is antitone in `κ` for `0 ≤ κ₁ ≤ κ₂`. -/
theorem IsSpread.mono {κ₁ κ₂ : ℝ} {F : Finset (Finset α)} (hκ : 0 ≤ κ₁) (hle : κ₁ ≤ κ₂)
    (h : IsSpread κ₂ F) : IsSpread κ₁ F := fun T =>
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ hle T.card) (Nat.cast_nonneg _)).trans (h T)

/-- Equivalent negative-exponent form of `κ`-spreadness for `0 < κ`. -/
theorem IsSpread.card_filter_le {κ : ℝ} {F : Finset (Finset α)} (h : IsSpread κ F)
    (hκ : 0 < κ) (T : Finset α) :
    ((F.filter fun S => T ⊆ S).card : ℝ) ≤ κ ^ (-(T.card : ℤ)) * F.card := by
  have hpos : 0 < κ ^ T.card := pow_pos hκ T.card
  rw [zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
  exact h T

end Cslib
