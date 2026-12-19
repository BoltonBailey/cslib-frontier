/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete

/-!
# Zero-Error Concrete Security Helpers for `Game.SuccWithin` and `Game.IndistinguishableWithin`

Lightweight companion lemmas to `CslibFrontier.Crypto.Game.Concrete` for discharging unconditional
`0`-error concrete `Game.SuccWithin` and `Game.IndistinguishableWithin` goals directly from support
characterizations, `PMF.pure false` evaluations, or exact game equality.

## Main results

* `Cslib.Crypto.Game.succWithin_zero_of_support_false`: `0`-error `Game.SuccWithin` when every
  supported outcome of `G adv κ` is `false`.
* `Cslib.Crypto.Game.succWithin_zero_of_eq_pure_false`: `0`-error `Game.SuccWithin` when
  `G adv κ = PMF.pure false`.
* `Cslib.Crypto.Game.indistinguishableWithin_zero_of_eq`: `0`-error `Game.IndistinguishableWithin`
  when `G₁ adv κ = G₂ adv κ`.
-/

public section

namespace Cslib.Crypto.Game

variable {Adv Resource : Type*} {G G₁ G₂ : Adv → ℕ → Game} {Within : ℕ → Resource → Adv → Prop}

/-- Concrete `0`-error `Game.SuccWithin` when every supported outcome is `false`. -/
theorem succWithin_zero_of_support_false
    (h : ∀ κ r adv, Within κ r adv → ∀ b ∈ (G adv κ).support, b = false) :
    SuccWithin G Within (fun _ _ => 0) := fun κ r adv hw => by
  have hzero : (G adv κ) true = 0 :=
    (PMF.apply_eq_zero_iff _ true).mpr fun hmem =>
      Bool.false_ne_true (h κ r adv hw true hmem).symm
  simp only [succProbability, hzero, ENNReal.toNNReal_zero, le_refl]

/-- Concrete `0`-error `Game.SuccWithin` when `G adv κ = PMF.pure false`. -/
theorem succWithin_zero_of_eq_pure_false
    (h : ∀ κ r adv, Within κ r adv → G adv κ = PMF.pure false) :
    SuccWithin G Within (fun _ _ => 0) :=
  fun κ r adv hw => by simp [h κ r adv hw, succProbability]

/-- Concrete `0`-error `Game.IndistinguishableWithin` when `G₁ adv κ = G₂ adv κ`. -/
theorem indistinguishableWithin_zero_of_eq
    (h : ∀ κ r adv, Within κ r adv → G₁ adv κ = G₂ adv κ) :
    IndistinguishableWithin G₁ G₂ Within (fun _ _ => 0) :=
  fun κ r adv hw => by rw [h κ r adv hw, advantage_self]

end Cslib.Crypto.Game

end
