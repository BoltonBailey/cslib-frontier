/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.MaskedIP
import CslibFrontier.Computability.Communication.Conical.Certificate
import CslibFrontier.Computability.Communication.Conical.Density
import CslibFrontier.Computability.Communication.Conical.Local
import Mathlib.Tactic.NormNum

/-!
# Certificate lifting with a constant gadget

The same gadget works at every arity. Partial problems are represented by a predicate
on the allowed strings. Off-promise strings may all be included. The covering family
may overlap and is required to cover only one prescribed fiber.
-/

public section

namespace Cslib.Communication.Conical

/-- Masked inner product on fifteen bits per player satisfies the splitting estimate
with weight two for a fixed bit. -/
theorem split_maskedIP : HasSplit maskedIP 2 := by
  simpa only [show (10 : ℝ) / 5 = 2 by norm_num] using mixing_maskedIP.hasSplit le_rfl

/-- Every cover of the fiber over a string with certificate complexity at least d
uses at least 2^d rectangles. Each rectangle must avoid the forbidden strings but
can otherwise be arbitrary. The cost is the actual number of rectangles. -/
theorem certificate_lifting {n d : ℕ} {b : Fin n → Bool} {P : (Fin n → Bool) → Prop}
    (hd : ∀ S : Finset (Fin n), (∀ z, (∀ i ∈ S, z i = b i) → P z) → d ≤ S.card)
    {ι : Type*} [Fintype ι] (A B : ι → Set (Fin n → BitString 14 × Bool))
    (hsound : ∀ j, ∀ x ∈ A j, ∀ y ∈ B j, P (fun i => maskedIP (x i) (y i)))
    (hcover : ∀ x y, (fun i => maskedIP (x i) (y i)) = b → ∃ j, x ∈ A j ∧ y ∈ B j) :
    2 ^ d ≤ Fintype.card ι := by
  have h := split_maskedIP.pow_le_card_of_cover (by norm_num)
    mixing_maskedIP.mass hd A B hsound hcover
  exact_mod_cast h

end Cslib.Communication.Conical
