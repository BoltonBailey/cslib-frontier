/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Minimum and maximum of computed binary naturals

Polynomial-time closure rules for the pointwise minimum and maximum of two binary-encoded natural
numbers (`encNat`), derived from `ComputableInPolyTime.binary_le'` and `ite_decide`. They fix
both intermediate number encodings and extract the local binary-order certificates used by
`Classes.IP.PSPACE` so other clients can reuse the same arithmetic while keeping automation
registration local.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.binary_max'`: pointwise maximum of two
  polynomial-time computable binary natural numbers is polynomial-time computable.
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_min'`: pointwise minimum of two
  polynomial-time computable binary natural numbers is polynomial-time computable.
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_foldl_max`: the maximum `l.foldl max init` of a
  polynomial-time computable list of binary natural numbers is polynomial-time computable.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}

/-- Maximum of two computed binary naturals. -/
theorem binary_max' (hl : ComputableInPolyTime left input encNat)
    (hr : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun x => max (left x) (right x)) input encNat := by
  simp only [max_def]
  exact ite_decide (binary_le' hl hr) hr hl

/-- Minimum of two computed binary naturals. -/
theorem binary_min' (hl : ComputableInPolyTime left input encNat)
    (hr : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun x => min (left x) (right x)) input encNat := by
  simp only [min_def]
  exact ite_decide (binary_le' hl hr) hl hr

/-- The maximum `(l x).foldl max init` of a computed list of binary naturals. -/
theorem binary_foldl_max {l : α → List ℕ} (init : ℕ)
    (hl : ComputableInPolyTime l input (encList encNat)) :
    ComputableInPolyTime (fun x => (l x).foldl max init) input encNat :=
  foldl_inv (encA := encNat) hl (const init) (binary_max' (fst encNat encNat) (snd encNat encNat))
    (fun x acc => acc = init ∨ acc ∈ l x) (fun _ => .inl rfl)
    (fun _ acc a ha hinv => (max_choice acc a).elim (·.symm ▸ hinv) (·.symm ▸ .inr ha))
    (size := fun x => (encList encNat (l x)).length + (encNat init).length)
    (by growth_poly)
    fun _ _ h => h.elim (by rintro rfl; omega)
      fun hm => (length_le_encList_of_mem encNat hm).trans (Nat.le_add_right _ _)

end Turing.MultiTapeTM.ComputableInPolyTime
