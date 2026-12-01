/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Tagged sums within a fixed workspace budget

Each injection prepends a single bit to the computed payload.

## Main results

* `Turing.MultiTapeTM.ComputableInSpace.budget_sumInl` and
  `Turing.MultiTapeTM.ComputableInSpace.budget_sumInr`: workspace certificates for the injections.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpace

variable {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}

/-- Attach the left tag to a value computed within the supplied budget. -/
@[fun_prop]
theorem budget_sumInl {S : α → ℕ} {f : α → β} (hf : ComputableInSpace f encA encB S) :
    ComputableInSpace (fun a => (Sum.inl (f a) : β ⊕ γ)) encA (encSum encB encC) S :=
  (((constZero [false]).append hf (encB := encBits) fun _ => rfl).mono_le fun _ =>
    (Nat.zero_add _).le)

/-- Attach the right tag to a value computed within the supplied budget. -/
@[fun_prop]
theorem budget_sumInr {S : α → ℕ} {f : α → γ} (hf : ComputableInSpace f encA encC S) :
    ComputableInSpace (fun a => (Sum.inr (f a) : β ⊕ γ)) encA (encSum encB encC) S :=
  (((constZero [true]).append hf (encB := encBits) fun _ => rfl).mono_le fun _ =>
    (Nat.zero_add _).le)

end Turing.MultiTapeTM.ComputableInSpace
