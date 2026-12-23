/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Polynomial-time monadic bind on optional values

Supplies `ComputableInPolyTime.optionBindWithInput` and `ComputableInPolyTime.optionBind` for
`Option.bind` under `Turing.MultiTapeTM.encSilentOption`, retaining captured inputs and requiring
no `Inhabited` instance on the payload type.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.optionBindWithInput`: bind a computed optional value
  with a polynomial-time continuation that retains the original input.
* `Turing.MultiTapeTM.ComputableInPolyTime.optionBind`: bind a computed optional value with a
  polynomial-time continuation.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

variable {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}

/-- Bind a computed optional value, charging the continuation jointly with the captured input. -/
@[fun_prop]
theorem optionBindWithInput {value : α → Option β} {f : α → β → Option γ}
    (hvalue : ComputableInPolyTime value encA (encSilentOption encB))
    (hf : ComputableInPolyTime (fun p : α × β => f p.1 p.2)
      (encProd encA encB) (encSilentOption encC)) :
    ComputableInPolyTime (fun a => (value a).bind (f a)) encA (encSilentOption encC) := by
  convert hvalue.optionElimWithInput (body := f) (.const none) hf using 1
  funext a
  cases value a <;> rfl

/-- Bind a computed optional value with a polynomial-time continuation. -/
@[fun_prop]
theorem optionBind {value : α → Option β} {f : β → Option γ}
    (hvalue : ComputableInPolyTime value encA (encSilentOption encB))
    (hf : ComputableInPolyTime f encB (encSilentOption encC)) :
    ComputableInPolyTime (fun a => (value a).bind f) encA (encSilentOption encC) :=
  optionBindWithInput hvalue (hf.comp (snd encA encB))

end Turing.MultiTapeTM.ComputableInPolyTime
