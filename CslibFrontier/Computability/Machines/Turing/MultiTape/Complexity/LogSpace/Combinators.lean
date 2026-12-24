/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary

/-!
# Shared unary bit-test and fixed-list Boolean combinators in logarithmic space

Focused helper lemmas for `Turing.MultiTapeTM.ComputableInLogSpace` shared across logspace
reductions, model checking, and circuit uniformity modules:

* `Turing.MultiTapeTM.ComputableInLogSpace.unaryTestBit`: testing a unary-indexed bit of a unary
  natural number (registered with `@[fun_prop]`).
* `Turing.MultiTapeTM.ComputableInLogSpace.listAll_const`: conjunction over a fixed finite list of
  logspace Boolean predicates.
* `Turing.MultiTapeTM.ComputableInLogSpace.listAny_const`: disjunction over a fixed finite list of
  logspace Boolean predicates.
-/

public section

namespace Turing.MultiTapeTM.ComputableInLogSpace

/-- **Testing a bit of a unary number** at a unary index, computed in logarithmic space. -/
@[fun_prop]
theorem unaryTestBit {γ : Type} {encIn : γ ↪ List Bool} {x i : γ → ℕ}
    (hx : ComputableInLogSpace x encIn encUnary)
    (hi : ComputableInLogSpace i encIn encUnary) :
    ComputableInLogSpace (fun a => (x a).testBit (i a)) encIn encBool :=
  ((Turing.CounterProgram.Unary.computableInLogSpace_lt
      (F₁ := fun _ _ => 0) (F₂ := fun a b => (a.testBit b).toNat)
      (.const 0) (.bit (.reg 0) (.reg 1)) (fun _ _ => rfl) (fun _ _ => rfl)).comp'
    (pair hx hi)).congr_fun fun a => by
      cases (x a).testBit (i a) <;> rfl

/-- **Conjunction of a fixed finite list of logspace Boolean predicates.** -/
theorem listAll_const {γ β : Type} {encIn : γ ↪ List Bool}
    (l : List β) {f : β → γ → Bool}
    (hf : ∀ b ∈ l, ComputableInLogSpace (f b) encIn encBool) :
    ComputableInLogSpace (fun a => l.all fun b => f b a) encIn encBool := by
  induction l with
  | nil => exact const true
  | cons b bs ih =>
    simpa only [List.all_cons] using
      bool_and (hf b List.mem_cons_self)
        (ih fun b' hb' => hf b' (List.mem_cons_of_mem b hb'))

/-- **Disjunction of a fixed finite list of logspace Boolean predicates.** -/
theorem listAny_const {γ β : Type} {encIn : γ ↪ List Bool}
    (l : List β) {f : β → γ → Bool}
    (hf : ∀ b ∈ l, ComputableInLogSpace (f b) encIn encBool) :
    ComputableInLogSpace (fun a => l.any fun b => f b a) encIn encBool := by
  induction l with
  | nil => exact const false
  | cons b bs ih =>
    simpa only [List.any_cons] using
      bool_or (hf b List.mem_cons_self)
        (ih fun b' hb' => hf b' (List.mem_cons_of_mem b hb'))

end Turing.MultiTapeTM.ComputableInLogSpace
