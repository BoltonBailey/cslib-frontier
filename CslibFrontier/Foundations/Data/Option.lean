/-
Copyright (c) 2026 Samuel Schlesinger, Evelyn Mitchell. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Evelyn Mitchell
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Option lemmas

Lemmas about `Option` operations such as `Option.elim` and `Option.getD`.

`Option.Rel r o₁ o₂` lifts a relation to optional values: both are `none`, or both are `some` with
related contents. Core states only its four constructor cases. This module adds that it inherits
reflexivity, symmetry and transitivity from `r`, is monotone in `r`, reduces to equality for
`r = (· = ·)`, and is preserved by `Option.bind` with related continuations. Observing a
computation that may fail as an `Option` and relating results up to `r` uses exactly these facts.

## Main results

* `Option.elim_eq_if_isSome`: `o.elim no yes = if o.isSome then yes (o.getD d) else no`.
* `Option.getD_self_eq_iff`: `o.getD b = b ↔ ∀ b', o = some b' → b = b'`.
* `Option.getD_beq_self_eq_true_iff`: `(o.getD b == b) = true ↔ ∀ b', o = some b' → b = b'`.
* `Option.rel_refl`, `Option.Rel.symm`, `Option.Rel.trans`, `Option.Rel.mono`: `Option.Rel`
  inherits the properties of `r`.
* `Option.rel_eq_iff`: lifting equality gives equality.
* `Option.Rel.bind`: binding related values to related continuations gives related values.
* `Cslib.ForMathlib.Option.eq_of_exists_mem_ge_iff`: an optional value in a partial order is
  determined by the lower bounds it reaches.
-/

public section

section

namespace Option

/-- Eliminating an optional value agrees with branching on `o.isSome` and reading `o.getD d`. -/
theorem elim_eq_if_isSome {α β : Type*} (d : α) (o : Option α) (no : β) (yes : α → β) :
    o.elim no yes = if o.isSome then yes (o.getD d) else no := by
  cases o <;> rfl

/-- An optional Boolean value `o` agrees with `b` on the defined part (that is,
`b = b'` whenever `o = some b'`) if and only if `o.getD b = b` holds. -/
@[simp]
theorem getD_self_eq_iff {o : Option Bool} {b : Bool} :
    o.getD b = b ↔ ∀ b', o = some b' → b = b' := by
  cases o with
  | none => simp
  | some b' =>
    simp only [Option.getD_some, Option.some.injEq, forall_eq']
    exact eq_comm

/-- An optional Boolean value `o` agrees with `b` on the defined part (that is,
`b = b'` whenever `o = some b'`) if and only if `o.getD b == b` holds. -/
theorem getD_beq_self_eq_true_iff {o : Option Bool} {b : Bool} :
    (o.getD b == b) = true ↔ ∀ b', o = some b' → b = b' := by
  rw [beq_iff_eq, getD_self_eq_iff]

end Option

/-- Replacing every accepted entry in an optional vector with a prescribed value retains
failure and returns precisely the vector of prescribed values on success. -/
theorem Vector.ofFnM_option_replace {α β : Type*} {n : ℕ} (f : Fin n → Option α) (v : Fin n → β) :
    Vector.ofFnM (fun i => (f i).map fun _ => v i) =
      (Vector.ofFnM f).map fun _ => Vector.ofFn v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Vector.ofFnM_succ, Vector.ofFnM_succ, ih (fun i => f i.castSucc) (fun i => v i.castSucc)]
    cases Vector.ofFnM (fun i : Fin n => f i.castSucc) <;>
      cases f (Fin.last n) <;> simp [Vector.ofFn_succ, Fin.last]

end

namespace Option

variable {α β γ δ : Type*} {r : α → β → Prop}

theorem rel_refl {r : α → α → Prop} (hr : ∀ a, r a a) : ∀ o : Option α, Rel r o o
  | none => .none
  | some a => .some (hr a)

theorem Rel.symm {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {o₁ o₂ : Option α}
    (h : Rel r o₁ o₂) : Rel r o₂ o₁ := by
  cases h with
  | none => exact .none
  | some h => exact .some (hr _ _ h)

theorem Rel.trans {r : α → α → Prop} (hr : ∀ a b c, r a b → r b c → r a c)
    {o₁ o₂ o₃ : Option α} (h₁₂ : Rel r o₁ o₂) (h₂₃ : Rel r o₂ o₃) : Rel r o₁ o₃ := by
  cases h₁₂ with
  | none => exact h₂₃
  | some h =>
    cases h₂₃ with
    | some h' => exact .some (hr _ _ _ h h')

theorem Rel.mono {s : α → β → Prop} (hrs : ∀ a b, r a b → s a b) {o₁ : Option α}
    {o₂ : Option β} (h : Rel r o₁ o₂) : Rel s o₁ o₂ := by
  cases h with
  | none => exact .none
  | some h => exact .some (hrs _ _ h)

@[simp] theorem rel_eq_iff {o₁ o₂ : Option α} : Rel (· = ·) o₁ o₂ ↔ o₁ = o₂ := by
  constructor
  · rintro (⟨rfl⟩ | _) <;> rfl
  · rintro rfl
    exact rel_refl (fun _ => rfl) o₁

/-- Binding related values to continuations that take related arguments to related results gives
related results. -/
theorem Rel.bind {s : γ → δ → Prop} {o₁ : Option α} {o₂ : Option β} (h : Rel r o₁ o₂)
    {f : α → Option γ} {g : β → Option δ} (hfg : ∀ a b, r a b → Rel s (f a) (g b)) :
    Rel s (o₁.bind f) (o₂.bind g) := by
  cases h with
  | none => exact .none
  | some h => exact hfg _ _ h

end Option

namespace Cslib.ForMathlib.Option

/-- An optional value in a partial order is determined by the lower bounds it reaches. -/
theorem eq_of_exists_mem_ge_iff {β : Type*} [PartialOrder β] {x y : Option β}
    (h : ∀ a, (∃ i ∈ x, a ≤ i) ↔ ∃ i ∈ y, a ≤ i) : x = y := by
  cases x <;> cases y
  · rfl
  · rename_i j
    simpa using h j
  · rename_i i
    simpa using h i
  · rename_i i j
    apply congrArg some
    exact le_antisymm (by simpa using (h i).mp ⟨i, rfl, le_rfl⟩)
      (by simpa using (h j).mpr ⟨j, rfl, le_rfl⟩)

end Cslib.ForMathlib.Option
