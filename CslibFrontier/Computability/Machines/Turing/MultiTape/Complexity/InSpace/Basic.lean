/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators

/-!
# Core combinators for output-charged space bounds

Provides the `fun_prop` registration for `Turing.MultiTapeTM.ComputableInSpaceWithOutput` together
with its core transport, composition, pairing, and fixed-budget combinators (including the
lightweight fixed-budget `fun_prop` rules), decoupled from `Complexity.LinearSpaceArith` and
`Complexity.InSpaceLib` so encoding generators such as `Encodings.Structure` do not pull in
arithmetic and list-space libraries.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.of_inO`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.exists_inO`: conversion with
  `ComputableInOWithOutput`, retaining the realizing machine.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.weaken`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.mono_le`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.length_le`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.of_enc_eq`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.of_encIn_eq`: bound weakening, output-length
  extraction, and encoding transport.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.comp`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.prod`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.append`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.ite`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.constZero`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.const`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.fst`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.snd`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.fst'`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.snd'`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.of_finite`: core closure rules.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_comp`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_comp_linear`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_prod`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_id`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_ite`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_const`: fixed-budget composition, pairing,
  identity, branching, and constants.
-/

public section

namespace Turing.MultiTapeTM

namespace ComputableInSpaceWithOutput

attribute [fun_prop] ComputableInSpaceWithOutput

section Combinators

variable {α β γ : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
  {encC : γ ↪ List Bool} {S₁ S₂ Bs : α → ℕ}

/-- Forget the explicit time bound of a `ComputableInOWithOutput` certificate, retaining its
machine. -/
theorem of_inO {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {S : α → ℕ}
    {f : α → β} {T : α → ℕ} (h : ComputableInOWithOutput f encIn encB T S) :
    ComputableInSpaceWithOutput f encIn encB S :=
  let ⟨c, hc, hl⟩ := h
  ⟨fun a => c * (T a + 1), c, hc, hl⟩

/-- Recover an existentially quantified `ComputableInOWithOutput` certificate from
`ComputableInSpaceWithOutput`, retaining the same realizing machine. -/
theorem exists_inO {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {S : α → ℕ}
    {f : α → β} (h : ComputableInSpaceWithOutput f encIn encB S) :
    ∃ T, ComputableInOWithOutput f encIn encB T S := by
  obtain ⟨t, c, hc, hl⟩ := h
  refine ⟨t, max c 1, hc.mono (fun a => ?_) (fun a => ?_), fun a => (hl a).trans ?_⟩
  · have : 1 ≤ max c 1 := le_max_right c 1
    nlinarith
  · exact Nat.mul_le_mul_right _ (le_max_left c 1)
  · exact Nat.mul_le_mul_right _ (le_max_left c 1)

/-- Weaken the charged workspace bound up to a constant factor via `BigOLe`. -/
theorem weaken {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {S S₁ : α → ℕ}
    {f : α → β} (h : ComputableInSpaceWithOutput f encIn encB S) (hS : S ≼ S₁) :
    ComputableInSpaceWithOutput f encIn encB S₁ :=
  let ⟨_, hT⟩ := h.exists_inO
  of_inO (hT.weaken (.refl _) hS)

/-- Weaken the charged workspace bound using a pointwise inequality. -/
theorem mono_le {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {S S₁ : α → ℕ}
    {f : α → β} (h : ComputableInSpaceWithOutput f encIn encB S) (hS : ∀ a, S a ≤ S₁ a) :
    ComputableInSpaceWithOutput f encIn encB S₁ :=
  h.weaken (.of_le hS)

/-- The encoded output length is bounded up to a constant factor by the charged workspace bound. -/
theorem length_le {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {S : α → ℕ}
    {f : α → β} (h : ComputableInSpaceWithOutput f encIn encB S) :
    (fun a => (encB (f a)).length) ≼ S :=
  let ⟨_, c, _, hl⟩ := h
  ⟨c, hl⟩

/-- Transport a charged workspace certificate to a function with identical encoded outputs. -/
theorem of_enc_eq {α β γ : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {S : α → ℕ} {f : α → β} {g : α → γ}
    (h : ComputableInSpaceWithOutput f encIn encB S) (he : ∀ a, encC (g a) = encB (f a)) :
    ComputableInSpaceWithOutput g encIn encC S :=
  let ⟨_, hT⟩ := h.exists_inO
  of_inO (hT.of_enc_eq he)

/-- Pull back a charged workspace certificate along an input map preserving the encoded word. -/
theorem of_encIn_eq {α α' β : Type*} {encIn : α ↪ List Bool} {encIn' : α' ↪ List Bool}
    {encB : β ↪ List Bool} {S : α → ℕ} {f : α → β} (e : α' → α)
    (h : ComputableInSpaceWithOutput f encIn encB S) (he : ∀ a, encIn' a = encIn (e a)) :
    ComputableInSpaceWithOutput (fun a => f (e a)) encIn' encB fun a => S (e a) :=
  let ⟨_, hT⟩ := h.exists_inO
  of_inO (hT.of_encIn_eq e fun a => (he a).symm)

/-- Compose two charged workspace-bounded functions, adding their space bounds. -/
theorem comp {α β γ : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {S₁ : α → ℕ} {f : α → β} {g : β → γ} {S₂ : β → ℕ}
    (hg : ComputableInSpaceWithOutput g encB encC S₂)
      (hf : ComputableInSpaceWithOutput f encIn encB S₁) :
    ComputableInSpaceWithOutput (fun a => g (f a)) encIn encC fun a => S₁ a + S₂ (f a) :=
  let ⟨_, hg⟩ := hg.exists_inO
  let ⟨_, hf⟩ := hf.exists_inO
  of_inO (hg.comp hf)

/-- Pair two charged workspace-bounded functions under `encProd`, adding their space bounds. -/
theorem prod {f : α → β} {g : α → γ} (hf : ComputableInSpaceWithOutput f encIn encB S₁)
    (hg : ComputableInSpaceWithOutput g encIn encC S₂) :
    ComputableInSpaceWithOutput (fun a => (f a, g a)) encIn (encProd encB encC)
      fun a => S₁ a + S₂ a :=
  let ⟨_, hf⟩ := hf.exists_inO
  let ⟨_, hg⟩ := hg.exists_inO
  of_inO (hf.prod hg)

/-- Compose within a shared workspace budget when the outer space bound fits the budget. -/
theorem budget_comp {α β γ : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {Bs : α → ℕ} {f : α → β} {g : β → γ} {Sg : β → ℕ}
    (hg : ComputableInSpaceWithOutput g encB encC Sg)
      (hf : ComputableInSpaceWithOutput f encIn encB Bs)
    (hS : (fun x => Sg (f x)) ≼ Bs) :
      ComputableInSpaceWithOutput (fun x => g (f x)) encIn encC Bs :=
  (hg.comp hf).weaken (.add (.refl _) hS)

/-- Compose a linear-space outer routine with an inner computation within a shared budget. -/
@[fun_prop]
theorem budget_comp_linear {α β γ : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {Bs : α → ℕ} {f : α → β} {g : β → γ}
    (hg : ComputableInSpaceWithOutput g encB encC fun b => (encB b).length)
    (hf : ComputableInSpaceWithOutput f encIn encB Bs) :
    ComputableInSpaceWithOutput (fun x => g (f x)) encIn encC Bs :=
  budget_comp hg hf hf.length_le

/-- Pair two computations sharing a common workspace budget under `encProd`. -/
@[fun_prop]
theorem budget_prod {f : α → β} {g : α → γ} (hf : ComputableInSpaceWithOutput f encIn encB Bs)
    (hg : ComputableInSpaceWithOutput g encIn encC Bs) :
    ComputableInSpaceWithOutput (fun x => (f x, g x)) encIn (encProd encB encC) Bs :=
  (hf.prod hg).weaken (.add (.refl _) (.refl _))

/-- Copy an encoded value when the caller's budget covers its input length. -/
@[fun_prop]
theorem budget_id {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (h : (fun a => (enc a).length) ≼ S) : ComputableInSpaceWithOutput (fun a => a) enc enc S :=
  (of_inO (ComputableInOWithOutput.of_eq fun _ => rfl)).weaken h

/-- Concatenate the encoded outputs of two space-bounded functions, adding their space bounds. -/
theorem append {α β γ δ : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {encD : δ ↪ List Bool} {S₁ S₂ : α → ℕ}
    {f₁ : α → β} {f₂ : α → γ} {g : α → δ}
    (h₁ : ComputableInSpaceWithOutput f₁ encIn encB S₁)
      (h₂ : ComputableInSpaceWithOutput f₂ encIn encC S₂)
    (hg : ∀ x, encD (g x) = encB (f₁ x) ++ encC (f₂ x)) :
    ComputableInSpaceWithOutput g encIn encD fun x => S₁ x + S₂ x :=
  let ⟨_, h₁⟩ := h₁.exists_inO
  let ⟨_, h₂⟩ := h₂.exists_inO
  of_inO (h₁.append h₂ hg)

/-- Branch on a space-bounded Boolean guard, charging the guard and the selected branch. -/
theorem ite {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {S₁ S₂ : α → ℕ}
    {c : α → Bool} {f g : α → β} {Sc : α → ℕ}
    (hc : ComputableInSpaceWithOutput c encIn encBool Sc)
      (hf : ComputableInSpaceWithOutput f encIn encB S₁)
    (hg : ComputableInSpaceWithOutput g encIn encB S₂) :
    ComputableInSpaceWithOutput (fun a => if c a then f a else g a) encIn encB
      fun a => Sc a + if c a then S₁ a else S₂ a :=
  let ⟨_, hc⟩ := hc.exists_inO
  let ⟨_, hf⟩ := hf.exists_inO
  let ⟨_, hg⟩ := hg.exists_inO
  of_inO (hc.ite hf hg)

/-- Branch on a Boolean guard within a shared workspace budget. -/
@[fun_prop]
theorem budget_ite {c : α → Bool} {f g : α → β}
    (hc : ComputableInSpaceWithOutput c encIn encBool Bs)
    (hf : ComputableInSpaceWithOutput f encIn encB Bs)
      (hg : ComputableInSpaceWithOutput g encIn encB Bs) :
    ComputableInSpaceWithOutput (fun x => if c x then f x else g x) encIn encB Bs :=
  (hc.ite hf hg).weaken (.add (.refl _) (.ite _ (.refl _) (.refl _)))

/-- A fixed output is computed within constant workspace, even when its input is unbounded: the
zero envelope is realized within `c * (0 + 1)` cells, as in `ComputableInOWithOutput.constZero`,
and weakens to any other bound by `mono_le`. -/
theorem constZero {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} (b : β) :
    ComputableInSpaceWithOutput (fun _ : α => b) encIn encB fun _ => 0 :=
  of_inO (ComputableInOWithOutput.constZero b)

/-- A fixed value, within any budget: its machine writes the value without reading the input, so
no allowance for the length of the input is needed. -/
@[fun_prop]
theorem budget_const (b : β) : ComputableInSpaceWithOutput (fun _ : α => b) encIn encB Bs :=
  (constZero b).mono_le fun _ => Nat.zero_le _

/-- A constant function is computable within workspace linear in the encoded input length. -/
theorem const {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} (b : β) :
    ComputableInSpaceWithOutput (fun _ : α => b) encIn encB fun a => (encIn a).length :=
  of_inO (ComputableInOWithOutput.const b)

/-- First projection of a framed pair in workspace linear in the encoded pair length. -/
theorem fst (enc₁ : β ↪ List Bool) (enc₂ : γ ↪ List Bool) :
    ComputableInSpaceWithOutput Prod.fst (encProd enc₁ enc₂) enc₁
      fun p => (encProd enc₁ enc₂ p).length :=
  of_inO (ComputableInOWithOutput.fst enc₁ enc₂)

/-- Second projection of a framed pair in workspace linear in the encoded pair length. -/
theorem snd (enc₁ : β ↪ List Bool) (enc₂ : γ ↪ List Bool) :
    ComputableInSpaceWithOutput Prod.snd (encProd enc₁ enc₂) enc₂
      fun p => (encProd enc₁ enc₂ p).length :=
  of_inO (ComputableInOWithOutput.snd enc₁ enc₂)

/-- First projection of a space-bounded pair-valued function, preserving its workspace bound. -/
@[fun_prop]
theorem fst' {S : α → ℕ} {f : α → β × γ}
    (h : ComputableInSpaceWithOutput f encIn (encProd encB encC) S) :
    ComputableInSpaceWithOutput (fun a => (f a).1) encIn encB S :=
  let ⟨_, h⟩ := h.exists_inO
  of_inO (ComputableInOWithOutput.fst' h)

/-- Second projection of a space-bounded pair-valued function, preserving its workspace bound. -/
@[fun_prop]
theorem snd' {S : α → ℕ} {f : α → β × γ}
    (h : ComputableInSpaceWithOutput f encIn (encProd encB encC) S) :
    ComputableInSpaceWithOutput (fun a => (f a).2) encIn encC S :=
  let ⟨_, h⟩ := h.exists_inO
  of_inO (ComputableInOWithOutput.snd' h)

/-- Any function on a finite domain is computable within workspace linear in the input length. -/
theorem of_finite {α β : Type*} [Finite α] {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    (f : α → β) :
    ComputableInSpaceWithOutput f encIn encB fun a => (encIn a).length :=
  of_inO (ComputableInDegree.of_finite f).inO_one

end Combinators

end ComputableInSpaceWithOutput

end Turing.MultiTapeTM
