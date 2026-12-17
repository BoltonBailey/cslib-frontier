/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds

/-! # Computational capabilities of pair, option and list encodings

The classes contain proofs of plain computational capabilities, not selected machines or clocks.
Pairing retains independent time and workspace bounds and explicitly charges the output pair.
-/

namespace Turing.MultiTapeTM

universe u v w

/-! ### Encodings of pairs, options and lists -/

section Classes

variable {α : Type u} {β : Type v}

/-- `enc` encodes pairs compatibly with `enc₁` and `enc₂`. -/
public class PairEncoding (enc₁ : α ↪ List Bool) (enc₂ : β ↪ List Bool)
    (enc : α × β ↪ List Bool) : Prop where
  /-- Pairing on `Type`-level inputs; `Turing.MultiTapeTM.PairEncoding.pair` lifts this to any
  input universe. -/
  pairOn {γ : Type} {encIn : γ ↪ List Bool} {f : γ → α} {g : γ → β} {t s : γ → ℕ} :
    ComputableInTimeAndSpace f encIn enc₁ t s →
    ComputableInTimeAndSpace g encIn enc₂ t s →
    ∃ c, ComputableInTimeAndSpace (fun x => (f x, g x)) encIn enc
      (fun x => c * (t x + 1)) (fun x => c * (s x + (enc (f x, g x)).length + 1))
  /-- The first projection is computable in linear time and space. -/
  fst : ComputableInDegree Prod.fst enc enc₁ 1 1
  /-- The second projection is computable in linear time and space. -/
  snd : ComputableInDegree Prod.snd enc enc₂ 1 1

/-- `enc` encodes options compatibly with `enc₁`. -/
public class OptionEncoding (enc₁ : α ↪ List Bool) (enc : Option α ↪ List Bool) : Prop where
  /-- Testing an option for `none` is computable in linear time and space, with constant output
  length. -/
  isNone : ComputableInDegree Option.isNone enc encBool 1 0
  /-- `some` is computable in linear time and space. -/
  some : ComputableInDegree some enc₁ enc 1 1
  /-- `Option.getD` is computable in linear time and space. -/
  getD (d : α) : ComputableInDegree (fun o => o.getD d) enc enc₁ 1 1

/-- `enc` encodes lists compatibly with `enc₁`. -/
public class ListEncoding (enc₁ : α ↪ List Bool) (enc : List α ↪ List Bool) : Prop where
  /-- `List.headD` is computable in linear time and space. -/
  headD (d : α) : ComputableInDegree (fun l => l.headD d) enc enc₁ 1 1
  /-- `List.tail` is computable in linear time and space. -/
  tail : ComputableInDegree List.tail enc enc 1 1
  /-- Testing a list for emptiness is computable in linear time and space. -/
  isEmpty : ComputableInDegree List.isEmpty enc encBool 1 1

/-- Pairing is a combinator: functions `f` and `g` computable from a common input in any universe
within common bounds combine into `fun x => (f x, g x)`, within a constant factor of those bounds,
plus space for the encoded pair. Different bounds are covered by
`Turing.MultiTapeTM.PairEncoding.pair_mono`. -/
public theorem PairEncoding.pair {enc₁ : α ↪ List Bool} {enc₂ : β ↪ List Bool}
    {enc : α × β ↪ List Bool} [h : PairEncoding enc₁ enc₂ enc]
    {γ : Type w} {encIn : γ ↪ List Bool} {f : γ → α} {g : γ → β} {t s : γ → ℕ}
    (hf : ComputableInTimeAndSpace f encIn enc₁ t s)
    (hg : ComputableInTimeAndSpace g encIn enc₂ t s) :
    ∃ c, ComputableInTimeAndSpace (fun x => (f x, g x)) encIn enc
      (fun x => c * (t x + 1)) (fun x => c * (s x + (enc (f x, g x)).length + 1)) := by
  let S := {w : List Bool // ∃ x : γ, encIn x = w}
  let encS : S ↪ List Bool := ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩
  let dec (y : S) : γ := Classical.choose y.property
  have hdec (y : S) : encIn (dec y) = encS y := Classical.choose_spec y.property
  have hdec_enc (x : γ) : dec ⟨encIn x, x, rfl⟩ = x := encIn.injective (hdec ⟨encIn x, x, rfl⟩)
  obtain ⟨k₁, Q₁, hfin₁, tm₁, h₁⟩ := hf
  obtain ⟨k₂, Q₂, hfin₂, tm₂, h₂⟩ := hg
  obtain ⟨c, k, Q, hfin, tm, htm⟩ := h.pairOn (encIn := encS)
    (f := f ∘ dec) (g := g ∘ dec) (t := t ∘ dec) (s := s ∘ dec)
    ⟨k₁, Q₁, hfin₁, tm₁, fun y => hdec y ▸ h₁ (dec y)⟩
    ⟨k₂, Q₂, hfin₂, tm₂, fun y => hdec y ▸ h₂ (dec y)⟩
  refine ⟨c, k, Q, hfin, tm, fun x => ?_⟩
  have hx := htm ⟨encIn x, x, rfl⟩
  simp only [Function.comp_apply, hdec_enc x] at hx
  exact hx

/-- Pairing functions computable within different bounds. -/
public theorem PairEncoding.pair_mono {enc₁ : α ↪ List Bool} {enc₂ : β ↪ List Bool}
    {enc : α × β ↪ List Bool} [h : PairEncoding enc₁ enc₂ enc]
    {γ : Type w}
    {encIn : γ ↪ List Bool} {f : γ → α} {g : γ → β} {t₁ s₁ t₂ s₂ : γ → ℕ}
    (hf : ComputableInTimeAndSpace f encIn enc₁ t₁ s₁)
    (hg : ComputableInTimeAndSpace g encIn enc₂ t₂ s₂) :
    ∃ c, ComputableInTimeAndSpace (fun x => (f x, g x)) encIn enc
      (fun x => c * (t₁ x + t₂ x + 1))
      (fun x => c * (s₁ x + s₂ x + (enc (f x, g x)).length + 1)) :=
  h.pair (γ := γ) (encIn := encIn) (f := f) (g := g)
    (t := fun x => t₁ x + t₂ x) (s := fun x => s₁ x + s₂ x)
    (hf.mono (fun _ => Nat.le_add_right _ _) (fun _ => Nat.le_add_right _ _))
    (hg.mono (fun _ => Nat.le_add_left _ _) (fun _ => Nat.le_add_left _ _))

end Classes

end Turing.MultiTapeTM
