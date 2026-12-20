/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
public import Cslib.Computability.Encoding.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelAppend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import Mathlib.Tactic.Linarith

/-!
# The framed encoding of pairs

`encProd enc₁ enc₂` encodes a pair as its framed first component (`Cslib.Encoding.delimit`)
followed by its second component. It has the capabilities of `Turing.MultiTapeTM.PairEncoding`.

Upstream's unfolding lemmas that `@[simps]` generates, such as `Cslib.Encoding.encProd_apply`, do
not rewrite in types. They are restated here and in the modules of the other encodings by `rfl`,
which does, and upstream's get low `simp` priority, so that the restatements apply first.

## Main definitions

* `Cslib.Encoding.encDelimited`: an encoding with every encoded value framed.
* `Cslib.Encoding.encProd`: the framed encoding of pairs.

## Main results

* `Turing.MultiTapeTM.length_le_encProd_left`, `Turing.MultiTapeTM.length_le_encProd_right`: each
  component's encoding length is bounded by the encoded pair length.
-/

attribute [simp low] Cslib.Encoding.encDelimited_apply Cslib.Encoding.encProd_apply

namespace Turing.MultiTapeTM

universe u v

variable {α : Type u} {β : Type v}

export Cslib.Encoding (encDelimited encProd length_encProd)

/-- Unfolding equation for `encDelimited`: frames `enc a` via `delimit`. -/
@[simp, nolint simpNF]
public lemma encDelimited_apply (enc : α ↪ List Bool) (a : α) :
    encDelimited enc a = delimit (enc a) := rfl

variable {enc₁ : α ↪ List Bool} {enc₂ : β ↪ List Bool}

-- Below the default priority: clients name it in `simp [encProd_apply]`, which would otherwise be
-- an unused argument.
/-- Unfolding equation for `encProd`: encodes a pair as `delimit (enc₁ p.1) ++ enc₂ p.2`. -/
@[simp 500, nolint simpNF]
public lemma encProd_apply (p : α × β) : encProd enc₁ enc₂ p = delimit (enc₁ p.1) ++ enc₂ p.2 :=
  rfl

/-- The encoded length of a pair is at least the encoded length of its first component. -/
public lemma length_le_encProd_left (enc₁ : α ↪ List Bool) (enc₂ : β ↪ List Bool) (p : α × β) :
    (enc₁ p.1).length ≤ (encProd enc₁ enc₂ p).length := by
  rw [length_encProd]; omega

/-- The encoded length of a pair is at least the encoded length of its second component. -/
public lemma length_le_encProd_right (enc₁ : α ↪ List Bool) (enc₂ : β ↪ List Bool) (p : α × β) :
    (enc₂ p.2).length ≤ (encProd enc₁ enc₂ p).length := by
  rw [length_encProd]; omega

/-- The framed pair encoding `encProd` supports linear projections and pairing. -/
public instance : PairEncoding enc₁ enc₂ (encProd enc₁ enc₂) where
  fst := .of_undelimit fun p => by simp
  snd := .of_dropDelimited fun p => by simp
  pairOn := fun {_ encIn f g t s} hf hg => by
    obtain ⟨c₁, k₁, Q₁, _, tm₁, h₁⟩ := Internal.NormalForm.bigO
      (show ComputableInO f encIn enc₁ t s from
        ⟨1, hf.mono (fun _ => by omega) (fun _ => by omega)⟩)
    obtain ⟨c₂, k₂, Q₂, _, tm₂, h₂⟩ := Internal.NormalForm.bigO
      (show ComputableInO g encIn enc₂ t s from
        ⟨1, hg.mono (fun _ => by omega) (fun _ => by omega)⟩)
    obtain ⟨c₀, k₀, Q₀, _, tm₀, h₀⟩ := Internal.NormalForm.linear
      (ComputableInDegree.of_delimit (f := id)
        (encIn := enc₁) (encMid := encDelimited enc₁) fun _ => rfl)
    let overhead := 6 * max k₁ k₀ + 20 + 2 * max (max k₁ k₀ + 2) k₂
    let ct := c₁ + c₂ + (c₀ + 4) * c₁ + c₀ + 9
    let cs := c₁ + c₂ + c₀ + 5 + overhead
    refine ⟨ct + cs, _, _, inferInstance, appendTM (tm₀.comp tm₁ true) tm₂, fun x => ?_⟩
    have h := ((h₁ x).comp (h₀ (f x)) true).append (h₂ x)
    change (appendTM (tm₀.comp tm₁ true) tm₂).ComputesInTimeAndSpace _ _ _ _
    have hl := (h₁ x).length_output_le
    have hp := length_le_encProd_left enc₁ enc₂ (f x, g x)
    have htime : c₀ * ((enc₁ (f x)).length + 1) + 4 * (enc₁ (f x)).length ≤
        (c₀ + 4) * c₁ * (t x + 1) + c₀ := by nlinarith
    have hspace : c₀ * ((enc₁ (f x)).length + 1) + 5 * (enc₁ (f x)).length ≤
        (c₀ + 5) * (encProd enc₁ enc₂ (f x, g x)).length + c₀ := by nlinarith
    have hct : ct * (t x + 1) ≤ (ct + cs) * (t x + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have hcs : cs * (s x + (encProd enc₁ enc₂ (f x, g x)).length + 1) ≤
        (ct + cs) * (s x + (encProd enc₁ enc₂ (f x, g x)).length + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have hm := h.mono (t' := ct * (t x + 1))
      (s' := cs * (s x + (encProd enc₁ enc₂ (f x, g x)).length + 1))
      (by dsimp [ct]; nlinarith)
      (by
        have ho := Nat.le_mul_of_pos_right overhead
          (Nat.succ_pos (s x + (encProd enc₁ enc₂ (f x, g x)).length))
        simp only [Nat.succ_eq_add_one] at ho
        dsimp [cs, overhead] at *
        nlinarith)
    exact (hm.mono hct hcs).computesInTimeAndSpace

end Turing.MultiTapeTM
