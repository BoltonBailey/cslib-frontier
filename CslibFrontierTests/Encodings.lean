/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts

/-!
# Tests for the framed encodings
-/

namespace CslibFrontierTests.Encodings

open Turing.MultiTapeTM

/-! ### The encoded words agree with the definitions that `Cslib.Encoding` replaced -/

section FormerDefinitions

variable {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)

/-- The former `unframe`. -/
def formerUnframe : List Bool → List Bool
  | true :: b :: v => b :: formerUnframe v
  | _ => []

/-- The former `dropFrame`. -/
def formerDropFrame : List Bool → List Bool
  | true :: _ :: v => formerDropFrame v
  | false :: v => v
  | _ => []

-- Every word, including words that are not codes, is read as before.
theorem undelimit_eq_formerUnframe : ∀ w, undelimit w = formerUnframe w
  | [] | [true] | false :: _ => by simp [formerUnframe]
  | true :: b :: v => by simp [formerUnframe, undelimit_eq_formerUnframe v]

theorem dropDelimited_eq_formerDropFrame : ∀ w, dropDelimited w = formerDropFrame w
  | [] | [true] | false :: _ => by simp [formerDropFrame]
  | true :: b :: v => by simp [formerDropFrame, dropDelimited_eq_formerDropFrame v]

example (w : List Bool) : frame w = w.flatMap (fun b => [true, b]) ++ [false] := rfl

example (a : α) : encDelimited e₁ a = frame (e₁ a) := rfl

example (p : α × β) : encPair e₁ e₂ p = frame (e₁ p.1) ++ e₂ p.2 := rfl

example {γ : α → Type} (e : ∀ a, γ a ↪ List Bool) (x : Σ a, γ a) :
    encSigma e₁ e x = frame (e₁ x.1) ++ e x.1 x.2 := rfl

example (l : List α) : encList e₁ l = l.flatMap (frame ∘ e₁) := rfl

example (x : α ⊕ β) :
    encSum e₁ e₂ x = Sum.elim (fun a => false :: e₁ a) (fun b => true :: e₂ b) x := rfl

example (n : ℕ) : encNat n = n.bits := rfl

example (b : Bool) : encBool b = [b] := rfl

example (w : List Bool) : encBits w = w := rfl

example (u : Unit) : encUnit u = [] := rfl

end FormerDefinitions

/-! ### The applied encodings rewrite definitionally, also in types -/

section Definitional

variable {α β : Type} {γ : α → Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
  (e : ∀ a, γ a ↪ List Bool)

example (b : Bool) : encBool b = [b] := by dsimp only [encBool_apply]

example (n : ℕ) : encNat n = n.bits := by dsimp only [encNat_apply]

example (w : List Bool) : encBits w = w := by dsimp only [encBits_apply]

example (u : Unit) : encUnit u = [] := by dsimp only [encUnit_apply]

example (a : α) (b : β) : encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b := by
  dsimp only [encPair_apply]

example (a : α) : encDelimited e₁ a = frame (e₁ a) := by dsimp only [encDelimited_apply]

example (a : α) (c : γ a) : encSigma e₁ e ⟨a, c⟩ = frame (e₁ a) ++ e a c := by
  dsimp only [encSigma_apply]

example (a : α) : encSum e₁ e₂ (.inl a) = false :: e₁ a := by dsimp only [encSum_inl]

example (b : β) : encSum e₁ e₂ (.inr b) = true :: e₂ b := by dsimp only [encSum_inr]

example (a : α) (l : List α) : encList e₁ (a :: l) = frame (e₁ a) ++ encList e₁ l := by
  dsimp only [encList_cons]

end Definitional

example : frame [true, false] = [true, true, true, false, false] := rfl

example : encPair encNat encBool (2, true) = [true, false, true, true, false, true] := by
  decide

example : encList encBool [true, false] = [true, true, false, true, false, false] := rfl

example (w u : List Bool) : undelimit (frame w ++ u) = w := undelimit_delimit_append w u

-- Binary successor can expose its raw output word with precisely the same time/space bounds.
example : ComputableInTimeAndSpace (fun n : ℕ => encNat (n + 1)) encNat encBits
    (fun n => 2 * (encNat n).length + 3) (fun _ => 0) :=
  let ⟨k, Q, hQ, tm, h⟩ := computableInTimeAndSpace_succ
  ⟨k, Q, hQ, tm, h⟩

-- The encoded successor, one digit longer after a carry out, is written within the linear clock.
example (n : ℕ) : (encNat (n + 1)).length ≤ 2 * (encNat n).length + 3 :=
  computableInTimeAndSpace_succ.length_le n

-- Binary predecessor and zero test: one transducer each, with the same exact bounds.
example : ComputableInTimeAndSpace (fun n : ℕ => encNat (n - 1)) encNat encBits
    (fun n => 2 * (encNat n).length + 3) (fun _ => 0) :=
  let ⟨k, Q, hQ, tm, h⟩ := computableInTimeAndSpace_pred
  ⟨k, Q, hQ, tm, h⟩

example : ComputableInTimeAndSpace (fun n : ℕ => encBool (decide (n = 0))) encNat encBits
    (fun n => 2 * (encNat n).length + 3) (fun _ => 0) :=
  let ⟨k, Q, hQ, tm, h⟩ := computableInTimeAndSpace_isZero
  ⟨k, Q, hQ, tm, h⟩

-- Concrete instances: the borrow out of `4 = 0b100` drops the leading digit, `0 - 1 = 0`, and the
-- clock for `4` (three digits) is `9` steps.
example : encNat (4 - 1) = [true, true] ∧ encNat (0 - 1) = [] ∧
    encNat (6 - 1) = [true, false, true] ∧ (fun n => 2 * (encNat n).length + 3) 4 = 9 := by
  decide

example : encBool (decide ((0 : ℕ) = 0)) = [true] ∧ encBool (decide ((4 : ℕ) = 0)) = [false] := by
  decide

end CslibFrontierTests.Encodings
