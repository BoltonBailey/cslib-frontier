/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Definitions
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Circuits.Basic
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-!
# Projections

Replacing each variable of a circuit by a constant or by another variable does not change its size.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

variable {ι κ G : Type}

/-- Each bit of `Φ X` is a constant or a fixed bit of `X`. -/
def IsProjection (Φ : Set κ → Set ι) : Prop := ∀ i, (∃ b : Prop, ∀ X, i ∈ Φ X ↔ b) ∨ ∃ j, ∀ X,
    i ∈ Φ X ↔ j ∈ X

/-- Replace the variable `i` by the variable or constant `φ i`. -/
private def Gate.project (φ : ι → κ ⊕ Bool) : Gate ι G → Gate κ G
  | .input i =>
    match φ i with
    | .inl j => .input j
    | .inr true => .and ∅
    | .inr false => .or ∅
  | .and s => .and s
  | .or s => .or s

private theorem Gate.children_project (φ : ι → κ ⊕ Bool) : ∀ g : Gate ι G,
    (g.project φ).children = g.children
  | .input i => by rw [project]; split <;> rfl
  | .and _ | .or _ => rfl

namespace MonotoneCircuit

/-- Replace each variable `i` by the variable or constant `φ i`. -/
@[reducible] private def project (C : MonotoneCircuit ι) (φ : ι → κ ⊕ Bool) :
    MonotoneCircuit κ where
  size := C.size
  gate g := (C.gate g).project φ
  acyclic g := by rw [Gate.children_project]; exact C.acyclic g
  output := C.output

private theorem fires_project (C : MonotoneCircuit ι) (φ : ι → κ ⊕ Bool) (X : Set κ)
    (g : Fin C.size) : (C.project φ).Fires X g ↔ C.Fires {i | (φ i).elim (· ∈ X) (· = true)} g := by
  induction g using C.gate_induction with
  | input g i h =>
    have h' : (C.project φ).gate g = (Gate.input i).project φ := congrArg (Gate.project φ) h
    rw [fires_input h]
    rcases hφ : φ i with j | _ | _ <;> simp only [Gate.project, hφ] at h'
    · simp [fires_input (C := C.project φ) h', hφ]
    · simp [fires_or (C := C.project φ) h', hφ]
    · simp [fires_and (C := C.project φ) h', hφ]
  | and g s h ih =>
    rw [fires_and h, fires_and (C := C.project φ) (congrArg (Gate.project φ) h)]
    exact forall₂_congr ih
  | or g s h ih =>
    rw [fires_or h, fires_or (C := C.project φ) (congrArg (Gate.project φ) h)]
    exact exists_congr fun g' => and_congr_right (ih g')

/-- A circuit of the same size does on `X` what `C` does on `Φ X`. -/
theorem exists_projection (C : MonotoneCircuit ι) {Φ : Set κ → Set ι} (hΦ : IsProjection Φ) :
    ∃ C' : MonotoneCircuit κ, C'.size = C.size ∧ ∀ X, C'.Accepts X ↔ C.Accepts (Φ X) := by
  classical
  have source (i : ι) : ∃ s : κ ⊕ Bool, ∀ X, i ∈ Φ X ↔ s.elim (· ∈ X) (· = true) := by
    obtain ⟨b, hb⟩ | ⟨j, hj⟩ := hΦ i
    · exact ⟨.inr (decide b), by simpa using hb⟩
    · exact ⟨.inl j, hj⟩
  choose φ hφ using source
  refine ⟨C.project φ, rfl, fun X => ?_⟩
  rw [show Φ X = {i | (φ i).elim (· ∈ X) (· = true)} from Set.ext fun i => hφ i X]
  exact C.fires_project φ X C.output

end MonotoneCircuit

end MonotoneMatching

end Cslib.CryptoNotes
