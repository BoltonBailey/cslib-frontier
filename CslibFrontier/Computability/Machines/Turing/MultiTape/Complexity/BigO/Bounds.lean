/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigOLe
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import Mathlib.Tactic.Linarith

/-!
# Independent computation bounds and encoded-output growth

Time, workspace and encoded output are separate obligations. These rules package, weaken, transport
or forget the encoded-output charge of a realizing machine without normalizing it or importing a
higher construction calculus. In particular,
`Turing.MultiTapeTM.computableInOWithOutput_iff_computableInO_and_length_le` and
`Turing.MultiTapeTM.computableInSpaceWithOutput_iff_computableInSpace_and_length_le` decompose the
output-charged predicates into uncharged machine bounds plus a pointwise output-length bound.

## Main results

* `Turing.MultiTapeTM.ComputableInOWithOutput.computableInO`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.length_le`,
  `Turing.MultiTapeTM.ComputableInO.with_output_bound`,
  `Turing.MultiTapeTM.computableInOWithOutput_iff_computableInO_and_length_le`: equivalence between
  output-charged `ComputableInOWithOutput` and uncharged `ComputableInO` with an output-length
  bound.
* `Turing.MultiTapeTM.ComputableInOWithOutput.of_bounds`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.mono`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.mono_time`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.mono_le`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.weaken`,
  `Turing.MultiTapeTM.ComputableInO.of_bounds`, `Turing.MultiTapeTM.ComputableInO.weaken`:
  packaging exact machine bounds and weakening asymptotic time and space bounds.
* `Turing.MultiTapeTM.ComputableInOWithOutput.of_enc_eq`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.of_encIn_eq`: transport along encoding-preserving
  output and input maps without changing the realizing machine.
* `Turing.MultiTapeTM.ComputableInOWithOutput.computableInPolyTime`: upgrading polynomially
  bounded time and space certificates to `ComputableInPolyTime`.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.computableInSpace`,
  `Turing.MultiTapeTM.ComputableInSpace.with_output_bound`,
  `Turing.MultiTapeTM.computableInSpaceWithOutput_iff_computableInSpace_and_length_le`: equivalence
  between output-charged and uncharged space bounds.
-/

public section
namespace Turing.MultiTapeTM.ComputableInOWithOutput

open Cslib

variable {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
  {T S : α → ℕ}

/-- Forget the encoded-output charge, retaining the same realizing machine. -/
theorem computableInO (h : ComputableInOWithOutput f encIn encOut T S) :
    ComputableInO f encIn encOut T S :=
  let ⟨c, hc, _⟩ := h
  ⟨c, hc⟩

/-- The encoded value is within the certificate's existing workspace charge. -/
theorem length_le (h : ComputableInOWithOutput f encIn encOut T S) :
    ∃ c, ∀ a, (encOut (f a)).length ≤ c * (S a + 1) :=
  let ⟨c, _, hl⟩ := h
  ⟨c, hl⟩

/-- Exact plain machine bounds and an explicit output charge supply asymptotic bounds. -/
theorem of_bounds {t s : α → ℕ}
    (hf : ComputableInTimeAndSpace f encIn encOut t s) (k : ℕ)
    (ht : ∀ a, t a ≤ k * (T a + 1)) (hs : ∀ a, s a ≤ k * (S a + 1))
    (hl : ∀ a, (encOut (f a)).length ≤ k * (S a + 1)) :
    ComputableInOWithOutput f encIn encOut T S :=
  ⟨k, hf.mono ht hs, hl⟩

/-- Weaken both bounds by independent pointwise estimates and a common constant. -/
theorem mono {T' S' : α → ℕ} (h : ComputableInOWithOutput f encIn encOut T S) (k : ℕ)
    (hT : ∀ a, T a ≤ k * (T' a + 1)) (hS : ∀ a, S a ≤ k * (S' a + 1)) :
    ComputableInOWithOutput f encIn encOut T' S' :=
  let ⟨c, hc, hl⟩ := h
  of_bounds hc (c * (k + 1)) (fun a => by nlinarith [hT a])
    (fun a => by nlinarith [hS a]) (fun a => by nlinarith [hS a, hl a])

/-- Weaken only the time bound up to a constant, keeping the space bound. -/
theorem mono_time {T' : α → ℕ} (h : ComputableInOWithOutput f encIn encOut T S) (k : ℕ)
    (hT : ∀ a, T a ≤ k * (T' a + 1)) : ComputableInOWithOutput f encIn encOut T' S :=
  h.mono (k + 1) (fun a => (hT a).trans (Nat.mul_le_mul_right _ (Nat.le_succ k)))
    fun _ => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))

/-- Pointwise larger bounds retain the same encoded-output charge. -/
theorem mono_le {T' S' : α → ℕ} (h : ComputableInOWithOutput f encIn encOut T S)
    (hT : ∀ a, T a ≤ T' a) (hS : ∀ a, S a ≤ S' a) :
    ComputableInOWithOutput f encIn encOut T' S' :=
  h.mono 1 (fun a => by have := hT a; omega) (fun a => by have := hS a; omega)

/-- Weaken independent time and charged workspace bounds up to constants. -/
theorem weaken {T' S' : α → ℕ} (h : ComputableInOWithOutput f encIn encOut T S)
    (hT : T ≼ T') (hS : S ≼ S') : ComputableInOWithOutput f encIn encOut T' S' :=
  let ⟨k₁, h₁⟩ := hT
  let ⟨k₂, h₂⟩ := hS
  h.mono (k₁ + k₂) (fun a => (h₁ a).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (fun a => (h₂ a).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

/-- An equal encoded output reuses the same machine and both resource budgets. -/
theorem of_enc_eq {γ : Type*} {encC : γ ↪ List Bool} {g : α → γ}
    (h : ComputableInOWithOutput f encIn encOut T S) (hg : ∀ a, encC (g a) = encOut (f a)) :
    ComputableInOWithOutput g encIn encC T S := by
  obtain ⟨c, ⟨k, State, hfinite, tm, htm⟩, hl⟩ := h
  exact ⟨c, ⟨k, State, hfinite, tm, fun a => hg a ▸ htm a⟩,
    fun a => by rw [hg a]; exact hl a⟩

/-- Pull back along an input map preserving the complete encoded word. No algorithm for the
semantic map is assumed: the realizing machine receives exactly the same word. -/
theorem of_encIn_eq {δ : Type*} {encD : δ ↪ List Bool}
    (h : ComputableInOWithOutput f encIn encOut T S) (g : δ → α)
    (hg : ∀ a, encIn (g a) = encD a) :
    ComputableInOWithOutput (f ∘ g) encD encOut (T ∘ g) (S ∘ g) := by
  obtain ⟨c, ⟨k, State, hfinite, tm, htm⟩, hl⟩ := h
  exact ⟨c, ⟨k, State, hfinite, tm, fun a => hg a ▸ htm (g a)⟩, fun a => hl (g a)⟩

/-- Polynomial bounds on both resource functions give a plain polynomial-time certificate. -/
theorem computableInPolyTime (h : ComputableInOWithOutput f encIn encOut T S)
    (hT : PolyBounded (fun a => (encIn a).length) T)
    (hS : PolyBounded (fun a => (encIn a).length) S) :
    ComputableInPolyTime f encIn encOut := by
  obtain ⟨c, h, _⟩ := h
  obtain ⟨ct, dt, ht⟩ := hT.exists_le
  obtain ⟨cs, ds, hs⟩ := hS.exists_le
  refine ⟨fun n => c * (ct * (n + 1) ^ dt + 1),
    fun n => c * (cs * (n + 1) ^ ds + 1), by fun_prop, by fun_prop, h.mono ?_ ?_⟩
  · exact fun a => Nat.mul_le_mul_left _ (Nat.add_le_add_right (ht a) 1)
  · exact fun a => Nat.mul_le_mul_left _ (Nat.add_le_add_right (hs a) 1)

end Turing.MultiTapeTM.ComputableInOWithOutput

namespace Turing.MultiTapeTM

variable {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
  {T S T' S' t s : α → ℕ}

/-- Add an independently proved output-length bound to an uncharged machine certificate. -/
public theorem ComputableInO.with_output_bound (h : ComputableInO f encIn encOut T S)
    (hl : (fun a => (encOut (f a)).length) ≼ S) : ComputableInOWithOutput f encIn encOut T S := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := hl
  refine ⟨c + d, hc.mono (fun a => Nat.mul_le_mul_right _ (Nat.le_add_right c d))
    (fun a => Nat.mul_le_mul_right _ (Nat.le_add_right c d)), ?_⟩
  exact fun a => (hd a).trans (Nat.mul_le_mul_right _ (Nat.le_add_left d c))

/-- Charged computability is exactly uncharged computation and a separate output-growth bound.
The two existential constants can be enlarged to a common constant without changing machines. -/
public theorem computableInOWithOutput_iff_computableInO_and_length_le :
    ComputableInOWithOutput f encIn encOut T S ↔ ComputableInO f encIn encOut T S ∧
      (fun a => (encOut (f a)).length) ≼ S :=
  ⟨fun h => ⟨h.computableInO, h.length_le⟩, fun ⟨h, hl⟩ => h.with_output_bound hl⟩

/-- Bounds up to constant factors. -/
public theorem ComputableInO.of_bounds (h : ComputableInTimeAndSpace f encIn encOut t s)
    (ht : t ≼ T) (hs : s ≼ S) : ComputableInO f encIn encOut T S :=
  let ⟨k₁, h₁⟩ := ht
  let ⟨k₂, h₂⟩ := hs
  ⟨k₁ + k₂, h.mono (fun a => (h₁ a).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    fun a => (h₂ a).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩

/-- Weakening the bounds, up to constant factors. -/
public theorem ComputableInO.weaken (h : ComputableInO f encIn encOut T S)
    (hT : T ≼ T') (hS : S ≼ S') : ComputableInO f encIn encOut T' S' :=
  let ⟨c, hc⟩ := h
  .of_bounds hc ((BigOLe.const_mul c (u := fun a => T a + 1)
    (.of_le_linear 1 1 fun _ => by omega)).trans hT)
    ((BigOLe.const_mul c (u := fun a => S a + 1) (.of_le_linear 1 1 fun _ => by omega)).trans hS)

/-- Forget the encoded-output charge of a space certificate, retaining the same realizing machine.
-/
public theorem ComputableInSpaceWithOutput.computableInSpace
    (h : ComputableInSpaceWithOutput f encIn encOut S) : ComputableInSpace f encIn encOut S :=
  let ⟨t, c, hc, _⟩ := h
  ⟨t, c, hc⟩

/-- Add an independently proved output-length bound to an uncharged space certificate. -/
public theorem ComputableInSpace.with_output_bound (h : ComputableInSpace f encIn encOut S)
    (hl : (fun a => (encOut (f a)).length) ≼ S) : ComputableInSpaceWithOutput f encIn encOut S := by
  obtain ⟨t, c, hc⟩ := h
  obtain ⟨d, hd⟩ := hl
  refine ⟨t, c + d, hc.mono (fun _ => le_rfl)
    (fun a => Nat.mul_le_mul_right _ (Nat.le_add_right c d)), ?_⟩
  exact fun a => (hd a).trans (Nat.mul_le_mul_right _ (Nat.le_add_left d c))

/-- Charged space computability is exactly uncharged space computability and a separate
output-growth bound. -/
public theorem computableInSpaceWithOutput_iff_computableInSpace_and_length_le :
    ComputableInSpaceWithOutput f encIn encOut S ↔ ComputableInSpace f encIn encOut S ∧
      (fun a => (encOut (f a)).length) ≼ S :=
  ⟨fun h => ⟨h.computableInSpace, let ⟨_, c, _, hl⟩ := h; ⟨c, hl⟩⟩,
    fun ⟨h, hl⟩ => h.with_output_bound hl⟩

end Turing.MultiTapeTM
