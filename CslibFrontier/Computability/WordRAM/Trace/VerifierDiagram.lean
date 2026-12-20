/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords

/-!
# Pinning and assigning literals in linker diagrams

Pins replace selected template literals. Assignments override the resulting literals on
an embedded family of sites. Neither operation changes the endpoints of the links.

## Main definitions

* `VerifierDiagram.pinnedDiagram` overrides literals according to a partial assignment.
* `ExteriorChoices.assignedDiagram` supplies a bit vector at distinct sites.

## Main results

* `assignedDiagram_reindex` preserves the diagram when sites and bits are permuted together.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.ExteriorChoices

open LinkerWords

/-- A physical diagram with its selected exterior literals supplied by one assignment. -/
noncomputable def assignedDiagram {p n k links : ℕ} (D : Diagram p n links)
    (sites : Fin k ↪ Slot p n) (bits : BitString k) : Diagram p n links where
  endpoint := D.endpoint
  literal := Function.extend sites bits D.literal

end Cslib.WordRAM.RegisterTrace.Compiler.ExteriorChoices

namespace Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram

open LinkerWords ExteriorChoices

section Pins

variable {p n links : ℕ}

/-- The diagram whose literal template is overridden by the pinned literal wherever `pin`
gives one. The links are unchanged. -/
@[expose] def pinnedDiagram (D : Diagram p n links) (pin : Slot p n → Option Bool) :
    Diagram p n links where
  endpoint := D.endpoint
  literal s := (pin s).getD (D.literal s)

@[simp]
theorem pinnedDiagram_endpoint (D : Diagram p n links) (pin : Slot p n → Option Bool) :
    (pinnedDiagram D pin).endpoint = D.endpoint := rfl

@[simp]
theorem pinnedDiagram_literal (D : Diagram p n links) (pin : Slot p n → Option Bool)
    (s : Slot p n) : (pinnedDiagram D pin).literal s = (pin s).getD (D.literal s) := rfl

/-- An assigned site reads its assigned bit as a literal. -/
@[simp]
theorem assignedDiagram_literal_site {k : ℕ} (D : Diagram p n links) (sites : Fin k ↪ Slot p n)
    (bits : BitString k) (i : Fin k) :
    (assignedDiagram D sites bits).literal (sites i) = bits i :=
  sites.injective.extend_apply bits D.literal i

/-- A cell outside the sites keeps its template literal. -/
theorem assignedDiagram_literal_of_not_site {k : ℕ} (D : Diagram p n links)
    (sites : Fin k ↪ Slot p n) (bits : BitString k) (s : Slot p n)
    (hs : s ∉ Set.range sites) : (assignedDiagram D sites bits).literal s = D.literal s :=
  Function.extend_apply' _ _ _ hs

@[simp]
theorem assignedDiagram_endpoint {k : ℕ} (D : Diagram p n links) (sites : Fin k ↪ Slot p n)
    (bits : BitString k) : (assignedDiagram D sites bits).endpoint = D.endpoint := by
  unfold assignedDiagram
  rfl

/-- Renumbering the sites together with the assigned bits gives the same diagram. -/
theorem assignedDiagram_reindex {k k' : ℕ} (D : Diagram p n links) (sites : Fin k ↪ Slot p n)
    (σ : Fin k' ≃ Fin k) (bits : BitString k) :
    assignedDiagram D (σ.toEmbedding.trans sites) (bits ∘ σ) = assignedDiagram D sites bits := by
  change Diagram.mk D.endpoint (Function.extend (sites ∘ σ) (bits ∘ σ) D.literal) =
    Diagram.mk D.endpoint (Function.extend sites bits D.literal)
  rw [σ.injective.extend_comp sites.injective]
  have h : Function.extend σ (bits ∘ σ) (D.literal ∘ sites) = bits := by
    funext i
    simp only [Equiv.extend_apply, Function.comp_apply, Equiv.apply_symm_apply]
  rw [h]

/-- The two-stage word: links first, then assigned sites, then pins, then the template. -/
theorem word_assigned_pinnedDiagram {k : ℕ} (D : Diagram p n links)
    (pin : Slot p n → Option Bool) (sites : Fin k ↪ Slot p n) (τ : BitString k)
    (bits : BitString links) (s : Slot p n) (hs : s ∉ Set.range D.endpoint) :
    word (assignedDiagram (pinnedDiagram D pin) sites τ) bits s.1 s.2 =
      Function.extend sites τ (fun s => (pin s).getD (D.literal s)) s :=
  word_of_notMem _ bits s hs

end Pins

end Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram

end
