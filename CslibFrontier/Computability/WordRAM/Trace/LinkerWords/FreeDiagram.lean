/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords

/-!
# Linker records for free processor slots

A free slot can be sampled by pointing both ends of one extra link to it.
The resulting endpoint map can repeat a slot within a record. Distinct records
still have disjoint slots, as required for two writes of the same bit.

## Main definitions

* `FreeDiagram` adds disjoint free sites to a wiring diagram.
* `FreeDiagram.endpointSlot` appends the repeated endpoints to the ordinary ones.

## Main results

* `FreeDiagram.endpointSlot_fst_eq` recovers the record from a slot.
* `FreeDiagram.range_endpointSlot` identifies the slots touched by the records.
* `FreeDiagram.endpoint_tape_le` bounds the space for four words per record.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

/-- A well-formed wiring diagram together with an embedded family of free exterior sites
disjoint from all linked endpoints. -/
structure FreeDiagram (p n links free : ℕ) where
  /-- The underlying linked wiring and literal template. -/
  diagram : Diagram p n links
  /-- The free exterior sites to be sampled independently by self-links. -/
  site : Fin free ↪ Slot p n
  /-- No free exterior site coincides with any linked endpoint. -/
  disjoint : ∀ i u, site i ≠ diagram.endpoint u

namespace FreeDiagram

variable {p n links free : ℕ}

/-- The ordinary links come first. Both ends of each free record point to its one site. -/
def endpointSlot (F : FreeDiagram p n links free) (u : Fin (links + free) × Fin 2) : Slot p n :=
  Fin.append (fun i => F.diagram.endpoint (i, u.2)) F.site u.1

@[simp]
theorem endpointSlot_castAdd (F : FreeDiagram p n links free) (i : Fin links) (f : Fin 2) :
    F.endpointSlot (Fin.castAdd free i, f) = F.diagram.endpoint (i, f) := by
  exact Fin.append_left _ _ i

@[simp]
theorem endpointSlot_natAdd (F : FreeDiagram p n links free) (k : Fin free) (f : Fin 2) :
    F.endpointSlot (Fin.natAdd links k, f) = F.site k := by
  exact Fin.append_right _ _ k

/-- Distinct records write to disjoint processor slots (only the two halves of a self-link
coincide). -/
theorem endpointSlot_fst_eq (F : FreeDiagram p n links free) {u v : Fin (links + free) × Fin 2}
    (h : F.endpointSlot u = F.endpointSlot v) : u.1 = v.1 := by
  obtain ⟨i, f⟩ := u
  obtain ⟨j, g⟩ := v
  revert h
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
    simp only [endpointSlot_castAdd, endpointSlot_natAdd]
  · exact fun h => congrArg (Fin.castAdd free) (congrArg Prod.fst (F.diagram.endpoint.injective h))
  · exact fun h => (F.disjoint b (a, f) h.symm).elim
  · exact fun h => (F.disjoint a (b, g) h).elim
  · exact fun h => congrArg (Fin.natAdd links) (F.site.injective h)

/-- The occupied slots are the linked endpoints together with the free exterior sites. -/
theorem range_endpointSlot (F : FreeDiagram p n links free) :
    Set.range F.endpointSlot = Set.range F.diagram.endpoint ∪ Set.range F.site := by
  ext s
  constructor
  · rintro ⟨⟨i, f⟩, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · exact Or.inl ⟨(j, f), (F.endpointSlot_castAdd j f).symm⟩
    · exact Or.inr ⟨k, (F.endpointSlot_natAdd k f).symm⟩
  · rintro (⟨⟨i, f⟩, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨(Fin.castAdd free i, f), F.endpointSlot_castAdd i f⟩
    · exact ⟨(Fin.natAdd links k, 0), F.endpointSlot_natAdd k 0⟩

/-- Linked endpoints and free exterior sites together occupy at most all `p * n` slots. -/
theorem two_mul_links_add_free_le (F : FreeDiagram p n links free) :
    2 * links + free ≤ p * n := by
  have h := Fintype.card_le_of_injective _
    (F.diagram.endpoint.injective.sumElim F.site.injective (fun u i => (F.disjoint i u).symm))
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- Combined link and free-site records number at most `p * n`. -/
theorem links_add_free_le (F : FreeDiagram p n links free) : links + free ≤ p * n := by
  have := F.two_mul_links_add_free_le
  omega

/-- The combined link and self-link endpoint tape fits in the unguessed certificate interval. -/
theorem endpoint_tape_le (F : FreeDiagram p n links free) :
    4 * (links + free) ≤ p * (2 * n - 1) * 6 := by
  have h := F.links_add_free_le
  have hh := Nat.mul_le_mul_left p (show 4 * n ≤ (2 * n - 1) * 6 by omega)
  rw [Nat.mul_assoc]
  rw [mul_left_comm] at hh
  exact (Nat.mul_le_mul_left 4 h).trans hh

-- A single free site uses both ends of one record even when there are no ordinary links.
private example : ∃ F : FreeDiagram 1 1 0 1, ∀ side : Fin 2, F.endpointSlot (0, side) = (0, 0) := by
  let F : FreeDiagram 1 1 0 1 := {
    diagram := {
      endpoint := ⟨fun u => Fin.elim0 u.1, fun u => Fin.elim0 u.1⟩
      literal := fun _ => false }
    site := ⟨fun _ => (0, 0), fun _ _ _ => Subsingleton.elim _ _⟩
    disjoint := fun _ u => Fin.elim0 u.1 }
  exact ⟨F, fun side => F.endpointSlot_natAdd 0 side⟩

end FreeDiagram

end Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

end
