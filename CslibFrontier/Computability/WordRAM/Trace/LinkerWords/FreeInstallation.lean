/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords.FreeDiagram
public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagram

/-!
# Installing link bits and free exterior bits together

Use the native linker on records whose endpoints may coincide within a record.
Each free site has one such record. Different records always write disjoint slots.

## Main results

* `word_append` splits a joint assignment into ordinary links and free bits.
* `install_word` reads the assigned wiring word from memory initialized with the literals.
* `exec` gives the law of that memory and the exact number of random choices.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords.FreeDiagram

open Cslib.Probability BinaryChoice

variable {p n links free : ℕ}

/-- The wiring word seen by processor `i` at bit `j` under a joint assignment to the links and
free exterior sites. -/
noncomputable def word (F : FreeDiagram p n links free) (bits : BitString (links + free))
    (i : Fin p) (j : Fin n) : Bool :=
  LinkerWords.word
    (ExteriorChoices.assignedDiagram F.diagram F.site (fun k => bits (Fin.natAdd links k)))
    (fun l => bits (Fin.castAdd free l)) i j

/-- Splitting a joint assignment recovers `assignedDiagram` applied to the exterior bits. -/
theorem word_append (F : FreeDiagram p n links free) (β : BitString links) (τ : BitString free) :
    F.word (Fin.append β τ) =
      LinkerWords.word (ExteriorChoices.assignedDiagram F.diagram F.site τ) β := by
  unfold word
  have hβ : (fun l => Fin.append β τ (Fin.castAdd free l)) = β := by
    funext l; exact Fin.append_left β τ l
  have hτ : (fun k => Fin.append β τ (Fin.natAdd links k)) = τ := by
    funext k; exact Fin.append_right β τ k
  rw [hβ, hτ]

/-- A linked cell reads its link bit. -/
theorem word_endpoint (F : FreeDiagram p n links free) (bits : BitString (links + free))
    (u : Fin links × Fin 2) :
    F.word bits (F.diagram.endpoint u).1 (F.diagram.endpoint u).2 =
      bits (Fin.castAdd free u.1) := by
  unfold word
  simpa only [VerifierDiagram.assignedDiagram_endpoint] using
    LinkerWords.word_endpoint
      (ExteriorChoices.assignedDiagram F.diagram F.site (fun k => bits (Fin.natAdd links k)))
      (fun l => bits (Fin.castAdd free l)) u

/-- A free exterior site reads its self-link bit. -/
theorem word_site (F : FreeDiagram p n links free) (bits : BitString (links + free))
    (k : Fin free) :
    F.word bits (F.site k).1 (F.site k).2 = bits (Fin.natAdd links k) := by
  unfold word
  have hnot : F.site k ∉ Set.range
      (ExteriorChoices.assignedDiagram F.diagram F.site
        (fun k => bits (Fin.natAdd links k))).endpoint := by
    rintro ⟨u, hu⟩
    rw [VerifierDiagram.assignedDiagram_endpoint] at hu
    exact F.disjoint k u hu.symm
  rw [LinkerWords.word_of_notMem _ _ _ hnot]
  exact VerifierDiagram.assignedDiagram_literal_site F.diagram F.site _ k

/-- Any remaining slot reads the diagram's template literal. -/
theorem word_of_notMem (F : FreeDiagram p n links free) (bits : BitString (links + free))
    (s : Slot p n) (hs : s ∉ Set.range F.endpointSlot) :
    F.word bits s.1 s.2 = F.diagram.literal s := by
  rw [range_endpointSlot, Set.mem_union, not_or] at hs
  unfold word
  have hnot : s ∉ Set.range
      (ExteriorChoices.assignedDiagram F.diagram F.site
        (fun k => bits (Fin.natAdd links k))).endpoint := by
    simpa only [VerifierDiagram.assignedDiagram_endpoint] using hs.1
  rw [LinkerWords.word_of_notMem _ _ _ hnot]
  exact VerifierDiagram.assignedDiagram_literal_of_not_site F.diagram F.site _ s hs.2

/-- The canonical physical tape of endpoint and self-link coordinates. -/
structure EndpointTape (F : FreeDiagram p n links free) (src : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The processor of each endpoint record. -/
  processor : ∀ u : Fin (links + free) × Fin 2,
    mem (src + 4 * u.1.val + 2 * u.2.val) = (F.endpointSlot u).1.val
  /-- The bit offset of each endpoint record. -/
  slot : ∀ u : Fin (links + free) × Fin 2,
    mem (src + 4 * u.1.val + 2 * u.2.val + 1) = (F.endpointSlot u).2.val

/-- Every slot outside both links and free exterior sites carries its template literal. -/
@[expose] def LiteralTape (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ s, s ∉ Set.range F.endpointSlot → mem (address base s) = (F.diagram.literal s).toNat

/-- Fill both linked endpoints and self-linked free exterior sites with their sampled bits,
preserving all other memory cells. -/
noncomputable def install (F : FreeDiagram p n links free) (base : ℕ)
    (mem : ℕ → ℕ) (bits : BitString (links + free)) : ℕ → ℕ :=
  Function.extend (address base ∘ F.endpointSlot) (fun u => (bits u.1).toNat) mem

private theorem slot_fst (F : FreeDiagram p n links free) :
    Function.FactorsThrough Prod.fst F.endpointSlot :=
  fun _ _ h => F.endpointSlot_fst_eq h

private theorem install_slot (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ)
    (bits : BitString (links + free)) (u : Fin (links + free) × Fin 2) :
    F.install base mem bits (address base (F.endpointSlot u)) = (bits u.1).toNat :=
  (slotValues F.slot_fst base bits).extend_apply mem u

/-- An ordinary endpoint stores its link bit. -/
theorem install_endpoint (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ)
    (bits : BitString (links + free)) (u : Fin links × Fin 2) :
    F.install base mem bits (address base (F.diagram.endpoint u)) =
      (bits (Fin.castAdd free u.1)).toNat := by
  simpa only [endpointSlot_castAdd] using F.install_slot base mem bits (Fin.castAdd free u.1, u.2)

/-- Each free site stores the bit of its own record. -/
theorem install_site (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ)
    (bits : BitString (links + free)) (k : Fin free) :
    F.install base mem bits (address base (F.site k)) =
      (bits (Fin.natAdd links k)).toNat := by
  simpa only [endpointSlot_natAdd] using F.install_slot base mem bits (Fin.natAdd links k, 0)

/-- All addresses outside the endpoint array retain their original values. -/
theorem install_unlinked (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ)
    (bits : BitString (links + free)) {a : ℕ} (ha : a ∉ Set.range (address base ∘ F.endpointSlot)) :
    F.install base mem bits a = mem a := by
  exact Function.extend_apply' _ _ _ ha

/-- Every processor reads its assigned word once the literal tape has been initialized. -/
theorem install_word (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ)
    (hlit : F.LiteralTape base mem) (bits : BitString (links + free)) (i : Fin p) (j : Fin n) :
    F.install base mem bits (address base (i, j)) = (F.word bits i j).toNat := by
  change F.install base mem bits (address base (i, j)) = (F.word bits (i, j).1 (i, j).2).toNat
  by_cases he : (i, j) ∈ Set.range F.diagram.endpoint
  · obtain ⟨u, hu⟩ := he
    rw [← hu, F.install_endpoint, F.word_endpoint]
  · by_cases hs : (i, j) ∈ Set.range F.site
    · obtain ⟨k, hk⟩ := hs
      rw [← hk, F.install_site, F.word_site]
    · have hnot : (i, j) ∉ Set.range F.endpointSlot := by
        rw [range_endpointSlot, Set.mem_union, not_or]
        exact ⟨he, hs⟩
      have haddr : address base (i, j) ∉ Set.range (address base ∘ F.endpointSlot) := by
        rintro ⟨u, hu⟩
        exact hnot ⟨u, address_injective base hu⟩
      rw [F.install_unlinked base mem bits haddr, F.word_of_notMem bits (i, j) hnot]
      exact hlit (i, j) hnot

/-- The installed memory determines all link and free bits. -/
theorem install_injective (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ) :
    Function.Injective (F.install base mem) := by
  exact installed_injective F.slot_fst base mem

/-- The unchanged native linker program draws one fair bit per ordinary link and one fair bit
per self-linked free exterior site. -/
theorem exec (F : FreeDiagram p n links free) (w src base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 4 * (links + free) ≤ base) (hfit : Fits w (base + p * n))
    (htape : F.EndpointTape src mem) :
    ExecRandLaw w code (initial src (links + free) base n mem)
      (fun _ => True) (ticks (links + free)) (links + free) (·.mem)
      ((PMF.uniformOfFintype (BitString (links + free))).map (F.install base mem)) ∧
    AtDepth (links + free) (codeComp w code (initial src (links + free) base n mem)) := by
  exact exec_slots F.endpointSlot F.slot_fst w src base mem hsep hfit htape.processor htape.slot

end Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords.FreeDiagram

end
