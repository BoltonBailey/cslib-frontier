/-
Copyright (c) 2026 Samuel Schlesinger, Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Basic

/-!
# Party restriction and reindexing for monotone span programs

Restricting a monotone span program along an embedding `e : Party' ↪ Party` retains only the rows
assigned to parties in the image of `e`, does not increase total row count, and transports
coalition acceptance along `Finset.map e`. Relabeling along an equivalence `e : Party ≃ Party'`
is the special case along `e.symm.toEmbedding` and preserves size exactly.

## Main definitions

* `Cslib.Circuits.MonotoneSpanProgram.restrict`: restrict a monotone span program along an
  embedding of party types.
* `Cslib.Circuits.MonotoneSpanProgram.reindex`: relabel the parties of a monotone span program
  along an equivalence.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.size_restrict_le`: party restriction does not increase size.
* `Cslib.Circuits.MonotoneSpanProgram.accepts_restrict`: party restriction transports acceptance
  along `Finset.map e`.
* `Cslib.Circuits.MonotoneSpanProgram.size_reindex`: party reindexing preserves size.
* `Cslib.Circuits.MonotoneSpanProgram.accepts_reindex`: party reindexing transports acceptance
  along `Finset.map e.symm.toEmbedding`.
-/

public section

namespace Cslib.Circuits.MonotoneSpanProgram

/-- Restrict a monotone span program to the parties selected by an embedding `e`. -/
@[expose] def restrict {F Party Party' : Type*} (P : MonotoneSpanProgram F Party)
    (e : Party' ↪ Party) : MonotoneSpanProgram F Party' where
  tailDim := P.tailDim
  rowDim j := P.rowDim (e j)
  matrix j := P.matrix (e j)

/-- Restricting parties along an embedding does not increase the size of a monotone span program. -/
theorem size_restrict_le {F Party Party' : Type*} [Fintype Party] [Fintype Party']
    (P : MonotoneSpanProgram F Party) (e : Party' ↪ Party) :
    (P.restrict e).size ≤ P.size := by
  have h : (P.restrict e).size = ∑ i ∈ Finset.univ.map e, P.rowDim i :=
    (Finset.sum_map Finset.univ e P.rowDim).symm
  rw [h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Restricting parties along an embedding `e` transports acceptance along `Finset.map e`. -/
@[simp]
theorem accepts_restrict {F Party Party' : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (e : Party' ↪ Party) (s : Finset Party') :
    (P.restrict e).Accepts s ↔ P.Accepts (s.map e) := by
  refine not_iff_not.mp ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, hv0, hnull⟩ := (P.restrict e).exists_nullVector_of_not_accepts h
    refine P.not_accepts_of_exists_nullVector v hv0 fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact hnull j hj
  · obtain ⟨v, hv0, hnull⟩ := P.exists_nullVector_of_not_accepts h
    exact (P.restrict e).not_accepts_of_exists_nullVector v hv0 fun j hj =>
      hnull (e j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)

/-- Relabel the party index type of a monotone span program along an equivalence `e`. -/
@[expose] def reindex {F Party Party' : Type*} (P : MonotoneSpanProgram F Party)
    (e : Party ≃ Party') : MonotoneSpanProgram F Party' :=
  P.restrict e.symm.toEmbedding

/-- Reindexing parties preserves the size of a monotone span program. -/
@[simp]
theorem size_reindex {F Party Party' : Type*} [Fintype Party] [Fintype Party']
    (P : MonotoneSpanProgram F Party) (e : Party ≃ Party') :
    (P.reindex e).size = P.size :=
  le_antisymm (P.size_restrict_le e.symm.toEmbedding) <| by
    have h := (P.reindex e).size_restrict_le e.toEmbedding
    simpa only [size, reindex, restrict, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] using h

/-- Reindexing parties preserves acceptance under `Finset.map e.symm.toEmbedding`. -/
@[simp]
theorem accepts_reindex {F Party Party' : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (e : Party ≃ Party') (s : Finset Party') :
    (P.reindex e).Accepts s ↔ P.Accepts (s.map e.symm.toEmbedding) :=
  P.accepts_restrict e.symm.toEmbedding s

end Cslib.Circuits.MonotoneSpanProgram
