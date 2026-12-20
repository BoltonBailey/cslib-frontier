/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CheckerSlots
public import CslibFrontier.Computability.WordRAM.Trace.PackedVertex

/-!
# Packed words for signed vertex checkers

A fixed checker receives one batch of consecutive records per word. At a width large enough
for the doubled header and tag, the product of its signed counts is one exactly when
every local test passes. The labels can come from an arbitrary type.

## Main results

* `checkerWords_eval` evaluates the templates to the signed checker words of the labelled batches.
* `exists_checkerWords_count` supplies a single valid program for every admissible width.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped Nat

/-- Signed checker templates for consecutive batches of the ordered literal records. -/
@[expose] def checkerWords {α : Type*} (program : Desc) (width : ℕ)
    (records : List (Kind × (Fin 3 → α))) : List (List (Bool ⊕ α)) :=
  (vertexBatches width records).map (checkerSlots program width)

/-- The number of physical checker processors is the ceiling by capacity per word. -/
theorem checkerWords_length {α : Type*} (program : Desc) (width : ℕ)
    (records : List (Kind × (Fin 3 → α))) :
    (checkerWords program width records).length = records.length ⌈/⌉ (width / 24) := by
  rw [checkerWords, List.length_map, vertexBatches_length]

/-- Labelling the incidences of every checker template gives the signed checker words of the
labelled records, batched in the same order. -/
theorem checkerWords_eval {α : Type*} (program : Desc) (width : ℕ)
    (records : List (Kind × (Fin 3 → α))) (label : α → Bool) :
    (checkerWords program width records).map (List.map (Sum.elim id label)) =
      (vertexBatches width (labelledChecks records label)).map (vertexWord program width) := by
  have hbatches : vertexBatches width (labelledChecks records label) =
      (vertexBatches width records).map (labelledChecks · label) := by
    refine List.ext_getElem (by simp [vertexBatches_length, labelledChecks]) fun j _ _ => ?_
    simp only [List.getElem_map, vertexBatches_getElem, labelledChecks, List.map_take,
      List.map_drop]
  rw [checkerWords, List.map_map, hbatches, List.map_map]
  exact List.map_congr_left fun batch _ => checkerSlots_eval program width batch label

/-- The fixed signed checker implements the product of the packed templates. Fitting
the header and tag twice already leaves room for one record. -/
theorem exists_checkerWords_count :
    ∃ program : Desc, Signed.valid program ∧ ∀ {α : Type*}
      (width : ℕ) (records : List (Kind × (Fin 3 → α))) (label : α → Bool),
      2 * ((delimit (eDesc program)).length + 1) ≤ width →
      (∀ word ∈ checkerWords program width records, word.length = width) ∧
        ((checkerWords program width records).map
          (fun word => Signed.universalCount (word.map (Sum.elim id label)))).prod =
          if records.all (fun r => r.1.test (label ∘ r.2)) then 1 else 0 := by
  obtain ⟨program, hp, hcount⟩ := exists_checkerSlots_count
  refine ⟨program, hp, fun {α} width records label hheader => ?_⟩
  have hwidth : 24 ≤ width := by
    cases ht : program.table with
    | nil =>
      -- The empty batch must accept, but an empty transition table halts with zero.
      let n := (delimit (eDesc program)).length + 1
      have h := (hcount n [] label (by simp [n])).2
      rw [checkerSlots_eval] at h
      simp only [labelledChecks, List.map_nil, vertexWord, List.flatMap_nil,
        List.append_nil, Signed.universalCount, Signed.run_frame_append _ _ hp,
        List.all_nil, ite_true] at h
      have halt (x : List ℕ) : Signed.move program x (Signed.initial program) =
          .halt .zero := by
        simp [Signed.move, Signed.initial, init, Signed.actions, ht]
      generalize (_ : ℕ) ^ 100 = t at h
      cases t <;> simp [Turing.SignedReplay.count, halt] at h
    | cons entry rest =>
      simp only [length_delimit, eDesc_apply, length_encProd, ht, encList_cons,
        List.length_append, eKey_apply, eAct_apply] at hheader
      omega
  obtain ⟨hsize, hprod⟩ := count_vertexBatches (fun r : Kind × (Fin 3 → α) =>
    r.1.test (label ∘ r.2)) hwidth hheader (checkerSlots program width)
    (fun word => Signed.universalCount (word.map (Sum.elim id label)))
    (hcount width · label) records
  constructor
  · simpa only [checkerWords, List.forall_mem_map] using hsize
  · simpa only [checkerWords, List.map_map] using hprod

end Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins
