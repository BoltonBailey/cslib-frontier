/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CheckerSlots
public import CslibFrontier.Computability.WordRAM.Trace.PackedVertex
import CslibFrontier.Tactic.StrideOmega

/-!
# Packed words for signed vertex checkers

A fixed checker receives one batch of consecutive records per word. At a width large enough
for the doubled header and tag, the product of its signed counts is one exactly when
every local test passes. The labels can come from an arbitrary type.

## Main results

* `checkerWords_eval` evaluates the templates to the signed checker words of the labelled batches.
* `exists_checkerWords_count` supplies a single valid program for every admissible width.
* `exists_incidence_of_checkerWords_eq_inr` locates every incidence slot of the templates.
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

/-- An incidence slot of one checker record is one of its last three fields. -/
private theorem recordSlots_inr {α : Type*} (k : Kind) (p : Fin 3 → α) {j : ℕ} {x : α}
    (h : (recordSlots k p)[j]? = some (.inr x)) : ∃ c : Fin 3, j = 9 + c.val := by
  unfold recordSlots at h
  rcases j with _ | j
  · simp at h
  · rw [List.getElem?_cons_succ] at h
    by_cases hj : j < 8
    · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_ofFn] at h
      simp [hj] at h
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hj),
        List.getElem?_ofFn] at h
      simp only [List.length_ofFn] at h
      split at h
      · exact ⟨⟨j - 8, by omega⟩, show j + 1 = 9 + (j - 8) by omega⟩
      · simp at h

/-- An incidence slot of a run of checker records is a last field of one record. -/
private theorem flatMap_recordSlots_inr {α : Type*} (vs : List (Kind × (Fin 3 → α))) {j : ℕ}
    {x : α} (h : (vs.flatMap fun v => recordSlots v.1 v.2)[j]? = some (.inr x)) :
    ∃ k < vs.length, ∃ c : Fin 3, j = 12 * k + 9 + c.val := by
  induction vs generalizing j with
  | nil => simp at h
  | cons v vs ih =>
    have hl : (recordSlots v.1 v.2).length = 12 := by simp [recordSlots]
    rw [List.flatMap_cons] at h
    by_cases hj : j < 12
    · obtain ⟨c, hc⟩ := recordSlots_inr v.1 v.2 (by rwa [List.getElem?_append_left (by omega)] at h)
      exact ⟨0, by simp, c, by omega⟩
    · rw [List.getElem?_append_right (by omega), hl] at h
      obtain ⟨k, hk, c, hc⟩ := ih h
      exact ⟨k + 1, Nat.succ_lt_succ hk, c, by omega⟩

/-- An incidence slot of one checker word is a last field of one of its records. -/
private theorem checkerSlots_inr {α : Type*} (program : Desc) (n : ℕ)
    (vs : List (Kind × (Fin 3 → α))) {j : ℕ} {x : α}
    (h : (checkerSlots program n vs)[j]? = some (.inr x)) :
    ∃ k < vs.length, ∃ c : Fin 3,
      j = (delimit (eDesc program)).length + 12 * k + 9 + c.val := by
  unfold checkerSlots at h
  dsimp only at h
  by_cases hj : j < ((delimit (eDesc program)).map (Sum.inl : Bool → Bool ⊕ α) ++
      vs.flatMap (fun v => recordSlots v.1 v.2)).length
  · rw [List.getElem?_append_left hj] at h
    by_cases hj' : j < (delimit (eDesc program)).length
    · rw [List.getElem?_append_left (by simpa using hj')] at h
      simp at h
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hj'),
        List.length_map] at h
      obtain ⟨k, hk, c, hc⟩ := flatMap_recordSlots_inr vs h
      exact ⟨k, hk, c, by omega⟩
  · rw [List.getElem?_append_right (by omega), ← List.replicate_succ, List.getElem?_replicate] at h
    split at h <;> simp at h

/-- Every incidence slot of the checker templates is field `9 + c` of record `v`, in word
`v / (width / 24)` at record offset `v % (width / 24)`. When `24 ≤ width` and the header fits,
this is the position that `packedIncidenceSlot` gives port `c` of vertex `v`, so this is the
converse of `checkerWords_incidence`. -/
theorem exists_incidence_of_checkerWords_eq_inr {α : Type*} (program : Desc) (width : ℕ)
    (records : List (Kind × (Fin 3 → α))) {i j : ℕ} {x : α}
    (h : ((checkerWords program width records)[i]?).bind (fun word => word[j]?) =
      some (.inr x)) :
    ∃ v < records.length, ∃ c : Fin 3, i = v / (width / 24) ∧
      j = (delimit (eDesc program)).length + 12 * (v % (width / 24)) + 9 + c.val := by
  simp only [checkerWords, Option.bind_eq_some_iff, List.getElem?_map,
    Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨_, hvi, rfl⟩, hword⟩ := h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hvi
  rw [vertexBatches_getElem width records i hi] at hword
  obtain ⟨k, hk, c, hc⟩ := checkerSlots_inr program width _ hword
  simp only [List.length_take, List.length_drop, Nat.lt_min] at hk
  exact ⟨width / 24 * i + k, by omega, c, by stride_omega, by stride_omega⟩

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
