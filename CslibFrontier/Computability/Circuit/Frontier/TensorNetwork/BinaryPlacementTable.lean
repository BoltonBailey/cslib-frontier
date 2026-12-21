/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CountingSort
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.NodupEquivFin

/-!
# Contiguous lists of old positions at a shrinking destination

Stable counting sort groups two-word records by their selected destination. The
common fiber size gives the starting offset of every list. Reading successive
source words there enumerates exactly the old positions that enter that tensor.

## Main results

* `holdsRecords_rows_iff` characterizes the input array cell by cell.
* `sort_spec` gives the output addresses, workspace and time bound for the stable sort.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

open Algorithms.WordRAM WordRAM WordRAM.Realization DataStructure

variable {n m : ℕ} (owner : Fin n → Fin m)

/-- A placement record holds the destination followed by the original vertex number. -/
private def row (i : Fin n) : Fin 2 → ℕ := ![(owner i).val, i.val]

/-- Initial placement records are emitted in old-vertex order. -/
def rows := (List.finRange n).map (row owner)

/-- Reading both fields of each placement record in source order. -/
theorem holdsRecords_rows_iff {base : ℕ} {mem : ℕ → ℕ} :
    HoldsRecords 2 base (rows owner) mem ↔ ∀ i : Fin n,
      mem (base + 2 * i.val) = (owner i).val ∧ mem (base + 2 * i.val + 1) = i.val := by
  rw [Fin.forall_iff]
  unfold HoldsRecords rows
  simp [row, Fin.forall_fin_two]

/-- The sources of one destination, preserving their original order. -/
private def sources (v : ℕ) := (List.finRange n).filter fun i => decide ((owner i).val = v)

/-- Reading the destination list gives a bijection onto its physical source fiber. -/
private def sourceEquiv (v : Fin m) : Fin (sources owner v).length ≃ {u // owner u = v} :=
  (List.Nodup.getEquiv _ (List.nodup_finRange n |>.filter _)).trans
    (Equiv.subtypeEquivRight fun u => by simp [Fin.ext_iff])

/-- Each list has the same length as its physical fiber. -/
private theorem sources_length {q : ℕ} (regular : ∀ v, Nat.card {u // owner u = v} = q)
    (v : Fin m) : (sources owner v).length = q := by
  rw [← regular v, ← Nat.card_congr (sourceEquiv owner v), Nat.card_fin]

/-- Fixed-stride index of a source within a regular fiber. -/
def sourceAt {q : ℕ} (regular : ∀ v, Nat.card {u // owner u = v} = q) (v : Fin m) :
    Fin q ≃ {u // owner u = v} :=
  (finCongr (sources_length owner regular v).symm).trans (sourceEquiv owner v)

/-- Exact row read at an offset within a sorted destination list. -/
private theorem sorted_get {q : ℕ} (regular : ∀ v, Nat.card {u // owner u = v} = q)
    (v : Fin m) (j : Fin q) :
    (countingSortPure m (fun a => a 0) (rows owner))[v.val * q + j.val]? =
      some (row owner (sourceAt owner regular v j).val) := by
  let group (k : ℕ) := (rows owner).filter fun a => decide (a 0 = k)
  have hgroup (k : ℕ) : group k = (sources owner k).map (row owner) := by
    unfold group rows sources
    rw [List.filter_map]
    rfl
  have hlen : ∀ k ∈ List.range m, (group k).length = q := by
    intro k hk
    rw [hgroup, List.length_map]
    exact sources_length owner regular ⟨k, List.mem_range.mp hk⟩
  have h := List.getElem?_flatMap_mul_add (List.range m) group q hlen (i := v.val) (j := j.val)
    (by simpa only [List.length_range] using v.isLt) j.isLt
  rw [List.getElem_range, hgroup] at h
  apply h.trans
  rw [List.getElem?_map, List.getElem?_eq_getElem
    (by simpa only [sources_length owner regular] using j.isLt)]
  rfl

/-- Framed linear-cost memory program that constructs every list with one
stable counting sort. Each queried source word belongs exactly to the given fiber. -/
theorem sort_spec {w base q : ℕ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (regular : ∀ v, Nat.card {u // owner u = v} = q)
    (input : HoldsRecords 2 base (rows owner) s.mem) (allocated : base + 2 * n ≤ s.frontier)
    (fits : Fits w (s.frontier + m + 2 * n)) :
    Memory.FramedTriple w s (countingSortProg ⟨m, n, 2, 0, base⟩) (10 * n + 3 * m + 2) ∅
      fun out s' => out.base = s.frontier + m ∧ out.Allocated s' ∧
        s'.frontier = s.frontier + m + 2 * n ∧ Memory.WellFormed w s' ∧
        ∀ (v : Fin m) (j : Fin q), s'.mem (out.base + 2 * (v.val * q + j.val) + 1) =
          (sourceAt owner regular v j).val.val := by
  have len : (rows owner).length = n := by simp [rows]
  have keys : ∀ a ∈ rows owner, a (0 : Fin 2) < m := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact (owner i).isLt
  have h := countingSortProg_spec (keyOff := 0) hwf input (len.symm ▸ allocated)
    (by decide) keys (len.symm ▸ fits)
  rw [len] at h
  refine h.mono (by omega) fun out s' ⟨hout, ha, hf, hw, stored⟩ => ?_
  refine ⟨congrArg Block.base hout, ha, hf, hw, fun v j => ?_⟩
  have lookup := sorted_get owner regular v j
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp lookup
  exact (stored _ hi 1).trans (congrFun eq 1)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
