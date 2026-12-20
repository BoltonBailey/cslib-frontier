/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ExactTriangle.Witnesses
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.RecordData
public import Mathlib.Data.Nat.Count
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Detection
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.WitnessScan.Exec

/-!
# Original false positives bound the actual native failed occurrences

Actual answer words and original query coordinates determine the native failure predicate.
`native_failed_count_le` retains the per-record occurrence count before applying any global
false-positive bound, while `native_failed_occurrences_le` injects a repetition-free chunk's
failed occurrences into `falsePositiveCount`, and `actual_success_iff` identifies the native
success predicate with an original zero triangle in the selected chunk and piece.

## Main results

* `RecordWitness.native_failed_count_le`: per-record failed native occurrences bounded by
  mathematical failed-scan occurrences.
* `RecordWitness.native_failed_occurrences_le`: repetition-free chunk failures bounded by
  `falsePositiveCount`.
* `RecordWitness.actual_success_iff`: native success equivalence with a zero triangle in the chunk
  and piece.
-/

public section

open Cslib.ForMathlib.Nat (mem_sqrtPrimeWindow_iff_sq sqrtPrimeWindow)

namespace Cslib.Algorithms.WordRAM.ExactTriangle.RecordWitness

open Cslib.WordRAM Cslib.Matrix Cslib.Algorithms.ExactTriangle
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Actual failed accepted queries are bounded by their finite occurrence count, retaining
the record's identity for a later global sum. Repetition assumptions are not needed here. -/
theorem native_failed_count_le {m n g p : ℕ} (values : ℕ → ℤ)
    (AB BC AC : ℕ → ℕ → ℤ) (wAB wBC wAC : Fin n → Fin n → ℤ)
    (hD : 16 ≤ D m) (hg : 1 ≤ g)
    (hAB : ∀ u v : Fin n, AB u.val v.val = wAB u v)
    (hBC : ∀ u v : Fin n, BC u.val v.val = wBC u v)
    (hAC : ∀ u v : Fin n, AC u.val v.val = wAC u v)
    (idx : InstanceIndex p) (qs : List (Fin n × Fin n)) (default : Fin n × Fin n)
    (a b : ℕ → ℕ) (hcoords : ∀ i : Fin qs.length,
      a i.val = (qs.get i).1.val ∧ b i.val = (qs.get i).2.val)
    (mem : ℕ → ℕ) (out : ℕ)
    (hanswer : ∀ i : Fin qs.length, mem (out + i.val) = Signed.encode
      ((RecordProduct.leftMatrix m n g p values idx *
        RecordProduct.rightMatrix m n g p values idx) (qs.get i).1 (qs.get i).2)) :
    let first := idx.piece * pieceSize (D m) g
    let length := min (pieceSize (D m) g) (n - first)
    Nat.count (fun i => mem (out + i) ≠ 0 ∧
      ∀ c : Fin length, AB (a i) (b i) + BC (b i) (first + c.val) +
        AC (a i) (first + c.val) ≠ 0) qs.length ≤
      Nat.count (fun i =>
        (RecordProduct.leftMatrix m n g p values idx *
          RecordProduct.rightMatrix m n g p values idx)
            (qs.getD i default).1 (qs.getD i default).2 ≠ 0 ∧
        scanPiece wAB wBC wAC (D m) g idx.piece
          (qs.getD i default).1 (qs.getD i default).2 = none) qs.length := by
  apply Nat.count_mono_left
  intro i hi hn
  let j : Fin qs.length := ⟨i, hi⟩
  have hget : qs.getD i default = qs.get j :=
    (List.getD_eq_getElem _ _ hi).trans (List.get_eq_getElem (l := qs) (i := j)).symm
  rw [hget]
  obtain ⟨ha, hb⟩ := hcoords j
  refine ⟨fun hz => hn.1 ((hanswer j).trans (hz ▸ rfl)), ?_⟩
  apply (WitnessScan.fails_iff_scanPiece_eq_none AB BC AC wAB wBC wAC
    hD hg hAB hBC hAC _ _).mp
  simpa only [j, ha, hb] using hn.2

/-- Interpret the native failure predicate on real product words. Each failed original query
occurs only once, so its count is bounded by original-weight modular false positives. -/
theorem native_failed_occurrences_le {m n g p : ℕ} (values : ℕ → ℤ)
    (AB BC AC : ℕ → ℕ → ℤ) (wAB wBC wAC : Fin n → Fin n → ℤ)
    (hD : 16 ≤ D m) (hg : 1 ≤ g) (hp : p ∈ sqrtPrimeWindow (D m))
    (hAB : ∀ u v : Fin n, AB u.val v.val = wAB u v)
    (hBC : ∀ u v : Fin n, BC u.val v.val = wBC u v)
    (hAC : ∀ u v : Fin n, AC u.val v.val = wAC u v)
    (hvaluesBC : ∀ b c, values (n * n + pairIndex (b, c)) = wBC b c)
    (hvaluesAC : ∀ a c, values (2 * (n * n) + pairIndex (a, c)) = wAC a c)
    (idx : InstanceIndex p) (hidx : idx ∈ instanceIndices wAB (D m) g p)
    (qs : List (Fin n × Fin n)) (default : Fin n × Fin n) (hqs : qs.Nodup)
    (hquery : ∀ q ∈ qs, q ∈ chunkOf wAB (D m) p idx.residue idx.chunk)
    (a b : ℕ → ℕ) (hcoords : ∀ i : Fin qs.length,
      a i.val = (qs.get i).1.val ∧ b i.val = (qs.get i).2.val)
    (mem : ℕ → ℕ) (out : ℕ)
    (hanswer : ∀ i : Fin qs.length, mem (out + i.val) = Signed.encode
      ((RecordProduct.leftMatrix m n g p values idx *
        RecordProduct.rightMatrix m n g p values idx) (qs.get i).1 (qs.get i).2)) :
    let first := idx.piece * pieceSize (D m) g
    let length := min (pieceSize (D m) g) (n - first)
    Nat.count (fun i => mem (out + i) ≠ 0 ∧
      ∀ c : Fin length, AB (a i) (b i) + BC (b i) (first + c.val) +
        AC (a i) (first + c.val) ≠ 0) qs.length ≤ falsePositiveCount wAB wBC wAC p := by
  exact (native_failed_count_le values AB BC AC wAB wBC wAC hD hg hAB hBC hAC
    idx qs default a b hcoords mem out hanswer).trans
    (RecordProduct.failed_occurrences_le values wAB wBC wAC hD hg hp
      hvaluesBC hvaluesAC idx hidx qs default hqs hquery)

/-- The actual native success condition is exactly an original zero triangle in the selected
existing chunk and piece. The nonzero-product condition is derived for every genuine zero. -/
theorem actual_success_iff {m n g p : ℕ} (values : ℕ → ℤ)
    (AB BC AC : ℕ → ℕ → ℤ) (wAB wBC wAC : Fin n → Fin n → ℤ)
    (hD : 16 ≤ D m) (hg : 1 ≤ g) (hp : p ∈ sqrtPrimeWindow (D m))
    (hAB : ∀ u v : Fin n, AB u.val v.val = wAB u v)
    (hBC : ∀ u v : Fin n, BC u.val v.val = wBC u v)
    (hAC : ∀ u v : Fin n, AC u.val v.val = wAC u v)
    (hvaluesBC : ∀ b c, values (n * n + pairIndex (b, c)) = wBC b c)
    (hvaluesAC : ∀ a c, values (2 * (n * n) + pairIndex (a, c)) = wAC a c)
    (idx : InstanceIndex p) (qs : List (Fin n × Fin n))
    (hset : qs.toFinset = chunkOf wAB (D m) p idx.residue idx.chunk)
    (a b : ℕ → ℕ) (hcoords : ∀ i : Fin qs.length,
      a i.val = (qs.get i).1.val ∧ b i.val = (qs.get i).2.val)
    (mem : ℕ → ℕ) (out : ℕ)
    (hanswer : ∀ i : Fin qs.length, mem (out + i.val) = Signed.encode
      ((RecordProduct.leftMatrix m n g p values idx *
        RecordProduct.rightMatrix m n g p values idx) (qs.get i).1 (qs.get i).2)) :
    let first := idx.piece * pieceSize (D m) g
    let length := min (pieceSize (D m) g) (n - first)
    (∃ i < qs.length, mem (out + i) ≠ 0 ∧
      ∃ c, first ≤ c ∧ c < first + length ∧ AB (a i) (b i) + BC (b i) c + AC (a i) c = 0) ↔
      ∃ q ∈ chunkOf wAB (D m) p idx.residue idx.chunk,
        ∃ c ∈ piece n (D m) g idx.piece, weightSum wAB wBC wAC q.1 q.2 c = 0 := by
  have pair_mem (i : Fin qs.length) : qs.get i ∈ chunkOf wAB (D m) p idx.residue idx.chunk := by
    rw [← hset, List.mem_toFinset]; exact List.get_mem _ _
  constructor
  · rintro ⟨i, hi, -, c, hlo, hhi, hz⟩
    let j : Fin qs.length := ⟨i, hi⟩
    have hn : c < n := by omega
    let vertex : Fin n := ⟨c, hn⟩
    have hc : vertex ∈ piece n (D m) g idx.piece :=
      (mem_piece_iff_interval hD hg vertex).mpr ⟨hlo, hhi⟩
    obtain ⟨ha, hb⟩ := hcoords j
    have he : AB (a i) (b i) + BC (b i) c + AC (a i) c =
        weightSum wAB wBC wAC (qs.get j).1 (qs.get j).2 vertex := by
      rw [ha, hb, show c = vertex.val from rfl, hAB, hBC, hAC]; rfl
    exact ⟨qs.get j, pair_mem j, vertex, hc, he.symm.trans hz⟩
  · rintro ⟨q, hq, c, hc, hz⟩
    have hmem : q ∈ qs := by rw [← List.mem_toFinset, hset]; exact hq
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    obtain ⟨ha, hb⟩ := hcoords j
    have hpair : (lopInstance wAB wBC wAC (D m) g p idx).HasCommonNeighbor q.1 q.2 :=
      (hasCommonNeighbor_lopInstance_iff wAB wBC wAC
        (mem_sqrtPrimeWindow_iff_sq.mp hp).1.ne_zero hq).mpr ⟨c, hc, by rw [hz]⟩
    have hprod := (RecordProduct.product_ne_zero_iff values wAB wBC wAC hD hg hp
      hvaluesBC hvaluesAC idx q.1 q.2).mpr hpair
    obtain ⟨hlo, hhi⟩ := (mem_piece_iff_interval hD hg c).mp hc
    refine ⟨j.val, j.isLt, fun hzero => hprod (Signed.encode_injective ?_), c.val, hlo, hhi, ?_⟩
    · rw [← hj]
      exact (hanswer j).symm.trans hzero
    · rw [ha, hb, hj, hAB, hBC, hAC]; exact hz

end Cslib.Algorithms.WordRAM.ExactTriangle.RecordWitness
