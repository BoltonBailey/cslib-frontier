/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.FixedPrime
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.FixedPrime.Accounting
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.FixedPrime.Controller
import CslibFrontier.Algorithms.ExactTriangle.PieceBounds
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.QuerySpec
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.QuerySpan
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordWitness.Failures
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega

/-!
# One-slot fixed-prime ExactTriangle program, cursor and slot execution

Only the catalogue is computed before traversal. Each iteration writes the next logical
chunk/piece into the same physical slot, runs the complete box product and original-weight
verifier at physical ordinal zero, and resets the heap by a charged copy. The controller
preserves chunk-major/piece-major order and stops immediately after success. No matrix, query or
solver scratch window is cleared between iterations.

The loop initialization and early-stop traversal control (together with `FixedPrime.receive`)
adapt `Host.Loop` at `anthropics/formal-math@16a5ce41304fcdaea4e0be7c132e1c361dc26da5`; one-slot
construction, heap reset and native charges are original.

## Main definitions

* `StreamingFixedPrime.program`: initialized one-slot fixed-prime ExactTriangle solver.
* `StreamingFixedPrime.Cursor`: stable metadata predicate shared across consecutive slot visits.

## Main results

* `StreamingFixedPrime.program_not_readsWidth`: `program` never reads its physical word width.
* `StreamingFixedPrime.program_fixed`: fixed finite code size envelope and width independence.
* `StreamingFixedPrime.exec_setup`: controller initialization from the total logical record count.
* `StreamingFixedPrime.exec_reset`: single-instruction heap reclamation copy.
* `StreamingFixedPrime.Cursor.visit_budget_le`: slot visit fits the standalone producer budget.
* `StreamingFixedPrime.catalogue_readback`: immutable residue and catalogue descriptor readback.
* `StreamingFixedPrime.exec_construct`: one-slot record and matrix construction from a dirty state.
* `StreamingFixedPrime.exec_record`: single-slot box-product and original-weight verification.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.StreamingFixedPrime

open Cslib.WordRAM Cslib.Matrix Cslib.Algorithms.ExactTriangle
open FixedPrime (recordBank)
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage

/-- The existing producer occupies the low sixty-four registers throughout the stream. -/
@[expose] def producerBank (i : Fin 64) : Fin 416 :=
  recordBank (RecordWitness.productBank (RecordProduct.producerBank i))

/-- Compute the actual catalogue and producer metadata, without materializing any record. -/
@[expose] def prepare : Code .standard 416 :=
  (Code.seq Instances.catalogue Instances.setup).rename producerBank

/-- Read the total logical count, not the initially zero produced counter. -/
@[expose] def setup : Code .standard 416 :=
  let count := producerBank Instances.total
  open FixedPrime.Reg in
  ram[ index ← #0; limit ← count; found ← #0; scans ← #0; one ← #1 ]

/-- Produce the next logical chunk/piece at the current heap and advance logical progress. -/
@[expose] def construct : Code .standard 416 := Instances.visit.rename producerBank

/-- The complete backend always reads physical slot zero. -/
@[expose] def select : Code .standard 416 :=
  .op (.const (recordBank (RecordWitness.productBank RecordProduct.Reg.ordinal)) 0)

/-- Reclaim the single record only after its answers and original weights have been consumed. -/
@[expose] def reset : Code .standard 416 :=
  .op (.copy (producerBank Instances.heap) (producerBank Instances.output))

/-- Every production, argument, solver, reset and return instruction is executed natively. -/
@[expose] def step : Code .standard 416 :=
  .seq construct (.seq select (.seq FixedPrime.record (.seq reset FixedPrime.receive)))

/-- The existing early-stop controller around immediate construction and consumption. -/
@[expose] def traverse : Code .standard 416 :=
  .seq setup (.loop (.lt FixedPrime.Reg.index FixedPrime.Reg.limit) step)

/-- Initialized one-slot solver over the original header and signed weight arrays. -/
@[expose] def program : Code .standard 416 := .seq prepare traverse

/-- The complete one-slot solver never reads its physical word width. -/
theorem program_not_readsWidth : ¬program.ReadsWidth := by
  simp only [program, prepare, traverse, setup, step, construct, select, reset,
    FixedPrime.record, FixedPrime.receive, BoxRecordWitness.program,
    Code.ReadsWidth, Code.readsWidth_rename, Op.ReadsWidth, Op.bin, reduceCtorEq,
    false_or, or_false]
  have hp := Instances.program_fixed.2
  simp only [Instances.program, Code.ReadsWidth] at hp
  exact fun h => h.elim (fun h => h.elim (hp ∘ .inl) (hp ∘ .inr ∘ .inl)) fun h =>
    h.elim (hp ∘ .inr ∘ .inr) fun h =>
      h.elim RecordBoxProduct.program_fixed.2 RecordWitness.consume_fixed.2

private theorem size_seq {r : ℕ} (a b : Code .standard r) : (Code.seq a b).size = a.size + b.size :=
  rfl

private theorem size_loop {r : ℕ} (c : Cond r) (b : Code .standard r) :
    (Code.loop c b).size = b.size + 3 := rfl

/-- The one-slot solver fits the retained fixed finite code envelope. -/
theorem program_fixed : (program.program FixedPrime.Reg.found).length ≤ 133152 ∧
    ¬(program.program FixedPrime.Reg.found).ReadsWidth := by
  refine ⟨?_, Code.not_readsWidth_program program_not_readsWidth _⟩
  have hp := Instances.program_fixed.1
  have hr := RecordBoxProduct.program_fixed.1
  have hc := RecordWitness.consume_fixed.1
  have hsetup : setup.size = 5 := rfl
  have hrecv : FixedPrime.receive.size = 7 := rfl
  have h1 : select.size = 1 := rfl
  have h2 : reset.size = 1 := rfl
  rw [Instances.program, size_seq, size_seq, size_loop] at hp
  rw [Code.program, List.length_append, Code.length_assemble, List.length_singleton,
    program, size_seq, prepare, Code.size_rename, size_seq,
    traverse, size_seq, hsetup, size_loop, step, size_seq, construct, Code.size_rename,
    size_seq, h1, size_seq, FixedPrime.record, Code.size_rename, BoxRecordWitness.program,
    size_seq, Code.size_rename, size_seq, h2, hrecv]
  omega

private theorem setup_preserves : ∀ i : Fin 416, i.val < 400 → setup.Preserves i := by
  decide +kernel

/-- Read the total logical count and charge all five controller initialization instructions. -/
theorem exec_setup {w : ℕ} (x : Data 416) (h1 : Fits w 1) :
    ∃ y, ExecWithin w setup x y 5 ∧ y.mem = x.mem ∧
      y.regs FixedPrime.Reg.index = 0 ∧
      y.regs FixedPrime.Reg.limit = x.regs (producerBank Instances.total) ∧
      y.regs FixedPrime.Reg.found = 0 ∧ y.regs FixedPrime.Reg.scans = 0 ∧
      y.regs FixedPrime.Reg.one = 1 ∧
      ∀ j : Fin 416, j.val < 400 → y.regs j = x.regs j := by
  refine WP.exists_execWithin_preserves (fun j hj => setup_preserves j hj) ?_
  wram_exec [setup]
  intro hpres
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, hpres⟩

/-- Reclaim the slot by an actual charged heap copy, retaining every word and other register. -/
theorem exec_reset {w : ℕ} (x : Data 416) :
    ExecWithin w reset x
      (x.set (producerBank Instances.heap) (x.regs (producerBank Instances.output))) 1 :=
  ExecWithin.copy

/-- Stable metadata shared by consecutive physical-slot visits. Neither the logical counter
nor the heap is fixed by this predicate. -/
structure Cursor (n D g p : ℕ) (values : ℕ → ℤ) (x : Data 64) : Prop where
  size : x.regs Instances.size = n
  dimension : x.regs Instances.dimension = D
  modulus : x.regs Instances.modulus = p
  pieceLength : x.regs Instances.pieceLength = pieceSize D g
  pieces : x.regs Instances.pieces = numPieces n D g
  chunks : x.regs Instances.chunks = ChunkCatalogue.before
    (fun rho => Nat.count (fun q => (values q % (p : ℤ)).toNat = rho) (n * n))
    (queryCap n D) p
  descriptors : x.regs Instances.descriptors = 5 + 6 * (n * n) + p + 2 * (n * n) * p
  output : x.regs Instances.output = 5 + 6 * (n * n) + p + 2 * (n * n) * p +
    3 * x.regs Instances.chunks
  total : x.regs Instances.total = x.regs Instances.chunks * x.regs Instances.pieces
  stride : x.regs Instances.stride = 6 + 2 * (n * D)
  one : x.regs Instances.one = 1
  three : x.regs Instances.three = 3
  srcLeft : x.regs Instances.srcLeft = 5 + 5 * (n * n)
  srcRight : x.regs Instances.srcRight = 5 + 4 * (n * n)

/-- Stable metadata is retained by any change confined outside its native register bank,
and by the two progressing counters. -/
theorem Cursor.transfer {n D g p : ℕ} {values : ℕ → ℤ} {x y : Data 64}
    (h : Cursor n D g p values x)
    (hr : ∀ j : Fin 64, 32 ≤ j.val → j.val < 50 → j ≠ Instances.produced →
      j ≠ Instances.heap → y.regs j = x.regs j) : Cursor n D g p values y := by
  have same (j : Fin 64)
      (hj : 32 ≤ j.val ∧ j.val < 50 ∧ j ≠ Instances.heap ∧ j ≠ Instances.produced) :
      y.regs j = x.regs j := hr j hj.1 hj.2.1 hj.2.2.2 hj.2.2.1
  exact ⟨by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by rw [same Instances.output (by decide), same Instances.chunks (by decide)]; exact h.output,
    by rw [same Instances.total (by decide), same Instances.chunks (by decide),
      same Instances.pieces (by decide)]; exact h.total,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame⟩

/-- The existing charged writer advances logical identity and allocation without changing
any stable cursor metadata. It need not preserve earlier physical records. -/
theorem Cursor.after_visit {w T n D g p : ℕ} {values : ℕ → ℤ} {x y : Data 64}
    (h : Cursor n D g p values x) (he : ExecWithin w Instances.visit x y T) :
    Cursor n D g p values y :=
  h.transfer fun j hj hj' hprod hheap =>
    he.regs_eq (Instances.visit_preserves j ⟨hj, hj', hheap, hprod⟩)

/-- A guarded slot visit needs no greater arithmetic/address budget than standalone production. -/
theorem Cursor.visit_budget_le {n D g p : ℕ} {values : ℕ → ℤ} {x : Data 64}
    (h : Cursor n D g p values x) (hD : 16 ≤ D) (hDn : D ≤ n) (hg : 1 ≤ g)
    (hh : x.regs Instances.heap = x.regs Instances.output)
    (hi : x.regs Instances.produced < x.regs Instances.total) :
    x.regs Instances.heap + x.regs Instances.stride + x.regs Instances.srcLeft +
      x.regs Instances.srcRight + 2 * (n * n) + 2 * p + x.regs Instances.descriptors +
      3 * x.regs Instances.chunks + n + x.regs Instances.pieces +
      x.regs Instances.pieces * x.regs Instances.pieceLength + x.regs Instances.produced + 16 ≤
        Instances.budget n D g p := by
  let N := n * n
  let K := x.regs Instances.chunks
  let H := x.regs Instances.pieces
  let B := x.regs Instances.pieceLength
  let S := 6 + 2 * (n * D)
  let out := x.regs Instances.output
  have hK : K ≤ p * N := by
    dsimp only [K]
    rw [h.chunks]
    exact ChunkCatalogue.before_le (one_le_queryCap (by omega) hDn)
      (fun _ _ => Nat.count_le _) le_rfl
  have hBn : B ≤ n := by
    dsimp only [B]
    rw [h.pieceLength]
    exact (pieceSize_le_sOf hg).trans ((Nat.sqrt_le_self D).trans hDn)
  have hHn : H ≤ n := by
    dsimp only [H]
    rw [h.pieces]
    exact (Nat.ceilDiv_le_iff (pieceSize_pos hD hg)).mpr
      (Nat.le_mul_of_pos_right n (pieceSize_pos hD hg))
  have hHB : H * B ≤ N := Nat.mul_le_mul hHn hBn
  have htotal : x.regs Instances.total = K * H := h.total
  have hpos : 1 ≤ K * H := by omega
  have hS : S ≤ K * H * S := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right S hpos
  have bound := Instances.budget_covers_loop (D := D) (g := g) hK hHn hHB
  have hout : out = 5 + 6 * N + p + 2 * N * p + 3 * K := h.output
  rw [hh, h.stride, h.srcLeft, h.srcRight, h.descriptors]
  change out + S + (5 + 5 * N) + (5 + 4 * N) + 2 * N + 2 * p +
    (5 + 6 * N + p + 2 * N * p) + 3 * K + n + H + H * B + x.regs Instances.produced + 16 ≤ _
  calc
    _ = 2 * out + S + 11 * N + 2 * p + n + H + H * B + x.regs Instances.produced + 26 := by
      rw [hout]
      ring
    _ ≤ 2 * out + K * H * S + 11 * N + 2 * p + n + H + H * B + K * H + 26 := by omega
    _ ≤ _ := by
      rw [hout]
      exact bound

/-- Retain just the actual residue arrays and selected catalogue descriptor below the slot. -/
theorem catalogue_readback {n D g p : ℕ} (values : ℕ → ℤ) (initial a x : Data 64)
    (hout : Instances.Output n D g p values initial a) (hp : p ≠ 0)
    (cursor : Cursor n D g p values x)
    (hmem : Set.EqOn x.mem a.mem (Set.Iio (a.regs Instances.output)))
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun u v : Fin n => values (pairIndex (u, v))) D g p) :
    (∀ k < 3 * (n * n), x.mem (5 + 3 * (n * n) + k) = (values k % (p : ℤ)).toNat) ∧
    (let C := fun rho => Nat.count (fun k => (values k % (p : ℤ)).toNat = rho) (n * n)
     let chunk := ChunkCatalogue.before C (queryCap n D) idx.residue.val + idx.chunk
     x.mem (chunk * 3 + x.regs Instances.descriptors) = idx.residue.val ∧
     x.mem (chunk * 3 + x.regs Instances.descriptors + 1) =
       RecordProduct.recordQueries n D p idx ∧
     x.mem (chunk * 3 + x.regs Instances.descriptors + 2) =
       RecordProduct.recordQueryCount n D p values idx) := by
  let N := n * n
  let C := fun rho => Nat.count (fun k => (values k % (p : ℤ)).toNat = rho) N
  let K := ChunkCatalogue.before C (queryCap n D) p
  let chunk := ChunkCatalogue.before C (queryCap n D) idx.residue.val + idx.chunk
  let desc := 5 + 6 * N + p + 2 * N * p
  have hcard : (residueClass (fun u v : Fin n => values (pairIndex (u, v))) p idx.residue).card =
      C idx.residue.val := QuerySpec.card_residueClass _ hp _ (by intro pair; rfl) idx.residue
  have hk := ((mem_instanceIndices _ idx).mp hidx).1
  have hk' : idx.chunk < C idx.residue.val ⌈/⌉ queryCap n D := by
    simpa only [numChunks, hcard] using hk
  have hchunk : chunk < K :=
    ChunkCatalogue.before_add_lt C (queryCap n D) idx.residue.isLt hk'
  have ho : a.regs Instances.output = desc + 3 * K := hout.2.2.2.1
  have hd := hout.2.2.2.2.2.2.2.2.2.1 idx.residue.val idx.residue.isLt idx.chunk hk'
  constructor
  · intro k hk
    rw [hmem (show 5 + 3 * N + k < a.regs Instances.output by rw [ho]; omega)]
    exact hout.2.2.2.2.2.2.1 k hk
  · have hdir (j : ℕ) (hj : j < 3) : desc + 3 * chunk + j < a.regs Instances.output := by
      rw [ho]
      omega
    rw [cursor.descriptors]
    change x.mem (chunk * 3 + desc) = _ ∧ x.mem (chunk * 3 + desc + 1) = _ ∧
      x.mem (chunk * 3 + desc + 2) = _
    have eq0 : chunk * 3 + desc = desc + 3 * chunk := by omega
    rw [eq0, hmem (hdir 0 (by decide)), hmem (hdir 1 (by decide)), hmem (hdir 2 (by decide))]
    exact hd

/-- Write one logical instance at the fixed physical slot from an arbitrary dirty state.
The destination is exactly one six-word descriptor followed by two raw matrices. The frame
protects the shared queries and original weights for every later piece and prime pass. -/
theorem exec_construct {w n D g p : ℕ} (values : ℕ → ℤ)
    (x : Data 64) (hD : 16 ≤ D) (hg : 1 ≤ g) (hp : p ≠ 0)
    (cursor : Cursor n D g p values x)
    (hheap : x.regs Instances.heap = x.regs Instances.output)
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun u v : Fin n => values (pairIndex (u, v))) D g p)
    (hi : x.regs Instances.produced = RecordProduct.recordOrdinal n D g p values idx)
    (hresidues : ∀ k < 3 * (n * n), x.mem (5 + 3 * (n * n) + k) =
      (values k % (p : ℤ)).toNat)
    (hdescriptor :
      let C := fun rho => Nat.count (fun k => (values k % (p : ℤ)).toNat = rho) (n * n)
      let chunk := ChunkCatalogue.before C (queryCap n D) idx.residue.val + idx.chunk
      x.mem (chunk * 3 + x.regs Instances.descriptors) = idx.residue.val ∧
      x.mem (chunk * 3 + x.regs Instances.descriptors + 1) =
        RecordProduct.recordQueries n D p idx ∧
      x.mem (chunk * 3 + x.regs Instances.descriptors + 2) =
        RecordProduct.recordQueryCount n D p values idx)
    (hfit : Fits w (x.regs Instances.heap + x.regs Instances.stride +
      x.regs Instances.srcLeft + x.regs Instances.srcRight + 2 * (n * n) + 2 * p +
      x.regs Instances.descriptors + 3 * x.regs Instances.chunks + n +
      x.regs Instances.pieces + x.regs Instances.pieces * x.regs Instances.pieceLength +
      x.regs Instances.produced + 16)) :
    let out := x.regs Instances.output
    let q := RecordProduct.recordQueries n D p idx
    let Q := RecordProduct.recordQueryCount n D p values idx
    ∃ y, ExecWithin w Instances.visit x y (40 * (n * D) + 66) ∧
      Cursor n D g p values y ∧ y.regs Instances.produced = x.regs Instances.produced + 1 ∧
      y.regs Instances.heap = out + (6 + 2 * (n * D)) ∧
      (Block.mk out 6).Realizes y.mem
        ![idx.residue.val, idx.piece, q, Q, out + 6, out + 6 + n * D] ∧
      (Block.mk (out + 6) (n * D)).Realizes y.mem (fun j =>
        WriteMatrices.entry false (RecordProduct.matrixArgs n D g p idx.residue.val idx.piece)
          (fun k => (values (2 * (n * n) + k) % (p : ℤ)).toNat) j.val) ∧
      (Block.mk (out + 6 + n * D) (n * D)).Realizes y.mem (fun j =>
        WriteMatrices.entry true (RecordProduct.matrixArgs n D g p idx.residue.val idx.piece)
          (fun k => (values (n * n + k) % (p : ℤ)).toNat) j.val) ∧
      (∀ u, u < out ∨ out + (6 + 2 * (n * D)) ≤ u → y.mem u = x.mem u) := by
  let N := n * n
  let R := fun k => (values k % (p : ℤ)).toNat
  let C := fun rho => Nat.count (fun k => R k = rho) N
  let H := numPieces n D g
  let K := ChunkCatalogue.before C (queryCap n D) p
  let chunk := ChunkCatalogue.before C (queryCap n D) idx.residue.val + idx.chunk
  let out := x.regs Instances.output
  obtain ⟨hk, hj⟩ := (mem_instanceIndices _ idx).mp hidx
  have hH : 0 < H := Nat.zero_lt_of_lt hj
  have hcard : (residueClass (fun u v : Fin n => values (pairIndex (u, v))) p idx.residue).card =
      C idx.residue.val := QuerySpec.card_residueClass _ hp R (by intro pair; rfl) idx.residue
  have hk' : idx.chunk < C idx.residue.val ⌈/⌉ queryCap n D := by
    simpa only [numChunks, hcard] using hk
  have hchunk : chunk < K := ChunkCatalogue.before_add_lt C (queryCap n D) idx.residue.isLt hk'
  have hdiv : x.regs Instances.produced / x.regs Instances.pieces = chunk := by
    rw [hi, cursor.pieces]; exact Nat.mul_add_div_of_lt chunk hj
  have hmod : x.regs Instances.produced % x.regs Instances.pieces = idx.piece := by
    rw [hi, cursor.pieces]; exact Nat.mul_add_mod_of_lt hj
  have hdesc :
      x.mem (chunk * 3 + x.regs Instances.descriptors) = idx.residue.val ∧
      x.mem (chunk * 3 + x.regs Instances.descriptors + 1) =
        RecordProduct.recordQueries n D p idx ∧
      x.mem (chunk * 3 + x.regs Instances.descriptors + 2) =
        RecordProduct.recordQueryCount n D p values idx := hdescriptor
  have hfirst : idx.piece * pieceSize D g ≤ n := (piece_start_lt hD hg hj).le
  have hres (k : ℕ) : R k < p := Int.natMod_lt hp
  have hleft (j : ℕ) (hj : j < N) : x.mem (x.regs Instances.srcLeft + j) = R (2 * N + j) := by
    rw [cursor.srcLeft, show 5 + 5 * (n * n) + j = 5 + 3 * (n * n) + (2 * N + j) by omega]
    exact hresidues _ (by omega)
  have hright (j : ℕ) (hj : j < N) : x.mem (x.regs Instances.srcRight + j) = R (N + j) := by
    rw [cursor.srcRight, show 5 + 4 * (n * n) + j = 5 + 3 * (n * n) + (N + j) by omega]
    exact hresidues _ (by omega)
  obtain ⟨y, he, yi, yh, hdr, hl, hr, frame⟩ := Instances.exec_visit x
    (fun k => R (2 * N + k)) (fun k => R (N + k)) cursor.one cursor.three
    (by rw [cursor.pieces]; exact hH)
    (by rw [hi, cursor.chunks, cursor.pieces]
        change chunk * H + idx.piece < K * H
        stride_omega)
    (by rw [cursor.stride, cursor.size, cursor.dimension])
    (by rw [hmod, cursor.pieceLength, cursor.size]; exact hfirst)
    (by rw [hdiv, hdesc.1, cursor.modulus]; exact idx.residue.isLt)
    (by rw [cursor.modulus]; exact fun k _ => hres _)
    (by rw [cursor.modulus]; exact fun k _ => hres _)
    (by simpa only [cursor.size] using hleft)
    (by simpa only [cursor.size] using hright)
    (by rw [cursor.srcLeft, cursor.size, hheap, cursor.output]; omega)
    (by rw [cursor.srcRight, cursor.size, hheap, cursor.output]; omega)
    (by simpa only [cursor.size, cursor.dimension, cursor.modulus] using hfit)
  rw [cursor.size, cursor.dimension] at he hl hr
  have argsL : InstancePair.leftArgs (Instances.pairInput x) =
      { RecordProduct.matrixArgs n D g p idx.residue.val idx.piece with
        src := x.regs Instances.srcLeft, dst := out + 6 } := by
    simp [InstancePair.leftArgs, Instances.pairInput, RecordProduct.matrixArgs,
      cursor.size, cursor.dimension, cursor.modulus, cursor.pieceLength,
      hmod, hdiv, hdesc.1, hheap, out,
      InstancePair.srcLeft, InstancePair.base, InstancePair.size, InstancePair.dimension,
      InstancePair.modulus, InstancePair.first, InstancePair.length, InstancePair.rho]
  have argsR : InstancePair.rightArgs (Instances.pairInput x) =
      { RecordProduct.matrixArgs n D g p idx.residue.val idx.piece with
        src := x.regs Instances.srcRight, dst := out + 6 + n * D } := by
    unfold InstancePair.rightArgs
    rw [argsL]
    simp [Instances.pairInput, hheap, out, cursor.size, cursor.dimension,
      InstancePair.srcRight, InstancePair.base, InstancePair.size, InstancePair.dimension]
  refine ⟨y, he, cursor.after_visit he, yi, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hheap, cursor.stride] using yh
  · rw [InstancePair.recordWords, argsL, argsR, hheap] at hdr
    simpa [Instances.pairInput, hmod, hdiv, hdesc.1, hdesc.2.1, hdesc.2.2,
      InstancePair.rho, InstancePair.piece, InstancePair.queries, InstancePair.count, out]
      using hdr
  · rwa [argsL] at hl
  · rwa [argsR] at hr
  · exact fun u hu => frame u (by rw [hheap, cursor.stride]; omega)

/-- Run the actual complete box backend on physical slot zero after native construction.
Only the immutable prefix is related to the standalone reference; current slot readback is
supplied by the actual one-slot writer, not by an all-record Output assertion. -/
theorem exec_record {w m n g p A : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D m)
    (hg : 1 ≤ g) (hp : p ∈ Cslib.ForMathlib.Nat.sqrtPrimeWindow (D m)) (hN : D m ^ 18 ≤ n)
    (hv : ∀ z ∈ values, z.natAbs ≤ A)
    (hW : FixedPrime.admissionWidth n (D m) g p A ≤ w + 2)
    (a : Data 64) (x : Data 416)
    (hout : Instances.Output n (D m) g p (fun q => values.getD q 0)
      (.init (PreparationInput.input n (D m) g p values)) a)
    (hmem : Set.EqOn x.mem a.mem (Set.Iio (a.regs Instances.output)))
    (hheap : a.regs Instances.heap ≤ PreparationInput.wordBound n (D m) g p A)
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices
      (fun u v : Fin n => values.getD (pairIndex (u, v)) 0) (D m) g p)
    (hi : x.regs (recordBank (RecordWitness.productBank RecordProduct.Reg.ordinal)) = 0)
    (houtput : x.regs (producerBank Instances.output) = a.regs Instances.output)
    (hslotHeap : x.regs (producerBank Instances.heap) =
      a.regs Instances.output + (6 + 2 * (n * D m)))
    (hslotLe : x.regs (producerBank Instances.heap) ≤ a.regs Instances.heap)
    (hslot :
      let out := a.regs Instances.output
      let q := RecordProduct.recordQueries n (D m) p idx
      let Q := RecordProduct.recordQueryCount n (D m) p (fun k => values.getD k 0) idx
      (Block.mk out 6).Realizes x.mem
        ![idx.residue.val, idx.piece, q, Q, out + 6, out + 6 + n * D m] ∧
      (Block.mk (out + 6) (n * D m)).Realizes x.mem (fun j =>
        WriteMatrices.entry false (RecordProduct.matrixArgs n (D m) g p idx.residue.val idx.piece)
          (fun k => (values.getD (2 * (n * n) + k) 0 % (p : ℤ)).toNat) j.val) ∧
      (Block.mk (out + 6 + n * D m) (n * D m)).Realizes x.mem (fun j =>
        WriteMatrices.entry true (RecordProduct.matrixArgs n (D m) g p idx.residue.val idx.piece)
          (fun k => (values.getD (n * n + k) 0 % (p : ℤ)).toNat) j.val)) :
    let V := fun q => values.getD q 0
    let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
      ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
    let Q := RecordProduct.recordQueryCount n (D m) p V idx
    let qs := RecordProduct.decodedQueries hn a.mem (RecordProduct.recordQueries n (D m) p idx) Q
    ∃ y S, ExecWithin (w + 2) FixedPrime.record x y
        (RecordBoxProduct.timeBound (m := m) qs + 5 * Nat.sqrt (D m) + 8 * Q +
          (42 * pieceSize (D m) g + 28) * S + 52) ∧
      y.regs (recordBank RecordWitness.Reg.scans) = S ∧
      (y.regs (recordBank RecordWitness.Reg.found) = 0 ∨
        y.regs (recordBank RecordWitness.Reg.found) = 1) ∧
      S ≤ FixedPrime.recordFailures (m := m) (g := g) hn V a.mem idx +
        y.regs (recordBank RecordWitness.Reg.found) ∧
      S ≤ n * n + 1 ∧
      (y.regs (recordBank RecordWitness.Reg.found) = 1 ↔
        ∃ q ∈ chunkOf (fun u v : Fin n => V (pairIndex (u, v))) (D m) p idx.residue idx.chunk,
          ∃ c ∈ piece n (D m) g idx.piece,
            V (pairIndex (q.1, q.2)) + V (n * n + pairIndex (q.2, c)) +
              V (2 * (n * n) + pairIndex (q.1, c)) = 0) ∧
      (y.regs (recordBank RecordWitness.Reg.found) = 1 →
        y.regs (recordBank RecordWitness.Reg.witnessA) < n ∧
        y.regs (recordBank RecordWitness.Reg.witnessB) < n ∧
        y.regs (recordBank RecordWitness.Reg.witnessC) < n ∧
        V (y.regs (recordBank RecordWitness.Reg.witnessA) * n +
            y.regs (recordBank RecordWitness.Reg.witnessB)) +
          V (n * n + (y.regs (recordBank RecordWitness.Reg.witnessB) * n +
            y.regs (recordBank RecordWitness.Reg.witnessC))) +
          V (2 * (n * n) + (y.regs (recordBank RecordWitness.Reg.witnessA) * n +
            y.regs (recordBank RecordWitness.Reg.witnessC))) = 0) ∧
      (∀ u, u < x.regs (producerBank Instances.heap) ∨
        x.regs (producerBank Instances.heap) + CallableProduct.windowSize n Q ≤ u →
          y.mem u = x.mem u) ∧
      (∀ j : Fin 64,
        y.regs (producerBank j) = x.regs (producerBank j)) ∧
      ∀ j : Fin 416, 400 ≤ j.val → y.regs j = x.regs j := by
  let V := fun q => values.getD q 0
  let AB := fun u v : ℕ => V (u * n + v)
  let BC := fun v c : ℕ => V (n * n + (v * n + c))
  let AC := fun u c : ℕ => V (2 * (n * n) + (u * n + c))
  let wAB := fun u v : Fin n => V (pairIndex (u, v))
  let wBC := fun v c : Fin n => V (n * n + pairIndex (v, c))
  let wAC := fun u c : Fin n => V (2 * (n * n) + pairIndex (u, c))
  have hDn : D m ≤ n := (Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN
  have hn : 0 < n := lt_of_lt_of_le (by omega) hDn
  have hp0 := (Cslib.ForMathlib.Nat.mem_sqrtPrimeWindow_iff_sq.mp hp).1.ne_zero
  let z := x.comap recordBank
  have hq := RecordProduct.query_end_le_output V hp0 (by omega) hDn idx hidx
  dsimp only [V] at hq
  rw [← hout.2.2.2.1] at hq
  have hinputEnd : 5 + 3 * (n * n) ≤ a.regs Instances.output := by
    rw [hout.2.2.2.1]; omega
  obtain ⟨_, _, _, hfirst, _, (hcoords : ∀ j < _, a.mem _ < n ∧ a.mem _ < n), hprefix⟩ :=
    RecordWitness.record_view V _ a hout hD hDn hg hp0 idx hidx
  have mem_eq (u : ℕ) (hu : u < a.regs Instances.output) : z.mem u = a.mem u := hmem hu
  have header (u : ℕ) (hu : u < 5 + 3 * (n * n)) : z.mem u =
      (Data.init (PreparationInput.input n (D m) g p values) : Data 64).mem u :=
    (mem_eq u (lt_of_lt_of_le hu hinputEnd)).trans (hprefix u hu)
  have hmatrix := RecordWitness.original_matrices values header
  have hmag := RecordWitness.original_magnitudes values hlen hv
  let q := RecordProduct.recordQueries n (D m) p idx
  let Q := RecordProduct.recordQueryCount n (D m) p V idx
  let qs := RecordProduct.decodedQueries hn a.mem q Q
  have hQ : Q ≤ n ^ 2 := (FixedPrime.recordQueryCount_le n (D m) p V idx).trans_eq (pow_two n).symm
  have hlenQ : qs.length = Q := RecordProduct.decodedQueries_length hn a.mem q Q
  have hqs : RecordProduct.decodedQueries hn z.mem q Q = qs :=
    FixedPrime.decodedQueries_eq_of_eqOn hn z.mem a.mem hmem hq
  have hq' : q + 2 * Q ≤ a.regs Instances.output := hq
  have zheap : z.regs (RecordWitness.productBank 42) =
      x.regs (producerBank Instances.heap) := rfl
  have zout : z.regs (RecordWitness.productBank 39) = a.regs Instances.output := houtput
  have admitted := FixedPrime.record_admitted hW
  obtain ⟨r, S, he, rs, rf, hS, riff, answers, rwit, rframe, rregs⟩ :=
    BoxRecordWitness.exec_at_record (g := g) (p := p) (U := A) V AB BC AC z hD hN
      (header 1 (by omega)) (header 2 (by omega)) (header 3 (by omega)) idx hi
      (by
        simp only [Nat.zero_mul, Nat.add_zero]
        rw [show z.regs (RecordWitness.productBank
          (RecordProduct.producerBank Instances.output)) = a.regs Instances.output from houtput]
        exact ⟨hinputEnd.trans (by rw [zheap, hslotHeap]; omega),
          by rw [zheap, hslotHeap]; omega,
          hq.trans (by rw [zheap, hslotHeap]; omega),
          hfirst, by simpa only [Block.Realizes, Block.read, z, Data.comap_mem, V] using hslot.1,
          fun j hj => ⟨(mem_eq _ (by omega)).trans_lt (hcoords j hj).1,
            (mem_eq _ (by omega)).trans_lt (hcoords j hj).2⟩⟩)
      (by simp only [Nat.zero_mul, Nat.add_zero, zout, zheap, hslotHeap]; omega)
      (by simpa only [Nat.zero_mul, Nat.add_zero, zout, z, Data.comap_mem, V,
            Block.Realizes, Block.read] using hslot.2.1)
      (by simpa only [Nat.zero_mul, Nat.add_zero, zout, z, Data.comap_mem, V,
            Block.Realizes, Block.read] using hslot.2.2)
      hmatrix hmag (RecordWitness.signed_fits admitted)
      (BoxRecordWitness.physical_fits (hslotLe.trans hheap) hQ hN admitted)
  dsimp only [q, Q] at hqs
  rw [hqs] at he answers
  have hcoordinate (i : Fin qs.length) :
      z.mem (q + 2 * i.val) = (qs.get i).1.val ∧
      z.mem (q + 2 * i.val + 1) = (qs.get i).2.val := by
    have hj : i.val < Q := by simpa only [hlenQ] using i.isLt
    have hv := RecordProduct.decodedQueries_get_val hn a.mem q Q i
      (hcoords i.val hj).1 (hcoords i.val hj).2
    exact ⟨(mem_eq _ (by omega)).trans hv.1.symm, (mem_eq _ (by omega)).trans hv.2.symm⟩
  have hfail := RecordWitness.native_failed_count_le V AB BC AC wAB wBC wAC hD hg
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) idx qs
    (⟨0, hn⟩, ⟨0, hn⟩) (fun j => z.mem (q + 2 * j))
    (fun j => z.mem (q + 2 * j + 1)) hcoordinate r.mem
    (r.regs (RecordWitness.productBank RecordProduct.Reg.result)) answers
  have hsuccess := RecordWitness.actual_success_iff V AB BC AC wAB wBC wAC hD hg hp
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) idx qs
    (FixedPrime.actual_queries_chunk hn V hout hD hDn hp0 idx hidx).2
    (fun j => z.mem (q + 2 * j)) (fun j => z.mem (q + 2 * j + 1))
    hcoordinate r.mem (r.regs (RecordWitness.productBank RecordProduct.Reg.result)) answers
  rw [hlenQ] at hfail hsuccess
  let y := r.extend recordBank x
  have hrecInj := Fin.castLE_injective (by decide : 400 ≤ 416)
  have yr (j : Fin 400) : y.regs (recordBank j) = r.regs j := hrecInj.extend_apply _ _ j
  have hex : ExecWithin (w + 2) FixedPrime.record x y
      (RecordBoxProduct.timeBound (m := m) qs + 5 * Nat.sqrt (D m) + 8 * Q +
        (42 * pieceSize (D m) g + 28) * S + 52) := by
    refine (he.rename hrecInj).mono (by stride_omega)
  refine ⟨y, S, hex, (yr _).trans rs, by simpa only [yr] using rf,
    by simpa only [FixedPrime.recordFailures, qs, q, Q, RecordProduct.decodedQueries_length,
         yr, V, wAB, wBC, wAC] using hS.trans (Nat.add_le_add_right hfail _),
    ?_, by simpa only [yr, wAB, wBC, wAC, weightSum] using riff.trans hsuccess,
    ?_, rframe, fun j => (yr _).trans (rregs _ (by change j.val < 65; omega)),
    fun j hj => Data.extend_castLE_regs_of_le r x j hj⟩
  · have hc := Nat.count_le (n := Q) (p := fun j =>
      r.mem (r.regs (RecordWitness.productBank RecordProduct.Reg.result) + j) ≠ 0 ∧
      ∀ c : Fin (min (pieceSize (D m) g) (n - idx.piece * pieceSize (D m) g)),
        AB (z.mem (q + 2 * j)) (z.mem (q + 2 * j + 1)) +
          BC (z.mem (q + 2 * j + 1)) (idx.piece * pieceSize (D m) g + c.val) +
          AC (z.mem (q + 2 * j)) (idx.piece * pieceSize (D m) g + c.val) ≠ 0)
    have : r.regs RecordWitness.Reg.found ≤ 1 := by rcases rf with h | h <;> omega
    have := FixedPrime.recordQueryCount_le n (D m) p V idx
    have := hS.trans (Nat.add_le_add_right hc _)
    omega
  · intro hf
    obtain ⟨ha, hb, _, hhi, hz, -⟩ := rwit ((yr _).symm.trans hf)
    have := min_le_right (pieceSize (D m) g) (n - idx.piece * pieceSize (D m) g)
    exact ⟨by simpa only [yr] using ha, by simpa only [yr] using hb,
      by simp only [yr]; omega, by simpa only [yr] using hz⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.StreamingFixedPrime
