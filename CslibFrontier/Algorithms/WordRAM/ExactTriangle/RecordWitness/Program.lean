/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Program
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.WitnessScan.Exec
public import Mathlib.Data.Nat.Count
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.List.Range

/-!
# Native consumption of one prepared record's product answers

The existing 320-register producer/product bank stays in place. A disjoint controller reads
the actual record, derives the original piece interval with charged square-root/ceiling code,
and reads nonzero encoded product answers and their raw interleaved coordinates. Each accepted
pair invokes the real original-weight verifier. Once a witness is found, later scans are skipped.
All memory is read-only in this phase; no result, catalogue or window snapshot is needed.

The consumer and scan accounting adapt the control of the pinned `ScanPairs.lean` procedure in the
proof of Theorem 17 at `anthropics/formal-math@16a5ce41304fcdaea4e0be7c132e1c361dc26da5`.
The native ABI, code and charged constants are original. These stage definitions are internal
implementation interfaces. The outer instance loop and prime/global parameter choice are separate.

## Main definitions

* `RecordWitness.header`: local descriptor and piece-interval decoder.
* `RecordWitness.step`: single short-circuit query-controller iteration.
* `RecordWitness.consume`: read-only consumer for one product-answer slice.
* `RecordWitness.program`: record product followed by original-weight verification.
* `RecordWitness.entryProgram`: producer, first-record selection and product/verifier entry.
* `RecordWitness.Fixed`: controller and verifier fixed-register ABI invariant.
* `RecordWitness.foundBefore`: short-circuit scan-trace flag after an input prefix.

## Main results

* `RecordWitness.consume_fixed`: fixed finite size envelope and width independence of `consume`.
* `RecordWitness.exec_header`: charged descriptor decoding and interval setup.
* `RecordWitness.scan_count_le`: short-circuit scan count bounded by failed candidates plus hit.
* `RecordWitness.exec_queries`: variable-cost short-circuit query loop execution and soundness.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.RecordWitness

open Cslib.WordRAM Cslib.Algorithms.ExactTriangle

namespace Reg

/-- Absolute product-answer pointer. -/
abbrev output : Fin 400 := 320
/-- Protected interleaved query-pair pointer. -/
abbrev queries : Fin 400 := 321
/-- Actual number of query occurrences. -/
abbrev count : Fin 400 := 322
/-- Original outer dimension. -/
abbrev size : Fin 400 := 323
/-- First original vertex of this piece. -/
abbrev first : Fin 400 := 324
/-- Actual number of original vertices in this piece. -/
abbrev length : Fin 400 := 325
/-- Number of query occurrences already treated. -/
abbrev index : Fin 400 := 326
/-- Constant one. -/
abbrev one : Fin 400 := 327
/-- Actual memory-address temporary. -/
abbrev address : Fin 400 := 328
/-- Loaded canonical-signed product answer. -/
abbrev answer : Fin 400 := 329
/-- Actual piece ordinal read from the prepared record. -/
abbrev piece : Fin 400 := 332
/-- Computed maximum piece length. -/
abbrev blockLength : Fin 400 := 333
/-- Original positive piece divisor. -/
abbrev divisor : Fin 400 := 334
/-- Index/product temporary. -/
abbrev temp : Fin 400 := 335
/-- Raw unsigned success flag. -/
abbrev found : Fin 400 := 392
/-- Original first coordinate of a verified triangle. -/
abbrev witnessA : Fin 400 := 393
/-- Original second coordinate of a verified triangle. -/
abbrev witnessB : Fin 400 := 394
/-- Original third coordinate of a verified triangle. -/
abbrev witnessC : Fin 400 := 395
/-- Actual number of original-weight interval scans performed. -/
abbrev scans : Fin 400 := 396
/-- Constant zero, disjoint from both procedure banks. -/
abbrev zero : Fin 400 := 399

end Reg

/-- Preserve the complete existing producer/product register bank. -/
@[expose] def productBank : Fin 320 → Fin 400 := Fin.castLE (by decide)

/-- The entire thirty-two-register original-weight verifier moves together. -/
@[expose] def scanBank (i : Fin 32) : Fin 400 := ⟨336 + i.val, by omega⟩

/-- The root computation temporarily reuses the first six verifier registers. -/
@[expose] def sqrtBank (i : Fin 6) : Fin 400 := ⟨336 + i.val, by omega⟩

/-- Actual charged square root for the local piece-size decoder. -/
@[expose] def squareRoot : Code .standard 400 := NatSqrt.program.rename sqrtBank

open Reg in
/-- Read original scalar words and the selected record's piece/query fields. -/
@[expose] def readRecord : Code .standard 400 :=
  let sqrtArg := sqrtBank NatSqrt.arg
  let productResult := productBank RecordProduct.Reg.result
  let ordinal := productBank RecordProduct.Reg.ordinal
  let records := productBank (RecordProduct.producerBank Instances.output)
  ram[
  one ← #1; zero ← #0; address ← #3; size ← *address;
  address ← #1; temp ← *address; sqrtArg ← temp;
  address ← #2; divisor ← *address; output ← productResult;
  temp ← size * temp; temp ← temp + temp; piece ← #6; temp ← temp + piece;
  address ← ordinal * temp;
  address ← records + address; address ← address + one; piece ← *address;
  address ← address + one; queries ← *address; address ← address + one; count ← *address;
  found ← #0; witnessA ← #0; witnessB ← #0; witnessC ← #0; scans ← #0; index ← #0 ]

open Reg in
/-- Compute the original interval and deliver the unchanged signed-array pointers once. -/
@[expose] def finishHeader : Code .standard 400 :=
  let root := sqrtBank NatSqrt.root
  let scanAB := scanBank WitnessScan.Reg.ab
  let scanBC := scanBank WitnessScan.Reg.bc
  let scanAC := scanBank WitnessScan.Reg.ac
  let scanN := scanBank WitnessScan.Reg.size
  let scanFirst := scanBank WitnessScan.Reg.first
  let scanLength := scanBank WitnessScan.Reg.length
  ram[
  blockLength ← root + divisor; blockLength ← blockLength - one;
  blockLength ← blockLength / divisor; first ← piece * blockLength; length ← size - first;
  if blockLength < length then [ length ← blockLength ] else [ length ← length ];
  scanAB ← #5; temp ← size * size;
  scanBC ← scanAB + temp;
  scanAC ← scanBC + temp;
  scanN ← size; scanFirst ← first;
  scanLength ← length ]

/-- Complete actual local descriptor and interval decoding. -/
@[expose] def header : Code .standard 400 :=
  .seq readRecord (.seq squareRoot finishHeader)

/-- Actual original signed-weight scan, with the complete bank renamed together. -/
@[expose] def scan : Code .standard 400 := WitnessScan.program.rename scanBank

open Reg in
/-- Load the real original coordinate pair and charge this invocation in the native counter. -/
@[expose] def deliverPair : Code .standard 400 :=
  let scanA := scanBank WitnessScan.Reg.a
  let scanB := scanBank WitnessScan.Reg.b
  ram[
  address ← index + index; address ← address + queries;
  scanA ← *address; address ← address + one;
  scanB ← *address; scans ← scans + one ]

open Reg in
/-- A verifier success returns its original vertex together with the actual pair that was read. -/
@[expose] def receiveWitness : Code .standard 400 :=
  let scanFound := scanBank WitnessScan.Reg.found
  let scanA := scanBank WitnessScan.Reg.a
  let scanB := scanBank WitnessScan.Reg.b
  let scanC := scanBank WitnessScan.Reg.witness
  ram[
  if scanFound = one then [
    found ← one; witnessA ← scanA; witnessB ← scanB;
    witnessC ← scanC ] else [ found ← found ] ]

/-- The accepted-candidate branch contains the real verifier, not a supplied witness routine. -/
@[expose] def scanPair : Code .standard 400 :=
  .seq deliverPair (.seq scan receiveWitness)

open Reg in
/-- Read a product answer only while searching, and skip all later scans after a success. -/
@[expose] def step : Code .standard 400 :=
  .seq (.branch (.eq found zero)
    (.seq (ram[ address ← output + index; answer ← *address ])
      (.branch (.eq answer zero) (.op (.copy answer answer)) scanPair))
    (.op (.copy answer answer))) (.op (.bin .add index index one))

/-- Consume one actual product-answer slice without modifying any memory. -/
@[expose] def consume : Code .standard 400 :=
  .seq header (.loop (.lt Reg.index Reg.count) step)

/-- Actual product calculation followed immediately by original-weight verification. -/
@[expose] def program : Code .standard 400 :=
  .seq (RecordProduct.program.rename productBank) consume

/-- The real producer occupies the existing low bank of the larger caller. -/
@[expose] def produce : Code .standard 400 := RecordProduct.produce.rename productBank

/-- Original initialized producer, actual first-record selection and actual product/verifier.
The selected ordinal is preserved by the real product, so no later reset is needed. -/
@[expose] def entryProgram : Code .standard 400 :=
  .seq produce (.seq (.op (.const (productBank RecordProduct.Reg.ordinal) 0)) program)

/-- The consumer is one fixed finite instruction graph and never reads the physical width. -/
theorem consume_fixed : consume.size ≤ 512 ∧ ¬consume.ReadsWidth := by decide

/-- The controller's fixed arguments and the verifier's shared array/interval arguments. -/
structure Fixed (n firstVertex spanLen out queryBase queryCount : ℕ) (x : Data 400) : Prop where
  /-- Absolute answer pointer. -/
  output : x.regs Reg.output = out
  /-- Original interleaved query pointer. -/
  queries : x.regs Reg.queries = queryBase
  /-- Actual occurrence count. -/
  count : x.regs Reg.count = queryCount
  /-- Original outer dimension. -/
  size : x.regs Reg.size = n
  /-- Original first piece vertex. -/
  first : x.regs Reg.first = firstVertex
  /-- Number of original piece vertices. -/
  length : x.regs Reg.length = spanLen
  /-- Constant one. -/
  one : x.regs Reg.one = 1
  /-- Constant zero. -/
  zero : x.regs Reg.zero = 0
  /-- Original signed A–B pointer delivered to the verifier. -/
  ab : x.regs (scanBank WitnessScan.Reg.ab) = 5
  /-- Original signed B–C pointer delivered to the verifier. -/
  bc : x.regs (scanBank WitnessScan.Reg.bc) = 5 + n * n
  /-- Original signed A–C pointer delivered to the verifier. -/
  ac : x.regs (scanBank WitnessScan.Reg.ac) = 5 + n * n + n * n
  /-- Verifier outer dimension. -/
  scanSize : x.regs (scanBank WitnessScan.Reg.size) = n
  /-- Verifier original first vertex. -/
  scanFirst : x.regs (scanBank WitnessScan.Reg.first) = firstVertex
  /-- Verifier interval length. -/
  scanLength : x.regs (scanBank WitnessScan.Reg.length) = spanLen

/-- Reuse the fixed ABI under a frame that excludes the query cursor, loaded coordinates,
verifier scratch and result/counter registers. -/
theorem Fixed.of_frame {n first length out queries count : ℕ} {x y : Data 400}
    (hx : Fixed n first length out queries count x)
    (he : ∀ i : Fin 400, i.val < 326 ∨ i = Reg.one ∨ i = Reg.zero ∨
      (345 ≤ i.val ∧ i.val ≤ 348) ∨ (351 ≤ i.val ∧ i.val ≤ 352) →
      y.regs i = x.regs i) : Fixed n first length out queries count y := by regs_frame

private theorem sqrtBank_injective : Function.Injective sqrtBank := fun _ _ h =>
  Fin.ext <| by simpa only [sqrtBank, Nat.add_left_cancel_iff] using congrArg Fin.val h

private theorem squareRoot_preserves (i : Fin 400) (hi : i.val < 336 ∨ 342 ≤ i.val) :
    squareRoot.Preserves i :=
  Code.preserves_rename_of_offset _ _ (fun _ => rfl) i hi

/-- Read the original dimension/divisor and this actual six-word record, then reset the
per-record search state. The record address is computed from the native selected ordinal. -/
theorem exec_readRecord {W n D g i records heap out : ℕ} (x : Data 400) (v : Fin 6 → ℕ)
    (hD : x.mem 1 = D) (hg : x.mem 2 = g) (hn : x.mem 3 = n)
    (hi : x.regs (productBank RecordProduct.Reg.ordinal) = i)
    (hrecords : x.regs (productBank (RecordProduct.producerBank Instances.output)) = records)
    (hout : x.regs (productBank RecordProduct.Reg.result) = out)
    (hrec : records + i * (6 + 2 * (n * D)) + 6 ≤ heap)
    (hv : ∀ j : Fin 6, x.mem (records + i * (6 + 2 * (n * D)) + j.val) = v j)
    (hfit : Fits W (heap + 2 * (n * D) + D + n + g + 128)) :
    ∃ y, ExecWithin W readRecord x y 28 ∧ y.mem = x.mem ∧
      y.regs (sqrtBank NatSqrt.arg) = D ∧ y.regs Reg.size = n ∧
      y.regs Reg.divisor = g ∧ y.regs Reg.output = out ∧
      y.regs Reg.piece = v 1 ∧ y.regs Reg.queries = v 2 ∧ y.regs Reg.count = v 3 ∧
      y.regs Reg.found = 0 ∧ y.regs Reg.witnessA = 0 ∧ y.regs Reg.witnessB = 0 ∧
      y.regs Reg.witnessC = 0 ∧ y.regs Reg.scans = 0 ∧ y.regs Reg.index = 0 ∧
      y.regs Reg.one = 1 ∧ y.regs Reg.zero = 0 ∧
      ∀ j : Fin 400, j.val < 320 → y.regs j = x.regs j := by
  let stride := n * D + n * D + 6
  let r := records + i * stride
  have heq : stride = 6 + 2 * (n * D) := by dsimp only [stride]; omega
  have hrange : r + 6 ≤ heap := by simpa only [r, heq] using hrec
  have hv1 : x.mem (r + 1) = v 1 := by simpa +decide [r, heq] using hv ⟨1, by decide⟩
  have hv2 : x.mem (r + 1 + 1) = v 2 := by
    simpa +decide [r, heq, Nat.add_assoc] using hv ⟨2, by decide⟩
  have hv3 : x.mem (r + 1 + 1 + 1) = v 3 := by
    simpa +decide [r, heq, Nat.add_assoc] using hv ⟨3, by decide⟩
  dsimp only [r, stride] at hrange hv1 hv2 hv3
  wram_exec (disch := first | fits | omega)
    [readRecord, hD, hg, hn, hi, hrecords, hout, hv1, hv2, hv3]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, fun _ hj => by
      rw [show sqrtBank NatSqrt.arg = 336 from rfl]
      update_simp [Reg.one, Reg.zero, Reg.address, Reg.size, Reg.temp, Reg.divisor, Reg.output,
        Reg.piece, Reg.queries, Reg.count, Reg.found, Reg.witnessA, Reg.witnessB, Reg.witnessC,
        Reg.scans, Reg.index]⟩

/-- The local interval decoder executes the actual square-root loop, preserving the complete
old bank and controller registers. Its result is derived, not a square-root certificate. -/
theorem exec_squareRoot {W D : ℕ} (x : Data 400)
    (hD : x.regs (sqrtBank NatSqrt.arg) = D) (hfit : Fits W (4 * D + 4)) :
    ∃ y, ExecWithin W squareRoot x y (5 * Nat.sqrt D + 7) ∧
      y.regs (sqrtBank NatSqrt.root) = Nat.sqrt D ∧ y.mem = x.mem ∧
      ∀ i : Fin 400, i.val < 336 ∨ 342 ≤ i.val → y.regs i = x.regs i := by
  obtain ⟨y, hy, hr, -, hm, -⟩ := NatSqrt.exec_rename sqrtBank sqrtBank_injective x (hD ▸ hfit)
  exact ⟨y, by simpa only [squareRoot, hD] using hy, by simpa only [hD] using hr, hm,
    fun i hi => hy.regs_eq (squareRoot_preserves i hi)⟩

/-- Compute the actual interval and original signed-array pointers after the real root loop.
All query/output metadata and success/counter initialization are preserved. -/
theorem exec_finishHeader {W n S g k : ℕ} (x : Data 400)
    (hroot : x.regs (sqrtBank NatSqrt.root) = S) (hn : x.regs Reg.size = n)
    (hg : x.regs Reg.divisor = g) (hk : x.regs Reg.piece = k)
    (h1 : x.regs Reg.one = 1) (hc : k * (S ⌈/⌉ g) ≤ n)
    (hfit : Fits W (S + g + 3 * (n * n) + n + 64)) :
    let B := S ⌈/⌉ g
    let first := k * B
    let length := min B (n - first)
    ∃ y, ExecWithin W finishHeader x y 15 ∧ y.mem = x.mem ∧
      y.regs Reg.blockLength = B ∧ y.regs Reg.first = first ∧ y.regs Reg.length = length ∧
      y.regs (scanBank WitnessScan.Reg.ab) = 5 ∧
      y.regs (scanBank WitnessScan.Reg.bc) = 5 + n * n ∧
      y.regs (scanBank WitnessScan.Reg.ac) = 5 + n * n + n * n ∧
      y.regs (scanBank WitnessScan.Reg.size) = n ∧
      y.regs (scanBank WitnessScan.Reg.first) = first ∧
      y.regs (scanBank WitnessScan.Reg.length) = length ∧
      ∀ i : Fin 400, i.val < 324 ∨ i = Reg.index ∨ i = Reg.one ∨ i = Reg.piece ∨
        i = Reg.divisor ∨ 392 ≤ i.val → y.regs i = x.regs i := by
  intro B first length
  have hquot : (S + g - 1) / g = B := Nat.ceilDiv_eq_add_pred_div S g
  unfold finishHeader
  by_cases hlt : B < n - first <;> (
    wram_exec (disch := first | fits | omega) [hroot, hn, hg, hk, h1, hquot, hlt]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
    · wram_simp [B]
    · wram_simp [first]
    · wram_simp
      omega
    · wram_simp
    · wram_simp
    · wram_simp
    · wram_simp
    · wram_simp [first]
    · wram_simp
      omega
    · dsimp only [Reg.index, Reg.one, Reg.piece, Reg.divisor] at hi
      rw [show scanBank WitnessScan.Reg.ab = 345 from rfl,
        show scanBank WitnessScan.Reg.bc = 346 from rfl,
        show scanBank WitnessScan.Reg.ac = 347 from rfl,
        show scanBank WitnessScan.Reg.size = 348 from rfl,
        show scanBank WitnessScan.Reg.first = 351 from rfl,
        show scanBank WitnessScan.Reg.length = 352 from rfl]
      update_simp [Reg.blockLength, Reg.first, Reg.length, Reg.temp])

/-- Complete charged local setup from real scalar and descriptor reads. The computed original
piece interval and all verifier arguments are conclusions of the actual code. -/
theorem exec_header {W n D g i records heap out : ℕ} (x : Data 400) (v : Fin 6 → ℕ)
    (hD : x.mem 1 = D) (hg : x.mem 2 = g) (hn : x.mem 3 = n)
    (hi : x.regs (productBank RecordProduct.Reg.ordinal) = i)
    (hrecords : x.regs (productBank (RecordProduct.producerBank Instances.output)) = records)
    (hout : x.regs (productBank RecordProduct.Reg.result) = out)
    (hrec : records + i * (6 + 2 * (n * D)) + 6 ≤ heap)
    (hv : ∀ j : Fin 6, x.mem (records + i * (6 + 2 * (n * D)) + j.val) = v j)
    (hfirst : v 1 * pieceSize D g ≤ n)
    (hfit : Fits W (heap + 4 * D + 2 * (n * D) + 3 * (n * n) + n + g + 512)) :
    let first := v 1 * pieceSize D g
    let length := min (pieceSize D g) (n - first)
    ∃ y, ExecWithin W header x y (5 * Nat.sqrt D + 50) ∧
      Fixed n first length out (v 2) (v 3) y ∧ y.mem = x.mem ∧
      y.regs Reg.found = 0 ∧ y.regs Reg.witnessA = 0 ∧ y.regs Reg.witnessB = 0 ∧
      y.regs Reg.witnessC = 0 ∧ y.regs Reg.scans = 0 ∧ y.regs Reg.index = 0 ∧
      ∀ j : Fin 400, j.val < 320 → y.regs j = x.regs j := by
  wram_exec [header]
  wram_call (exec_readRecord x v hD hg hn hi hrecords hout hrec hv (by fits))
    with a ⟨am, aD, an, ag, ao, ak, aq, aQ, af, aa, ab, ac, as, ai, a1, a0, ar⟩
  wram_exec
  wram_call (exec_squareRoot a aD (by fits)) with b ⟨bS, bm, br⟩
  wram_call (exec_finishHeader b bS (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) hfirst (by fits [Nat.sqrt_le_self D]))
    with y ⟨ym, yB, yf, yl, yab, ybc, yac, yn, yfirst, ylength, yr⟩
  exact ⟨by omega, by regs_frame, ym.trans (bm.trans am),
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    fun j hj => (yr j (Or.inl (by omega))).trans ((br j (Or.inl (by omega))).trans (ar j hj))⟩

/-- Pure value of the cached flag: an earlier accepted pair has a genuine original witness. -/
@[expose] def foundBefore (accept hit : ℕ → Bool) (i : ℕ) : Bool :=
  (List.range i).any fun j => accept j && hit j

/-- Before reading any answer, the native success flag is false. -/
theorem foundBefore_zero (accept hit : ℕ → Bool) : foundBefore accept hit 0 = false := rfl

/-- One actual query extends the previous success flag by its own accepted witness result. -/
theorem foundBefore_succ (accept hit : ℕ → Bool) (i : ℕ) :
    foundBefore accept hit (i + 1) = (foundBefore accept hit i || (accept i && hit i)) := by
  simp [foundBefore, List.range_succ]

/-- The cached success flag records an actually accepted earlier query. -/
theorem foundBefore_eq_true (accept hit : ℕ → Bool) (i : ℕ) :
    foundBefore accept hit i = true ↔ ∃ j < i, accept j = true ∧ hit j = true := by
  simp [foundBefore, List.any_eq_true, List.mem_range]

/-- Every actual scan except at most the successful one is a failed accepted candidate.
The functions describe original input values; no such function is an algorithm argument. -/
theorem scan_count_le (accept hit : ℕ → Bool) (Q : ℕ) :
    Nat.count (fun i => (accept i && !foundBefore accept hit i) = true) Q ≤
      Nat.count (fun i => (accept i && !hit i) = true) Q +
        (foundBefore accept hit Q).toNat := by
  induction Q with
  | zero => simp [foundBefore]
  | succ Q ih =>
    rw [Nat.count_succ, Nat.count_succ, foundBefore_succ]
    rcases ha : accept Q <;> rcases hh : hit Q <;> rcases hf : foundBefore accept hit Q <;>
      simp_all only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
        Bool.or_false, Bool.or_true, Bool.toNat_false, Bool.toNat_true,
        Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem scanBank_injective : Function.Injective scanBank := fun _ _ h =>
  Fin.ext (by simpa only [scanBank, Nat.add_left_cancel_iff] using congrArg Fin.val h)

/-- Execute the real original-weight verifier on the disjoint bank. Every scanned weight
comes from the original arrays; a nonzero product answer supplies no original-weight witness. -/
theorem exec_scan {w U n first length out queries count a b : ℕ}
    (AB BC AC : ℕ → ℕ → ℤ) (x : Data 400)
    (hx : Fixed n first length out queries count x)
    (hargA : x.regs (scanBank WitnessScan.Reg.a) = a)
    (hargB : x.regs (scanBank WitnessScan.Reg.b) = b)
    (ha : a < n) (hb : b < n) (hc : first + length ≤ n)
    (hmem : ∀ i < n, ∀ j < n,
      x.mem (5 + (i * n + j)) = Signed.encode (AB i j) ∧
      x.mem (5 + n * n + (i * n + j)) = Signed.encode (BC i j) ∧
      x.mem (5 + n * n + n * n + (i * n + j)) = Signed.encode (AC i j))
    (hmag : ∀ i < n, ∀ j < n,
      (AB i j).natAbs ≤ U ∧ (BC i j).natAbs ≤ U ∧ (AC i j).natAbs ≤ U)
    (hU : GenericRAM.Signed.Fits w (2 * U : ℕ))
    (hfit : Fits (w + 2) (6 * (n * n) + n + first + length + 24)) :
    ∃ y, ExecWithin (w + 2) scan x y (42 * length + 17) ∧
      Fixed n first length out queries count y ∧ y.mem = x.mem ∧
      y.regs (scanBank WitnessScan.Reg.a) = a ∧
      y.regs (scanBank WitnessScan.Reg.b) = b ∧
      (y.regs (scanBank WitnessScan.Reg.found) = 0 ∨
        y.regs (scanBank WitnessScan.Reg.found) = 1) ∧
      (y.regs (scanBank WitnessScan.Reg.found) = 1 ↔
        ∃ c, first ≤ c ∧ c < first + length ∧ AB a b + BC b c + AC a c = 0) ∧
      (y.regs (scanBank WitnessScan.Reg.found) = 1 →
        first ≤ y.regs (scanBank WitnessScan.Reg.witness) ∧
        y.regs (scanBank WitnessScan.Reg.witness) < first + length ∧
        AB a b + BC b (y.regs (scanBank WitnessScan.Reg.witness)) +
          AC a (y.regs (scanBank WitnessScan.Reg.witness)) = 0) ∧
      ∀ i : Fin 400, i.val < 336 ∨ 368 ≤ i.val → y.regs i = x.regs i := by
  let A : WitnessScan.Args := ⟨5, 5 + n * n, 5 + n * n + n * n, n, a, b, first, length⟩
  obtain ⟨y, he, ⟨⟨sab, sbc, sac, sn, sa', sb', sfirst, slength⟩, sm, sf, si, sw⟩, _⟩ :=
    ExecWithin.rename_post scanBank_injective (WitnessScan.exec A AB BC AC (x.comap scanBank)
      ⟨hx.ab, hx.bc, hx.ac, hx.scanSize, hargA, hargB, hx.scanFirst, hx.scanLength⟩ ha hb hc
      hmem hmag hU (hfit.of_le (by dsimp only [A, WitnessScan.Args.addressBound]; omega)))
  exact ⟨y, he, by regs_frame, sm, sa', sb', sf, si, sw,
    fun i hi => he.regs_eq (Code.preserves_rename_of_offset _ _ (fun _ => rfl) i hi)⟩

/-- Load the actual query occurrence into the verifier arguments and increment the native
scan count. No query enumeration or pair supplied as an algorithm argument replaces the loads. -/
theorem exec_deliverPair {W n first length out queries count i scans a b : ℕ} (x : Data 400)
    (hx : Fixed n first length out queries count x)
    (hi : x.regs Reg.index = i) (hs : x.regs Reg.scans = scans)
    (ha : x.mem (queries + 2 * i) = a) (hb : x.mem (queries + 2 * i + 1) = b)
    (hfit : Fits W (queries + 2 * i + scans + 8)) :
    ∃ y, ExecWithin W deliverPair x y 6 ∧ Fixed n first length out queries count y ∧
      y.mem = x.mem ∧ y.regs (scanBank WitnessScan.Reg.a) = a ∧
      y.regs (scanBank WitnessScan.Reg.b) = b ∧ y.regs Reg.scans = scans + 1 ∧
      y.regs Reg.index = i ∧ y.regs Reg.found = x.regs Reg.found ∧
      ∀ j : Fin 400, j.val < 326 ∨ j = Reg.one ∨ j = Reg.zero ∨
        (345 ≤ j.val ∧ j.val ≤ 348) ∨ (351 ≤ j.val ∧ j.val ≤ 352) →
        y.regs j = x.regs j := by
  have hreadA : x.mem (i + i + queries) = a := by simpa only [two_mul, Nat.add_comm] using ha
  have hreadB : x.mem (i + i + queries + 1) = b := by
    simpa only [two_mul, Nat.add_comm] using hb
  wram_exec [deliverPair, hi, hs, hx.queries, hx.one, hreadA, hreadB]
  exact ⟨by regs_frame, rfl, by wram_simp, by wram_simp, by wram_simp,
    by regs_frame, by regs_frame, fun j hj => by
      dsimp only [Reg.one, Reg.zero] at hj
      rw [show scanBank WitnessScan.Reg.a = 349 from rfl,
        show scanBank WitnessScan.Reg.b = 350 from rfl]
      update_simp [Reg.address, Reg.scans]⟩

/-- Copy back only a genuinely reported verifier success and its actual original coordinates.
This is a charged native branch, preserving all fixed arguments, memory and the scan count. -/
theorem exec_receiveWitness {W n first length out queries count flag a b c : ℕ} (x : Data 400)
    (hx : Fixed n first length out queries count x)
    (hf : x.regs (scanBank WitnessScan.Reg.found) = flag)
    (ha : x.regs (scanBank WitnessScan.Reg.a) = a)
    (hb : x.regs (scanBank WitnessScan.Reg.b) = b)
    (hc : x.regs (scanBank WitnessScan.Reg.witness) = c) :
    ∃ y, ExecWithin W receiveWitness x y 5 ∧ Fixed n first length out queries count y ∧
      y.mem = x.mem ∧ y.regs Reg.found = (if flag = 1 then 1 else x.regs Reg.found) ∧
      y.regs Reg.witnessA = (if flag = 1 then a else x.regs Reg.witnessA) ∧
      y.regs Reg.witnessB = (if flag = 1 then b else x.regs Reg.witnessB) ∧
      y.regs Reg.witnessC = (if flag = 1 then c else x.regs Reg.witnessC) ∧
      y.regs Reg.scans = x.regs Reg.scans ∧ y.regs Reg.index = x.regs Reg.index ∧
      ∀ j : Fin 400, j.val < 326 ∨ j = Reg.one ∨ j = Reg.zero ∨
        (345 ≤ j.val ∧ j.val ≤ 348) ∨ (351 ≤ j.val ∧ j.val ≤ 352) →
        y.regs j = x.regs j := by
  unfold receiveWitness
  by_cases h : flag = 1 <;>
    wram_exec [h, hf, ha, hb, hc, hx.one] <;>
    exact ⟨by regs_frame, rfl, by wram_simp [h], by wram_simp [h], by wram_simp [h],
      by wram_simp [h], by regs_frame, by regs_frame, fun j hj => by
        dsimp only [Reg.one, Reg.zero] at hj
        update_simp [Reg.found, Reg.witnessA, Reg.witnessB, Reg.witnessC]⟩

/-- Execute one selected candidate from its actual query words. A reported witness satisfies
the original integer equation, independently of whether the modular candidate was genuine. -/
theorem exec_scanPair {w U n first length out queries count i scans a b : ℕ}
    (AB BC AC : ℕ → ℕ → ℤ) (x : Data 400)
    (hx : Fixed n first length out queries count x)
    (hi : x.regs Reg.index = i) (hs : x.regs Reg.scans = scans)
    (hf : x.regs Reg.found = 0)
    (haWord : x.mem (queries + 2 * i) = a)
    (hbWord : x.mem (queries + 2 * i + 1) = b)
    (ha : a < n) (hb : b < n) (hc : first + length ≤ n)
    (hmem : ∀ u < n, ∀ v < n,
      x.mem (5 + (u * n + v)) = Signed.encode (AB u v) ∧
      x.mem (5 + n * n + (u * n + v)) = Signed.encode (BC u v) ∧
      x.mem (5 + n * n + n * n + (u * n + v)) = Signed.encode (AC u v))
    (hmag : ∀ u < n, ∀ v < n,
      (AB u v).natAbs ≤ U ∧ (BC u v).natAbs ≤ U ∧ (AC u v).natAbs ≤ U)
    (hU : GenericRAM.Signed.Fits w (2 * U : ℕ))
    (hfit : Fits (w + 2)
      (queries + 2 * i + scans + 6 * (n * n) + n + first + length + 32)) :
    ∃ y, ExecWithin (w + 2) scanPair x y (42 * length + 28) ∧
      Fixed n first length out queries count y ∧ y.mem = x.mem ∧
      y.regs Reg.index = i ∧ y.regs Reg.scans = scans + 1 ∧
      (y.regs Reg.found = 0 ∨ y.regs Reg.found = 1) ∧
      (y.regs Reg.found = 1 ↔
        ∃ c, first ≤ c ∧ c < first + length ∧ AB a b + BC b c + AC a c = 0) ∧
      (y.regs Reg.found = 1 →
        y.regs Reg.witnessA = a ∧ y.regs Reg.witnessB = b ∧
        first ≤ y.regs Reg.witnessC ∧ y.regs Reg.witnessC < first + length ∧
        AB a b + BC b (y.regs Reg.witnessC) + AC a (y.regs Reg.witnessC) = 0) := by
  obtain ⟨d, hd, dFixed, dm, da, db, ds, di, df, -⟩ :=
    exec_deliverPair (W := w + 2) x hx hi hs haWord hbWord (by fits)
  obtain ⟨s, he, sFixed, sm, sa, sb, sf, iffFound, sw, frame⟩ :=
    exec_scan AB BC AC d dFixed da db ha hb hc (by simpa only [dm] using hmem) hmag hU (by fits)
  obtain ⟨y, hy, yFixed, ym, yf, ya, yb, yc, ys, yi, -⟩ :=
    exec_receiveWitness s sFixed rfl sa sb rfl
  obtain ⟨sIndex, sScans, sFound⟩ :
      s.regs Reg.index = i ∧ s.regs Reg.scans = scans + 1 ∧ s.regs Reg.found = 0 := by regs_frame
  have yflag : y.regs Reg.found = s.regs (scanBank WitnessScan.Reg.found) := by
    rcases sf with sf | sf <;> simp only [yf, sf, sFound, Nat.zero_ne_one, ↓reduceIte]
  refine ⟨y, (hd.seq (he.seq hy)).mono (by omega), yFixed, ym.trans (sm.trans dm),
    yi.trans sIndex, ys.trans sScans, by simpa only [yflag] using sf,
    by simpa only [yflag] using iffFound, fun hfound => ?_⟩
  have hsfound : s.regs (scanBank WitnessScan.Reg.found) = 1 := yflag.symm.trans hfound
  obtain ⟨lo, hi, hz⟩ := sw hsfound
  simp only [hsfound, ↓reduceIte] at ya yb yc
  exact ⟨ya, yb, yc ▸ lo, yc ▸ hi, yc ▸ hz⟩

/-- A nonzero actual product word, while still searching, causes exactly one native scan.
The six additional instructions include both branches, answer access and cursor advancement. -/
theorem exec_step_scan {w U n first length out queries count i scans a b : ℕ}
    (AB BC AC : ℕ → ℕ → ℤ) (x : Data 400)
    (hx : Fixed n first length out queries count x)
    (hi : x.regs Reg.index = i) (hs : x.regs Reg.scans = scans)
    (hf : x.regs Reg.found = 0) (hanswer : x.mem (out + i) ≠ 0)
    (haWord : x.mem (queries + 2 * i) = a)
    (hbWord : x.mem (queries + 2 * i + 1) = b)
    (ha : a < n) (hb : b < n) (hc : first + length ≤ n)
    (hmem : ∀ u < n, ∀ v < n,
      x.mem (5 + (u * n + v)) = Signed.encode (AB u v) ∧
      x.mem (5 + n * n + (u * n + v)) = Signed.encode (BC u v) ∧
      x.mem (5 + n * n + n * n + (u * n + v)) = Signed.encode (AC u v))
    (hmag : ∀ u < n, ∀ v < n,
      (AB u v).natAbs ≤ U ∧ (BC u v).natAbs ≤ U ∧ (AC u v).natAbs ≤ U)
    (hU : GenericRAM.Signed.Fits w (2 * U : ℕ))
    (hfit : Fits (w + 2)
      (out + queries + 3 * i + scans + 6 * (n * n) + n + first + length + 40)) :
    ∃ y, ExecWithin (w + 2) step x y (42 * length + 34) ∧
      Fixed n first length out queries count y ∧ y.mem = x.mem ∧
      y.regs Reg.index = i + 1 ∧ y.regs Reg.scans = scans + 1 ∧
      (y.regs Reg.found = 0 ∨ y.regs Reg.found = 1) ∧
      (y.regs Reg.found = 1 ↔
        ∃ c, first ≤ c ∧ c < first + length ∧ AB a b + BC b c + AC a c = 0) ∧
      (y.regs Reg.found = 1 →
        y.regs Reg.witnessA = a ∧ y.regs Reg.witnessB = b ∧
        first ≤ y.regs Reg.witnessC ∧ y.regs Reg.witnessC < first + length ∧
        AB a b + BC b (y.regs Reg.witnessC) + AC a (y.regs Reg.witnessC) = 0) := by
  have hfit' : Fits (w + 2)
      (queries + 2 * i + scans + 6 * (n * n) + n + first + length + 32) := by fits
  wram_exec * [step, hx.zero, hx.output, hanswer]
  wram_call (exec_scanPair AB BC AC _
    (hx.of_frame fun j hj => by
      have haddr : j ≠ Reg.address := fun he => by
        subst j; norm_num [Reg.address, Reg.one, Reg.zero] at hj
      have hans : j ≠ Reg.answer := fun he => by
        subst j; norm_num [Reg.answer, Reg.one, Reg.zero] at hj
      wram_simp [haddr, hans])
    (by wram_simp [hi]) (by wram_simp [hs]) (by wram_simp [hf])
    haWord hbWord ha hb hc hmem hmag hU hfit')
    with s ⟨sFixed, sm, si, ss, sf, sh, sw⟩
  wram_exec * [sFixed.one]
  wram_simp [sm, ss]
  refine ⟨sFixed.of_frame fun j hj => ?_, sf, sh, sw⟩
  have hne : j ≠ Reg.index := fun he => by
    subst j; norm_num [Reg.index, Reg.one, Reg.zero] at hj
  wram_simp [hne]

/-- Zero answers and an already successful flag incur no verifier call. In particular the
actual scan counter and all returned witness coordinates are preserved. -/
theorem exec_step_skip {W n first length out queries count i : ℕ} (x : Data 400)
    (hx : Fixed n first length out queries count x) (hi : x.regs Reg.index = i)
    (hskip : x.regs Reg.found ≠ 0 ∨ x.mem (out + i) = 0)
    (hfit : Fits W (out + i + 2)) :
    ∃ y, ExecWithin W step x y 6 ∧ Fixed n first length out queries count y ∧
      y.mem = x.mem ∧ y.regs Reg.index = i + 1 ∧
      ∀ j : Fin 400, j ≠ Reg.index → j ≠ Reg.address → j ≠ Reg.answer →
        y.regs j = x.regs j := by
  unfold step
  by_cases hf : x.regs Reg.found = 0
  · have hz : x.mem (out + i) = 0 := hskip.resolve_left (not_not_intro hf)
    wram_exec * [hx.output, hx.zero, hx.one]
    refine ⟨hx.of_frame fun j hj => ?_, rfl, by wram_simp,
      fun j hj ha hb => by wram_simp [hj, ha, hb]⟩
    have hindex : j ≠ Reg.index := fun he => by
      subst j; norm_num [Reg.index, Reg.one, Reg.zero] at hj
    have haddr : j ≠ Reg.address := fun he => by
      subst j; norm_num [Reg.address, Reg.one, Reg.zero] at hj
    have hans : j ≠ Reg.answer := fun he => by
      subst j; norm_num [Reg.answer, Reg.one, Reg.zero] at hj
    wram_simp [hindex, haddr, hans]
  · wram_exec * [hx.zero, hx.one]
    refine ⟨hx.of_frame fun j hj => ?_, rfl, by wram_simp,
      fun j hj _ hb => by wram_simp [hj, hb]⟩
    have hindex : j ≠ Reg.index := fun he => by
      subst j; norm_num [Reg.index, Reg.one, Reg.zero] at hj
    have hans : j ≠ Reg.answer := fun he => by
      subst j; norm_num [Reg.answer, Reg.one, Reg.zero] at hj
    wram_simp [hindex, hans]

private theorem potential_step (active : ℕ → Prop) [DecidablePred active]
    {i Q T : ℕ} (hi : i < Q) :
    (if active i then T + 6 else 6) + 2 +
        (8 * (Q - (i + 1)) + T * (Nat.count active Q - Nat.count active (i + 1))) ≤
      8 * (Q - i) + T * (Nat.count active Q - Nat.count active i) := by
  have hle : Nat.count active (i + 1) ≤ Nat.count active Q :=
    Nat.count_monotone active (Nat.succ_le_of_lt hi)
  rw [show Q - i = Q - (i + 1) + 1 by omega, Nat.mul_add]
  by_cases h : active i
  · rw [ite_eq_left h]
    rw [Nat.count_succ, ite_eq_left h] at hle ⊢
    rw [show Nat.count active Q - Nat.count active i =
      (Nat.count active Q - (Nat.count active i + 1)) + 1 by omega, Nat.mul_add]
    omega
  · simp only [ite_eq_right h, Nat.count_succ, Nat.add_zero]
    omega

/-- Run the actual answer/query loop. Every query coordinate is read from the protected
interleaved block, and every success is verified against the original three integer arrays.
Only accepted pairs without an original witness contribute to the failure count. -/
theorem exec_queries {w U n first length out queries Q : ℕ}
    (AB BC AC : ℕ → ℕ → ℤ) (a b : ℕ → ℕ) (x : Data 400)
    (hx : Fixed n first length out queries Q x)
    (hi : x.regs Reg.index = 0) (hs : x.regs Reg.scans = 0)
    (hf : x.regs Reg.found = 0)
    (hquery : ∀ i < Q, x.mem (queries + 2 * i) = a i ∧
      x.mem (queries + 2 * i + 1) = b i ∧ a i < n ∧ b i < n)
    (hc : first + length ≤ n)
    (hmem : ∀ u < n, ∀ v < n,
      x.mem (5 + (u * n + v)) = Signed.encode (AB u v) ∧
      x.mem (5 + n * n + (u * n + v)) = Signed.encode (BC u v) ∧
      x.mem (5 + n * n + n * n + (u * n + v)) = Signed.encode (AC u v))
    (hmag : ∀ u < n, ∀ v < n,
      (AB u v).natAbs ≤ U ∧ (BC u v).natAbs ≤ U ∧ (AC u v).natAbs ≤ U)
    (hU : GenericRAM.Signed.Fits w (2 * U : ℕ))
    (hfit : Fits (w + 2)
      (out + queries + 4 * Q + 6 * (n * n) + n + first + length + 64)) :
    ∃ y S, ExecWithin (w + 2) (.loop (.lt Reg.index Reg.count) step) x y
        (8 * Q + (42 * length + 28) * S + 2) ∧
      Fixed n first length out queries Q y ∧ y.mem = x.mem ∧
      y.regs Reg.index = Q ∧ y.regs Reg.scans = S ∧
      S ≤ Nat.count (fun i => x.mem (out + i) ≠ 0 ∧
        ∀ c : Fin length, AB (a i) (b i) + BC (b i) (first + c.val) +
          AC (a i) (first + c.val) ≠ 0) Q + y.regs Reg.found ∧
      (y.regs Reg.found = 0 ∨ y.regs Reg.found = 1) ∧
      (y.regs Reg.found = 1 ↔ ∃ i < Q, x.mem (out + i) ≠ 0 ∧
        ∃ c, first ≤ c ∧ c < first + length ∧ AB (a i) (b i) + BC (b i) c + AC (a i) c = 0) ∧
      (y.regs Reg.found = 1 → ∃ i < Q,
        x.mem (out + i) ≠ 0 ∧ y.regs Reg.witnessA = a i ∧ y.regs Reg.witnessB = b i ∧
        first ≤ y.regs Reg.witnessC ∧ y.regs Reg.witnessC < first + length ∧
        AB (a i) (b i) + BC (b i) (y.regs Reg.witnessC) +
          AC (a i) (y.regs Reg.witnessC) = 0) := by
  let accept (i : ℕ) : Bool := decide (x.mem (out + i) ≠ 0)
  let hit (i : ℕ) : Bool := decide (∃ c : Fin length,
    AB (a i) (b i) + BC (b i) (first + c.val) + AC (a i) (first + c.val) = 0)
  let active (i : ℕ) : Prop := (accept i && !foundBefore accept hit i) = true
  have hit_iff (i : ℕ) : hit i = true ↔ ∃ c, first ≤ c ∧ c < first + length ∧
      AB (a i) (b i) + BC (b i) c + AC (a i) c = 0 := by
    simp only [hit, decide_eq_true_eq]
    exact ⟨fun ⟨c, hz⟩ => ⟨first + c.val, by omega, by omega, hz⟩,
      fun ⟨c, hlo, hhi, hz⟩ =>
        ⟨⟨c - first, by omega⟩, by simpa only [Nat.add_sub_of_le hlo] using hz⟩⟩
  let I (y : Data 400) : Prop :=
    Fixed n first length out queries Q y ∧ y.mem = x.mem ∧ y.regs Reg.index ≤ Q ∧
    y.regs Reg.found = (foundBefore accept hit (y.regs Reg.index)).toNat ∧
    y.regs Reg.scans = Nat.count active (y.regs Reg.index) ∧
    (y.regs Reg.found = 1 → ∃ i < y.regs Reg.index,
      x.mem (out + i) ≠ 0 ∧ y.regs Reg.witnessA = a i ∧ y.regs Reg.witnessB = b i ∧
      first ≤ y.regs Reg.witnessC ∧ y.regs Reg.witnessC < first + length ∧
      AB (a i) (b i) + BC (b i) (y.regs Reg.witnessC) +
        AC (a i) (y.regs Reg.witnessC) = 0)
  let Φ (y : Data 400) := 8 * (Q - y.regs Reg.index) +
    (42 * length + 28) * (Nat.count active Q - Nat.count active (y.regs Reg.index))
  have hstart : I x := ⟨hx, rfl, by omega,
    by simp only [hi, hf, foundBefore_zero, Bool.toNat_false],
    by simp only [hi, hs, Nat.count_zero], fun h => by omega⟩
  have body (y : Data 400) (hy : I y) (hcond : (Cond.lt Reg.index Reg.count).Holds y) :
      ∃ z T, ExecWithin (w + 2) step y z T ∧ I z ∧ T + 2 + Φ z ≤ Φ y := by
    obtain ⟨yFixed, ym, yi, yf, ys, yw⟩ := hy
    let i := y.regs Reg.index
    change y.regs Reg.found = (foundBefore accept hit i).toNat at yf
    have hilt : i < Q := by simpa only [Cond.holds_lt, yFixed.count] using hcond
    have hscans : y.regs Reg.scans ≤ Q := ys ▸ (Nat.count_le active).trans yi
    by_cases hact : active i
    · have hinfo : accept i = true ∧ foundBefore accept hit i = false := by
        simpa only [active, Bool.and_eq_true, Bool.not_eq_true_eq_eq_false] using hact
      have hanswer : y.mem (out + i) ≠ 0 := ym ▸ of_decide_eq_true hinfo.1
      obtain ⟨haWord, hbWord, ha, hb⟩ := hquery i hilt
      obtain ⟨z, he, zFixed, zm, zi, zs, zf, zh, zw⟩ := exec_step_scan (i := i) AB BC AC y yFixed
        rfl rfl (by rw [yf, hinfo.2]; rfl) hanswer (ym ▸ haWord) (ym ▸ hbWord) ha hb hc (ym ▸ hmem)
        hmag hU (hfit.of_le (by dsimp only [i]; omega))
      have zflag : z.regs Reg.found = (hit i).toNat := by
        cases hh : hit i
        · exact zf.resolve_right fun h =>
            Bool.false_ne_true (hh ▸ (hit_iff i).mpr (zh.mp h))
        · exact zh.mpr ((hit_iff i).mp hh)
      refine ⟨z, 42 * length + 34, he, ⟨zFixed, zm.trans ym, by omega,
        by simpa only [zi, foundBefore_succ, hinfo.1, hinfo.2, Bool.true_and, Bool.false_or]
             using zflag,
        by rwa [zi, Nat.count_succ, ite_eq_left hact, ← ys],
        fun hz => let ⟨za, zb, zlo, zhi, zeq⟩ := zw hz
          ⟨i, by omega, ym ▸ hanswer, za, zb, zlo, zhi, zeq⟩⟩, ?_⟩
      simpa only [ite_eq_left hact, Φ, zi, i] using
        potential_step active (T := 42 * length + 28) hilt
    · have hskip : y.regs Reg.found ≠ 0 ∨ y.mem (out + i) = 0 := by
        by_cases hz : y.regs Reg.found = 0
        · refine Or.inr (by_contra fun hn => hact ?_)
          have hb : foundBefore accept hit i = false := Bool.toNat_eq_zero.mp (yf.symm.trans hz)
          simpa only [active, accept, hb, Bool.not_false, Bool.and_true, decide_eq_true_eq] using
            ym ▸ hn
        · exact Or.inl hz
      obtain ⟨z, he, zFixed, zm, zi, frame⟩ := exec_step_skip (i := i) y yFixed rfl hskip
        (hfit.of_le (by dsimp only [i]; omega))
      have zreg (r : Fin 400)
          (hr : r ≠ Reg.index ∧ r ≠ Reg.address ∧ r ≠ Reg.answer := by decide) :
          z.regs r = y.regs r := frame r hr.1 hr.2.1 hr.2.2
      have hnext : foundBefore accept hit (i + 1) = foundBefore accept hit i := by
        rw [foundBefore_succ]
        cases ha : accept i <;> cases hb : foundBefore accept hit i <;>
          simp_all [active]
      refine ⟨z, 6, he, ⟨zFixed, zm.trans ym, by omega,
        by rwa [zi, hnext, zreg Reg.found],
        by rwa [zi, Nat.count_succ, ite_eq_right hact, Nat.add_zero, zreg Reg.scans],
        fun hz => by
          obtain ⟨j, hj, hm, hwa, hwb, hlo, hhi, hzsum⟩ := yw ((zreg Reg.found).symm.trans hz)
          exact ⟨j, by omega, hm, (zreg Reg.witnessA).trans hwa, (zreg Reg.witnessB).trans hwb,
            zreg Reg.witnessC ▸ hlo, zreg Reg.witnessC ▸ hhi, zreg Reg.witnessC ▸ hzsum⟩⟩, ?_⟩
      simpa only [ite_eq_right hact, Φ, zi, i] using
        potential_step active (T := 42 * length + 28) hilt
  obtain ⟨y, he, ⟨yFixed, ym, yi, yf, ys, yw⟩, hend⟩ := ExecWithin.loop_potential I Φ body hstart
  have yindex : y.regs Reg.index = Q := by simp only [Cond.holds_lt, yFixed.count] at hend; omega
  have hfail : Nat.count (fun i => (accept i && !hit i) = true) Q =
      Nat.count (fun i => x.mem (out + i) ≠ 0 ∧
        ∀ c : Fin length, AB (a i) (b i) + BC (b i) (first + c.val) +
          AC (a i) (first + c.val) ≠ 0) Q := by
    congr 1 with i : 1
    simp only [accept, hit, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true_eq_eq_false, decide_eq_false_iff_not, not_exists]
  refine ⟨y, Nat.count active Q,
    by simpa only [Φ, hi, Nat.sub_zero, Nat.count_zero, Nat.mul_zero, Nat.add_zero] using he,
    yFixed, ym, yindex, yindex ▸ ys,
    by rw [← hfail, yf, yindex]; exact scan_count_le accept hit Q,
    by rw [yf, yindex]; cases foundBefore accept hit Q <;> simp,
    by simp only [yf, yindex, Bool.toNat_eq_one, foundBefore_eq_true, accept, decide_eq_true_eq,
         hit_iff],
    yindex ▸ yw⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.RecordWitness
