/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.StreamWriter
public import CslibFrontier.Computability.WordRAM.Trace.JobChunks

/-!
# Net memory effect of one native job record

The native writer routines `beginCode`, `appendCode` and `closeCode` have the state effects
`beginData`, `appendData` and `closeData`. This file composes those effects over a whole payload:
open a record, append each payload bit after placing it in the payload register, and fill in the
length header. Although the header is filled in after the payload, the net memory effect is a
single consecutive write of the public record `records width [bits]`: the live tag, the
most-significant-bit-first length header and the payload, starting at the cell chosen by
`beginAddress`.

## Main definitions

* `recordData`: the state after opening, appending the payload and closing one record.

## Main results

* `recordData_mem`: the complete record is written consecutively from `beginAddress`, and all
  other memory is unchanged.
* `recordData_cursors`: the cursor ends just past the payload, and the chunk limit becomes
  `limit + chunk` exactly when the record opens the next chunk and stays `limit` otherwise.
* `recordData_reg`: the chunk size, the largest record size, the header width and the constant
  one are unchanged.
-/
public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer

open Reg Algorithms.Lean.Huffman

private theorem foldPayload_reg (bits : List Bool) (x : Data 12) (r : Reg)
    (hc : r ≠ cursor) (hl : r ≠ len) (hp : r ≠ payload) :
    (bits.foldl (fun y b => appendData (y.set payload b.toNat)) x).regs r = x.regs r := by
  induction bits generalizing x with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons, ih, appendData_reg _ r hc hl, Data.set_regs_of_ne hp]

private theorem foldPayload_fields (bits : List Bool) (x : Data 12) :
    (bits.foldl (fun y b => appendData (y.set payload b.toNat)) x).mem =
        putBits (x.regs cursor) bits x.mem ∧
      (bits.foldl (fun y b => appendData (y.set payload b.toNat)) x).regs cursor =
        x.regs cursor + bits.length ∧
      (bits.foldl (fun y b => appendData (y.set payload b.toNat)) x).regs len =
        x.regs len + bits.length := by
  induction bits generalizing x with
  | nil => simp
  | cons b bs ih =>
    let y := x.set payload b.toNat
    obtain ⟨hm, hc, hl⟩ := appendData_fields y
    obtain ⟨hm', hc', hl'⟩ := ih (appendData y)
    have hyc : y.regs cursor = x.regs cursor := Data.set_regs_of_ne (by decide) _
    have hyl : y.regs len = x.regs len := Data.set_regs_of_ne (by decide) _
    have hyp : y.regs payload = b.toNat := Data.set_regs_self _ _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [List.foldl_cons, hm', hm, hc, hyc, hyp, putBits_cons]
      rfl
    · rw [List.foldl_cons, hc', hc, hyc, List.length_cons]
      omega
    · rw [List.foldl_cons, hl', hl, hyl, List.length_cons]
      omega

/-- The state after the effects of opening a record, appending the payload `bits` (placing each
bit in the payload register first) and closing it. -/
@[expose] def recordData (bits : List Bool) (x : Data 12) : Data 12 :=
  closeData (bits.foldl (fun y b => appendData (y.set payload b.toNat)) (beginData x))

/-- The record's writes amount to installing one literal record at its chosen start cell,
leaving all other memory untouched. -/
theorem recordData_mem (bits : List Bool) (x : Data 12) :
    (recordData bits x).mem = putBits (beginAddress x) (records (x.regs width) [bits]) x.mem := by
  have hw := length_bitsOfNat (x.regs width) bits.length
  obtain ⟨hb, hh, hcur, hlen, _⟩ := beginData_fields x
  obtain ⟨hm, _, hl⟩ := foldPayload_fields bits (beginData x)
  have hheader := foldPayload_reg bits (beginData x) header (by decide) (by decide) (by decide)
  have hwidth := foldPayload_reg bits (beginData x) width (by decide) (by decide) (by decide)
  rw [beginData_reg x width (by decide) (by decide) (by decide) (by decide) (by decide)]
    at hwidth
  rw [recordData, closeData_mem, hm, hheader, hwidth, hl, hlen, Nat.zero_add, hcur, hb, hh,
    putBits_comm _ _ _ _ _ (by rw [hw])]
  simp only [records, List.append_nil, putBits_append, putBits_cons, List.length_cons, hw,
    Bool.toNat_true]
  congr 1
  omega

/-- After one record the cursor is immediately after its payload. The chunk limit becomes
`limit + chunk` exactly when the record opens the next chunk, and stays `limit` otherwise. -/
theorem recordData_cursors (bits : List Bool) (x : Data 12) :
    (recordData bits x).regs cursor = beginAddress x + 1 + x.regs width + bits.length ∧
    (recordData bits x).regs limit = if x.regs limit < x.regs cursor + x.regs largest then
      x.regs limit + x.regs chunk else x.regs limit := by
  obtain ⟨_, _, hcur, _, hlim⟩ := beginData_fields x
  have hcur' := (foldPayload_fields bits (beginData x)).2.1
  have hlim' := foldPayload_reg bits (beginData x) limit (by decide) (by decide) (by decide)
  exact ⟨(closeData_reg _ cursor (by decide) (by decide) (by decide)).trans
      (hcur'.trans (by rw [hcur])),
    (closeData_reg _ limit (by decide) (by decide) (by decide)).trans (hlim'.trans hlim)⟩

/-- A whole record leaves the chunk size, the largest record size, the header width and the
constant one unchanged. These are exactly the registers that a record preserves for every
payload. -/
theorem recordData_reg (bits : List Bool) (x : Data 12) {r : Reg}
    (hr : r = chunk ∨ r = width ∨ r = largest ∨ r = one) :
    (recordData bits x).regs r = x.regs r := by
  rcases hr with rfl | rfl | rfl | rfl <;>
    rw [recordData, closeData_reg, foldPayload_reg, beginData_reg] <;> decide

end Cslib.WordRAM.RegisterTrace.Jobs.Writer
