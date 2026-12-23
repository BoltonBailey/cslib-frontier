/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBatcher
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
public import CslibFrontier.Computability.WordRAM.Trace.EventOutput

/-!
# Literal slices of the physical public description

The padding is before the first advice write. Each bucket receives an interval of
the original description by intersecting its absolute row range with that write
segment. The local query agrees with the global event at every offset, including
padding rows and positions beyond the last write.

## Main results

* `bucketAdvice_length` counts the writes assigned to a bucket.
* `issuedLiteral_eq` recovers the full event lookup from just the assigned writes.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.LiteralSlices

/-- Number of description words strictly preceding the given physical row. -/
def cut (pad length row : ℕ) := min length (row - pad)

/-- Source words to copy for a bucket with the stated first row and capacity. -/
def count (pad length base size : ℕ) := cut pad length (base + size) - cut pad length base

/-- The copied interval is exactly the set of description addresses physically in the bucket. -/
theorem mem_slice_iff {pad length base size i : ℕ} :
    cut pad length base ≤ i ∧ i < cut pad length base + count pad length base size ↔
      i < length ∧ base ≤ pad + i ∧ pad + i < base + size := by
  simp only [cut, count]
  omega

/-- A bucket never receives more words than it has physical rows. -/
theorem count_le (pad length base size : ℕ) : count pad length base size ≤ size := by
  simp only [count, cut]
  omega

/-- Source offsets and lengths always remain within the description. -/
private theorem end_le (pad length base size : ℕ) :
    cut pad length base + count pad length base size ≤ length := by
  simp only [cut, count]
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.LiteralSlices

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Layers Probe

variable {h low t w : ℕ}

/-- A blank read fills each unused row before any literal advice write. -/
def literals (h low t : ℕ) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    List (BitString (EventOutput.outputWidth w)) :=
  paddedAdviceRows (2 ^ (h + low)) t (fun b => Fin.append b (fun _ => false)) advice

/-- The literal prefix occupies every row before the first active tick. -/
theorem length_literals (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (cap : advice.length + t ≤ 2 ^ (h + low)) :
    (literals h low t advice).length + t = 2 ^ (h + low) :=
  length_paddedAdviceRows (fun b => Fin.append b (fun _ : Fin 3 => false)) advice cap

/-- Fixed public word at a prefix address. -/
def literalAt (pre : List (BitString (EventOutput.outputWidth w))) (i : Fin (2 ^ (h + low))) :
    BitString (EventOutput.outputWidth w) := pre[i.val]?.getD (fun _ => false)

/-- Literal advice words issued to this bucket, in the original order. -/
def bucketAdvice (h low t : ℕ) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (l : Lane h) : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)) :=
  let pad := 2 ^ (h + low) - (advice.length + t)
  let base := l.val * 2 ^ low
  (advice.drop (LiteralSlices.cut pad advice.length base)).take
    (LiteralSlices.count pad advice.length base (2 ^ low))

/-- Issuing one bucket copies exactly its clipped interval. -/
theorem bucketAdvice_length (h low t : ℕ) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (l : Lane h) :
    let pad := 2 ^ (h + low) - (advice.length + t)
    (bucketAdvice h low t advice l).length =
      LiteralSlices.count pad advice.length (l.val * 2 ^ low) (2 ^ low) := by
  intro pad
  have hb := LiteralSlices.end_le pad advice.length (l.val * 2 ^ low) (2 ^ low)
  simp only [bucketAdvice, List.length_take, List.length_drop]
  exact min_eq_left (by dsimp only [pad] at hb; omega)

/-- The bucket's literal query needs only the physical first row and the row of the
first issued literal. Blank prefix rows and offsets after the advice use fixed words. -/
def issuedLiteral (base pad first : ℕ) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (o : Offset low) : BitString (EventOutput.outputWidth w) :=
  let i := base + o.val
  if i < pad then Fin.append (probeBits false 0 0) (fun _ => false)
  else (slice[i - pad - first]?).elim (fun _ => false) fun e =>
    Fin.append (probeBits true e.1 e.2) (fun _ => false)

/-- The physical advice query at every row uses only this bucket's compact literal slice. -/
theorem issuedLiteral_eq (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (l : Lane h) :
    let pad := 2 ^ (h + low) - (advice.length + t)
    let base := l.val * 2 ^ low
    issuedLiteral (low := low) base pad (LiteralSlices.cut pad advice.length base)
      (bucketAdvice h low t advice l) =
      literalAt (literals h low t advice) ∘ Batcher.row l := by
  intro pad base
  funext o
  let i := base + o.val
  let j := i - pad
  let first := LiteralSlices.cut pad advice.length base
  let count := LiteralSlices.count pad advice.length base (2 ^ low)
  have hrow : (Batcher.row l o).val = i := Batcher.row_val l o
  have hlo : base ≤ i := Nat.le_add_right ..
  have hhi : i < base + 2 ^ low := Nat.add_lt_add_left o.isLt _
  let emit (e : Fin (2 ^ (w + 1)) × Fin (2 ^ w)) : BitString (EventOutput.outputWidth w) :=
    Fin.append (probeBits true e.1 e.2) (fun _ => false)
  change (if i < pad then _ else
    (((advice.drop first).take count)[j - first]?).elim (fun _ => false) emit) =
      (((literals h low t advice)[(Batcher.row l o).val]?).getD (fun _ => false))
  rw [hrow]
  by_cases hpad : i < pad
  · rw [ite_eq_left hpad]
    change _ = ((List.replicate pad _ ++ advice.map emit)[i]?).getD _
    rw [List.getElem?_append_left (by simpa only [List.length_replicate] using hpad),
      List.getElem?_replicate_of_lt hpad]
    rfl
  · rw [ite_eq_right hpad]
    have hj : pad + j = i := Nat.add_sub_of_le (Nat.le_of_not_gt hpad)
    have hfirst : first ≤ j := (Nat.min_le_right _ _).trans (Nat.sub_le_sub_right hlo pad)
    have hcut : first + (j - first) = j := Nat.add_sub_of_le hfirst
    have hmem : j - first < count ↔ j < advice.length := by
      have he := LiteralSlices.mem_slice_iff (pad := pad) (length := advice.length)
        (base := base) (size := 2 ^ low) (i := j)
      change first ≤ j ∧ j < first + count ↔ _ at he
      rw [hj] at he
      omega
    change _ = ((List.replicate pad _ ++ advice.map emit)[i]?).getD _
    rw [List.getElem?_append_right (by rw [List.length_replicate]; exact Nat.le_of_not_gt hpad),
      List.length_replicate, List.getElem?_map]
    by_cases hin : j < advice.length
    · rw [List.getElem?_take_of_lt (hmem.mpr hin), List.getElem?_drop, hcut,
        List.getElem?_eq_getElem hin]
      rfl
    · have hn : ((advice.drop first).take count).length ≤ j - first := by
        rw [List.length_take]
        exact (Nat.min_le_left _ _).trans (Nat.le_of_not_gt (hmem.not.mpr hin))
      rw [List.getElem?_eq_none hn, List.getElem?_eq_none (Nat.le_of_not_gt hin)]
      rfl

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
