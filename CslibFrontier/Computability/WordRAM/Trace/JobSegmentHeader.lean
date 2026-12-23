/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobSegmentIssuer
public import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.FrameHeader
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Issue job records from a configuration header

## Main definitions

* `fromHeader` loads the start, end and stride, then issues the segment records.

## Main results

* `fromHeader_length` gives the placement of the next block.
* `emit_fromHeader` emits the encoded jobs from arbitrary scratch and retains
  the header pointer for the next stage.
* `emit_withPointers` also loads the tally and entry configuration addresses.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer

private def args : Fin 3 ↪ Fin 9 := ⟨![7, 8, 6], by decide⟩

/-- Initialize the nine-register issuer from the three consecutive header fields. -/
private def setup (off : ℕ) : Code .exact (2 + 9) :=
  .seq (FrameHeader.code off args) <|
    .seq (.op (.const (Fin.natAdd 2 (1 : Fin 9)) 1)) (.op (.const (Fin.natAdd 2 (4 : Fin 9)) 0))

/-- The header pointer remains available after establishing the issuer invariant. -/
private theorem setup_exec {w addr off cell last stride : ℕ} (x : Data (2 + 9))
    (hp : x.regs 0 = addr) (header : Block.HoldsList (addr + off) [cell, last, stride] x.mem)
    (room : Fits w (addr + off + 2)) :
    ∃ y, ExecWithin w (setup off) x y 11 ∧ y.regs 0 = addr ∧
      Inv x.mem stride last (y.comap (Fin.natAdd 2)) cell := by
  obtain ⟨a, run, ptr, hc, hl, hs, hm⟩ := FrameHeader.exec args x hp header room
  have set : ExecWithin w (.op (B := .exact) (.const (Fin.natAdd 2 (1 : Fin 9)) 1)) a
      (a.set (Fin.natAdd 2 (1 : Fin 9)) 1) 1 := ExecWithin.const (room.of_le (by omega))
  have clear (b : Data (2 + 9)) :
      ExecWithin w (.op (B := .exact) (.const (Fin.natAdd 2 (4 : Fin 9)) 0)) b
        (b.set (Fin.natAdd 2 (4 : Fin 9)) 0) 1 := ExecWithin.const (room.of_le (by omega))
  refine ⟨_, run.seq (set.seq (clear _)), ?_, ?_⟩
  · wram_simp
    exact ptr
  · constructor <;> wram_simp [Data.comap_regs, Data.comap_mem] <;>
      first | exact hs | exact hc | exact hl | exact hm

private theorem setup_size (off : ℕ) : (setup off).size = 11 := by
  change (FrameHeader.code off args).size + 2 = 11
  rw [FrameHeader.code_size]

variable {r : ℕ}

private def issuer (bank : Fin (2 + 9) ↪ Fin r) : Fin 9 ↪ Fin r :=
  ⟨fun i => bank (Fin.natAdd 2 i), bank.injective.comp (Fin.natAdd_injective 9 2)⟩

/-- Start from the header pointer in register zero of the supplied bank. -/
def fromHeader (bank : Fin (2 + 9) ↪ Fin r) (off pc : ℕ) : List (Instruction .exact r) :=
  ((((setup off).rename bank).assemble pc).map Instruction.native) ++
    ((code (pc + (setup off).size)).map (Instruction.rename (issuer bank)))

/-- The code size is independent of the number and lengths of the records. -/
theorem fromHeader_length (bank : Fin (2 + 9) ↪ Fin r) (off pc : ℕ) :
    (fromHeader bank off pc).length = 110 := by
  simp only [fromHeader, List.length_append, List.length_map, Code.length_assemble,
    Code.size_rename, length_code, setup_size]

/-- The reader costs at most eleven instructions before entering the issuer.
All registers outside the bank and the header pointer are preserved. -/
theorem emit_fromHeader {w pc addr off stride cell : ℕ} (bank : Fin (2 + 9) ↪ Fin r)
    {q : List (Instruction .exact r)}
    (placed : Cslib.Program.Contains q pc (fromHeader bank off pc))
    (jobs : List Segments) (pos : 0 < stride) (x : Data r) (hp : x.regs (bank 0) = addr)
    (header : Block.HoldsList (addr + off) [cell, cell + 12 * jobs.length, stride] x.mem)
    (room : Fits w (addr + off + 2)) (fit : Fits w (cell + 12 * jobs.length))
    (stored : ∀ i : Fin jobs.length, Stored w x.mem stride (cell + 12 * i.val) jobs[i.val]) :
    ∃ y t, t ≤ (jobs.map fun s => s.ticks + 1).sum + 13 ∧
      Emission w q ⟨pc, x⟩ ⟨pc + 110, y⟩ t (encode (jobs.map Segments.bits)) ∧
      y.mem = x.mem ∧ y.regs (bank 0) = addr ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  unfold fromHeader at placed
  obtain ⟨a, ⟨u, hu, run⟩, ptr, inv⟩ := setup_exec (x.comap bank) hp header room
  let z := a.extend bank x
  have start : Emission w q ⟨pc, x⟩ ⟨pc + ((setup off).rename bank).size, z⟩ u [] :=
    Emission.assemble (run.rename bank.injective) placed.append_left
  have view : z.comap (issuer bank) = a.comap (Fin.natAdd 2) :=
    congrArg (Data.comap (Fin.natAdd 2)) (Data.comap_extend bank.injective a x)
  have tail := placed.append_right
  simp only [List.length_map, Code.length_assemble, Code.size_rename] at tail start
  obtain ⟨y, emit, mem, keep⟩ := emit_jobs_at (issuer bank) tail jobs pos z
    (view.symm ▸ inv) fit stored
  refine ⟨y, u + ((jobs.map fun s => s.ticks + 1).sum + 2), ?_, ?_, mem, ?_, fun i hi => ?_⟩
  · omega
  · simpa only [List.nil_append, setup_size, Nat.add_assoc]
      using start.seq emit
  · exact (keep _ fun j => bank.injective.ne (by
      intro e
      have := congrArg Fin.val e
      simp at this)).trans (Data.extend_regs_of_eq bank.injective a x 0 _ rfl |>.trans ptr)
  · exact (keep _ fun j => hi (Fin.natAdd 2 j)).trans (Data.extend_regs_of_forall_ne a x i hi)

private def pointers (off : ℕ) : Code .exact 4 :=
  FrameHeader.pair (off + 3) (Function.Embedding.refl (Fin 2))

private theorem pointers_size (off : ℕ) : (pointers off).size = 6 :=
  FrameHeader.pair_size _ _

/-- After issuing the records, reuse the header pointer to load the tally
and entry addresses from the next two cells. -/
def withPointers (bank : Fin 11 ↪ Fin r) (dest : Fin 4 ↪ Fin r) (off pc : ℕ) :
    List (Instruction .exact r) :=
  fromHeader bank off pc ++
    (((pointers off).rename dest).assemble (pc + 110)).map Instruction.native

/-- The two final loads add six instructions to the issuer. -/
theorem withPointers_length (bank : Fin 11 ↪ Fin r) (dest : Fin 4 ↪ Fin r) (off pc : ℕ) :
    (withPointers bank dest off pc).length = 116 := by
  simp only [withPointers, List.length_append, fromHeader_length, List.length_map,
    Code.length_assemble, Code.size_rename, pointers_size]

/-- The issuer and loader need only agree on the header register. The last two
destinations may overwrite issuer scratch. Memory and the issued commands survive. -/
theorem emit_withPointers {w pc addr off stride cell tally entry : ℕ}
    (bank : Fin 11 ↪ Fin r) (dest : Fin 4 ↪ Fin r) (shared : dest 0 = bank 0)
    {q : List (Instruction .exact r)}
    (placed : Cslib.Program.Contains q pc (withPointers bank dest off pc))
    (jobs : List Segments) (pos : 0 < stride) (x : Data r) (hp : x.regs (bank 0) = addr)
    (header : Block.HoldsList (addr + off)
      [cell, cell + 12 * jobs.length, stride, tally, entry] x.mem)
    (room : Fits w (addr + off + 4)) (fit : Fits w (cell + 12 * jobs.length))
    (stored : ∀ i : Fin jobs.length, Stored w x.mem stride (cell + 12 * i.val) jobs[i.val]) :
    ∃ y t, t ≤ (jobs.map fun s => s.ticks + 1).sum + 19 ∧
      Emission w q ⟨pc, x⟩ ⟨pc + 116, y⟩ t (encode (jobs.map Segments.bits)) ∧
      y.mem = x.mem ∧ y.regs (dest 2) = tally ∧ y.regs (dest 3) = entry := by
  change Block.HoldsList _ ([cell, cell + 12 * jobs.length, stride] ++ [tally, entry]) _ at header
  obtain ⟨first, last⟩ := Block.holdsList_append_iff.mp header
  unfold withPointers at placed
  have load := placed.append_right
  rw [fromHeader_length] at load
  obtain ⟨a, t, ht, emit, am, ap, _⟩ :=
    emit_fromHeader bank placed.append_left jobs pos x hp first (room.of_le (by omega)) fit stored
  have ptr : (a.comap dest).regs (FrameHeader.ptr 2) = addr := by
    change a.regs (dest 0) = addr
    rw [shared, ap]
  have pair : Block.HoldsList (addr + (off + 3)) [tally, entry] (a.comap dest).mem := by
    rw [Data.comap_mem, am, ← Nat.add_assoc]
    exact last
  obtain ⟨b, ⟨u, hu, run⟩, _, bt, be, bm⟩ :=
    FrameHeader.pair_exec (Function.Embedding.refl (Fin 2)) (a.comap dest) ptr pair
      (room.of_le (by omega))
  refine ⟨b.extend dest a, t + u, by omega, ?_, bm.trans am, ?_, ?_⟩
  · change Exec w (pointers off) _ _ u at run
    have done := Emission.assemble (run.rename dest.injective) load
    simpa only [Code.size_rename, pointers_size, List.append_nil, Nat.add_assoc] using emit.seq done
  · exact (Data.extend_regs_of_eq dest.injective b a 2 _ rfl).trans bt
  · exact (Data.extend_regs_of_eq dest.injective b a 3 _ rfl).trans be

end Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
