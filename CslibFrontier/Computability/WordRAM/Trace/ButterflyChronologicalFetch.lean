/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch
public import CslibFrontier.Computability.WordRAM.PackedFieldScan
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Fetching instructions of the fixed public program

The program tape stores four words per instruction. The same seven-register lookup
reads every program and returns the missing record for any out-of-range counter.
The packed scan reads one as true and all other cells as false. It does not check
the binary-cell verdict.

## Main results

* `ProgramTape.image_init` identifies a program stored after an arbitrary input prefix.
* `FromRow.exec_readback` decodes a counter, fetches its record and preserves memory.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch

private abbrev position : Fin 7 := 0
private abbrev zero : Fin 7 := 1
private abbrev one : Fin 7 := 2

private abbrev opcode : Fin 7 := 3
private abbrev first : Fin 7 := 4
private abbrev second : Fin 7 := 5
private abbrev third : Fin 7 := 6

private def output (x : Data 7) : Uniform.Record :=
  ⟨x.regs opcode, x.regs first, x.regs second, x.regs third⟩

/-- The instruction fields fit the word width. -/
@[expose] def FitsFields (w : ℕ) (f : Uniform.Record) : Prop :=
  Fits w f.opcode ∧ Fits w f.first ∧ Fits w f.second ∧ Fits w f.third

namespace ProgramTape

/-- The first word and instruction count of the immutable program area. -/
structure Layout where
  /-- Start of the opcode of instruction zero. -/
  base : ℕ
  /-- Number of consecutive four-word records. -/
  count : ℕ

/-- The four physical words of the public instruction format. -/
@[expose] def fieldWords (f : Uniform.Record) : Fin 4 → ℕ := ![f.opcode, f.first, f.second, f.third]

/-- Serialize each actual opcode record, in program-counter order. -/
def words {r : ℕ} (p : List (Jobs.Instruction .exact r)) : List ℕ :=
  (List.finRange p.length).flatMap fun i =>
    (List.finRange 4).map (fieldWords (fields (some p[i])))

/-- The program image has exactly four words per instruction. -/
theorem words_length {r : ℕ} (p : List (Jobs.Instruction .exact r)) :
    (words p).length = 4 * p.length := by
  simp only [words, List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
    List.sum_replicate_nat, Nat.mul_comm]

/-- The input format preserves fitting instruction fields when stored as numeric words. -/
theorem words_fit {r m : ℕ} (p : List (Jobs.Instruction .exact r))
    (hLength : Fits m (4 * p.length))
    (hFields : ∀ ins ∈ p, FitsFields m (fields (some ins))) : InputFits m (words p) := by
  suffices h : ∀ (i : Fin p.length) (j : Fin 4), Fits m (fieldWords (fields (some p[i])) j) by
    simpa only [words, List.nil_append] using InputFits.flatMap_finRange []
      (fun i : Fin p.length => fieldWords (fields (some p[i])))
      (by simpa [Nat.mul_comm] using hLength)
      (by simp) h
  intro i j
  obtain ⟨ho, ha, hb, hc⟩ := hFields p[i] (List.getElem_mem i.isLt)
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun x => x.elim0)))) j
  exacts [ho, ha, hb, hc]

/-- Each addressed row is the underlying public instruction record. -/
@[expose] def Image {r : ℕ} (L : Layout) (p : List (Jobs.Instruction .exact r))
    (mem : ℕ → ℕ) : Prop :=
  L.count = p.length ∧ ∀ i : Fin p.length, ∀ j : Fin 4,
    mem (L.base + 4 * i.val + j.val) = fieldWords (fields (some p[i])) j

/-- The standard word-list input has the program image immediately after its prefix. -/
theorem image_init {r s : ℕ} (pre : List ℕ) (p : List (Jobs.Instruction .exact r)) :
    Image ⟨pre.length + 1, p.length⟩ p (Data.init (pre ++ words p) : Data s).mem := by
  refine ⟨rfl, fun i j => ?_⟩
  change (Data.init _ : Data s).mem (pre.length + 1 + 4 * i.val + j.val) = _
  rw [show pre.length + 1 + 4 * i.val + j.val = pre.length + 1 + (i.val * 4 + j.val)
    by omega]
  exact Data.init_mem_flatMap_finRange pre
    (fun i : Fin p.length => fieldWords (fields (some p[i]))) i j

private abbrev pointer : Fin 7 := 0
private abbrev base : Fin 7 := 1
private abbrev limit : Fin 7 := 2

/-- Use the same argument registers as the physical row reader. -/
private def Ready (L : Layout) (pc : ℕ) (x : Data 7) : Prop :=
  x.regs 0 = pc ∧ x.regs 1 = L.base ∧ x.regs 2 = L.count

private def readFields : Code .exact 7 := ram_exact[
  pointer ← pointer + pointer;
  pointer ← pointer + pointer;
  pointer ← pointer + base;
  base ← #1;
  opcode ← *pointer;
  pointer ← pointer + base;
  first ← *pointer;
  pointer ← pointer + base;
  second ← *pointer;
  pointer ← pointer + base;
  third ← *pointer ]

private def absent : Code .exact 7 := ram_exact[
  opcode ← #0;
  first ← #0;
  second ← #0;
  third ← #0 ]

/-- One serialized lookup program, with no program-dependent instructions. -/
private def code : Code .exact 7 := .branch (.lt pointer limit) readFields absent

/-- The fixed lookup costs at most twelve native ticks and frames the entire memory. -/
private theorem exec_from {r m : ℕ} (L : Layout) (p : List (Jobs.Instruction .exact r)) (pc : ℕ)
    (x : Data 7) (ready : Ready L pc x) (img : Image L p x.mem)
    (room : pc < L.count → Fits m (L.base + 4 * pc + 3)) :
    ∃ y, ExecWithin m code x y 12 ∧ y.mem = x.mem ∧
      output y = fields p[pc]? := by
  obtain ⟨hPC, hBase, hCount⟩ := ready
  obtain ⟨hLen, hRows⟩ := img
  let guard := Cond.lt pointer limit
  have hGuard : guard.Holds x ↔ pc < L.count := by
    change x.regs 0 < x.regs 2 ↔ _
    rw [hPC, hCount]
  by_cases active : pc < L.count
  · have room := room active
    let i : Fin p.length := ⟨pc, hLen ▸ active⟩
    let f := fields (some p[i])
    let addr := L.base + 4 * pc
    have hLookup : fields p[pc]? = f := by
      rw [List.getElem?_eq_getElem i.isLt]
      rfl
    have hOne : Fits m 1 := room.of_le (by omega)
    have h2pc : Fits m (pc + pc) := room.of_le (by omega)
    have h4pc : Fits m ((pc + pc) + (pc + pc)) := room.of_le (by omega)
    have hAddr : Fits m addr := room.of_le (by dsimp only [addr]; omega)
    have hA1 : Fits m (addr + 1) := room.of_le (by dsimp only [addr]; omega)
    have hA2 : Fits m (addr + 1 + 1) := room.of_le (by dsimp only [addr]; omega)
    have hA3 : Fits m (addr + 1 + 1 + 1) := room.of_le (by dsimp only [addr]; omega)
    have a0 : x.mem addr = f.opcode := by
      simpa only [Fin.val_zero, Nat.add_zero, fieldWords, Matrix.cons_val_zero, f, addr, i]
        using hRows i 0
    have a1 : x.mem (addr + 1) = f.first := hRows i 1
    have a2 : x.mem (addr + 1 + 1) = f.second := by
      have ha := hRows i 2
      change x.mem (addr + 2) = f.second at ha
      simpa only [Nat.add_assoc] using ha
    have a3 : x.mem (addr + 1 + 1 + 1) = f.third := by
      have ha := hRows i 3
      change x.mem (addr + 3) = f.third at ha
      simpa only [Nat.add_assoc] using ha
    have hAddress : (pc + pc) + (pc + pc) + L.base = addr := by dsimp only [addr]; omega
    have hActual : Fits m ((pc + pc) + (pc + pc) + L.base) := hAddress.symm ▸ hAddr
    have read : ∃ y, ExecWithin m readFields x y 11 ∧
        y.mem = x.mem ∧ output y = f := by
      apply WP.exists_execWithin
      wram_exec [readFields, hPC, hBase, hOne, h2pc, h4pc, hActual, hAddress,
        hA1, hA2, hA3, a0, a1, a2, a3]
      wram_simp [output]
    obtain ⟨y, hy, hm, hF⟩ := read
    exact ⟨y, ExecWithin.branch_pos (hGuard.mpr active) hy, hm,
      hF.trans hLookup.symm⟩
  · have hLookup : fields p[pc]? = fields (none : Option (Jobs.Instruction .exact r)) := by
      rw [List.getElem?_eq_none (by omega)]
    have read : ∃ y, ExecWithin m absent x y 4 ∧
        y.mem = x.mem ∧ output y = fields
          (none : Option (Jobs.Instruction .exact r)) := by
      apply WP.exists_execWithin
      wram_exec [absent, fits_zero m]
      wram_simp [output, fields]
    obtain ⟨y, hy, hm, hf⟩ := read
    exact ⟨y, (ExecWithin.branch_neg (mt hGuard.mp active) hy).mono (by decide), hm,
      hf.trans hLookup.symm⟩

end ProgramTape

namespace FromRow

private abbrev readBank : Fin 8 → Fin 15 := Fin.castAdd 7
private abbrev fetchBank : Fin 7 → Fin 15 := Fin.natAdd 8

private def move : Code .exact 15 :=
  .op (.copy (fetchBank position) (readBank PackedFieldScan.value))

/-- Read the PC and execute the program tape lookup. -/
def code : Code .exact 15 :=
  .seq (PackedFieldScan.code.rename readBank) (.seq move (ProgramTape.code.rename fetchBank))

/-- Initial image with the program base and instruction count. -/
@[expose] def initial (L : ProgramTape.Layout) (atPc k : ℕ) (mem : ℕ → ℕ) : Data 15 :=
  (PackedFieldScan.initial atPc k mem).banks ![0, L.base, L.count, 0, 0, 0, 0]

/-- Read back the result of the native instruction lookup. -/
@[expose] def output (x : Data 15) : Uniform.Record :=
  ⟨x.regs 11, x.regs 12, x.regs 13, x.regs 14⟩

/-- Read and fetch with the serialized program, preserving the entire physical memory. -/
theorem exec_readback {r m k : ℕ} (L : ProgramTape.Layout)
    (p : List (Jobs.Instruction .exact r))
    (atPc : ℕ) (mem : ℕ → ℕ) (wide : k ≤ m) (room : Fits m (atPc + k))
    (img : ProgramTape.Image L p mem) :
    let pc := (BitString.equivFin k (PackedFieldScan.bits mem atPc k)).val
    (pc < L.count → Fits m (L.base + 4 * pc + 3)) →
    ∃ y, ExecWithin m code (initial L atPc k mem) y (11 * k + (12 + 3)) ∧
      y.mem = mem ∧ output y = fields p[pc]? := by
  intro pc addr
  let x := initial L atPc k mem
  have hj : fetchBank.Injective := Fin.natAdd_injective _ _
  obtain ⟨a, ha, ham, hap, _, _⟩ := PackedFieldScan.exec atPc k mem room wide
  let u := a.banks ![0, L.base, L.count, 0, 0, 0, 0]
  have runB : ExecWithin m (PackedFieldScan.code.rename readBank) x u (11 * k + 2) :=
    ha.banks_left _
  have hPC : u.regs (readBank PackedFieldScan.value) = pc := by
    simpa only [u, Data.banks, readBank, Fin.addCases_left] using hap
  let c := u.set (fetchBank position) pc
  have runC : ExecWithin m move u c 1 := by
    apply WP.execWithin
    wram_exec [move, hPC]
    rfl
  have hKept (j : Fin 7) (hne : j ≠ position) :
      (c.comap fetchBank).regs j = (![0, L.base, L.count, 0, 0, 0, 0] : Fin 7 → ℕ) j := by
    rw [Data.comap_regs, Data.set_regs_of_ne (hj.ne hne)]
    simp only [u, Data.banks, fetchBank, Fin.addCases_right]
  have hCmem : (c.comap fetchBank).mem = mem := ham
  have hCpc : (c.comap fetchBank).regs 0 = pc := by
    change c.regs (fetchBank position) = pc
    exact Data.set_regs_self ..
  obtain ⟨d, hd, hdm, hval⟩ := ProgramTape.exec_from L p pc (c.comap fetchBank)
    ⟨hCpc, hKept zero (by decide), hKept one (by decide)⟩ (hCmem.symm ▸ img) addr
  let y := d.extend fetchBank c
  have runY : ExecWithin m (ProgramTape.code.rename fetchBank) c y 12 := hd.rename hj
  refine ⟨y, (runB.seq (runC.seq runY)).mono (by omega), hdm.trans hCmem, ?_⟩
  change Fetch.output (y.comap fetchBank) = _
  rw [Data.comap_extend hj d c, hval]

-- One bit precedes a one-instruction image. The cell 1 selects the first missing row.
-- Every other value, including 2, scans as zero and retrieves the instruction.
example (cell : ℕ) :
    let p : List (Jobs.Instruction .exact 1) := [.beginJob]
    let mem := (Data.init ([cell] ++ ProgramTape.words p) : Data 15).mem
    ∃ y, ExecWithin 5 code (initial ⟨2, 1⟩ 1 1 mem) y 26 ∧ y.mem = mem ∧
      output y = if cell = 1 then Uniform.noRecord else ⟨21, 0, 0, 0⟩ := by
  intro p mem
  have img : ProgramTape.Image ⟨2, 1⟩ p mem := ProgramTape.image_init (s := 15) [cell] p
  have pc : (BitString.equivFin 1 (PackedFieldScan.bits mem 1 1)).val =
      (decide (cell = 1)).toNat := by
    have h : mem 1 = cell := by simp [mem, Data.init_mem_succ]
    rw [BitString.val_equivFin_eq_sum]
    simp [PackedFieldScan.bits, h]
  obtain ⟨y, run, hm, ho⟩ := exec_readback (m := 5) (k := 1) ⟨2, 1⟩ p 1 mem
    (by decide) (by decide) img (by rw [pc]; by_cases hc : cell = 1 <;> simp [hc, Fits])
  refine ⟨y, run, hm, ?_⟩
  rw [ho, pc]
  by_cases hc : cell = 1 <;> simp [hc, p, fields]

end FromRow

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch
