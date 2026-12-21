/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobEmissionRename
public import CslibFrontier.Computability.WordRAM.Trace.JobNumberEmitter
public import CslibFrontier.Computability.WordRAM.Trace.JobRawArrayEmitter
import CslibFrontier.Computability.Program.Contains
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Issuing jobs from six-segment records

Each twelve-cell record describes four bit spans and two arrays of numbers.
The first array can be strided, and the final bit span is tagged. The issuer
returns after the last record and leaves memory unchanged.

## Main results

* `Segments.ticks_le` bounds the cost of one record by its encoded bit length.
* `emit_jobs` gives the commands and exact clock for the record loop.
* `emit_jobs_at` places the loop inside a larger register bank.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer

/-- Running facts of the record loop: the constant registers, the record cursor, the address
after the last record and the unchanged memory. -/
structure Inv (mem : ℕ → ℕ) (stride last : ℕ) (x : Data 9) (cursor : ℕ) : Prop where
  /-- Register 1 holds one. -/
  one : x.regs 1 = 1
  /-- Register 4 holds zero. -/
  zero : x.regs 4 = 0
  /-- Register 6 holds the distance between the words of the first array. -/
  stride : x.regs 6 = stride
  /-- Register 7 holds the address of the next record cell. -/
  cursor : x.regs 7 = cursor
  /-- Register 8 holds the address after the last record. -/
  last : x.regs 8 = last
  /-- Memory is the original memory. -/
  mem : x.mem = mem

/-- Two record cells name a stored bit span. -/
@[expose] def BitsAt (w : ℕ) (mem : ℕ → ℕ) (cell : ℕ) (bits : List Bool) : Prop :=
  mem (cell + 1) = mem cell + bits.length ∧ Fits w (mem cell + bits.length) ∧
    ∀ i : Fin bits.length, mem (mem cell + i.val) = bits[i.val].toNat

/-- Two record cells name a stored word array with the given distance between words. -/
@[expose] def WordsAt (w : ℕ) (mem : ℕ → ℕ) (cell stride : ℕ) (xs : List ℕ) : Prop :=
  mem (cell + 1) = mem cell + xs.length * stride ∧ Fits w (mem cell + xs.length * stride) ∧
    (∀ i : Fin xs.length, mem (mem cell + i.val * stride) = xs[i.val]) ∧
    ∀ i : Fin xs.length, Fits w xs[i.val]

/-- Load the two cells of a record entry into registers 0 and 2. -/
private def fetch : List (Instruction .exact 9) :=
  [.native (.op (.load 0 7)), .native (.op (.exactBin .add 7 7 1)),
   .native (.op (.load 2 7)), .native (.op (.exactBin .add 7 7 1))]

private theorem fetch_emit {w pc : ℕ} {p : List (Instruction .exact 9)}
    (placed : Cslib.Program.Contains p pc fetch) {mem : ℕ → ℕ} {stride last cell : ℕ}
    (x : Data 9) (inv : Inv mem stride last x cell) (fit : Fits w (cell + 2)) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 4, y⟩ 4 [] ∧ Inv mem stride last y (cell + 2) ∧
      y.regs 0 = mem cell ∧ y.regs 2 = mem (cell + 1) := by
  have atCode (i : Fin fetch.length) : p[pc + i.val]? = fetch[i.val]? := placed.fetch i i.isLt
  obtain ⟨h1, h4, h6, h7, h8, hm⟩ := inv
  let a := x.set 0 (mem cell)
  let b := a.set 7 (cell + 1)
  let c := b.set 2 (mem (cell + 1))
  let d := c.set 7 (cell + 2)
  have one : Fits w (cell + 1) := fit.of_le (by omega)
  have r1 : Emission w p ⟨pc, x⟩ ⟨pc + 1, a⟩ 1 [] :=
    Emission.op (atCode ⟨0, by simp [fetch]⟩) (by simp [Op.eval, a, h7, hm])
  have r2 : Emission w p ⟨pc + 1, a⟩ ⟨pc + 2, b⟩ 1 [] :=
    Emission.op (atCode ⟨1, by simp [fetch]⟩) (by simp [b, a, h7, h1, Data.put_of_fits one])
  have r3 : Emission w p ⟨pc + 2, b⟩ ⟨pc + 3, c⟩ 1 [] :=
    Emission.op (atCode ⟨2, by simp [fetch]⟩) (by simp [Op.eval, c, b, a, hm])
  have r4 : Emission w p ⟨pc + 3, c⟩ ⟨pc + 4, d⟩ 1 [] :=
    Emission.op (atCode ⟨3, by simp [fetch]⟩) (by simp [d, c, b, a, h1, Data.put_of_fits fit])
  refine ⟨d, r1.seq (r2.seq (r3.seq r4)), ⟨?_, ?_, ?_, ?_, ?_, hm⟩, ?_, ?_⟩ <;>
    simp [d, c, b, a, h1, h4, h6, h8]

private theorem Inv.of_frame {mem : ℕ → ℕ} {stride last cell : ℕ} {x y : Data 9}
    (inv : Inv mem stride last x cell) (hm : y.mem = x.mem)
    (hr : ∀ i : Fin 9, i ≠ 0 → i ≠ 3 → i ≠ 5 → y.regs i = x.regs i) :
    Inv mem stride last y cell :=
  ⟨(hr 1 (by decide) (by decide) (by decide)).trans inv.one,
    (hr 4 (by decide) (by decide) (by decide)).trans inv.zero,
    (hr 6 (by decide) (by decide) (by decide)).trans inv.stride,
    (hr 7 (by decide) (by decide) (by decide)).trans inv.cursor,
    (hr 8 (by decide) (by decide) (by decide)).trans inv.last, hm.trans inv.mem⟩

private theorem bitSeg_emit {w pc : ℕ} {p : List (Instruction .exact 9)}
    (tag : Bool) (placed : Cslib.Program.Contains p pc (fetch ++ RawArray.spanCode 5 tag (pc + 4)))
    {mem : ℕ → ℕ} {stride last cell : ℕ} (x : Data 9) (inv : Inv mem stride last x cell)
    (fit : Fits w (cell + 2)) (bits : List Bool) (stored : BitsAt w mem cell bits) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 10 + tag.toNat, y⟩ ((5 + tag.toNat) * bits.length + 6)
        ((WordEmitter.stream tag bits).map Command.bit) ∧
      Inv mem stride last y (cell + 2) := by
  obtain ⟨a, first, ia, a0, a2⟩ := fetch_emit placed.append_left x inv fit
  obtain ⟨y, run, hm, _, hr⟩ := RawArray.emit_span tag
    placed.append_right bits (mem cell) a a0
    ia.one (a2.trans stored.1) stored.2.1 (fun i => by rw [ia.mem]; exact stored.2.2 i)
  refine ⟨y, ?_, ia.of_frame hm (fun i h0 h3 _ => hr i h0 h3)⟩
  rw [show (5 + tag.toNat) * bits.length + 6 = 4 + ((5 + tag.toNat) * bits.length + 2) by omega]
  exact first.seq run

private theorem numbersSeg_emit {w pc : ℕ} {s : Fin 9} {p : List (Instruction .exact 9)}
    (placed : Cslib.Program.Contains p pc (fetch ++ numbersCode s (pc + 4)))
    (hs0 : s ≠ 0) (hs3 : s ≠ 3) (hs5 : s ≠ 5)
    {mem : ℕ → ℕ} {stride last cell : ℕ} (x : Data 9) (inv : Inv mem stride last x cell)
    (fit : Fits w (cell + 2)) (xs : List ℕ) (gap : ℕ) (pos : 0 < gap)
    (hs : ∀ y, Inv mem stride last y (cell + 2) → y.regs s = gap)
    (stored : WordsAt w mem cell gap xs) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 26, y⟩ (numbersTicks xs + 4)
        ((numbersBits xs).map Command.bit) ∧
      Inv mem stride last y (cell + 2) := by
  obtain ⟨a, first, ia, a0, a2⟩ := fetch_emit placed.append_left x inv fit
  obtain ⟨y, run, hm, hr⟩ := numbers_emit (w := w) placed.append_right hs0 hs3 hs5 xs (mem cell) gap
    a pos a0 ia.one ia.zero (hs a ia) (a2.trans stored.1) stored.2.1
    (ia.mem.symm ▸ stored.2.2.1) stored.2.2.2
  exact ⟨y, by simpa [fetch, Nat.add_comm 4] using first.seq run, ia.of_frame hm hr⟩

/-- The six stored parts of one job. -/
structure Segments where
  /-- Bits before the first word array. -/
  pre : List Bool
  /-- The first word array. -/
  claims : List ℕ
  /-- Bits between the word arrays. -/
  mid : List Bool
  /-- The second word array. -/
  adm : List ℕ
  /-- Bits after the second word array. -/
  post : List Bool
  /-- Bits sent with a tag. -/
  recv : List Bool

/-- The job issued for a record. -/
@[expose] def Segments.bits (s : Segments) : List Bool :=
  s.pre ++ (numbersBits s.claims ++ (s.mid ++ (numbersBits s.adm ++ (s.post ++
    (WordEmitter.stream true s.recv ++ [false])))))

/-- Exact clock of one job, including its return jump. -/
@[expose] def Segments.ticks (s : Segments) : ℕ :=
  5 * s.pre.length + numbersTicks s.claims + 5 * s.mid.length + numbersTicks s.adm +
    5 * s.post.length + 6 * s.recv.length + 36

/-- The loop body costs at most five ticks per emitted bit plus forty ticks. -/
theorem Segments.ticks_le (s : Segments) : s.ticks ≤ 5 * s.bits.length + 40 := by
  have claims := numbersTicks_le s.claims
  have adm := numbersTicks_le s.adm
  simp [Segments.ticks, Segments.bits, WordEmitter.stream]
  omega

/-- A twelve-cell record names the six parts of a job. -/
structure Stored (w : ℕ) (mem : ℕ → ℕ) (stride cell : ℕ) (s : Segments) : Prop where
  /-- Cells 0 and 1. -/
  pre : BitsAt w mem cell s.pre
  /-- Cells 2 and 3. -/
  claims : WordsAt w mem (cell + 2) stride s.claims
  /-- Cells 4 and 5. -/
  mid : BitsAt w mem (cell + 4) s.mid
  /-- Cells 6 and 7. -/
  adm : WordsAt w mem (cell + 6) 1 s.adm
  /-- Cells 8 and 9. -/
  post : BitsAt w mem (cell + 8) s.post
  /-- Cells 10 and 11. -/
  recv : BitsAt w mem (cell + 10) s.recv

/-- Registers 7 and 8 hold the address of the next record and the address after the last
record, register 6 the distance between the words of the first array, registers 1 and 4 one
and zero. The block ends at its last label plus one. -/
def code (pc : ℕ) : List (Instruction .exact 9) :=
  [.native (.branch (.lt 7 8) (pc + 2)), .native (.jump (pc + 99)), .beginJob] ++
  ((fetch ++ RawArray.spanCode 5 false (pc + 7)) ++ ((fetch ++ numbersCode 6 (pc + 17)) ++
  ((fetch ++ RawArray.spanCode 5 false (pc + 43)) ++ ((fetch ++ numbersCode 1 (pc + 53)) ++
  ((fetch ++ RawArray.spanCode 5 false (pc + 79)) ++
  ((fetch ++ RawArray.spanCode 5 true (pc + 89)) ++
  [.appendBit 4, .endJob, .native (.jump pc)]))))))

/-- The record loop has ninety-nine instructions. -/
theorem length_code (pc : ℕ) : (code pc).length = 99 := by
  simp [code, fetch, RawArray.spanCode, numbersCode]

private theorem job_emit {w pc : ℕ} {p : List (Instruction .exact 9)}
    (placed : Cslib.Program.Contains p pc (code pc)) {mem : ℕ → ℕ} {stride last cell : ℕ}
    (pos : 0 < stride) (x : Data 9) (inv : Inv mem stride last x cell)
    (fit : Fits w (cell + 12)) (s : Segments)
    (stored : Stored w mem stride cell s) :
    ∃ y, Emission w p ⟨pc + 2, x⟩ ⟨pc, y⟩ s.ticks (encode [s.bits]) ∧
      Inv mem stride last y (cell + 12) := by
  have atCode (i : Fin (code pc).length) :
      p[pc + i.val]? = (code pc)[i.val]? := placed.fetch i i.isLt
  have rest := placed.append_right
  have open_ : p[pc + 2]? = some .beginJob := by simpa [code] using atCode ⟨2, by simp [code]⟩
  have close : p[pc + 97]? = some .endJob := by
    simpa [code, fetch, RawArray.spanCode, numbersCode] using
      atCode ⟨97, by simp [code, fetch, RawArray.spanCode, numbersCode]⟩
  obtain ⟨a, r₁, ia⟩ := bitSeg_emit false rest.append_left x inv (fit.of_le (by omega))
    s.pre stored.pre
  obtain ⟨b, r₂, ib⟩ := numbersSeg_emit rest.append_right.append_left (by decide) (by decide)
    (by decide) a ia (fit.of_le (by omega)) s.claims stride pos (fun _ h => h.stride)
    stored.claims
  obtain ⟨c, r₃, ic⟩ := bitSeg_emit false rest.append_right.append_right.append_left b ib
    (fit.of_le (by omega)) s.mid stored.mid
  obtain ⟨d, r₄, id⟩ := numbersSeg_emit rest.append_right.append_right.append_right.append_left
    (by decide) (by decide) (by decide) c ic (fit.of_le (by omega)) s.adm 1 Nat.one_pos
    (fun _ h => h.one) stored.adm
  obtain ⟨e, r₅, ie⟩ := bitSeg_emit false
    rest.append_right.append_right.append_right.append_right.append_left d id
    (fit.of_le (by omega)) s.post stored.post
  obtain ⟨y, r₆, iy⟩ := bitSeg_emit true
    rest.append_right.append_right.append_right.append_right.append_right.append_left e ie
    (fit.of_le (by omega)) s.recv stored.recv
  refine ⟨y, ?_, iy⟩
  have first : Emission w p ⟨pc + 2, x⟩ ⟨pc + 3, x⟩ 1 [.beginJob] :=
    Emission.tick (by simp only [emit, open_])
      (stepRand_jump (by simp only [getElem?_erase, open_, Option.map_some, Instruction.erase]))
  have last : Emission w p ⟨pc + 97, y⟩ ⟨pc + 98, y⟩ 1 [.endJob] :=
    Emission.tick (by simp only [emit, close])
      (stepRand_jump (by simp only [getElem?_erase, close, Option.map_some, Instruction.erase]))
  rw [show s.ticks = 1 + (5 * s.pre.length + 6 + (numbersTicks s.claims + 4 +
    (5 * s.mid.length + 6 + (numbersTicks s.adm + 4 + (5 * s.post.length + 6 +
      (6 * s.recv.length + 6 + (1 + (1 + 1)))))))) by
    simp only [Segments.ticks]
    omega]
  simpa [encode, Segments.bits, WordEmitter.stream] using
    first.seq (r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (r₆.seq
      ((Emission.bit (w := w) y 4 false
        (atCode ⟨96, by simp [code, fetch, RawArray.spanCode, numbersCode]⟩) iy.zero).seq
        (last.seq (Emission.jump (w := w) y
          (atCode ⟨98, by simp [code, fetch, RawArray.spanCode, numbersCode]⟩))))))))))

/-- The record loop issues one job for every stored record and keeps memory. -/
theorem emit_jobs {w pc : ℕ} {p : List (Instruction .exact 9)}
    (placed : Cslib.Program.Contains p pc (code pc)) (jobs : List Segments)
    {mem : ℕ → ℕ} {stride cell : ℕ} (pos : 0 < stride) (x : Data 9)
    (inv : Inv mem stride (cell + 12 * jobs.length) x cell)
    (fit : Fits w (cell + 12 * jobs.length))
    (stored : ∀ i : Fin jobs.length, Stored w mem stride (cell + 12 * i.val) jobs[i.val]) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 99, y⟩ ((jobs.map fun s => s.ticks + 1).sum + 2)
        (encode (jobs.map Segments.bits)) ∧ y.mem = mem := by
  have atCode (i : Fin (code pc).length) :
      p[pc + i.val]? = (code pc)[i.val]? := placed.fetch i i.isLt
  induction jobs generalizing cell x with
  | nil =>
    have run : Emission w p ⟨pc, x⟩ ⟨pc + 1, x⟩ 1 [] := by
      simpa [inv.cursor, inv.last] using
        Emission.branch (w := w) x (.lt 7 8) (atCode ⟨0, by simp [code]⟩)
    exact ⟨x, by
        simpa [encode] using run.seq (Emission.jump (w := w) x (atCode ⟨1, by simp [code]⟩)),
      inv.mem⟩
  | cons s ss ih =>
    have ent : Emission w p ⟨pc, x⟩ ⟨pc + 2, x⟩ 1 [] := by
      simpa [inv.cursor, inv.last] using
        Emission.branch (w := w) x (.lt 7 8) (atCode ⟨0, by simp [code]⟩)
    have room : cell + 12 + 12 * ss.length = cell + 12 * (s :: ss).length := by
      simp only [List.length_cons]
      omega
    obtain ⟨a, job, ia⟩ := job_emit placed pos x inv (fit.of_le (by omega)) s
      (by simpa using stored ⟨0, by simp⟩)
    obtain ⟨y, tail, hm⟩ := ih (cell := cell + 12) a (room ▸ ia) (room ▸ fit) fun i => by
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm 12] using stored ⟨i.val + 1, by simp⟩
    refine ⟨y, ?_, hm⟩
    rw [show (((s :: ss).map fun s => s.ticks + 1).sum + 2) =
      1 + (s.ticks + ((ss.map fun s => s.ticks + 1).sum + 2)) by
      simp only [List.map_cons, List.sum_cons]
      omega]
    simpa [encode] using ent.seq (job.seq tail)

/-- The record loop in any injected register bank of a larger program. -/
theorem emit_jobs_at {w pc r : ℕ} (bank : Fin 9 ↪ Fin r) {q : List (Instruction .exact r)}
    (placed : Cslib.Program.Contains q pc ((code pc).map (Instruction.rename bank)))
    (jobs : List Segments) {mem : ℕ → ℕ} {stride cell : ℕ} (pos : 0 < stride) (x : Data r)
    (inv : Inv mem stride (cell + 12 * jobs.length) (x.comap bank) cell)
    (fit : Fits w (cell + 12 * jobs.length))
    (stored : ∀ i : Fin jobs.length, Stored w mem stride (cell + 12 * i.val) jobs[i.val]) :
    ∃ y, Emission w q ⟨pc, x⟩ ⟨pc + 99, y⟩ ((jobs.map fun s => s.ticks + 1).sum + 2)
        (encode (jobs.map Segments.bits)) ∧ y.mem = mem ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  let pad : List (Instruction .exact 9) := List.replicate pc (.native (.halt 0))
  obtain ⟨y, run, hm⟩ := emit_jobs (w := w)
    (⟨pad, [], by simp, by simp [pad]⟩ : Cslib.Program.Contains (pad ++ code pc) pc (code pc))
    jobs pos (x.comap bank) inv fit stored
  exact ⟨y.extend bank x, Emission.rename_at 0 run bank.injective placed x rfl, hm,
    fun i hi => Data.extend_regs_of_forall_ne _ _ _ hi⟩

end Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
