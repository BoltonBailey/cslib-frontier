/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.FixedPrime
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.StreamingFixedPrime.Program
public import CslibFrontier.Computability.WordRAM.CopySum
public import CslibFrontier.Computability.WordRAM.MemoryWindow
public import CslibFrontier.Computability.WordRAM.Power
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.FlatEndpoint
import CslibFrontier.Computability.WordRAM.MemoryWindow.Dynamic
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.IntervalCases

/-!
# Caller-safe fixed-prime native code, parameters, and input layout

The fixed 640-register standard program protects the selector's entire low 160-register bank.
Arguments 600–607 are raw `n, D, g, p`, signed `AB/BC/AC` pointers, and workspace base; they
survive every call. Raw verdict, witness coordinates, and scan counts return in 632–636.
Registers 160–578 embed the complete translated 416-register fixed-prime solver and its three
memory-window registers.

The adapter copies the three original arrays into workspace while accumulating their raw-word sum,
writes five original-input headers, and computes its own source modulus with native
ceiling-logarithm and power loops. No caller catalogue or reserved window is cleared or copied.

## Main definitions

* `CallableFixedPrime.sourceWidth`, `CallableFixedPrime.windowSize`: computable source width and
  virtual address reservation from original scalars and the copied raw-word sum.
* `CallableFixedPrime.program`: complete 640-register callable solver (`adapt`, `setup`, `solve`,
  `receive`).
* `CallableFixedPrime.headerMemory`, `CallableFixedPrime.copyMemory`,
  `CallableFixedPrime.rawTotal`: copied-input memory states and accumulated raw-word sum.

## Main results

* `CallableFixedPrime.source_admission`, `CallableFixedPrime.source_bounds`: source admission and
  modulus bounds from original parameters and the copied raw-word sum.
* `CallableFixedPrime.program_preserves`, `CallableFixedPrime.program_not_readsWidth`,
  `CallableFixedPrime.program_fixed`: selector/argument framing, width-independence, and code size.
* `CallableFixedPrime.exec_header`, `CallableFixedPrime.exec_firstCopy`,
  `CallableFixedPrime.exec_nextCopy`, `CallableFixedPrime.exec_copy`: stage execution rules for
  header stores and matrix copies.
* `CallableFixedPrime.rawTotal_le`, `CallableFixedPrime.copyMemory_input`: raw-word sum bounds and
  exact agreement of copied memory with `PreparationInput.input`.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime

open Cslib.WordRAM

section

open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage

/-- Width computed from the original scalars and the actual copied raw-word sum. -/
@[expose] def sourceWidth (n D g p total : ℕ) : ℕ :=
  6166 * Nat.clog 2 (n + D + g + p + total + 4)

/-- A virtual address reservation; the program never clears or snapshots this interval. -/
@[expose] def windowSize (n D g p total : ℕ) : ℕ := 2 ^ sourceWidth n D g p total

private theorem admission_mono {n D g p A B : ℕ}
    (hn : n ≤ B) (hD : D ≤ B) (hg : g ≤ B) (hp : p ≤ B) (hA : A ≤ B) :
    FixedPrime.admissionWidth n D g p A ≤ FixedPrime.admissionWidth B B B B B := by
  have henv : PreparationInput.envelope n D g p A ≤ PreparationInput.envelope B B B B B := by
    dsimp only [PreparationInput.envelope, Instances.budget, Catalogue.budget]
    gcongr
  have hP : PreparationInput.wordBound n D g p A ≤ PreparationInput.wordBound B B B B B :=
    Nat.mul_le_mul_left 16 henv
  have hn2 := Nat.pow_le_pow_left hn 2
  have hr : RecordProduct.admissionWidth n D g p A ≤ RecordProduct.admissionWidth B B B B B :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.clog_mono_right 2 henv) 3)
      (Nat.mul_le_mul_left 256 (Nat.clog_mono_right 2 (by omega)))
  have hM := CallableProduct.windowSize_mono hn hn2
  have henv' : RecordWitness.envelope n D g p A ≤ RecordWitness.envelope B B B B B := by
    unfold RecordWitness.envelope
    gcongr
  have hC : FixedPrime.counterEnvelope n p ≤ FixedPrime.counterEnvelope B B := by
    unfold FixedPrime.counterEnvelope
    gcongr
  exact max_le_max (Nat.add_le_add_right (max_le_max hr (Nat.clog_mono_right 2 henv')) 3)
    (Nat.add_le_add_right (Nat.clog_mono_right 2 hC) 1)

/-- A word sum bounding every original integer's magnitude guarantees the whole source
admission. This is a numerical theorem; the adapter computes the sum and logarithm itself. -/
theorem source_admission (n D g p total : ℕ) :
    FixedPrime.admissionWidth n D g p total ≤ sourceWidth n D g p total := by
  let B := n + D + g + p + total + 2
  have hl := FixedPrime.admissionWidth_le_log (κ := 1) (A := B) (by omega : 1 ≤ B)
    (le_refl B) (le_refl B) (le_refl B) (by simp)
  exact (admission_mono (B := B) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
    (by simpa only [sourceWidth, B, Nat.reduceMul, Nat.reduceAdd] using hl)

/-- The computed source is wide enough for the two-bit signed-kernel extension. -/
theorem sourceWidth_two_lt (n D g p total : ℕ) : 2 < sourceWidth n D g p total := by
  have := Nat.clog_pos (b := 2) (n := n + D + g + p + total + 4) (by decide) (by omega)
  unfold sourceWidth
  omega

/-- The computed modulus covers the original scalar sum, exponent and native coefficient.
These are original-parameter facts, independent of the physical width or any execution. -/
theorem source_bounds (n D g p total : ℕ) :
    n + D + g + p + total + 4 ≤ windowSize n D g p total ∧
      sourceWidth n D g p total < windowSize n D g p total ∧
      6166 ≤ windowSize n D g p total := by
  have hc := Nat.clog_pos (b := 2) (n := n + D + g + p + total + 4) (by decide) (by omega)
  have hlog : Nat.clog 2 (n + D + g + p + total + 4) ≤ sourceWidth n D g p total := by
    unfold sourceWidth
    omega
  have h6166 : 6166 ≤ sourceWidth n D g p total := by
    unfold sourceWidth
    omega
  have hwidth : sourceWidth n D g p total < windowSize n D g p total := Nat.lt_two_pow_self
  exact ⟨(Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) hlog),
    hwidth, h6166.trans hwidth.le⟩

end

namespace Reg

/-- Original side length. -/
abbrev n : Fin 640 := 600
/-- Runtime inner dimension, required to be a power of four by the correctness theorem. -/
abbrev dimension : Fin 640 := 601
/-- Runtime piece parameter. -/
abbrev groups : Fin 640 := 602
/-- Runtime fixed prime. -/
abbrev prime : Fin 640 := 603
/-- Canonical signed AB source pointer. -/
abbrev ab : Fin 640 := 604
/-- Canonical signed BC source pointer. -/
abbrev bc : Fin 640 := 605
/-- Canonical signed AC source pointer. -/
abbrev ac : Fin 640 := 606
/-- Caller-owned base of the dirty working interval. -/
abbrev base : Fin 640 := 607
/-- Computed raw-word sum of all three original matrices. -/
abbrev total : Fin 640 := 608
/-- Computed square side length. -/
abbrev area : Fin 640 := 609
/-- Header word count. -/
abbrev length : Fin 640 := 611
/-- Header store address. -/
abbrev address : Fin 640 := 612
/-- Constant one used for the five header stores. -/
abbrev one : Fin 640 := 615
/-- Header constant, finally five. -/
abbrev constant : Fin 640 := 619
/-- Raw zero/one original ET verdict. -/
abbrev found : Fin 640 := 632
/-- Original AB-row coordinate on success. -/
abbrev witnessA : Fin 640 := 633
/-- Original middle coordinate on success. -/
abbrev witnessB : Fin 640 := 634
/-- Original AC-column coordinate on success. -/
abbrev witnessC : Fin 640 := 635
/-- Total actual original-weight scans over all visited records. -/
abbrev scans : Fin 640 := 636

end Reg

/-- The complete solver and its compiler registers move as one bank, above the selector. -/
@[expose] def sourceBank (i : Fin 419) : Fin 640 := ⟨160 + i.val, by omega⟩

/-- An unchanged source register in the high physical bank. -/
@[expose] def sourceReg (i : Fin 416) : Fin 640 := sourceBank (i.castAdd 3)

/-- The copy/sum loop uses eight disjoint setup registers. -/
@[expose] def copyBank (i : Fin 8) : Fin 640 := ⟨620 + i.val, by omega⟩

/-- Ceiling-logarithm setup uses the first four copy temporaries. -/
@[expose] def clogBank (i : Fin 4) : Fin 640 := ⟨620 + i.val, by omega⟩

/-- Power setup uses the first five copy temporaries. -/
@[expose] def powerBank (i : Fin 5) : Fin 640 := ⟨620 + i.val, by omega⟩

open Reg in
/-- Write the actual original-input length and four raw scalar headers. -/
@[expose] def header : Code .standard 640 := ram[
  one ← #1; area ← n * n; constant ← #3; length ← area * constant;
  constant ← #4; length ← length + constant; address ← base; *address ← length;
  address ← address + one; *address ← dimension;
  address ← address + one; *address ← groups;
  address ← address + one; *address ← n;
  address ← address + one; *address ← prime; constant ← #5 ]

/-- Prepare the first original matrix and initialize its actual raw-word accumulator. -/
@[expose] def firstCopy : Code .standard 640 :=
  let src := copyBank 0
  let dst := copyBank 1
  let len := copyBank 2
  let total := copyBank 7
  ram[ src ← Reg.ab; dst ← Reg.base + Reg.constant; len ← Reg.area; total ← #0 ]

/-- Advance the destination by one copied square, retaining the actual running word sum. -/
@[expose] def nextCopy (src : Fin 640) : Code .standard 640 :=
  let source := copyBank 0
  let dst := copyBank 1
  let len := copyBank 2
  ram[ source ← src; dst ← dst + len ]

/-- Only the original matrix spans are copied. Every loaded word also contributes to the
computed source-width argument; no external magnitude/exponent certificate is read. -/
@[expose] def adapt : Code .standard 640 :=
  .seq header <| .seq firstCopy <| .seq (ArrayCopySum.program.rename copyBank) <|
    .seq (nextCopy Reg.bc) <| .seq (ArrayCopySum.program.rename copyBank) <|
      .seq (nextCopy Reg.ac) <| .seq (ArrayCopySum.program.rename copyBank)
        (.op (.copy Reg.total (copyBank 7)))

/-- Form the actual argument of the ceiling logarithm. -/
@[expose] def sizeArgument : Code .standard 640 :=
  let arg := clogBank 0
  let constant := clogBank 2
  ram[ arg ← Reg.n; arg ← arg + Reg.dimension; arg ← arg + Reg.groups;
    arg ← arg + Reg.prime; arg ← arg + Reg.total; constant ← #4; arg ← arg + constant ]

/-- Deliver the computed exponent and base to the actual power routine. -/
@[expose] def powerArguments : Code .standard 640 :=
  let logarithm := clogBank 1
  let coefficient := powerBank 2
  let exponent := powerBank 3
  ram[ coefficient ← #6166; exponent ← logarithm * coefficient; coefficient ← #2 ]

/-- Deliver the computed power and runtime base to the memory-window compiler bank. -/
@[expose] def windowArguments : Code .standard 640 :=
  let base := sourceBank MemoryWindow.Reg.base
  let modulus := sourceBank MemoryWindow.Reg.modulus
  let value := powerBank 0
  ram[ base ← Reg.base; modulus ← value ]

/-- Compute the actual source modulus and normalize the fixed source register bank.
Neither the dirty memory window nor the caller's register bank is cleared. -/
@[expose] def setup : Code .standard 640 :=
  .seq sizeArgument <| .seq (NatClog.program.rename clogBank) <|
    .seq powerArguments <| .seq (Power.program.rename powerBank) <|
      .seq windowArguments ((MemoryWindow.normalizeRegisters 416).rename sourceBank)

/-- Every original solver load/store has actual runtime address translation and normalization. -/
@[expose] def solve : Code .standard 640 :=
  (MemoryWindow.compile StreamingFixedPrime.program).rename sourceBank

/-- Return raw verdict, original coordinates and the single accumulated scan counter. -/
@[expose] def receive : Code .standard 640 :=
  let found := sourceReg FixedPrime.Reg.found
  let a := sourceReg (FixedPrime.recordBank RecordWitness.Reg.witnessA)
  let b := sourceReg (FixedPrime.recordBank RecordWitness.Reg.witnessB)
  let c := sourceReg (FixedPrime.recordBank RecordWitness.Reg.witnessC)
  let scans := sourceReg FixedPrime.Reg.scans
  ram[ Reg.found ← found; Reg.witnessA ← a; Reg.witnessB ← b;
    Reg.witnessC ← c; Reg.scans ← scans ]

/-- One uniform callable solver; all copies, setup, invocation and return instructions are real. -/
@[expose] def program : Code .standard 640 := .seq adapt (.seq setup (.seq solve receive))

/-- The entire source bank is embedded injectively, including all compiler temporaries. -/
theorem sourceBank_injective : Function.Injective sourceBank := fun _ _ h =>
  Fin.ext (Nat.add_left_cancel (by simpa only [sourceBank] using congrArg Fin.val h))

private theorem small_preserves : ∀ i : Fin 640,
    i.val < 160 ∨ (600 ≤ i.val ∧ i.val < 608) →
    header.Preserves i ∧ firstCopy.Preserves i ∧
    (nextCopy Reg.bc).Preserves i ∧ (nextCopy Reg.ac).Preserves i ∧
    sizeArgument.Preserves i ∧
    receive.Preserves i ∧ (.op (.copy Reg.total (copyBank 7)) : Code .standard 640).Preserves i :=
  by decide +kernel

/-- Both the selector's low 160 registers and the actual original call arguments are preserved
syntactically, for all executions and every physical word width. -/
theorem program_preserves (i : Fin 640)
    (hi : i.val < 160 ∨ (600 ≤ i.val ∧ i.val < 608)) : program.Preserves i := by
  obtain ⟨hh, hf, hb, ha, hs, hr, ht⟩ := small_preserves i hi
  have hc := Code.preserves_rename_of_offset ArrayCopySum.program copyBank
    (fun _ => rfl) i (.inl (by omega))
  have hsrc_ne (j : Fin 419) : sourceBank j ≠ i := fun hj => by
    have := j.isLt
    have hv := congrArg Fin.val hj
    dsimp only [sourceBank] at hv
    omega
  refine ⟨⟨hh, hf, hc, hb, hc, ha, hc, ht⟩,
    ⟨hs, MemoryWindow.preserves_dynamicSetupBank (r := 416) sourceBank powerBank Reg.base 6166
      (fun k hk => by
        have := k.isLt
        have hv := congrArg Fin.val hk
        dsimp only [powerBank] at hv
        omega) hsrc_ne⟩,
    (MemoryWindow.compile StreamingFixedPrime.program).preserves_rename_of_forall_ne
      sourceBank i hsrc_ne, hr⟩

private theorem adapt_size : adapt.size = 59 := by decide +kernel

private theorem setup_size : setup.size = 446 := by
  change (Code.seq sizeArgument
    (MemoryWindow.dynamicSetupBank (r := 416) sourceBank powerBank Reg.base 6166)).size = 446
  have ha : sizeArgument.size = 7 := rfl
  have hb := MemoryWindow.size_dynamicSetupBank (r := 416) sourceBank powerBank Reg.base 6166
  simp only [Code.size] at ha hb
  simp only [Code.size, Program.Code.size, ha, hb]

/-- Runtime modulus computation, translation and input adaptation never read physical width. -/
theorem program_not_readsWidth : ¬program.ReadsWidth :=
  not_or.mpr ⟨by decide +kernel, not_or.mpr
    ⟨not_or.mpr ⟨by decide +kernel,
      MemoryWindow.dynamicSetupBank_not_readsWidth (r := 416) sourceBank powerBank Reg.base 6166⟩,
    not_or.mpr ⟨by simpa only [solve, Code.readsWidth_rename, MemoryWindow.readsWidth_compile]
      using StreamingFixedPrime.program_not_readsWidth, by decide +kernel⟩⟩⟩

/-- One fixed standard program with 640 registers, at most 400000 slots including halt,
and no reads of the physical width. -/
theorem program_fixed : (program.program Reg.found).length ≤ 400000 ∧
    ¬(program.program Reg.found).ReadsWidth := by
  refine ⟨?_, Code.not_readsWidth_program program_not_readsWidth _⟩
  have hsource := StreamingFixedPrime.program_fixed.1
  have hcompile := MemoryWindow.size_compile StreamingFixedPrime.program
  simp only [Code.length_program, program, Program.Code.size, adapt_size, setup_size, solve,
    Code.size_rename, show receive.size = 5 by decide +kernel] at hsource ⊢
  omega

/-- The memory after the five actual scalar-header stores. -/
@[expose] def headerMemory (mem : ℕ → ℕ) (base n D g p : ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update mem
    base (n * n * 3 + 4)) (base + 1) D) (base + 2) g) (base + 3) n) (base + 4) p

/-- Source field registers of `header`. -/
private abbrev headerFields : Fin 5 → Fin 640 :=
  ![Reg.length, Reg.dimension, Reg.groups, Reg.n, Reg.prime]

private theorem header_preserves {j : Fin 640} (hj : j.val < 609) : header.Preserves j := by
  revert hj j
  decide +kernel

/-- The unchanged original scalar registers supply every header store and length computation. -/
theorem exec_header {W : ℕ} (x : Data 640)
    (hfit : Fits W (x.regs Reg.base + 4 * (x.regs Reg.n * x.regs Reg.n) + 1024)) :
    ∃ y, ExecWithin W header x y 17 ∧
      y.regs Reg.area = x.regs Reg.n * x.regs Reg.n ∧ y.regs Reg.constant = 5 ∧
      y.mem = headerMemory x.mem (x.regs Reg.base) (x.regs Reg.n)
        (x.regs Reg.dimension) (x.regs Reg.groups) (x.regs Reg.prime) ∧
      ∀ j : Fin 640, j.val < 609 → y.regs j = x.regs j := by
  have hcode : header = ram[
      Reg.one ← #1; Reg.area ← Reg.n * Reg.n; Reg.constant ← #3;
      Reg.length ← Reg.area * Reg.constant;
      Reg.constant ← #4; Reg.length ← Reg.length + Reg.constant;
      ⟪appendCode (storeRecord Reg.base Reg.address Reg.one headerFields)
        (ram[ Reg.constant ← #5 ])⟫ ] := rfl
  refine WP.exists_execWithin_preserves (fun j hj => header_preserves hj) ?_
  rw [hcode]
  wram_exec (disch := first | fits | omega)
  refine WP.of_append_exec
    (storeRecord_exec Reg.base Reg.address Reg.one headerFields _
      (by decide) (by decide) (by wram_simp) (by wram_simp; fits)) ?_
  rintro u ⟨humem, _, _, huregs⟩
  wram_simp at humem
  have humem' : u.mem = writeWords x.mem (x.regs Reg.base)
      ![x.regs Reg.n * x.regs Reg.n * 3 + 4, x.regs Reg.dimension,
        x.regs Reg.groups, x.regs Reg.n, x.regs Reg.prime] := by
    rw [humem]
    congr 1
    funext i
    match i with
    | 0 | 1 => wram_simp
    | 2 | 3 | 4 => wram_simp; rfl
  have uarea : u.regs Reg.area = x.regs Reg.n * x.regs Reg.n :=
    (huregs Reg.area (by decide)).trans (by wram_simp)
  wram_exec
  intro hregs
  wram_simp [uarea]
  exact ⟨humem', hregs⟩

private theorem copyBank_injective : Function.Injective copyBank := by
  intro i j h
  have hv := congrArg Fin.val h
  exact Fin.ext (by simpa only [copyBank] using Nat.add_left_cancel hv)

private theorem copyBank_ne_of_not_mem {j : Fin 640} (hj : j.val < 620 ∨ 628 ≤ j.val)
    (i : Fin 8) : copyBank i ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  have hi := i.isLt
  change 620 + i.val = j.val at hv
  rcases hj with h | h <;> omega

/-- Deliver the original AB arguments and zero accumulator after the real header. -/
theorem exec_firstCopy {W : ℕ} (x : Data 640) (hc : x.regs Reg.constant = 5)
    (hfit : Fits W (x.regs Reg.base + 5)) :
    ∃ y, ExecWithin W firstCopy x y 4 ∧ y.mem = x.mem ∧
      y.regs (copyBank 0) = x.regs Reg.ab ∧
      y.regs (copyBank 1) = x.regs Reg.base + 5 ∧
      y.regs (copyBank 2) = x.regs Reg.area ∧ y.regs (copyBank 7) = 0 ∧
      ∀ j : Fin 640, j.val < 620 → y.regs j = x.regs j := by
  wram_exec [firstCopy, hc]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun j hj => by have hn := copyBank_ne_of_not_mem (Or.inl hj); wram_simp [hn]⟩

/-- Deliver a subsequent matrix pointer and advance only the destination span. -/
theorem exec_nextCopy {W : ℕ} (src : Fin 640) (x : Data 640)
    (hfit : Fits W (x.regs (copyBank 1) + x.regs (copyBank 2))) :
    ∃ y, ExecWithin W (nextCopy src) x y 2 ∧ y.mem = x.mem ∧
      y.regs (copyBank 0) = x.regs src ∧
      y.regs (copyBank 1) = x.regs (copyBank 1) + x.regs (copyBank 2) ∧
      y.regs (copyBank 2) = x.regs (copyBank 2) ∧
      y.regs (copyBank 7) = x.regs (copyBank 7) ∧
      ∀ j : Fin 640, j.val < 620 → y.regs j = x.regs j := by
  wram_exec [nextCopy]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun j hj => by have hn := copyBank_ne_of_not_mem (Or.inl hj); wram_simp [hn]⟩

/-- Actual copied words and running sum, with all caller registers outside the eight scratch
registers unchanged. This stage theorem is an implementation interface. -/
theorem exec_copy {W : ℕ} (x : Data 640) (h1 : Fits W 1)
    (hs : Fits W (x.regs (copyBank ArrayCopySum.Reg.src) +
      x.regs (copyBank ArrayCopySum.Reg.len)))
    (hd : Fits W (x.regs (copyBank ArrayCopySum.Reg.dst) +
      x.regs (copyBank ArrayCopySum.Reg.len)))
    (ht : Fits W (x.regs (copyBank ArrayCopySum.Reg.total) +
      ArrayCopySum.wordSum x.mem (x.regs (copyBank ArrayCopySum.Reg.src))
        (x.regs (copyBank ArrayCopySum.Reg.len))))
    (hsep : x.regs (copyBank ArrayCopySum.Reg.src) +
      x.regs (copyBank ArrayCopySum.Reg.len) ≤ x.regs (copyBank ArrayCopySum.Reg.dst)) :
    ∃ y, ExecWithin W (ArrayCopySum.program.rename copyBank) x y
        (8 * x.regs (copyBank ArrayCopySum.Reg.len) + 4) ∧
      ArrayCopySum.Post copyBank x y ∧
      ∀ j : Fin 640, j.val < 620 ∨ 628 ≤ j.val → y.regs j = x.regs j := by
  obtain ⟨y, hy, post, hframe⟩ :=
    ExecWithin.rename_post copyBank_injective (ArrayCopySum.exec (x.comap copyBank)
      h1 hs hd ht hsep)
  exact ⟨y, hy, post.of_comap, fun j hj => hframe j (copyBank_ne_of_not_mem hj)⟩

/-- Sum accumulated by the three native matrix copies, in original row-major order. -/
@[expose] def rawTotal (n : ℕ) (values : List ℤ) : ℕ :=
  ∑ q ∈ Finset.range (3 * (n * n)), Signed.encode (values.getD q 0)

/-- No additional scan of the matrices is needed: the three copy accumulators concatenate. -/
theorem rawTotal_split (n : ℕ) (values : List ℤ) :
    rawTotal n values =
      (∑ q ∈ Finset.range (n * n), Signed.encode (values.getD q 0)) +
      (∑ q ∈ Finset.range (n * n), Signed.encode (values.getD (n * n + q) 0)) +
      (∑ q ∈ Finset.range (n * n), Signed.encode (values.getD (2 * (n * n) + q) 0)) := by
  unfold rawTotal
  rw [show 3 * (n * n) = (n * n + n * n) + n * n by omega,
    Finset.sum_range_add, Finset.sum_range_add]
  simp only [two_mul]

/-- Every original integer fits the magnitude supplied by the actual word accumulator. -/
theorem natAbs_le_rawTotal {n : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (z : ℤ) (hz : z ∈ values) :
    z.natAbs ≤ rawTotal n values := by
  obtain ⟨q, hq, he⟩ := List.mem_iff_getElem.mp hz
  have henc : z.natAbs ≤ Signed.encode z := by
    unfold Signed.encode
    omega
  refine henc.trans ?_
  simpa only [rawTotal, List.getD_eq_getElem _ _ hq, he] using Finset.single_le_sum
    (f := fun q : ℕ => Signed.encode (values.getD q 0)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega : q < 3 * (n * n)))

/-- Original polynomial weight bounds also bound the computed runtime word sum. -/
theorem rawTotal_le {n A : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ A) :
    rawTotal n values ≤ 3 * (n * n) * (2 * A + 1) := by
  calc
    _ ≤ ∑ _q ∈ Finset.range (3 * (n * n)), (2 * A + 1) :=
      Finset.sum_le_sum fun q hq => by
        have hb := hv (values.getD q 0) (List.getD_mem 0 (by have := Finset.mem_range.mp hq; omega))
        unfold Signed.encode
        split_ifs <;> omega
    _ = _ := by simp

/-- Scalar stores do not change the caller prefix. -/
theorem headerMemory_below (mem : ℕ → ℕ) (b n D g p q : ℕ) (hq : q < b) :
    headerMemory mem b n D g p q = mem q := by
  update_simp [headerMemory]

/-- The scalar header writes exactly five cells. -/
theorem headerMemory_outside (mem : ℕ → ℕ) (b n D g p q : ℕ)
    (hq : q < b ∨ b + 5 ≤ q) : headerMemory mem b n D g p q = mem q := by
  update_simp [headerMemory]

/-- Memory after the actual five header stores and three square copies. -/
@[expose] def copyMemory (mem : ℕ → ℕ) (b n D g p ab bc ac : ℕ) : ℕ → ℕ :=
  ArrayCopy.copyPrefix (ArrayCopy.copyPrefix (ArrayCopy.copyPrefix
    (headerMemory mem b n D g p) ab (b + 5) (n * n))
      bc (b + 5 + n * n) (n * n)) ac (b + 5 + n * n + n * n) (n * n)

/-- The actual copied spans never change the original caller prefix. -/
theorem copyMemory_below (mem : ℕ → ℕ) (b n D g p ab bc ac q : ℕ) (hq : q < b) :
    copyMemory mem b n D g p ab bc ac q = mem q := by
  unfold copyMemory
  rw [ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_outside (by omega),
    ArrayCopy.copyPrefix_outside (by omega), headerMemory_below _ _ _ _ _ _ _ hq]

/-- Input adaptation touches only its five header words and three original squares. -/
theorem copyMemory_outside (mem : ℕ → ℕ) (b n D g p ab bc ac q : ℕ)
    (hq : q < b ∨ b + 5 + 3 * (n * n) ≤ q) :
    copyMemory mem b n D g p ab bc ac q = mem q := by
  unfold copyMemory
  rw [ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_outside (by omega),
    ArrayCopy.copyPrefix_outside (by omega), headerMemory_outside _ _ _ _ _ _ _ (by omega)]

/-- The three real copies preserve canonical signed encoding and original matrix order.
Their source arrays may alias one another; every source span precedes caller workspace. -/
theorem copyMemory_payload {n b D g p ab bc ac : ℕ} (mem : ℕ → ℕ) (values : List ℤ)
    (hab : ab + n * n ≤ b) (hbc : bc + n * n ≤ b) (hac : ac + n * n ≤ b)
    (vab : ∀ q < n * n, mem (ab + q) = Signed.encode (values.getD q 0))
    (vbc : ∀ q < n * n, mem (bc + q) = Signed.encode (values.getD (n * n + q) 0))
    (vac : ∀ q < n * n, mem (ac + q) = Signed.encode (values.getD (2 * (n * n) + q) 0))
    (q : ℕ) (hq : q < 3 * (n * n)) :
    copyMemory mem b n D g p ab bc ac (b + 5 + q) = Signed.encode (values.getD q 0) := by
  unfold copyMemory
  by_cases hfirst : q < n * n
  · rw [ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_outside (by omega),
      ArrayCopy.copyPrefix_read hfirst, headerMemory_below _ _ _ _ _ _ _ (by omega)]
    exact vab q hfirst
  · by_cases hsecond : q < 2 * (n * n)
    · rw [ArrayCopy.copyPrefix_outside (by omega),
        show b + 5 + q = b + 5 + n * n + (q - n * n) by omega,
        ArrayCopy.copyPrefix_read (by omega : q - n * n < n * n),
        ArrayCopy.copyPrefix_outside (by omega), headerMemory_below _ _ _ _ _ _ _ (by omega)]
      simpa only [show n * n + (q - n * n) = q by omega] using vbc (q - n * n) (by omega)
    · rw [show b + 5 + q = b + 5 + n * n + n * n + (q - 2 * (n * n)) by omega,
        ArrayCopy.copyPrefix_read (by omega : q - 2 * (n * n) < n * n),
        ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_outside (by omega),
        headerMemory_below _ _ _ _ _ _ _ (by omega)]
      simpa only [show 2 * (n * n) + (q - 2 * (n * n)) = q by omega] using
        vac (q - 2 * (n * n)) (by omega)

/-- The copied words form exactly the existing initialized input block. This is readback of
actual stores and copies, not an input layout supplied to the algorithm. -/
theorem copyMemory_input {n b D g p ab bc ac : ℕ} (mem : ℕ → ℕ) (values : List ℤ)
    (hlen : values.length = 3 * (n * n))
    (hab : ab + n * n ≤ b) (hbc : bc + n * n ≤ b) (hac : ac + n * n ≤ b)
    (vab : ∀ q < n * n, mem (ab + q) = Signed.encode (values.getD q 0))
    (vbc : ∀ q < n * n, mem (bc + q) = Signed.encode (values.getD (n * n + q) 0))
    (vac : ∀ q < n * n, mem (ac + q) = Signed.encode (values.getD (2 * (n * n) + q) 0))
    (q : ℕ) (hq : q < 5 + 3 * (n * n)) :
    copyMemory mem b n D g p ab bc ac (b + q) =
      (Data.init (PreparationInput.input n D g p values) : Data 64).mem q := by
  by_cases hh : q < 5
  · unfold copyMemory
    rw [ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_outside (by omega),
      ArrayCopy.copyPrefix_outside (by omega)]
    interval_cases q <;> simp [headerMemory, Data.init, PreparationInput.input, hlen,
      Nat.mul_comm, Nat.add_comm, ← Nat.add_assoc]
  · rw [show b + q = b + 5 + (q - 5) by omega,
      copyMemory_payload mem values hab hbc hac vab vbc vac (q - 5) (by omega)]
    simpa only [show 5 + (q - 5) = q by omega] using
      (PreparationInput.input_word n D g p values (q - 5)).symm

end Cslib.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime
