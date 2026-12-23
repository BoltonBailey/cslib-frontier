/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClock
public import CslibFrontier.Computability.WordRAM.PackedFieldScan
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Selecting a physical chronological register operand

An operand number from the fetched instruction selects its predecessor register
directly in the occupied terminal port, carry field, or fixed starting memory.
For a width `b` chosen by the caller, the native reader returns the selected
value modulo `2 ^ b`. An out-of-range selector returns zero without reading memory.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Operand

open Clock

private abbrev bank : Fin 8 → Fin 18 := Fin.natAdd 10
private abbrev previous : Fin 18 := 0

/-- The operand index retained by the reader. -/
abbrev selector : Fin 18 := 1
private abbrev count : Fin 18 := 2
private abbrev width : Fin 18 := 3
private abbrev span : Fin 18 := 4
private abbrev two : Fin 18 := 5
private abbrev ptr : Fin 18 := 6

/-- The selected and truncated operand value. -/
abbrev value : Fin 18 := 7

private abbrev scanEnd : Fin 18 := bank 0
private abbrev scanLength : Fin 18 := bank 1

private def args : Code .exact 18 :=
  ram_exact[ptr ← selector + two; ptr ← ptr * width; ptr ← previous + ptr;
    scanEnd ← ptr + width; scanLength ← width;
    ⟪.op (.const (bank 2) 0)⟫; ⟪.op (.const (bank 3) 1)⟫; ⟪.op (.const (bank 4) 2)⟫;
    ⟪.op (.const (bank 5) 0)⟫; ⟪.op (.const (bank 6) 0)⟫; ⟪.op (.const (bank 7) 1)⟫]

private def loadOperand : Code .exact 18 :=
  .seq args <| .seq (PackedFieldScan.code.rename bank)
    (.op (.exactBin .mod value (bank PackedFieldScan.value) span))

/-- Fetch a selected predecessor register using a single bounded physical field read. -/
def code : Code .exact 18 :=
  .branch (.lt selector count) loadOperand (.op (.const value 0))

/-- The fetched index remains available after the read. -/
theorem preserves_selector : code.Preserves selector :=
  ⟨⟨by decide, Code.preserves_rename_of_forall_ne _ bank selector (by decide), by decide⟩,
    by decide⟩

/-- The current predecessor pointer, fetched index, and immutable format registers. -/
@[expose] def initial (base i r k w : ℕ) (mem : ℕ → ℕ) : Data 18 :=
  (⟨![base, 0, r, k, 2 ^ w, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩ : Data 18).set 1 i

/-- Only these six arguments are read from the calling bank. -/
@[expose] def Ready (base i r k w : ℕ) (x : Data 18) : Prop :=
  ∀ j : Fin 18, j.val < 6 → x.regs j = (initial base i r k w x.mem).regs j

private theorem fits_block {m base r k : ℕ} (room : Fits m (base + (r + 2) * k))
    (i : ℕ) (hi : i < r + 2) : Fits m (base + i * k + k) :=
  room.of_le (by
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right k hi) _)

private theorem args_exec {m base i r k w : ℕ} (x : Data 18)
    (H : Ready base i r k w x) (indices : Fits m (i + 2))
    (last : Fits m (base + (i + 2) * k + k)) :
    let ptr := base + (i + 2) * k
    ∃ y, ExecWithin m args x y 11 ∧ y.mem = x.mem ∧
      y.comap bank = PackedFieldScan.initial ptr k x.mem := by
  intro physical
  unfold Ready at H
  wram_exec [args, H, initial, Matrix.cons_val, previous, selector, width, two, indices, last]
  refine ⟨rfl, Data.ext (funext fun j => ?_) rfl⟩
  fin_cases j <;> wram_simp [Data.comap_regs, PackedFieldScan.initial, physical] <;> rfl

/-- The physical word selection resolves every index, including out-of-range register numbers.
Only a zero-width read needs an independent bound on the register index.
At positive width the final address already bounds the index. -/
theorem exec_from {m base i r k w : ℕ} (x : Data 18) (H : Ready base i r k w x)
    (bounds : i < r → (k = 0 → Fits m (i + 2)) ∧
      Fits m (base + (i + 2) * k + k) ∧ k ≤ m) :
    ∃ y, ExecWithin m code x y (11 * k + 17) ∧ y.mem = x.mem ∧
      y.regs value = if i < r then
        (BitString.equivFin k (PackedFieldScan.bits x.mem (base + (i + 2) * k) k)).val % 2 ^ w
      else 0 := by
  have ri : x.regs selector = i := H selector (by decide)
  have rr : x.regs count = r := H count (by decide)
  apply WP.exists_execWithin
  unfold code
  by_cases hi : i < r
  · obtain ⟨empty, last, wide⟩ := bounds hi
    have indices : Fits m (i + 2) := by
      by_cases hk : k = 0
      · exact empty hk
      · apply last.of_le
        have := Nat.le_mul_of_pos_right (i + 2) (Nat.pos_of_ne_zero hk)
        omega
    wram_exec [ri, rr, hi]
    unfold loadOperand
    wram_call (args_exec x H indices last) with a ⟨ham, har⟩
    wram_call (har.symm ▸ PackedFieldScan.exec (base + (i + 2) * k) k x.mem
        last wide)
      renamed (Fin.natAdd_injective _ _) with b ⟨⟨hzm, hWord, _, _⟩, _⟩
    have hmod : Fits m ((BitString.equivFin k
        (PackedFieldScan.bits x.mem (base + (i + 2) * k) k)).val % 2 ^ w) :=
      (Nat.mod_le _ _).trans_lt ((BitString.equivFin k _).isLt.trans_le
        (Nat.pow_le_pow_right (by decide) wide))
    wram_exec * [show b.regs (bank PackedFieldScan.value) = _ from hWord,
      show x.regs span = 2 ^ w from H span (by decide),
      Nat.two_pow_pos w, hmod]
    exact ⟨hzm, by wram_simp [hi]⟩
  · wram_exec [ri, rr, hi]
    exact ⟨rfl, by wram_simp [hi]⟩

private theorem read_eq {base i r k w cap : ℕ} (before : BitString (tickWidth r k w)) (mem : ℕ → ℕ)
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ cap⟩
    (if i < r then
      (BitString.equivFin k (PackedFieldScan.bits mem (base + (i + 2) * k) k)).val % 2 ^ cap
    else 0) = PublicControl.register s i := by
  intro row s
  rw [PublicControl.register]
  by_cases hi : i < r
  · let j : Fin r := ⟨i, hi⟩
    simp only [hi, ↓reduceDIte, ↓reduceIte]
    change (BitString.equivFin k (PackedFieldScan.bits mem (base + (i + 2) * k) k)).val % 2 ^ cap =
      (rowPart before (.reg j)).val % 2 ^ cap
    apply congrArg (fun bits => (BitString.equivFin k bits).val % 2 ^ cap)
    change _ = BitString.block
      (before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) j.succ.succ
    funext z
    simpa only [PackedFieldScan.bits, BitString.block_apply, finProdFinEquiv_apply_val,
      Nat.mul_comm k _, Nat.add_comm z.val, Nat.add_assoc, Fin.val_succ, j] using
      congrFun image (finProdFinEquiv (j.succ.succ, z))
  · simp only [hi, ↓reduceDIte, ↓reduceIte]

/-- Read a predecessor field with an independently chosen value cap. The packed row
layout continues to use the original public slot width. An out-of-range selector reads
no word and needs no address or width bound. -/
theorem exec_row_with_cap {m base i r k w cap : ℕ} (before : BitString (tickWidth r k w))
    (x : Data 18) (ready : Ready base i r k cap x)
    (index : k = 0 → i < r → Fits m (i + 2))
    (bounds : i < r → Fits m (base + (r + 2) * k) ∧ k ≤ m)
    (image : PackedFieldScan.bits x.mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ cap⟩
    ∃ y, ExecWithin m code x y (11 * k + 17) ∧ y.mem = x.mem ∧
      y.regs value = PublicControl.register s i := by
  intro row s
  obtain ⟨y, hy, hm, hv⟩ := exec_from x ready
    (fun hi => ⟨fun hk => index hk hi, fits_block (bounds hi).1 (i + 2) (by omega),
      (bounds hi).2⟩)
  exact ⟨y, hy, hm, hv.trans (read_eq (cap := cap) before x.mem image)⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Operand
