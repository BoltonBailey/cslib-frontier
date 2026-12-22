/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflySlotDirection
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Computing the physical address of a Batcher word

A comparator needs the addresses of its own input, the partner and the output.
The same scalar computation serves all three, including the final layer.

## Main results

* `wordBase_read` recovers the selected bit at each offset into a physical word.
* `word_eq` identifies the scalar address with the scheduled word base.
* `exec_from` computes this address with twelve registers in at most fourteen ticks.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly

open Layers

namespace BucketCompare

/-- First address of an ordinary word in its selected physical port. -/
@[expose] def wordBase {h low width : ℕ}
    (p : Schedule h low width ((h + low) * (h + low))) (cursor : Fin h)
    (base : Bool → ℕ) (layer : Fin ((h + low) * (h + low) + 1)) (o : Offset low) : ℕ :=
  base ((p.mask layer).val.testBit cursor.val) + (layer.val * 2 ^ low + o.val) * width

/-- Every bit of the selected ordinary row is at its contiguous physical address. -/
theorem wordBase_read {h low width : ℕ}
    (p : Schedule h low width ((h + low) * (h + low))) (c : Fin h)
    (base : Bool → ℕ) (layer : Fin ((h + low) * (h + low) + 1)) (o : Offset low)
    (mem : ℕ → ℕ) (port : Bool → Neighbors.Slot h low width
      ((h + low) * (h + low)) → Bool)
    (image : ∀ b s, mem (base b + SlotDirection.ordinal s) = (port b s).toNat)
    (b : Fin width) :
    mem (wordBase p c base layer o + b.val) =
      (Butterfly.selected (Neighbors.mask p) c port (.inl (layer, o, b))).toNat := by
  simpa only [wordBase, Butterfly.selected, Neighbors.mask, SlotDirection.ordinal, Nat.add_assoc]
    using image ((p.mask layer).val.testBit c.val) (.inl (layer, o, b))

end BucketCompare

namespace ComparatorArguments.Address

/-- The outgoing side for any ordinary row depends only on its layer. -/
@[expose] def side (d low cursor layer : ℕ) : Bool :=
  decide (layer / d < d ∧ layer / d = layer % d + (cursor + low))

/-- Scalar address of an ordinary layer word in the two selected buffers. -/
@[expose] def word (d low cursor layer off width : ℕ) (base : Bool → ℕ) : ℕ :=
  base (side d low cursor layer) + (layer * 2 ^ low + off) * width

/-- The scalar side agrees with the physical Batcher mask, including the last layer. -/
theorem side_eq {h low width : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (k : Fin h) (t : Fin ((h + low) * (h + low) + 1)) :
    side (h + low) low k.val t.val =
      ((Batcher.schedule key h low).mask t).val.testBit k.val := by
  -- A stationary bit lets us query the slot theorem even when the key is empty.
  let b : Fin (1 + width) := ⟨0, by omega⟩
  have hq : t.val * 2 ^ low + 0 < SlotDirection.cells h low := by
    simpa only [SlotDirection.cells, Nat.mul_comm (2 ^ low)] using
      Nat.mul_add_lt_mul_of_lt_of_lt t.isLt (Nat.two_pow_pos low)
  simpa only [SlotDirection.direction, SlotDirection.ordinal, Nat.mul_add_div_of_lt _ b.isLt,
    hq, ↓reduceIte, Nat.mul_add_div_of_lt _ (Nat.two_pow_pos low), Neighbors.mask,
    Stationary.schedule, side] using
    SlotDirection.direction_eq (side := 1) key k (.inl (t, ⟨0, Nat.two_pow_pos low⟩, b))

/-- Scalar address arithmetic matches the actual occupied word address. -/
theorem word_eq {h low sideWidth width : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (k : Fin h) (base : Bool → ℕ)
    (t : Fin ((h + low) * (h + low) + 1)) (o : Offset low) :
    word (h + low) low k.val t.val o.val (sideWidth + width) base =
      BucketCompare.wordBase (Stationary.schedule sideWidth (Batcher.schedule key h low))
        k base t o := by
  simp only [word, BucketCompare.wordBase, Stationary.schedule, side_eq key k t]

private abbrev dreg : Fin 12 := 0
private abbrev size : Fin 12 := 1
private abbrev cursorShift : Fin 12 := 2
private abbrev atLayer : Fin 12 := 3
private abbrev atOffset : Fin 12 := 4
private abbrev wordWidth : Fin 12 := 5
private abbrev stay : Fin 12 := 6
private abbrev flip : Fin 12 := 7
private abbrev s : Fin 12 := 8
private abbrev j : Fin 12 := 9
private abbrev p : Fin 12 := 10
/-- The computed selected word base. -/
abbrev result : Fin 12 := 11

private def choose : Code .exact 12 :=
  .branch (.lt s dreg)
    (.seq (.op (.exactBin .add j j cursorShift)) (.branch (.eq s j)
      (.op (.copy result flip)) (.op (.copy result stay))))
    (.op (.copy result stay))

/-- One native address computation for an ordinary word. -/
def code : Code .exact 12 :=
  .seq (.op (.exactBin .div s atLayer dreg)) <|
  .seq (.op (.exactBin .mod j atLayer dreg)) <|
  .seq choose <| ram_exact[p ← atLayer * size; p ← p + atOffset;
    p ← p * wordWidth; result ← result + p]

/-- Only these geometry and runtime arguments are read by the address calculation. -/
@[expose] def initial (d low cursor layer off width : ℕ) (base : Bool → ℕ)
    (mem : ℕ → ℕ) : Data 12 :=
  ⟨![d, 2 ^ low, cursor + low, layer, off, width, base false, base true, 0, 0, 0, 0],
    mem⟩

/-- Dirty scratch is allowed for the address calculation. -/
@[expose] def Args (d low cursor layer off width : ℕ) (base : Bool → ℕ) (x : Data 12) : Prop :=
  ∀ j : Fin 12, j.val ≤ 7 → x.regs j = (initial d low cursor layer off width base x.mem).regs j

/-- Checked address selection from its scalar geometry. -/
theorem exec_from {m d low cursor layer off width : ℕ} (base : Bool → ℕ) (x : Data 12)
    (args : Args d low cursor layer off width base x) (hd : 0 < d) (hw : 0 < width)
    (hoff : Fits m (layer % d + (cursor + low)))
    (room : ∀ b, Fits m (base b + (layer * 2 ^ low + off) * width)) :
    ∃ y, ExecWithin m code x y 14 ∧ y.mem = x.mem ∧
      y.regs result = word d low cursor layer off width base := by
  unfold Args at args
  have fbody := (room false).of_le (Nat.le_add_left .. :
    (layer * 2 ^ low + off) * width ≤ base false + (layer * 2 ^ low + off) * width)
  have fsum' := fbody.of_le (Nat.le_mul_of_pos_right _ hw)
  have fprod : Fits m (layer * 2 ^ low) := fsum'.of_le (Nat.le_add_right ..)
  have hLayer := fprod.of_le (Nat.le_mul_of_pos_right layer (Nat.two_pow_pos low))
  have fs := hLayer.of_le (Nat.div_le_self layer d)
  have fj := hLayer.of_le (Nat.mod_le layer d)
  wram_exec [code, choose, args, initial, Matrix.cons_val, dreg, size, cursorShift,
    atLayer, atOffset, wordWidth, stay, flip, fs, fj, hoff, fprod, fsum', fbody, room true,
    room false] <;> wram_simp <;>
    simp_all only [word, side, true_and, false_and, decide_true, decide_false]

/-- Computing an address leaves the eight geometry and base registers intact. -/
theorem preserves_inputs : ∀ i : Fin 12, i.val ≤ 7 → code.Preserves i := by decide

end ComparatorArguments.Address

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
