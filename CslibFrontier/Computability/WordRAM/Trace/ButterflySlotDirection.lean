/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBatcher
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyStationary
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Native routing direction for a physical butterfly slot

The local verifier can choose a port from the scalar bit address alone.
Row cells and carry slots occupy consecutive blocks in a common ordering.

## Main results

* `ordinalEquiv_val`: `ordinalEquiv` numbers the slots by their physical bit addresses.
* `ordinal_bijective` numbers the row bits and carry bits without gaps.
* `checks_iff` reduces the two-port routing test to local bit comparisons.
* `exec` computes the selected side within fifteen ticks.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SlotDirection

open Layers Neighbors

/-- Number of ordinary row words before the carry slots. -/
def cells (h low : ℕ) := ((h + low) * (h + low) + 1) * 2 ^ low

/-- Physical bit address with bit number varying fastest within every word. -/
def ordinal {h low width : ℕ} : Neighbors.Slot h low width ((h + low) * (h + low)) → ℕ
  | .inl (t, o, b) => (t.val * 2 ^ low + o.val) * width + b.val
  | .inr (j, b) => (cells h low + j.val) * width + b.val

/-- Arithmetic selection of the outgoing side for this bit address at cursor k. -/
def direction (d low size width ordinary k i : ℕ) : Bool :=
  let q := i / width
  if q < ordinary then
    let t := q / size
    decide (t / d < d ∧ t / d = t % d + (k + low))
  else decide (k ≤ q - ordinary)

/-- The physical bit addresses as a numbering of the slots: row cells first, then the carry
slots. -/
def ordinalEquiv (h low width : ℕ) :
    Neighbors.Slot h low width ((h + low) * (h + low)) ≃ Fin ((cells h low + h) * width) :=
  (Equiv.sumCongr
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv) :
      Cell ((h + low) * (h + low)) low width ≃ Fin (cells h low * width))
    (@finProdFinEquiv h width)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_mul (cells h low) h width).symm))

/-- The numbering of a slot is its physical bit address. -/
theorem ordinalEquiv_val {h low width : ℕ}
    (s : Neighbors.Slot h low width ((h + low) * (h + low))) :
    (ordinalEquiv h low width s).val = ordinal s := by
  rcases s with ⟨t, o, b⟩ | ⟨j, b⟩
  · change b.val + width * (o.val + 2 ^ low * t.val) =
      (t.val * 2 ^ low + o.val) * width + b.val
    ac_rfl
  · change cells h low * width + (b.val + width * j.val) =
      (cells h low + j.val) * width + b.val
    rw [Nat.add_mul]
    ac_rfl

/-- The scalar scan visits every physical bit slot exactly once, including the carry copies. -/
theorem ordinal_bijective (h low width : ℕ) :
    let N := (cells h low + h) * width
    ∃ f : Neighbors.Slot h low width ((h + low) * (h + low)) → Fin N,
      (∀ s, (f s).val = ordinal s) ∧ Function.Bijective f :=
  ⟨ordinalEquiv h low width, ordinalEquiv_val, (ordinalEquiv h low width).bijective⟩

private theorem coordinates_lane {h low : ℕ} (x : Fin (2 ^ (h + low))) :
    ((Batcher.coordinates h low x).1).val = x.val / 2 ^ low := rfl

/-- The scalar routing decision is the mask bit of the actual extended Batcher schedule. -/
theorem direction_eq {h low side width : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (k : Fin h)
    (s : Neighbors.Slot h low (side + width) ((h + low) * (h + low))) :
    direction (h + low) low (2 ^ low) (side + width) (cells h low) k.val (ordinal s) =
      ((mask (Stationary.schedule side (Batcher.schedule key h low)) s).val).testBit k.val := by
  rcases s with ⟨t, o, b⟩ | ⟨j, b⟩
  · have hb := b.isLt
    have ho := o.isLt
    have hq : t.val * 2 ^ low + o.val < cells h low := by
      simpa only [cells, Nat.mul_comm (2 ^ low)] using Nat.mul_add_lt_mul_of_lt_of_lt t.isLt o.isLt
    simp only [direction, ordinal, Nat.mul_add_div_of_lt _ hb, hq, ↓reduceIte,
      Nat.mul_add_div_of_lt _ ho, mask,
      Stationary.schedule, Batcher.schedule, coordinates_lane, Nat.testBit_div_two_pow,
      Batcher.displacement]
    split_ifs with ha
    · rw [Nat.testBit_two_pow]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    · simp
      omega
  · have hb := b.isLt
    simp [direction, ordinal, Nat.mul_add_div_of_lt _ hb, mask, rowMask]

/-- Every ordinary word of the final layer resides in the stay buffer. -/
theorem terminal_side {h low side width : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (c : Fin h) (o : Offset low) (b : Fin (side + width)) :
    ((Neighbors.mask (Stationary.schedule side (Batcher.schedule key h low))
      (.inl (Fin.last ((h + low) * (h + low)), o, b))).val).testBit c.val =
        false := by
  have hd : 0 < h + low := by have := c.isLt; omega
  have hz : Batcher.displacement (h + low) ((h + low) * (h + low)) = 0 := by
    apply Fin.ext
    simp only [Batcher.displacement, Nat.mul_div_left _ hd, lt_self_iff_false, and_false,
      ↓reduceDIte, Fin.val_zero]
  simp only [Neighbors.mask, Stationary.schedule, Batcher.schedule, Fin.val_last, hz,
    coordinates_lane, Fin.val_zero, Nat.zero_div, Nat.zero_testBit]

/-- Padding and relay checks using only the local bits at one physical slot. -/
def acceptsBit (launch current previous : Bool) (out inc : Bool → Bool) : Bool :=
  !out (!current) && (launch || (out current == inc previous))

/-- The routing predicate of the physical network with every slot occupied is the
conjunction of the scalar tests at its bit addresses, including a one-cursor cycle. -/
theorem checks_iff {h low side width : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (v : Position h)
    (out inc : Bool → Neighbors.Slot h low (side + width) ((h + low) * (h + low)) → Bool) :
    let p := Stationary.schedule side (Batcher.schedule key h low)
    let select := fun k s =>
      direction (h + low) low (2 ^ low) (side + width) (cells h low) k (ordinal s)
    Butterfly.checks (mask p) (fun _ _ => true) v out inc ↔ ∀ s,
      acceptsBit (decide (v.1.val = 0)) (select v.1.val s)
        (select ((finRotate _).symm v.1).val s) (fun b => out b s) (fun b => inc b s) := by
  intro p select
  have eqn (k : Fin h) (s : Neighbors.Slot h low (side + width) ((h + low) * (h + low))) :
      select k.val s = ((mask p s).val).testBit k.val := direction_eq key k s
  let c := fun s => ((mask p s).val).testBit v.1.val
  have off : (∀ s b, b ≠ c s → out b s = false) ↔ ∀ s, out (!(c s)) s = false :=
    ⟨fun H s => H s _ (by cases c s <;> decide), fun H s b hb => Bool.eq_not.mpr hb ▸ H s⟩
  simp only [Butterfly.checks, eqn, acceptsBit]
  change ((∀ s b, b ≠ c s → out b s = false) ∧ _) ↔ _
  rw [off]
  by_cases first : v.1.val = 0
  · simp [first, c]
  · simp [first, c, funext_iff, forall_and, Butterfly.selected]

-- At the sole cursor the carry is sent on the flip port. Launch ignores the incoming
-- zero there, but setting the unused outgoing bit still fails the padding check.
example :
    let carry : Neighbors.Slot 1 0 1 ((1 + 0) * (1 + 0)) := .inr (0, 0)
    let flip := direction 1 0 1 1 (cells 1 0) 0 (ordinal carry)
    flip = true ∧ acceptsBit true flip flip id (fun _ => false) = true ∧
      acceptsBit true flip flip (fun _ => true) (fun _ => false) = false := by
  exact ⟨rfl, rfl, rfl⟩

/-- Registers 0–6 hold the bit address, bit width, bucket size, row depth,
ordinary word count, cursor and low part width respectively. Register 11 returns the side. -/
def code : Code .exact 12 :=
  .seq (.op (.exactBin .div 7 0 1)) <|
  .branch (.lt 7 4)
    (.seq (.op (.exactBin .div 8 7 2)) <|
     .seq (.op (.exactBin .div 9 8 3)) <|
     .branch (.lt 9 3)
       (.seq (.op (.exactBin .mod 10 8 3)) <|
        .seq (.op (.exactBin .add 11 5 6)) <|
        .seq (.op (.exactBin .add 10 10 11))
          (.branch (.eq 9 10) (.op (.const 11 1)) (.op (.const 11 0))))
       (.op (.const 11 0)))
    (.seq (.op (.exactBin .sub 8 7 4))
      (.branch (.lt 8 5) (.op (.const 11 0)) (.op (.const 11 1))))

/-- A constant number of native instructions computes the port bit without a routing table. -/
theorem exec {w i width size d ordinary k low : ℕ} (x : Data 12)
    (h0 : x.regs 0 = i) (h1 : x.regs 1 = width) (h2 : x.regs 2 = size)
    (h3 : x.regs 3 = d) (h4 : x.regs 4 = ordinary) (h5 : x.regs 5 = k)
    (h6 : x.regs 6 = low) (hw : 0 < width) (hs : 0 < size) (hd : 0 < d)
    (fq : Fits w (i / width)) (hoff : Fits w (d + (k + low))) :
    ∃ y, ExecWithin w code x y 15 ∧ y.mem = x.mem ∧
      y.regs 11 = (direction d low size width ordinary k i).toNat := by
  have ft := fq.of_le (Nat.div_le_self (i / width) size)
  have fa := ft.of_le (Nat.div_le_self (i / width / size) d)
  have fb := ft.of_le (Nat.mod_le (i / width / size) d)
  have fc := hoff.of_le (Nat.le_add_left (k + low) d)
  have fl := hoff.of_le (Nat.add_le_add_right (Nat.mod_lt (i / width / size) hd).le (k + low))
  have fsub := fq.of_le (Nat.sub_le (i / width) ordinary)
  have fone : Fits w 1 := hoff.of_le (by omega)
  wram_exec [code, h0, h1, h2, h3, h4, h5, h6, hw, hs, hd, fq, ft, fa, fb,
    fc, fl, fsub, fone, fits_zero w] <;>
    wram_simp <;> simp_all only [direction, ← Nat.not_lt, ↓reduceIte, true_and, false_and,
      not_true_eq_false, not_false_eq_true, decide_true, decide_false, Bool.toNat_false,
      Bool.toNat_true]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SlotDirection
