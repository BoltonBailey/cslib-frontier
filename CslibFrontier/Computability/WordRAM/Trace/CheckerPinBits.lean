/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CheckerPins
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Cslib.Foundations.Data.Fin.Tuple
import Mathlib.Tactic.FinCases

/-!
# One fixed native program writes the live tag and truth-table pins

The selector writes the literal table mask in its own bank. The following loop
writes its digits low-first, just after the live tag. Both phases share memory and
leave every other address unchanged.

* `vertexInitial_set`: the caller can change the output address by setting one register.
* `vertexCode_exec`: the nine pin words of one trivalent checker take at most eighty ticks.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins.Emit

private abbrev ptr : Fin 7 := 0
private abbrev current : Fin 7 := 1
private abbrev remaining : Fin 7 := 2
private abbrev one : Fin 7 := 3
private abbrev two : Fin 7 := 4
private abbrev zero : Fin 7 := 5
private abbrev digit : Fin 7 := 6

private def bitBody : Code .exact 7 :=
  .seq (.op (.exactBin .mod digit current two)) <|
    .seq (.op (.store ptr digit)) <|
      .seq (.op (.exactBin .add ptr ptr one)) <|
        .seq (.op (.exactBin .div current current two))
          (.op (.exactBin .sub remaining remaining one))

/-- Emit the specified number of low-to-high binary digits as consecutive literal pin words. -/
private def bitCode : Code .exact 7 := .loop (.lt zero remaining) bitBody

/-- Initialize the cursor, binary input and requested digit count. -/
private def initial (base value count : ℕ) (m : ℕ → ℕ) : Data 7 :=
  ⟨![base, value, count, 1, 2, 0, 0], m⟩

private def step (x : Data 7) : Data 7 :=
  let bit := x.regs current % 2
  ((((x.set digit bit).write (x.regs ptr) bit).set ptr (x.regs ptr + 1)).set
    current (x.regs current / 2)).set remaining (x.regs remaining - 1)

private theorem bitBody_exec (w : ℕ) (x : Data 7) (h₁ : x.regs one = 1)
    (h₂ : x.regs two = 2) (ha : Fits w (x.regs ptr + 1)) (hv : Fits w (x.regs current))
    (hr : Fits w (x.regs remaining)) (hpos : 0 < x.regs remaining) :
    Exec w bitBody x (step x) 5 := by
  have hp : 0 < 2 := by decide
  have hdiv := hv.of_le (Nat.div_le_self _ 2)
  have hmod := hv.of_le (Nat.mod_le _ 2)
  have hsub := hr.of_le (Nat.sub_le (x.regs remaining) 1)
  refine WP.Exact.exec ?_
  wram_exec [bitBody, h₁, h₂, ha, hdiv, hmod, hp, hsub, hpos]
  rfl

/-- State just after emitting a prefix of the binary word. -/
private def afterBits : ℕ → Data 7 → Data 7
  | 0, x => x
  | k + 1, x => step (afterBits k x)

private theorem fields_after (base value count : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    (afterBits k (initial base value count m)).regs ptr = base + k ∧
    (afterBits k (initial base value count m)).regs current = value / 2 ^ k ∧
    (afterBits k (initial base value count m)).regs remaining = count - k ∧
    (afterBits k (initial base value count m)).regs one = 1 ∧
    (afterBits k (initial base value count m)).regs two = 2 ∧
    (afterBits k (initial base value count m)).regs zero = 0 := by
  induction k with
  | zero => simp [afterBits, initial, ptr, current, remaining, one, two, zero]
  | succ k ih =>
    obtain ⟨ha, hv, hr, h₁, h₂, hz⟩ := ih
    simp only [afterBits]
    wram_simp [step, ha, hv, hr, h₁, h₂, hz, Nat.div_div_eq_div_mul, pow_succ]
    omega

/-- The binary literal output loop costs seven native ticks per digit and two to stop. -/
private theorem bitCode_exec (w base value count : ℕ) (m : ℕ → ℕ)
    (ha : Fits w (base + count)) (hv : Fits w value) :
    Exec w bitCode (initial base value count m) (afterBits count (initial base value count m))
      (7 * count + 2) := by
  rw [Nat.mul_comm 7 count]
  refine Exec.loop (fun k => afterBits k (initial base value count m)) count 5 ?_ ?_ ?_
  · intro k hk
    have h := fields_after base value count m k
    simp [Cond.Holds, h, hk]
  · have h := fields_after base value count m count
    simp [Cond.Holds, h]
  · intro k hk
    obtain ⟨hp, hc, hr, h₁, h₂, _⟩ := fields_after base value count m k
    exact bitBody_exec w _ h₁ h₂ (by fits) (hc ▸ hv.of_le (Nat.div_le_self _ _)) (by fits)
      (by omega)

@[local grind =]
private theorem mem_after (base value count : ℕ) (m : ℕ → ℕ) (k a : ℕ) :
    (afterBits k (initial base value count m)).mem a =
      if base ≤ a ∧ a < base + k then (value.testBit (a - base)).toNat else m a := by
  induction k with
  | zero => simp [afterBits, initial]
  | succ k ih =>
    obtain ⟨hp, hc, _, _, _, _⟩ := fields_after base value count m k
    simp only [afterBits, step, Data.set_mem, Data.write_mem, hp, hc]
    by_cases hh : a = base + k
    · rw [hh, Function.update_self, ite_eq_left (by omega), Nat.add_sub_cancel_left,
        Nat.toNat_testBit]
    · rw [Function.update_of_ne hh, ih]
      grind

private abbrev maskBank : Fin 11 ↪ Fin 18 := Fin.castAddEmb 7
private abbrev bitBank : Fin 7 ↪ Fin 18 := Fin.natAddEmb 11

private def prepare : Code .exact 18 :=
  .seq (.op (.copy (bitBank current) (maskBank mask))) <|
    .seq (.op (.store (bitBank ptr) (bitBank one))) <|
      .op (.exactBin .add (bitBank ptr) (bitBank ptr) (bitBank one))

/-- Register holding the starting address of the nine-word record. -/
abbrev vertexCursor : Fin 18 := 11

/-- A fixed native program selects and writes the live tag and eight literal table pins. -/
def vertexCode : Code .exact 18 :=
  .seq (maskCode.rename maskBank) (.seq prepare (bitCode.rename bitBank))

/-- Pinned opcode and constants with a separate live-record output cursor. -/
def vertexInitial (k : Kind) (base : ℕ) (m : ℕ → ℕ) : Data 18 :=
  ⟨Fin.append (CheckerPins.initial k m).regs (initial base 0 8 m).regs, m⟩

/-- The initial cursor and truth table registers do not change the input memory. -/
@[simp]
theorem vertexInitial_mem (k : Kind) (base : ℕ) (m : ℕ → ℕ) :
    (vertexInitial k base m).mem = m := by rfl

/-- The caller can retarget the output by updating just the cursor register. -/
theorem vertexInitial_set (k : Kind) (base addr : ℕ) (m : ℕ → ℕ) :
    (vertexInitial k base m).set vertexCursor addr = vertexInitial k addr m := by
  ext i : 2
  · fin_cases i <;> rfl
  · rfl

private theorem vertexInitial_mask (k : Kind) (base : ℕ) (m : ℕ → ℕ) :
    (vertexInitial k base m).comap maskBank = CheckerPins.initial k m := by
  ext i : 2
  · simp [vertexInitial, maskBank, Fin.castAddEmb]
  · rfl

private theorem vertexInitial_bits (k : Kind) (base : ℕ) (m : ℕ → ℕ) :
    (vertexInitial k base m).comap bitBank = initial base 0 8 m := by
  ext i : 2
  · exact Fin.append_right _ _ i
  · rfl

private def setup (x : Data 18) (value base : ℕ) : Data 18 :=
  (((x.set (bitBank current) value).write base 1).set (bitBank ptr) (base + 1))

private theorem prepare_exec (w : ℕ) (x : Data 18) (value base : ℕ)
    (hvalue : x.regs (maskBank mask) = value)
    (hptr : x.regs (bitBank ptr) = base) (h₁ : x.regs (bitBank one) = 1)
    (hfit : Fits w (base + 1)) : Exec w prepare x (setup x value base) 3 := by
  refine WP.Exact.exec ?_
  wram_exec [prepare, hvalue, hptr, h₁, hfit]
  rfl

private theorem setup_comap (x : Data 18) (value base : ℕ)
    (h : (x.comap bitBank).regs = (initial base 0 8 x.mem).regs) :
    (setup x value base).comap bitBank =
      initial (base + 1) value 8 (Function.update x.mem base 1) := by
  have hwrite (z : Data 18) :
      (z.write base 1).comap bitBank = (z.comap bitBank).write base 1 := rfl
  rw [setup, Data.comap_set bitBank.injective, hwrite, Data.comap_set bitBank.injective]
  ext i : 2
  · simp only [Data.set_regs, Data.write_regs, h]
    fin_cases i <;> rfl
  · rfl

/-- The native literal pins of one trivalent vertex occupy nine consecutive words. The
first is the live tag and the following eight are the expected truth-table entries. -/
theorem vertexCode_exec (w : ℕ) (k : Kind) (base : ℕ) (m : ℕ → ℕ)
    (hmask : Fits w 255) (hfit : Fits w (base + 9)) :
    ∃ result, ExecWithin w vertexCode (vertexInitial k base m) result 80 ∧
      result.mem base = 1 ∧
      (∀ j : Fin 8, result.mem (base + 1 + j.val) = (vertexTable k.test j).toNat) ∧
      ∀ a, a < base ∨ base + 9 ≤ a → result.mem a = m a := by
  let x := vertexInitial k base m
  let y := (CheckerPins.initial k m).set mask k.mask
  let z := y.extend maskBank x
  let next := setup z k.mask base
  let bits := afterBits 8 (initial (base + 1) k.mask 8 (Function.update m base 1))
  have hz : ExecWithin w (maskCode.rename maskBank) x z 19 :=
    ExecWithin.rename maskBank.injective (vertexInitial_mask k base m ▸ maskCode_exec w k m hmask)
  have hvalue : z.regs (maskBank mask) = k.mask := by
    rw [Data.extend_regs_of_eq maskBank.injective y x mask _ rfl]
    simp [y]
  have hregs : (z.comap bitBank).regs = (initial base 0 8 m).regs := by
    funext j
    rw [Data.comap_regs,
      Data.extend_regs_of_forall_ne (f := maskBank) y x (bitBank j)
        (fun i => Fin.castAdd_ne_natAdd i j)]
    exact congrArg (fun a : Data 7 => a.regs j) (vertexInitial_bits k base m)
  have hp := prepare_exec w z k.mask base hvalue (congrFun hregs ptr) (congrFun hregs one) (by fits)
  have hbits : ExecWithin w (bitCode.rename bitBank) next (bits.extend bitBank next) 58 :=
    ExecWithin.rename bitBank.injective (by
      rw [setup_comap z k.mask base hregs]
      exact (bitCode_exec w (base + 1) k.mask 8 _ hfit (hmask.of_le k.mask_le)).within)
  refine ⟨bits.extend bitBank next, hz.seq (hp.within.seq hbits), ?_, fun j => ?_, fun a ha => ?_⟩
  · change bits.mem base = 1
    grind
  · change bits.mem (base + 1 + j.val) = _
    simp [bits, mem_after, show base + 1 ≤ base + 1 + j.val ∧ base + 1 + j.val < base + 1 + 8 by
      omega]
  · change bits.mem a = m a
    grind

end Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins.Emit
