/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Signed.Encoding
public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Signed arithmetic implemented by unsigned word-RAM instructions

The input registers hold the encodings of two signed integers. The routines use only ordinary
unsigned arithmetic, comparisons and branches; no signed operation is added to the machine.
The bounds exclude the final halt; `Exec.executes` adds exactly one instruction.
Registers `left` (index 0) and `right` (index 1) are inputs, `result` (index 2) is the output,
and indices 3 through 8 are scratch, including `two` (index 3). Memory and all other registers
are preserved. `Code.rename` can place the routines in a larger register file.

The source semantics are `GenericRAM.Signed.Arithmetic.eval`, covering all five operations:
addition, subtraction, multiplication, Euclidean division and Euclidean remainder, including
Lean's total zero-divisor conventions (`a / 0 = 0` and `a % 0 = a`). The common `w + 2`
allowance covers exact out-of-range sums, differences and minimum/`-1` quotients; it is not a
minimal-width claim for results that fit the source range.

## Main definitions

* `Signed.add`, `Signed.subtract`, `Signed.multiply`, `Signed.divide`, `Signed.modulo`:
  fixed unsigned instruction blocks.
* `Signed.Frame`: preservation of memory, operands and registers outside the workspace.

## Main results

* `Signed.exec_add`, `Signed.exec_subtract`, `Signed.exec_multiply`, `Signed.exec_divide`,
  `Signed.exec_modulo`: charged executions with two extra unsigned bits, independent of the
  operands and source width.

## References

The instruction blocks and their representation are original implementation choices.
-/

@[expose] public section

namespace Cslib.WordRAM.Signed

variable {r : ℕ}

/-- First encoded operand. -/
abbrev left : Fin (r + 9) := ⟨0, by omega⟩
/-- Second encoded operand. -/
abbrev right : Fin (r + 9) := ⟨1, by omega⟩
/-- Encoded result. -/
abbrev result : Fin (r + 9) := ⟨2, by omega⟩
/-- Constant two, used to extract magnitudes and signs. -/
abbrev two : Fin (r + 9) := ⟨3, by omega⟩
/-- Decoded magnitude of the first operand. -/
abbrev magA : Fin (r + 9) := ⟨4, by omega⟩
/-- Decoded magnitude of the second operand. -/
abbrev magB : Fin (r + 9) := ⟨5, by omega⟩
/-- First operand sign, later reused for the result sign. -/
abbrev signA : Fin (r + 9) := ⟨6, by omega⟩
/-- Second operand sign. -/
abbrev signB : Fin (r + 9) := ⟨7, by omega⟩
/-- Constant zero, used to normalize the result. -/
abbrev zero : Fin (r + 9) := ⟨8, by omega⟩

@[local grind =]
private def signedValue (m s : ℕ) : ℤ := if s = 0 then m else -(m : ℤ)

@[local grind =]
private def packed (m s : ℕ) : ℕ := 2 * m + if m = 0 then 0 else s

@[local grind =]
private theorem packed_eq_encode {m s : ℕ} (hs : s ≤ 1) :
    packed m s = encode (signedValue m s) := by
  grind [encode]

private theorem signedValue_mul {m₁ m₂ s₁ s₂ : ℕ} (hs₁ : s₁ ≤ 1) (hs₂ : s₂ ≤ 1) :
    signedValue m₁ s₁ * signedValue m₂ s₂ =
      signedValue (m₁ * m₂) (if s₁ = s₂ then 0 else 1) := by
  dsimp [signedValue]
  split_ifs <;> first | contradiction | omega | simp

/-- Decode the two input words into four scratch registers in six instructions. -/
def unpack : Code .standard (r + 9) := ram[
  two ← #2; zero ← #0;
  magA ← left / two; magB ← right / two;
  signA ← left % two; signB ← right % two ]

/-- Encode a magnitude and sign, setting the sign of zero to zero. -/
def finish : Code .standard (r + 9) := ram[
  if result = zero then [ result ← #0 ]
  else [ result ← result + result; result ← result + signA ] ]

/-- Add equal-sign magnitudes, or subtract the smaller opposite-sign magnitude. -/
def addMagnitudes : Code .standard (r + 9) := ram[
  if signA = signB then [ result ← magA + magB ]
  else [ if magA < magB then [ result ← magB - magA; signA ← signB ]
         else [ result ← magA - magB ] ] ]

/-- Combine decoded operands and encode their sum. -/
def addCore : Code .standard (r + 9) := ram[ ⟪addMagnitudes⟫; ⟪finish⟫ ]

/-- Add two sign-and-magnitude words, normalizing the sign of zero. -/
def add : Code .standard (r + 9) := ram[ ⟪unpack⟫; ⟪addCore⟫ ]

/-- Reverse the right sign bit; the result register temporarily holds the constant one. -/
def flipRightSign : Code .standard (r + 9) := ram[
  result ← #1; signB ← result - signB ]

/-- Subtract by reversing the second operand's sign before the addition block.
The temporary sign of zero is immaterial and the result is normalized. -/
def subtract : Code .standard (r + 9) := ram[
  ⟪unpack⟫; ⟪flipRightSign⟫; ⟪addCore⟫ ]

/-- Multiply the decoded magnitudes and set the product sign. -/
def multiplyMagnitudes : Code .standard (r + 9) := ram[
  result ← magA * magB;
  if signA = signB then [ signA ← #0 ] else [ signA ← #1 ] ]

/-- Multiply the magnitudes and compare the signs, normalizing the sign of zero. -/
def multiply : Code .standard (r + 9) := ram[
  ⟪unpack⟫; ⟪multiplyMagnitudes⟫; ⟪finish⟫ ]

/-- Compute the Euclidean quotient magnitude and sign from decoded operands. -/
def divideMagnitudes : Code .standard (r + 9) := ram[
  if zero < magB then [
    result ← magA / magB;
    magA ← magA % magB;
    if zero < signA then [
      if zero < magA then [ result ← result + signA ] else [ signA ← signA ] ]
    else [ signA ← signA ];
    if signA = signB then [ signA ← #0 ] else [ signA ← #1 ] ]
  else [ result ← #0; signA ← #0 ] ]

/-- Signed Euclidean division on sign-and-magnitude words, matching Lean's `a / 0 = 0`
convention and, for `b ≠ 0`, Lean's Euclidean `Int.ediv`: the quotient for which `a % b` lies in
`[0, |b|)` (rounding toward `-∞` when `b > 0` and toward `+∞` when `b < 0`). -/
def divide : Code .standard (r + 9) := ram[
  ⟪unpack⟫; ⟪divideMagnitudes⟫; ⟪finish⟫ ]

/-- Compute the encoded Euclidean remainder from decoded operands, preserving `a % 0 = a`. -/
def moduloCore : Code .standard (r + 9) := ram[
  if zero < magB then [
    result ← magA % magB;
    if zero < result then [
      if zero < signA then [ result ← magB - result ] else [ result ← result ];
      result ← result + result ]
    else [ result ← #0 ] ]
  else [ result ← left ] ]

/-- Signed Euclidean remainder on sign-and-magnitude words, matching Lean's `a % 0 = a`
convention and returning a nonnegative remainder below `|b|` when `b ≠ 0`. -/
def modulo : Code .standard (r + 9) := ram[
  ⟪unpack⟫; ⟪moduloCore⟫ ]

private theorem exec_unpack {w : ℕ} {a b : ℤ} (ha : GenericRAM.Signed.Fits w a)
    (hb : GenericRAM.Signed.Fits w b) (x : Data (r + 9))
    (hxa : x.regs left = encode a) (hxb : x.regs right = encode b) :
    ∃ y, ExecWithin (w + 2) unpack x y 6 ∧ y.regs zero = 0 ∧
      y.regs left = encode a ∧ y.regs magA = a.natAbs ∧ y.regs magB = b.natAbs ∧
      y.regs signA = (if a < 0 then 1 else 0) ∧ y.regs signB = (if b < 0 then 1 else 0) ∧
      y.mem = x.mem := by
  have : Fits (w + 2) (if a < 0 then 1 else 0) := by split_ifs <;> fits
  have : Fits (w + 2) (if b < 0 then 1 else 0) := by split_ifs <;> fits
  wram_exec [unpack, hxa, hxb, encode_div_two, encode_mod_two]
  wram_simp [hxa]

private theorem exec_finish {w : ℕ} (x : Data (r + 9)) (hz : x.regs zero = 0)
    (hfit : Fits w (2 * x.regs result + x.regs signA)) :
    ∃ y, ExecWithin w finish x y 4 ∧
      y.regs result = packed (x.regs result) (x.regs signA) ∧ y.mem = x.mem := by
  wram_exec [finish, hz] <;> wram_simp [packed, hc, two_mul]

private theorem exec_addCore {w : ℕ} (x : Data (r + 9)) {a b sa sb : ℕ}
    (ha : x.regs magA = a) (hb : x.regs magB = b)
    (hsa : x.regs signA = sa) (hsb : x.regs signB = sb) (hz : x.regs zero = 0)
    (hsa1 : sa ≤ 1) (hsb1 : sb ≤ 1) (hf : Fits w (2 * (a + b) + 1)) :
    ∃ y, ExecWithin w addCore x y 9 ∧
      y.regs result = encode (signedValue a sa + signedValue b sb) ∧ y.mem = x.mem := by
  unfold addCore addMagnitudes
  generalize hfin : (finish : Code .standard (r + 9)) = sub
  wram_exec [ha, hb, hsa, hsb] <;>
    · subst hfin
      wram_call (exec_finish _ (by wram_simp [hz]) (by
        wram_simp [hsa]
        fits)) with y ⟨hyr, hym⟩
      wram_simp [hsa] at hyr
      exact ⟨by omega, by grind, hym⟩

/-- Memory and registers outside the output and six scratch registers are unchanged. -/
def Frame (x y : Data (r + 9)) : Prop :=
  y.mem = x.mem ∧ ∀ i, i.val < 2 ∨ 9 ≤ i.val → y.regs i = x.regs i

private theorem preserves {i : Fin (r + 9)} (hi : i.val < 2 ∨ 9 ≤ i.val) :
    (add (r := r)).Preserves i ∧ (subtract (r := r)).Preserves i ∧
      (multiply (r := r)).Preserves i ∧ (divide (r := r)).Preserves i ∧
      (modulo (r := r)).Preserves i := by
  simp only [add, subtract, multiply, divide, modulo,
    multiplyMagnitudes, divideMagnitudes, moduloCore, unpack, flipRightSign,
    addCore, addMagnitudes, finish,
    Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    result, two, zero, magA, magB, signA, signB, Fin.ext_iff]
  omega

private theorem exec_unpacked {w T : ℕ} {a b : ℤ} {body : Code .standard (r + 9)}
    (ha : GenericRAM.Signed.Fits w a) (hb : GenericRAM.Signed.Fits w b)
    (x : Data (r + 9)) (hxa : x.regs left = encode a) (hxb : x.regs right = encode b)
    {v : ℕ}
    (hpres : ∀ i : Fin (r + 9), i.val < 2 ∨ 9 ≤ i.val → (Code.seq unpack body).Preserves i)
    (hbody : ∀ z : Data (r + 9), z.regs zero = 0 → z.regs left = encode a →
      z.regs magA = a.natAbs → z.regs magB = b.natAbs →
      z.regs signA = (if a < 0 then 1 else 0) → z.regs signB = (if b < 0 then 1 else 0) →
      WP (w + 2) body z fun y t => t ≤ T ∧ y.regs result = v ∧ y.mem = z.mem) :
    ∃ y, ExecWithin (w + 2) (.seq unpack body) x y (T + 6) ∧
      y.regs result = v ∧ Frame x y := by
  obtain ⟨z, hz, hz0, hzl, hma, hmb, hsa, hsb, hzm⟩ := exec_unpack ha hb x hxa hxb
  obtain ⟨y, hy, hyr, hym⟩ := (hbody z hz0 hzl hma hmb hsa hsb).exists_execWithin
  have he := hz.seq hy
  exact ⟨y, by simpa [Nat.add_comm] using he, hyr, hym.trans hzm,
    fun i hi => he.regs_eq (hpres i hi)⟩

/-- Signed addition runs within fifteen instructions at unsigned width `w + 2`.
The result is exact even when the sum does not fit the source signed range. -/
theorem exec_add {w : ℕ} {a b : ℤ} (ha : GenericRAM.Signed.Fits w a)
    (hb : GenericRAM.Signed.Fits w b) (x : Data (r + 9))
    (hxa : x.regs left = encode a) (hxb : x.regs right = encode b) :
    ∃ y, ExecWithin (w + 2) add x y 15 ∧
      y.regs result = encode (GenericRAM.Signed.Arithmetic.eval .add a b) ∧ Frame x y :=
  exec_unpacked (T := 9) ha hb x hxa hxb (fun _ hi => (preserves hi).1)
    fun z hz0 _ hma hmb hsa hsb =>
      WP.of_spec (exec_addCore z hma hmb hsa hsb hz0 (by grind) (by grind) (by fits))
        fun _ ⟨hyr, hym⟩ => ⟨le_rfl, by grind [GenericRAM.Signed.Arithmetic.eval], hym⟩

/-- Signed subtraction runs within seventeen instructions at unsigned width `w + 2`.
The result is exact even when the difference does not fit the source signed range. -/
theorem exec_subtract {w : ℕ} {a b : ℤ} (ha : GenericRAM.Signed.Fits w a)
    (hb : GenericRAM.Signed.Fits w b) (x : Data (r + 9))
    (hxa : x.regs left = encode a) (hxb : x.regs right = encode b) :
    ∃ y, ExecWithin (w + 2) subtract x y 17 ∧
      y.regs result = encode (GenericRAM.Signed.Arithmetic.eval .sub a b) ∧ Frame x y := by
  refine exec_unpacked (T := 11) ha hb x hxa hxb (fun _ hi => (preserves hi).2.1)
    fun z hz0 _ hma hmb hsa hsb => ?_
  unfold flipRightSign
  generalize hcore : (addCore : Code .standard (r + 9)) = sub
  wram_exec [hsb]
  subst hcore
  wram_call (exec_addCore _ (a := a.natAbs) (b := b.natAbs)
      (sa := if a < 0 then 1 else 0) (sb := 1 - if b < 0 then 1 else 0)
      (by wram_simp [hma]) (by wram_simp [hmb]) (by wram_simp [hsa]) (by wram_simp)
      (by wram_simp [hz0]) (by grind) (by grind) (by fits)) with y ⟨hyr, hym⟩
  exact ⟨by omega, by grind [GenericRAM.Signed.Arithmetic.eval], hym⟩

/-- Signed multiplication runs within fourteen instructions at unsigned width `w + 2`,
provided the mathematical product fits the source signed range. No double-width unsigned
product is needed: the magnitudes' product equals the magnitude of the signed result. -/
theorem exec_multiply {w : ℕ} {a b : ℤ} (ha : GenericRAM.Signed.Fits w a)
    (hb : GenericRAM.Signed.Fits w b) (hp : GenericRAM.Signed.Fits w (a * b))
    (x : Data (r + 9)) (hxa : x.regs left = encode a) (hxb : x.regs right = encode b) :
    ∃ y, ExecWithin (w + 2) multiply x y 14 ∧
      y.regs result = encode (GenericRAM.Signed.Arithmetic.eval .mul a b) ∧ Frame x y := by
  have hprod_fit : Fits (w + 2) (2 * (a.natAbs * b.natAbs) + 1) := by
    rw [← Int.natAbs_mul]
    fits
  refine exec_unpacked (T := 8) ha hb x hxa hxb (fun _ hi => (preserves hi).2.2.1)
    fun z hz0 _ hma hmb hsa hsb => ?_
  unfold multiplyMagnitudes
  generalize hfin : (finish : Code .standard (r + 9)) = sub
  wram_exec [hma, hmb, hsa, hsb] <;>
    · subst hfin
      wram_call (exec_finish _ (by wram_simp [hz0]) (by
        wram_simp
        fits)) with y ⟨hyr, hym⟩
      wram_simp at hyr
      exact ⟨by omega, by grind [GenericRAM.Signed.Arithmetic.eval], hym⟩

@[local grind =]
private def divMagnitude (a b sa : ℕ) : ℕ :=
  if 0 < b then a / b + if 0 < sa ∧ 0 < a % b then 1 else 0 else 0

@[local grind =]
private def divSign (b sa sb : ℕ) : ℕ :=
  if 0 < b then if sa = sb then 0 else 1 else 0

@[local grind =]
private def modMagnitude (a b sa : ℕ) : ℕ :=
  if 0 < a % b then if 0 < sa then b - a % b else a % b else 0

private theorem div_mod_signedValue {m n sa sb : ℕ} (hn : 0 < n) (hsa : sa ≤ 1) (hsb : sb ≤ 1) :
    (modMagnitude m n sa : ℤ) +
      signedValue n sb * signedValue (divMagnitude m n sa) (divSign n sa sb) =
      signedValue m sa := by
  rw [signedValue_mul hsb (by grind)]
  have := Nat.div_add_mod m n
  have := Nat.mod_lt m hn
  grind [Nat.mul_add]

private theorem div_mod_nonzero {a b : ℤ} (hb : b ≠ 0) :
    a / b = signedValue (divMagnitude a.natAbs b.natAbs (if a < 0 then 1 else 0))
      (divSign b.natAbs (if a < 0 then 1 else 0) (if b < 0 then 1 else 0)) ∧
      a % b = (modMagnitude a.natAbs b.natAbs (if a < 0 then 1 else 0) : ℤ) := by
  have hn : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hdm := div_mod_signedValue (m := a.natAbs) (n := b.natAbs)
    (sa := if a < 0 then 1 else 0) (sb := if b < 0 then 1 else 0) hn (by grind) (by grind)
  have hlt := Nat.mod_lt a.natAbs hn
  by_cases hbp : 0 < b
  · exact (Int.ediv_emod_unique hbp).mpr ⟨by grind, Nat.cast_nonneg _, by grind⟩
  · exact (Int.ediv_emod_unique' (by omega)).mpr ⟨by grind, Nat.cast_nonneg _, by grind⟩

private theorem ediv_eq_signedValue (a b : ℤ) :
    a / b = signedValue (divMagnitude a.natAbs b.natAbs (if a < 0 then 1 else 0))
      (divSign b.natAbs (if a < 0 then 1 else 0) (if b < 0 then 1 else 0)) := by
  by_cases hb : b = 0
  · subst hb
    grind
  · exact (div_mod_nonzero hb).1

/-- Signed Euclidean division runs within twenty instructions at unsigned width `w + 2`,
including Lean's `a / 0 = 0` convention. The result is exact even at the minimum/`-1`
signed overflow `(-2 ^ (w - 1)) / (-1) = 2 ^ (w - 1)`, where `GenericRAM.Signed.model` faults and
the compiled block returns `encode (2 ^ (w - 1))` without fault reflection. -/
theorem exec_divide {w : ℕ} {a b : ℤ} (ha : GenericRAM.Signed.Fits w a)
    (hb : GenericRAM.Signed.Fits w b) (x : Data (r + 9))
    (hxa : x.regs left = encode a) (hxb : x.regs right = encode b) :
    ∃ y, ExecWithin (w + 2) divide x y 20 ∧
      y.regs result = encode (GenericRAM.Signed.Arithmetic.eval .div a b) ∧ Frame x y := by
  let sa : ℕ := if a < 0 then 1 else 0
  let sb : ℕ := if b < 0 then 1 else 0
  have : sa ≤ 1 := by grind
  have hqfit : Fits (w + 2) (2 * (a.natAbs / b.natAbs + 1) + 1) := by fits
  refine exec_unpacked (T := 14) ha hb x hxa hxb (fun _ hi => (preserves hi).2.2.2.1)
    fun z hz0 _ hma hmb hsa' hsb' => ?_
  have hpre : ∃ q, ExecWithin (w + 2) divideMagnitudes z q 10 ∧
      q.regs result = divMagnitude a.natAbs b.natAbs sa ∧
      q.regs signA = divSign b.natAbs sa sb ∧ q.regs zero = 0 ∧ q.mem = z.mem := by
    wram_exec [divideMagnitudes, hz0, hma, hmb, hsa', hsb'] <;>
      · wram_simp [hz0]
        grind
  wram_call hpre with q ⟨hqm, hqs, hq0, hqmem⟩
  have hdm_le : divMagnitude a.natAbs b.natAbs sa ≤ a.natAbs / b.natAbs + 1 := by grind
  have hds_le : divSign b.natAbs sa sb ≤ 1 := by grind
  wram_call (exec_finish q hq0 (by
    rw [hqm, hqs]
    fits)) with y ⟨hyr, hym⟩
  rw [hqm, hqs] at hyr
  exact ⟨by omega, by grind [ediv_eq_signedValue, GenericRAM.Signed.Arithmetic.eval],
    hym.trans hqmem⟩

/-- Signed Euclidean remainder runs within thirteen instructions at unsigned width `w + 2`,
including Lean's `a % 0 = a` convention. -/
theorem exec_modulo {w : ℕ} {a b : ℤ} (ha : GenericRAM.Signed.Fits w a)
    (hb : GenericRAM.Signed.Fits w b) (x : Data (r + 9))
    (hxa : x.regs left = encode a) (hxb : x.regs right = encode b) :
    ∃ y, ExecWithin (w + 2) modulo x y 13 ∧
      y.regs result = encode (GenericRAM.Signed.Arithmetic.eval .mod a b) ∧ Frame x y := by
  refine exec_unpacked (T := 7) ha hb x hxa hxb (fun _ hi => (preserves hi).2.2.2.2)
    fun z hz0 hzl hma hmb hsa' _ => ?_
  unfold moduloCore
  wram_exec [hz0, hzl, hma, hmb, hsa'] <;>
    · wram_simp
      by_cases hb0 : b = 0
      · subst hb0
        grind [GenericRAM.Signed.Arithmetic.eval]
      · have := (div_mod_nonzero (a := a) hb0).2
        grind [GenericRAM.Signed.Arithmetic.eval]

end Cslib.WordRAM.Signed
