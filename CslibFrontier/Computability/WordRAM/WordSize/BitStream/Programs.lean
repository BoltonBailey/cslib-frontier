/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.Multiword.Digits
public import CslibFrontier.Computability.WordRAM.StoreFree
public import CslibFrontier.Computability.WordRAM.SymbolicExec
public import CslibFrontier.Computability.WordRAM.WordSize.BitStream.Layout
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.SymbolicExec.Bounded
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp

/-!
# Tight unaligned bit-stream Word-RAM programs and boundary helpers

Runtime-width `Basis.exact` programs implementing tight packed bit-stream access with zero trailing
slack words: guarded two-word bit-slice load and store (`readSliceCode`, `writeSliceCode`),
single-register `w₁`-bit word access (`readWordSingleCode`, `writeWordSingleCode`), fixed-`d`
half-word multi-limb word access (`limbRegs`, `readWordLimbsCode`, `writeWordLimbsCode`), and
packed-end / tail-masking routines (`packedEndCode`, `maskTailCode`, `clearTailMem`).

## Main definitions

* `Cslib.WordRAM.WordSize.readSliceCode`, `Cslib.WordRAM.WordSize.writeSliceCode`: guarded tight
  two-word `k`-bit slice load and store (`k ≤ w₂`) on `Data 10`.
* `Cslib.WordRAM.WordSize.readWordSingleCode`, `Cslib.WordRAM.WordSize.writeWordSingleCode`:
  single-register `w₁`-bit word load and store (`w₁ ≤ w₂`) on `Data 10`.
* `Cslib.WordRAM.WordSize.limbRegs`, `Cslib.WordRAM.WordSize.readWordLimbsCode`,
  `Cslib.WordRAM.WordSize.writeWordLimbsCode`: fixed-`d` half-word (`Multiword.radix w₂`) limb
  load and store (`w₁ ≤ d * (w₂ / 2)`, `2 ≤ w₂`) on `Data (14 + d)`.
* `Cslib.WordRAM.WordSize.packedEndCode`, `Cslib.WordRAM.WordSize.maskTailCode`,
  `Cslib.WordRAM.WordSize.clearTailMem`: runtime-width packed-end address and trailing-bit masking
  routines on `Data 10` plus the pure tail-clearing memory update.

## Main results

* `readSliceCode_execBounded`, `writeSliceCode_execBounded`: frontier-bounded `ExecBounded`
  specifications for an arbitrary frontier limit `L` guarded by `hact`.
* `readWordSingleCode_execBounded`, `writeWordSingleCode_execBounded`,
  `readWordLimbsCode_execBounded`, `writeWordLimbsCode_execBounded`: frontier-bounded `ExecBounded`
  specifications under the tight limit `base + packedWords S w₁ w₂`.
* `readWordSingleCode_storeFree`, `readWordLimbsCode_storeFree`: `readWordSingleCode` and
  `readWordLimbsCode d` contain no `store` instruction.
* `clearTailMem_spec`, `readWord_clearTailMem_eq`, `packedEndCode_execBounded`,
  `maskTailCode_execBounded`: tail-clearing invariants and `ExecBounded` boundary specifications.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded)

attribute [scoped grind =] Data.set_regs_self Data.set_regs_of_ne Data.comap_regs
  Fin.val_castAdd Fin.val_natAdd

private theorem execBounded_seq_exists {r w L T₁ T₂ T : ℕ} {c₁ c₂ : Code .exact r}
    {x y : Data r} {P : Data r → Prop}
    (h₁ : ExecBounded w L c₁ x y T₁) (h₂ : ∃ z, ExecBounded w L c₂ y z T₂ ∧ P z)
    (hT : T₁ + T₂ ≤ T) :
    ∃ z : Data r, ExecBounded w L (.seq c₁ c₂) x z T ∧ P z :=
  let ⟨z, hz, hp⟩ := h₂
  ⟨z, (h₁.seq hz).mono hT, hp⟩

private theorem execBounded_branch_pos_exists {r w L T : ℕ} {cond : Cond r}
    {pos neg : Code .exact r} {x : Data r} {P : Data r → Prop}
    (hc : cond.Holds x) (h : ∃ y, ExecBounded w L pos x y T ∧ P y) :
    ∃ y : Data r, ExecBounded w L (.branch cond pos neg) x y (T + 1) ∧ P y :=
  let ⟨y, hy, hp⟩ := h
  ⟨y, ExecBounded.branch_pos hc hy, hp⟩

private def wideWordOffset (w₁ w₂ idx : ℕ) : ℕ :=
  idx * (w₁ / w₂) + BitPackedArray.wordOffset (w₁ % w₂) w₂ idx

private def wideBitOffset (w₁ w₂ idx : ℕ) : ℕ :=
  BitPackedArray.bitOffset (w₁ % w₂) w₂ idx

private theorem wideWordOffset_eq_mul_div {w₁ w₂ idx : ℕ} (hw₂ : 0 < w₂) :
    wideWordOffset w₁ w₂ idx = (idx * w₁) / w₂ :=
  (mul_div_decomp hw₂).symm

private theorem wideBitOffset_eq_mul_mod (w₁ w₂ idx : ℕ) :
    wideBitOffset w₁ w₂ idx = (idx * w₁) % w₂ := by
  rw [wideBitOffset, BitPackedArray.bitOffset_eq_mul_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem readBitSlice_eq_low {base wOff bOff k w₂ : ℕ} (hle : bOff + k ≤ w₂)
    (mem : ℕ → ℕ) :
    BitPackedArray.readBitSlice base wOff bOff k w₂ mem =
      (mem (base + wOff) >>> bOff) &&& (2 ^ k - 1) := by
  simp [BitPackedArray.readBitSlice, Nat.min_eq_left (show k ≤ w₂ - bOff by omega)]

private theorem writeBitSlice_eq_low {base wOff bOff k w₂ : ℕ} (hle : bOff + k ≤ w₂)
    (mem : ℕ → ℕ) (val : ℕ) :
    let old₀ := (mem (base + wOff) >>> bOff) &&& (2 ^ k - 1)
    let val₀ := val &&& (2 ^ k - 1)
    BitPackedArray.writeBitSlice base wOff bOff k w₂ mem val =
      Function.update mem (base + wOff) (mem (base + wOff) ^^^ ((old₀ ^^^ val₀) <<< bOff)) := by
  simp [BitPackedArray.writeBitSlice, Nat.min_eq_left (show k ≤ w₂ - bOff by omega)]

/-! ## Section 1: Guarded tight two-word slice programs (`Code .exact 10`) -/

private structure MaskSetupPost (bOff k w₂ : ℕ) (x y : Data 10) : Prop where
  mem : y.mem = x.mem
  r0 : y.regs 0 = x.regs 0
  r1 : y.regs 1 = x.regs 1
  r2 : y.regs 2 = x.regs 2
  r3 : y.regs 3 = x.regs 3
  r5 : y.regs 5 = bOff
  r6 : y.regs 6 = min k (w₂ - bOff)
  r7 : y.regs 7 = 2 ^ min k (w₂ - bOff) - 1
  r8 : y.regs 8 = 2 ^ (k - min k (w₂ - bOff)) - 1

private theorem maskSetupCode_execBounded {bOff k w₂ L : ℕ} {x : Data 10}
    (hb : bOff < w₂) (hkw : k ≤ w₂) (hr5 : x.regs 5 = bOff) (hr8 : x.regs 8 = w₂)
    (hr9 : x.regs 9 = k) :
    ∃ y : Data 10,
      ExecBounded w₂ L BitPackedArray.maskSetupCode x y 15 ∧ MaskSetupPost bOff k w₂ x y := by
  set k₀ := min k (w₂ - bOff)
  set k₁ := k - k₀
  have hk₁ : k₁ < w₂ := by omega
  have hsum : ¬k₀ = 0 → 2 ^ (k₀ - 1) + (2 ^ (k₀ - 1) - 1) = 2 ^ k₀ - 1 := fun h => by
    simpa only [Nat.one_shiftLeft] using Nat.two_pow_pred_add_sub_one (Nat.pos_of_ne_zero h)
  refine ExecBounded.exists_of_wp_regOnly (by decide) ?_
  unfold BitPackedArray.maskSetupCode
  wram_exec -split [hr5, hr8]
  refine WP.cut (fun y t => t ≤ 3 ∧ y = (x.set 6 (w₂ - bOff)).set 6 k₀) ?_ ?_
  · wram_exec [hr9]
    · exact congrArg _ (Nat.min_eq_left hc.le).symm
    · exact congrArg _ (Nat.min_eq_right (by omega)).symm
  · rintro y t ⟨ht, rfl⟩
    have hksub : k - k₀ = k₁ := rfl
    wram_exec [hr9, hksub, hsum, Nat.one_shiftLeft, Nat.one_le_two_pow]
    all_goals constructor <;> wram_simp [hr5, hc, pow_zero, k₀, k₁]

private def readSliceLow : Code .exact 10 :=
  .seq (.op (.load 9 3)) <|
  .seq (.op (.exactBin .shiftRight 9 9 5)) <|
  .seq (.op (.exactBin .and 2 9 7)) <|
  .op (.const 4 0)

private def readSliceHigh : Code .exact 10 :=
  .seq (.op (.load 9 4)) <|
  .seq (.op (.exactBin .and 9 9 8)) <|
  .seq (.op (.exactBin .shiftLeft 9 9 6)) <|
  .op (.exactBin .xor 2 2 9)

private def sliceSkeleton (zeroCode lowCode hiCode : Code .exact 10) : Code .exact 10 :=
  .seq (.op (.const 4 0)) <|
  .branch (.eq 9 4) zeroCode
    (.seq (.op (.exactWidth 8)) <|
    .seq BitPackedArray.maskSetupCode <|
    .seq lowCode <|
    .branch (.lt 4 8)
      (.seq (.seq (.op (.const 4 1)) (.op (.exactBin .add 4 3 4))) hiCode)
      .skip)

private structure SliceLowPost (hiCode : Code .exact 10) (Thi base wOff bOff k w₂ L : ℕ)
    (P : Data 10 → Prop) (x₂ : Data 10) : Prop where
  r3 : x₂.regs 3 = base + wOff
  r4 : x₂.regs 4 = 0
  r8 : x₂.regs 8 = 2 ^ (k - min k (w₂ - bOff)) - 1
  onCross : w₂ < bOff + k →
    ∃ y, ExecBounded w₂ L hiCode ((x₂.set 4 1).set 4 (base + wOff + 1)) y Thi ∧ P y
  onNoCross : bOff + k ≤ w₂ → P x₂

private structure SliceLowState (base wOff bOff k w₂ : ℕ) (mem' : ℕ → ℕ) (r2' : ℕ)
    (x x₂ : Data 10) : Prop where
  mem : x₂.mem = mem'
  r0 : x₂.regs 0 = x.regs 0
  r1 : x₂.regs 1 = x.regs 1
  r2 : x₂.regs 2 = r2'
  r3 : x₂.regs 3 = base + wOff
  r4 : x₂.regs 4 = 0
  r5 : x₂.regs 5 = bOff
  r6 : x₂.regs 6 = min k (w₂ - bOff)
  r8 : x₂.regs 8 = 2 ^ (k - min k (w₂ - bOff)) - 1

private theorem sliceSkeleton_execBounded {zeroCode lowCode hiCode : Code .exact 10}
    {Tlow Thi base wOff bOff k w₂ L : ℕ} {x : Data 10} {P : Data 10 → Prop}
    (hkw : k ≤ w₂) (hr5 : x.regs 5 = bOff) (hr9 : x.regs 9 = k)
    (hzero : k = 0 → ∃ y, ExecBounded w₂ L zeroCode (x.set 4 0) y 1 ∧ P y)
    (hact : 0 < k → bOff < w₂ ∧ base + wOff < L ∧
      (w₂ < bOff + k → base + wOff + 1 < L ∧ Fits w₂ (base + wOff + 1)))
    (hbody : 0 < k → ∀ x₁ : Data 10, MaskSetupPost bOff k w₂ x x₁ →
      ∃ x₂, ExecBounded w₂ L lowCode x₁ x₂ Tlow ∧
        SliceLowPost hiCode Thi base wOff bOff k w₂ L P x₂) :
    ∃ y : Data 10,
      ExecBounded w₂ L (sliceSkeleton zeroCode lowCode hiCode) x y (Tlow + Thi + 22) ∧ P y := by
  refine execBounded_seq_exists (T₂ := Tlow + Thi + 21)
    (ExecBounded.const (d := 4) (v := 0) (fits_zero w₂)) ?_ (by omega)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (execBounded_branch_pos_exists (by simp [Cond.Holds, hr9]) (hzero rfl)).imp
      fun _ ⟨h, hp⟩ => ⟨h.mono (by omega), hp⟩
  · obtain ⟨hb, _, hbd1⟩ := hact hk
    have hw : ExecBounded (B := .exact) w₂ L (.op (.exactWidth 8))
        (x.set 4 0) ((x.set 4 0).set 8 w₂) 1 := ExecBounded.alu rfl (fits_self w₂)
    obtain ⟨x₁, hmask, hm⟩ :=
      maskSetupCode_execBounded (L := L) (x := (x.set 4 0).set 8 w₂) hb hkw
        (by wram_simp [hr5]) (by wram_simp) (by wram_simp [hr9])
    obtain ⟨x₂, hlow, hlp⟩ := hbody hk x₁
      ⟨hm.mem, by wram_simp [hm.r0], by wram_simp [hm.r1], by wram_simp [hm.r2],
        by wram_simp [hm.r3], hm.r5, hm.r6, hm.r7, hm.r8⟩
    have htail : ∃ y, ExecBounded w₂ L (.branch (.lt 4 8)
        (.seq (.seq (.op (.const 4 1)) (.op (.exactBin .add 4 3 4))) hiCode) .skip)
        x₂ y (Thi + 3) ∧ P y := by
      by_cases hcross : w₂ < bOff + k
      · obtain ⟨y, hhi, hp⟩ := hlp.onCross hcross
        have hpos : 0 < 2 ^ (k - min k (w₂ - bOff)) - 1 :=
          Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
        have h1f : Fits w₂ 1 := Nat.one_lt_two_pow (by omega)
        have hprep : ExecBounded w₂ L (.seq (.op (.const 4 1)) (.op (.exactBin .add 4 3 4)))
            x₂ ((x₂.set 4 1).set 4 (base + wOff + 1)) 2 := by
          wram_exec bounded [h1f, hlp.r3, (hbd1 hcross).2]
        exact ⟨y, ExecBounded.branch_pos (by simp [Cond.Holds, hlp.r4, hlp.r8, hpos])
          ((hprep.seq hhi).mono (by omega)), hp⟩
      · exact ⟨x₂, (ExecBounded.branch_neg
          (by simp [Cond.Holds, hlp.r4, hlp.r8, show k - min k (w₂ - bOff) = 0 by omega])
          ExecBoundedExact.skip.within).mono (by omega), hlp.onNoCross (by omega)⟩
    obtain ⟨y, htail, hp⟩ := htail
    exact ⟨y, (ExecBounded.branch_neg (by simp [Cond.Holds, hr9, hk.ne'])
      (hw.seq (hmask.seq (hlow.seq htail)))).mono (by omega), hp⟩

/-- Runtime-width guarded two-word bit-slice load on `Data 10`. Given `reg 3 = base + wOff`,
`reg 5 = bOff`, and `reg 9 = k` (`k ≤ w₂`), places `BitPackedArray.readBitSlice base wOff bOff k w₂
mem` in `reg 2` while preserving `mem` and registers `0, 1, 3, 5`. Touches no memory when `k = 0`
and neither forms nor loads `base + wOff + 1` when `bOff + k ≤ w₂`. -/
def readSliceCode : Code .exact 10 :=
  sliceSkeleton (.op (.const 2 0)) readSliceLow readSliceHigh

private structure ReadSlicePost (base wOff bOff k w₂ : ℕ) (x y : Data 10) : Prop where
  mem : y.mem = x.mem
  r0 : y.regs 0 = x.regs 0
  r1 : y.regs 1 = x.regs 1
  r3 : y.regs 3 = base + wOff
  r5 : y.regs 5 = bOff
  r2 : y.regs 2 = BitPackedArray.readBitSlice base wOff bOff k w₂ x.mem

private theorem readSliceCode_spec {base wOff bOff k w₂ L : ℕ} {x : Data 10}
    (hkw : k ≤ w₂) (hx : x.Bounded w₂)
    (hr3 : x.regs 3 = base + wOff) (hr5 : x.regs 5 = bOff) (hr9 : x.regs 9 = k)
    (hact : 0 < k → bOff < w₂ ∧ base + wOff < L ∧
      (w₂ < bOff + k → base + wOff + 1 < L ∧ Fits w₂ (base + wOff + 1))) :
    ∃ y : Data 10,
      ExecBounded w₂ L readSliceCode x y 30 ∧ ReadSlicePost base wOff bOff k w₂ x y := by
  refine sliceSkeleton_execBounded (Tlow := 4) (Thi := 4) hkw hr5 hr9
    (fun hk => ?_) hact fun hk x₁ hm => ?_
  · subst hk
    exact ⟨(x.set 4 0).set 2 0, ExecBounded.const (fits_zero w₂),
      ⟨rfl, by simp, by simp, by simp [hr3], by simp [hr5], by simp [BitPackedArray.readBitSlice]⟩⟩
  · set k₀ := min k (w₂ - bOff)
    have hfr3 : x₁.regs 3 = base + wOff := hm.r3.trans hr3
    obtain ⟨x₂, hlow, hst⟩ : ∃ x₂ : Data 10,
        ExecBounded w₂ L readSliceLow x₁ x₂ 4 ∧
        SliceLowState base wOff bOff k w₂ x.mem ((x.mem (base + wOff) >>> bOff) &&& (2 ^ k₀ - 1))
          x x₂ := by
      unfold readSliceLow
      wram_exec bounded [hm.mem, hm.r0, hm.r1, hfr3, hm.r5, hm.r6, hm.r7, hm.r8, hx.2 _,
        (hact hk).2.1]
      constructor <;> first | exact hm.mem | wram_simp [hm.mem, hm.r0, hm.r1, hfr3, hm.r5, hm.r6,
        hm.r7, hm.r8, k₀]
    refine ⟨x₂, hlow, hst.r3, hst.r4, hst.r8, fun hcross => ?_, fun hle =>
      ⟨hst.mem, hst.r0, hst.r1, hst.r3, hst.r5, by
        rw [hst.r2, readBitSlice_eq_low hle, show k₀ = k by omega]⟩⟩
    unfold readSliceHigh
    wram_exec bounded [hst.mem, hst.r0, hst.r1, hst.r2, hst.r3, hst.r5, hst.r6, hst.r8, hx.2 _,
      ((hact hk).2.2 hcross).1, BitPackedArray.readBitSlice, Nat.shiftRight_zero, k₀]
    constructor <;> first | exact hst.mem | wram_simp [hst.mem, hst.r0, hst.r1, hst.r2, hst.r3,
      hst.r5, hst.r6, hst.r8, BitPackedArray.readBitSlice, Nat.shiftRight_zero,
      Nat.and_two_pow_sub_one_eq_mod, k₀]

/-- `readSliceCode` executes in at most `30` exact-basis instructions with all loads strictly below
`L`, leaving `mem` and registers `0, 1, 3, 5` unchanged. -/
theorem readSliceCode_execBounded {base wOff bOff k w₂ L : ℕ} {x : Data 10}
    (hkw : k ≤ w₂) (hx : x.Bounded w₂)
    (hr3 : x.regs 3 = base + wOff) (hr5 : x.regs 5 = bOff) (hr9 : x.regs 9 = k)
    (hact : 0 < k → bOff < w₂ ∧ base + wOff < L ∧
      (w₂ < bOff + k → base + wOff + 1 < L ∧ Fits w₂ (base + wOff + 1))) :
    ∃ y : Data 10,
      ExecBounded w₂ L readSliceCode x y 30 ∧
      y.mem = x.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 3 = base + wOff ∧ y.regs 5 = bOff ∧
      y.regs 2 = BitPackedArray.readBitSlice base wOff bOff k w₂ x.mem :=
  let ⟨y, hy, hp⟩ := readSliceCode_spec hkw hx hr3 hr5 hr9 hact
  ⟨y, hy, hp.mem, hp.r0, hp.r1, hp.r3, hp.r5, hp.r2⟩

private def loadXorStore (a : Fin 10) : Code .exact 10 :=
  .seq (.op (.load 7 a)) <|
  .seq (.op (.exactBin .xor 9 7 9)) <|
  .op (.store a 9)

private def writeSliceLow : Code .exact 10 :=
  .seq (.op (.load 9 3)) <|
  .seq (.seq (.op (.exactBin .shiftRight 9 9 5)) <|
    .seq (.op (.exactBin .and 9 9 7)) <|
    .seq (.op (.exactBin .and 7 2 7)) <|
    .seq (.op (.exactBin .xor 9 9 7)) <|
    .op (.exactBin .shiftLeft 9 9 5)) <|
  .seq (loadXorStore 3) <|
  .op (.const 4 0)

private def writeSliceHigh : Code .exact 10 :=
  .seq (.op (.load 9 4)) <|
  .seq (.seq (.op (.exactBin .and 9 9 8)) <|
    .seq (.op (.exactBin .shiftRight 7 2 6)) <|
    .seq (.op (.exactBin .and 7 7 8)) <|
    .op (.exactBin .xor 9 9 7)) <|
  loadXorStore 4

/-- Runtime-width guarded two-word bit-slice store on `Data 10`. Given `reg 2 = val`,
`reg 3 = base + wOff`, `reg 5 = bOff`, and `reg 9 = k` (`k ≤ w₂`), updates `mem` to
`BitPackedArray.writeBitSlice base wOff bOff k w₂ mem val` while preserving registers `0, 1, 2, 3,
5`. Touches no memory when `k = 0` and neither forms nor accesses `base + wOff + 1` when
`bOff + k ≤ w₂`. -/
def writeSliceCode : Code .exact 10 :=
  sliceSkeleton .skip writeSliceLow writeSliceHigh

private structure WriteSlicePost (base wOff bOff k w₂ val : ℕ) (x y : Data 10) : Prop where
  mem : y.mem = BitPackedArray.writeBitSlice base wOff bOff k w₂ x.mem val
  r0 : y.regs 0 = x.regs 0
  r1 : y.regs 1 = x.regs 1
  r2 : y.regs 2 = val
  r3 : y.regs 3 = base + wOff
  r5 : y.regs 5 = bOff

private theorem writeSliceCode_spec {base wOff bOff k w₂ val L : ℕ} {x : Data 10}
    (hkw : k ≤ w₂) (hx : x.Bounded w₂)
    (hr2 : x.regs 2 = val) (hr3 : x.regs 3 = base + wOff) (hr5 : x.regs 5 = bOff)
    (hr9 : x.regs 9 = k)
    (hact : 0 < k → bOff < w₂ ∧ base + wOff < L ∧
      (w₂ < bOff + k → base + wOff + 1 < L ∧ Fits w₂ (base + wOff + 1))) :
    ∃ y : Data 10,
      ExecBounded w₂ L writeSliceCode x y 40 ∧ WriteSlicePost base wOff bOff k w₂ val x y := by
  refine sliceSkeleton_execBounded (Tlow := 10) (Thi := 8) hkw hr5 hr9
    (fun hk => ?_) hact fun hk x₁ hm => ?_
  · subst hk
    exact ⟨x.set 4 0, ExecBoundedExact.skip.within.mono (by omega),
      ⟨by simp [BitPackedArray.writeBitSlice], by simp, by simp, by simp [hr2], by simp [hr3],
        by simp [hr5]⟩⟩
  · set k₀ := min k (w₂ - bOff)
    set w0 := x.mem (base + wOff)
    set d0 := ((w0 >>> bOff &&& 2 ^ k₀ - 1) ^^^ (val &&& 2 ^ k₀ - 1)) <<< bOff
    set mem₁ := Function.update x.mem (base + wOff) (w0 ^^^ d0)
    have hval : Fits w₂ val := hr2 ▸ hx.1 2
    have hbo : bOff + k₀ ≤ w₂ := by
      have := (hact hk).1
      omega
    have hfr2 : x₁.regs 2 = val := hm.r2.trans hr2
    have hfr3 : x₁.regs 3 = base + wOff := hm.r3.trans hr3
    obtain ⟨x₂, hlow, hst⟩ : ∃ x₂ : Data 10,
        ExecBounded w₂ L writeSliceLow x₁ x₂ 10 ∧
        SliceLowState base wOff bOff k w₂ mem₁ val x x₂ := by
      unfold writeSliceLow loadXorStore
      wram_exec bounded [hm.mem, hm.r0, hm.r1, hfr2, hfr3, hm.r5, hm.r6, hm.r7, hm.r8, hx.2 _, hval,
        (hact hk).2.1, mem₁, w0, d0]
      constructor <;> wram_simp [hm.mem, hm.r0, hm.r1, hfr2, hfr3, hm.r5, hm.r6, hm.r7, hm.r8,
        Nat.and_two_pow_sub_one_eq_mod, mem₁, w0, d0, k₀]
    refine ⟨x₂, hlow, hst.r3, hst.r4, hst.r8, fun hcross => ?_, fun hle =>
      ⟨by
        rw [hst.mem, writeBitSlice_eq_low hle]
        simp [mem₁, w0, d0, show k₀ = k by omega],
        hst.r0, hst.r1, hst.r2, hst.r3, hst.r5⟩⟩
    have hne : base + wOff + 1 ≠ base + wOff := by omega
    unfold writeSliceHigh loadXorStore
    wram_exec bounded [hst.mem, hst.r0, hst.r1, hst.r2, hst.r3, hst.r5, hst.r6, hst.r8, hx.2 _,
      hval, ((hact hk).2.2 hcross).1, BitPackedArray.writeBitSlice, Function.update_of_ne hne,
      Nat.shiftRight_zero, Nat.shiftLeft_zero, mem₁, w0, d0, k₀]
    constructor <;> wram_simp [hst.mem, hst.r0, hst.r1, hst.r2, hst.r3, hst.r5, hst.r6, hst.r8,
      BitPackedArray.writeBitSlice, Function.update_of_ne hne, Nat.shiftRight_zero,
      Nat.shiftLeft_zero, Nat.and_two_pow_sub_one_eq_mod, mem₁, w0, d0, k₀]

/-- `writeSliceCode` executes in at most `40` exact-basis instructions with all accesses strictly
below `L`, preserving registers `0, 1, 2, 3, 5`. -/
theorem writeSliceCode_execBounded {base wOff bOff k w₂ val L : ℕ} {x : Data 10}
    (hkw : k ≤ w₂) (hx : x.Bounded w₂)
    (hr2 : x.regs 2 = val) (hr3 : x.regs 3 = base + wOff) (hr5 : x.regs 5 = bOff)
    (hr9 : x.regs 9 = k)
    (hact : 0 < k → bOff < w₂ ∧ base + wOff < L ∧
      (w₂ < bOff + k → base + wOff + 1 < L ∧ Fits w₂ (base + wOff + 1))) :
    ∃ y : Data 10,
      ExecBounded w₂ L writeSliceCode x y 40 ∧
      y.mem = BitPackedArray.writeBitSlice base wOff bOff k w₂ x.mem val ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = val ∧
      y.regs 3 = base + wOff ∧ y.regs 5 = bOff :=
  let ⟨y, hy, hp⟩ := writeSliceCode_spec hkw hx hr2 hr3 hr5 hr9 hact
  ⟨y, hy, hp.mem, hp.r0, hp.r1, hp.r2, hp.r3, hp.r5⟩

/-! ## Section 2: Overflow-free offset setup and single-register word access -/

private def wideOffsetCode : Code .exact 10 :=
  .seq (.op (.exactWidth 8)) <|
  .seq (.op (.exactBin .div 6 9 8)) <|
  .seq (.op (.exactBin .mod 7 9 8)) <|
  .seq (.op (.exactBin .mul 6 1 6)) <|
  .seq (.op (.exactBin .div 3 1 8)) <|
  .seq (.op (.exactBin .mul 3 3 7)) <|
  .seq (.op (.exactBin .mod 5 1 8)) <|
  .seq (.op (.exactBin .mul 5 5 7)) <|
  .seq (.op (.exactBin .div 4 5 8)) <|
  .seq (.op (.exactBin .add 3 3 4)) <|
  .seq (.op (.exactBin .add 3 6 3)) <|
  .seq (.op (.exactBin .add 3 0 3)) <|
  .op (.exactBin .mod 5 5 8)

private structure WideOffsetPost (base idx w₁ w₂ : ℕ) (x y : Data 10) : Prop where
  mem : y.mem = x.mem
  r0 : y.regs 0 = base
  r1 : y.regs 1 = idx
  r2 : y.regs 2 = x.regs 2
  r9 : y.regs 9 = w₁
  r3 : y.regs 3 = base + (idx * w₁) / w₂
  r5 : y.regs 5 = (idx * w₁) % w₂

private theorem wideOffsetCode_execBounded {base idx w₁ w₂ L : ℕ} {x : Data 10}
    (hw₂ : 0 < w₂) (hx : x.Bounded w₂)
    (hr0 : x.regs 0 = base) (hr1 : x.regs 1 = idx) (hr9 : x.regs 9 = w₁)
    (hfit : Fits w₂ (base + wideWordOffset w₁ w₂ idx)) :
    ∃ y : Data 10,
      ExecBounded w₂ L wideOffsetCode x y 13 ∧ WideOffsetPost base idx w₁ w₂ x y := by
  have hrmod : Fits w₂ ((idx % w₂) * (w₁ % w₂)) :=
    BitPackedArray.mod_mul_lt_two_pow hw₂ (Nat.le_of_lt (Nat.mod_lt w₁ hw₂)) idx
  have hw_def : idx * (w₁ / w₂) +
      ((idx / w₂) * (w₁ % w₂) + ((idx % w₂) * (w₁ % w₂)) / w₂) = wideWordOffset w₁ w₂ idx := rfl
  have h4 : Fits w₂ (wideWordOffset w₁ w₂ idx) := by fits
  have h1 : Fits w₂ (idx * (w₁ / w₂)) := h4.of_le (hw_def ▸ Nat.le_add_right _ _)
  have h3 : Fits w₂ ((idx / w₂) * (w₁ % w₂) + ((idx % w₂) * (w₁ % w₂)) / w₂) :=
    h4.of_le (hw_def ▸ Nat.le_add_left _ _)
  have h2 : Fits w₂ ((idx / w₂) * (w₁ % w₂)) := h3.of_le (Nat.le_add_right _ _)
  have hidx : Fits w₂ idx := hr1 ▸ hx.1 1
  have hw₁ : Fits w₂ w₁ := hr9 ▸ hx.1 9
  have hbo : ((idx % w₂) * (w₁ % w₂)) % w₂ = wideBitOffset w₁ w₂ idx := rfl
  refine ExecBounded.exists_of_wp_regOnly (by decide) ?_
  wram_exec [wideOffsetCode, hr0, hr1, hr9, fits_self w₂, hidx, hw₁, hrmod, h1, h2, h3, h4, hw_def,
    hbo]
  constructor <;>
    wram_simp [hr0, hr1, hr9, wideWordOffset_eq_mul_div hw₂, wideBitOffset_eq_mul_mod]

private theorem sliceBounds_of_interval {base S w₁ w₂ pos k : ℕ} (hw₂ : 0 < w₂)
    (hk : 0 < k) (hend : pos + k ≤ S * w₁) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) :
    pos % w₂ < w₂ ∧ base + pos / w₂ < base + packedWords S w₁ w₂ ∧
      (w₂ < pos % w₂ + k → base + pos / w₂ + 1 < base + packedWords S w₁ w₂ ∧
        Fits w₂ (base + pos / w₂ + 1)) := by
  have h0 := bit_div_lt_packedWords hw₂ (show pos < S * w₁ by omega)
  refine ⟨Nat.mod_lt pos hw₂, by omega, fun hcross => ?_⟩
  have h1 := bit_div_lt_packedWords hw₂ (show (pos / w₂ + 1) * w₂ < S * w₁ by
    rw [Nat.add_one_mul, Nat.mul_comm]
    stride_omega)
  rw [Nat.mul_div_cancel _ hw₂] at h1
  exact ⟨by omega, by fits⟩

private theorem startOffset_fits {base S w₁ w₂ idx : ℕ} (hw₂ : 0 < w₂) (hidx : idx < S)
    (hbase : Fits w₂ base) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) :
    Fits w₂ (base + wideWordOffset w₁ w₂ idx) := by
  rcases Nat.eq_zero_or_pos w₁ with rfl | hw₁
  · simpa [wideWordOffset, BitPackedArray.wordOffset] using hbase
  · rw [wideWordOffset_eq_mul_div hw₂]
    have hlt := bit_div_lt_packedWords hw₂ (show idx * w₁ < S * w₁ by stride_omega)
    fits

/-- Runtime-width single-register `w₁`-bit word load (`w₁ ≤ w₂`) on `Data 10`. Inputs:
`reg 0 = base`, `reg 1 = idx`, `reg 9 = w₁`. Output: `reg 2 = readWord base w₁ w₂ mem idx`. -/
def readWordSingleCode : Code .exact 10 :=
  .seq wideOffsetCode readSliceCode

/-- `readWordSingleCode` contains no `store` instruction and thus lifts onto read-only ports. -/
theorem readWordSingleCode_storeFree : readWordSingleCode.StoreFree := by decide

/-- Runtime-width single-register `w₁`-bit word store (`w₁ ≤ w₂`) on `Data 10`. Inputs:
`reg 0 = base`, `reg 1 = idx`, `reg 2 = val`, `reg 9 = w₁`. -/
def writeWordSingleCode : Code .exact 10 :=
  .seq wideOffsetCode writeSliceCode

/-- `readWordSingleCode` executes in at most `43` instructions under the tight frontier
`base + packedWords S w₁ w₂`, preserving `mem`, `reg 0`, and `reg 1`. -/
theorem readWordSingleCode_execBounded {base S w₁ w₂ idx : ℕ} {x : Data 10}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hidx : idx < S)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (hx : x.Bounded w₂)
    (hr0 : x.regs 0 = base) (hr1 : x.regs 1 = idx) (hr9 : x.regs 9 = w₁) :
    ∃ y : Data 10,
      ExecBounded w₂ (base + packedWords S w₁ w₂) readWordSingleCode x y 43 ∧
      y.mem = x.mem ∧ y.regs 0 = base ∧ y.regs 1 = idx ∧
      y.regs 2 = readWord base w₁ w₂ x.mem idx := by
  obtain ⟨x₁, h1, hp1⟩ := wideOffsetCode_execBounded
    (L := base + packedWords S w₁ w₂) hw₂ hx hr0 hr1 hr9
    (startOffset_fits hw₂ hidx (hr0 ▸ hx.1 0) hfit)
  obtain ⟨y, h2, hp2⟩ := readSliceCode_spec hle (h1.bounded hx)
    hp1.r3 hp1.r5 hp1.r9 fun hk => sliceBounds_of_interval hw₂ hk (by stride_omega) hfit
  refine ⟨y, h1.seq h2, hp2.mem.trans hp1.mem, hp2.r0.trans hp1.r0, hp2.r1.trans hp1.r1, ?_⟩
  rw [hp2.r2, hp1.mem, readWord_eq_readPacked hle, BitPackedArray.readPacked,
    BitPackedArray.wordOffset_eq_mul_div hw₂, BitPackedArray.bitOffset_eq_mul_mod]

/-- `writeWordSingleCode` executes in at most `53` instructions under the tight frontier
`base + packedWords S w₁ w₂`, updating `mem` to `writeWord base w₁ w₂ x.mem idx val` and preserving
`reg 0`, `reg 1`, and `reg 2`. -/
theorem writeWordSingleCode_execBounded {base S w₁ w₂ idx val : ℕ} {x : Data 10}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hidx : idx < S)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (hx : x.Bounded w₂)
    (hr0 : x.regs 0 = base) (hr1 : x.regs 1 = idx) (hr2 : x.regs 2 = val) (hr9 : x.regs 9 = w₁) :
    ∃ y : Data 10,
      ExecBounded w₂ (base + packedWords S w₁ w₂) writeWordSingleCode x y 53 ∧
      y.mem = writeWord base w₁ w₂ x.mem idx val ∧
      y.regs 0 = base ∧ y.regs 1 = idx ∧ y.regs 2 = val := by
  obtain ⟨x₁, h1, hp1⟩ := wideOffsetCode_execBounded
    (L := base + packedWords S w₁ w₂) hw₂ hx hr0 hr1 hr9
    (startOffset_fits hw₂ hidx (hr0 ▸ hx.1 0) hfit)
  obtain ⟨y, h2, hp2⟩ := writeSliceCode_spec hle (h1.bounded hx)
    (hp1.r2.trans hr2) hp1.r3 hp1.r5 hp1.r9 fun hk =>
      sliceBounds_of_interval hw₂ hk (by stride_omega) hfit
  refine ⟨y, h1.seq h2, ?_, hp2.r0.trans hp1.r0, hp2.r1.trans hp1.r1, hp2.r2⟩
  rw [hp2.mem, hp1.mem, writeWord_eq_writePacked hle, BitPackedArray.writePacked,
    BitPackedArray.wordOffset_eq_mul_div hw₂, BitPackedArray.bitOffset_eq_mul_mod]

/-! ## Section 3: Fixed-limb-count `w₁`-bit word load and store (`Code .exact (14 + d)`) -/

/-- The `d` little-endian half-word (`Multiword.radix w₂`) digit registers `14, …, 14 + d - 1`
used by `readWordLimbsCode d` and `writeWordLimbsCode d`. -/
abbrev limbRegs (d : ℕ) : List (Fin (14 + d)) :=
  List.ofFn (Fin.natAdd 14)

/-- `limbRegs d` contains no duplicate registers. -/
theorem limbRegs_nodup (d : ℕ) : (limbRegs d).Nodup :=
  List.nodup_ofFn.mpr (Fin.natAdd_injective d 14)

/-- A register belongs to `limbRegs d` iff its index is at least `14`. -/
@[scoped grind =] theorem mem_limbRegs_iff {d : ℕ} {g : Fin (14 + d)} :
    g ∈ limbRegs d ↔ 14 ≤ g.val := by
  constructor
  · intro hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    simp
  · intro hg
    exact List.mem_ofFn.mpr ⟨⟨g.val - 14, by omega⟩, Fin.ext (by
      dsimp
      omega)⟩

private abbrev embed10 (d : ℕ) (i : Fin 10) : Fin (14 + d) :=
  Fin.castAdd d (Fin.castAdd 4 i)

private abbrev hreg (d : ℕ) (i : Fin 14) : Fin (14 + d) :=
  Fin.castAdd d i

private def limbsSetupCode (d : ℕ) : Code .exact (14 + d) :=
  .seq
    (.seq (.op (.exactWidth (hreg d 13))) <|
    .seq (.op (.const (hreg d 4) 2)) <|
    .seq (.op (.exactBin .div (hreg d 12) (hreg d 13) (hreg d 4))) <|
    .seq (.op (.copy (hreg d 11) (hreg d 10))) (.op (.copy (hreg d 9) (hreg d 10))))
    (wideOffsetCode.rename (embed10 d))

private def minRemCode (d : ℕ) : Code .exact (14 + d) :=
  .seq (.op (.copy (hreg d 9) (hreg d 11))) <|
  .branch (.lt (hreg d 12) (hreg d 9)) (.op (.copy (hreg d 9) (hreg d 12))) .skip

private def advanceCursorCode (d : ℕ) : Code .exact (14 + d) :=
  .seq (.op (.exactBin .sub (hreg d 11) (hreg d 11) (hreg d 9))) <|
  .seq (.op (.const (hreg d 4) 0)) <|
  .branch (.lt (hreg d 4) (hreg d 11))
    (.seq (.op (.exactBin .add (hreg d 5) (hreg d 5) (hreg d 9))) <|
    .branch (.lt (hreg d 5) (hreg d 13))
      .skip
      (.seq (.op (.exactBin .sub (hreg d 5) (hreg d 5) (hreg d 13))) <|
      .seq (.op (.const (hreg d 4) 1)) <|
      .op (.exactBin .add (hreg d 3) (hreg d 3) (hreg d 4))))
    .skip

private def limbStepCode (d : ℕ) (zeroC mid : Code .exact (14 + d)) : Code .exact (14 + d) :=
  .seq (.op (.const (hreg d 4) 0)) <|
  .branch (.eq (hreg d 11) (hreg d 4)) zeroC
    (.seq (minRemCode d) (.seq mid (.seq (minRemCode d) (advanceCursorCode d))))

private def readLimbStep (d : ℕ) (reg : Fin (14 + d)) : Code .exact (14 + d) :=
  limbStepCode d (.op (.const reg 0))
    (.seq (readSliceCode.rename (embed10 d)) (.op (.copy reg (hreg d 2))))

private def writeLimbStep (d : ℕ) (reg : Fin (14 + d)) : Code .exact (14 + d) :=
  limbStepCode d .skip
    (.seq (.op (.copy (hreg d 2) reg)) (writeSliceCode.rename (embed10 d)))

private def seqLimbs {r : ℕ} (step : Fin r → Code .exact r) : List (Fin r) → Code .exact r
  | [] => .skip
  | g :: gs => .seq (step g) (seqLimbs step gs)

/-- Runtime-width `d`-limb load on `Data (14 + d)`. Given `reg 0 = base`, `reg 1 = idx`, and
`reg 10 = w₁` (`2 ≤ w₂`, `w₁ ≤ d * (w₂ / 2)`), decodes `readWord base w₁ w₂ mem idx` into
little-endian `Multiword.radix w₂` digits in `limbRegs d`, preserving `mem` and regs `0, 1, 10`. -/
def readWordLimbsCode (d : ℕ) : Code .exact (14 + d) :=
  .seq (limbsSetupCode d) (seqLimbs (readLimbStep d) (limbRegs d))

/-- `readWordLimbsCode d` contains no `store` instruction and thus lifts onto read-only ports. -/
theorem readWordLimbsCode_storeFree (d : ℕ) : (readWordLimbsCode d).StoreFree := by
  have ⟨hwo, hrs⟩ : wideOffsetCode.StoreFree ∧ readSliceCode.StoreFree :=
    readWordSingleCode_storeFree
  have hsetup : (limbsSetupCode d).StoreFree :=
    ⟨by simp [Code.StoreFree, Op.StoreFree, Op.exactBin, Op.exactWidth], hwo.rename⟩
  have hstep (reg : Fin (14 + d)) : (readLimbStep d reg).StoreFree := by
    simp [readLimbStep, limbStepCode, minRemCode, advanceCursorCode, Code.StoreFree, Op.StoreFree,
      Op.exactBin, hrs.rename]
  have hseq (gs : List (Fin (14 + d))) : (seqLimbs (readLimbStep d) gs).StoreFree := by
    induction gs with
    | nil => trivial
    | cons g _ ih => exact ⟨hstep g, ih⟩
  exact ⟨hsetup, hseq _⟩

/-- Runtime-width `d`-limb store on `Data (14 + d)`. Given `reg 0 = base`, `reg 1 = idx`,
`reg 10 = w₁` (`2 ≤ w₂`, `w₁ ≤ d * (w₂ / 2)`), and bounded `Multiword.radix w₂` digits in
`limbRegs d`, writes the low `w₁` bits of `Multiword.value (Multiword.radix w₂) x (limbRegs d)`
at logical index `idx`, preserving registers `0, 1, 10` and `limbRegs d`. -/
def writeWordLimbsCode (d : ℕ) : Code .exact (14 + d) :=
  .seq (limbsSetupCode d) (seqLimbs (writeLimbStep d) (limbRegs d))

private theorem embed10_inj (d : ℕ) : Function.Injective (embed10 d) :=
  (Fin.castAdd_injective 14 d).comp (Fin.castAdd_injective 10 4)

@[local grind =] private theorem embed10_eq_hreg {d : ℕ} (i : Fin 10) :
    embed10 d i = hreg d ⟨i.val, by omega⟩ := rfl

@[local grind =] private theorem ext_in {d : ℕ} (z : Data 10) (x : Data (14 + d)) (j : Fin 14)
    (hj : j.val < 10) : (z.extend (embed10 d) x).regs (hreg d j) = z.regs ⟨j.val, hj⟩ :=
  Data.extend_regs_of_eq (embed10_inj d) z x ⟨j.val, hj⟩ (hreg d j) (Fin.ext rfl)

@[local grind =] private theorem ext_outside {d : ℕ} {z : Data 10} {x : Data (14 + d)}
    {g : Fin (14 + d)} (hg : 10 ≤ g.val) : (z.extend (embed10 d) x).regs g = x.regs g :=
  Data.extend_regs_of_forall_ne z x g fun j h => by grind

private theorem testBit_readBitSlice_eq {base pos k w₂ : ℕ} (hw₂ : 0 < w₂) (hkw : k ≤ w₂)
    (mem : ℕ → ℕ) (j : ℕ) :
    (BitPackedArray.readBitSlice base (pos / w₂) (pos % w₂) k w₂ mem).testBit j =
      (decide (j < k) && readBit base w₂ mem (pos + j)) := by
  by_cases hj : j < k
  · rw [BitPackedArray.testBit_readBitSlice (Nat.mod_lt pos hw₂) hkw _ hj,
      Nat.div_add_mod', readBit_eq_testBit hw₂, decide_eq_true hj, Bool.true_and]
  · have hlt := (BitPackedArray.readBitSlice_lt base (pos / w₂) (pos % w₂) k w₂ mem).trans_le
      (Nat.pow_le_pow_right two_pos (Nat.not_lt.mp hj))
    simp [hj, Nat.testBit_lt_two_pow hlt]

private theorem writeBitSlice_mod {base wOff bOff k w₂ : ℕ} (mem : ℕ → ℕ) (val : ℕ) :
    BitPackedArray.writeBitSlice base wOff bOff k w₂ mem (val % 2 ^ k) =
      BitPackedArray.writeBitSlice base wOff bOff k w₂ mem val := by
  have hpow : 2 ^ k = 2 ^ min k (w₂ - bOff) * 2 ^ (k - min k (w₂ - bOff)) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.min_le_left _ _)]
  simp only [BitPackedArray.writeBitSlice, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, hpow, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self,
    Nat.mod_mod]

private theorem readBit_writeBitSlice {base wOff bOff k w₂ : ℕ} (hb : bOff < w₂) (hkw : k ≤ w₂)
    (mem : ℕ → ℕ) (val bit : ℕ) :
    readBit base w₂ (BitPackedArray.writeBitSlice base wOff bOff k w₂ mem val) bit =
      if wOff * w₂ + bOff ≤ bit ∧ bit < wOff * w₂ + bOff + k then
        val.testBit (bit - (wOff * w₂ + bOff))
      else
        readBit base w₂ mem bit := by
  have hw₂ : 0 < w₂ := Nat.zero_lt_of_lt hb
  by_cases h : wOff * w₂ + bOff ≤ bit ∧ bit < wOff * w₂ + bOff + k
  · rw [ite_eq_left h, ← writeBitSlice_mod]
    set j := bit - (wOff * w₂ + bOff)
    have hj : j < k := by omega
    have htb := BitPackedArray.testBit_readBitSlice (base := base) (wOff := wOff) hb hkw
      (BitPackedArray.writeBitSlice base wOff bOff k w₂ mem (val % 2 ^ k)) hj
    rw [BitPackedArray.readBitSlice_writeBitSlice_self _ _ _ _ _ _
      (Nat.mod_lt _ (Nat.two_pow_pos k)), Nat.testBit_mod_two_pow, decide_eq_true hj,
      Bool.true_and, show wOff * w₂ + bOff + j = bit by omega] at htb
    rw [readBit_eq_testBit hw₂, ← htb]
  · rw [ite_eq_right h, readBit, readBit,
      BitPackedArray.readBitSlice_writeBitSlice_of_disjoint hb (Nat.mod_lt bit hw₂) ?_ mem val]
    stride_omega

private theorem minRem_execBounded {d rem w₂ L : ℕ} {x : Data (14 + d)}
    (hr11 : x.regs (hreg d 11) = rem) (hr12 : x.regs (hreg d 12) = w₂ / 2) :
    ∃ y : Data (14 + d), ExecBounded w₂ L (minRemCode d) x y 4 ∧
      y.mem = x.mem ∧ y.regs (hreg d 9) = min rem (w₂ / 2) ∧
      ∀ g : Fin (14 + d), g ≠ hreg d 9 → y.regs g = x.regs g := by
  refine ExecBounded.exists_of_wp_regOnly (by simp [minRemCode, IsRegOnlyCode, IsRegOnlyOp]) ?_
  wram_exec [minRemCode, hr11, hr12]
  · exact ⟨rfl, by wram_simp [Nat.min_eq_right hc.le], fun g hg => by wram_simp⟩
  · exact ⟨rfl, by wram_simp [Nat.min_eq_left (Nat.le_of_not_lt hc)], fun g hg => by wram_simp⟩

private theorem advanceCursor_execBounded {d base S w₁ w₂ pos rem : ℕ} {x : Data (14 + d)}
    (hw₂ : 2 ≤ w₂) (hrem_fit : Fits w₂ rem) (hend : pos + rem ≤ S * w₁)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hr3 : x.regs (hreg d 3) = base + pos / w₂) (hr5 : x.regs (hreg d 5) = pos % w₂)
    (hr9 : x.regs (hreg d 9) = min rem (w₂ / 2)) (hr11 : x.regs (hreg d 11) = rem)
    (hr13 : x.regs (hreg d 13) = w₂) :
    ∃ y : Data (14 + d), ExecBounded w₂ (base + packedWords S w₁ w₂) (advanceCursorCode d) x y 9 ∧
      (y.mem = x.mem ∧ y.regs (hreg d 11) = rem - min rem (w₂ / 2)) ∧
      (0 < rem - min rem (w₂ / 2) →
        y.regs (hreg d 3) = base + (pos + min rem (w₂ / 2)) / w₂ ∧
        y.regs (hreg d 5) = (pos + min rem (w₂ / 2)) % w₂) ∧
      ∀ g : Fin (14 + d), g ≠ hreg d 3 → g ≠ hreg d 4 → g ≠ hreg d 5 → g ≠ hreg d 11 →
        y.regs g = x.regs g := by
  set chunk := min rem (w₂ / 2)
  have hwpos : 0 < w₂ := by omega
  have h1f : Fits w₂ 1 := Nat.one_lt_two_pow (by omega)
  have hsub_fit : Fits w₂ (rem - chunk) := hrem_fit.of_le (Nat.sub_le _ _)
  have hsum_lt : Fits w₂ (pos % w₂ + chunk) :=
    lt_of_lt_of_le (by
      have := Nat.mod_lt pos hwpos
      omega) (Nat.mul_le_pow (a := 2) (by omega) w₂)
  have hsm := Nat.succ_mul (pos / w₂) w₂
  refine ExecBounded.exists_of_wp_regOnly
    (by simp [advanceCursorCode, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin]) ?_
  wram_exec [advanceCursorCode, hr3, hr5, hr9, hr11, hr13, hsub_fit, hsum_lt, h1f]
  case hfit =>
    have hlt := bit_div_lt_packedWords hwpos (show (pos / w₂ + 1) * w₂ < S * w₁ by stride_omega)
    rw [Nat.mul_div_cancel _ hwpos] at hlt
    fits
  · exact ⟨⟨rfl, rfl⟩, fun _ => by
      wram_simp [hr3, show (pos + chunk) / w₂ = pos / w₂ by stride_omega,
        show (pos + chunk) % w₂ = pos % w₂ + chunk by stride_omega, chunk],
      fun g h3 h4 h5 h11 => by wram_simp⟩
  · exact ⟨⟨rfl, rfl⟩, fun _ => by wram_simp [hr3,
      show (pos + chunk) / w₂ = pos / w₂ + 1 by stride_omega,
      show (pos + chunk) % w₂ = pos % w₂ + chunk - w₂ by stride_omega, chunk, Nat.add_assoc],
      fun g h3 h4 h5 h11 => by wram_simp⟩
  · exact ⟨⟨rfl, rfl⟩, fun _ => by omega, fun g h3 h4 h5 h11 => by wram_simp⟩

private structure LimbInv (d base w₁ w₂ pos rem : ℕ) (x : Data (14 + d)) : Prop where
  bdd : x.Bounded w₂
  r0 : x.regs (hreg d 0) = base
  r10 : x.regs (hreg d 10) = w₁
  r11 : x.regs (hreg d 11) = rem
  r12 : x.regs (hreg d 12) = w₂ / 2
  r13 : x.regs (hreg d 13) = w₂
  cur : 0 < rem → x.regs (hreg d 3) = base + pos / w₂ ∧ x.regs (hreg d 5) = pos % w₂

private theorem LimbInv.of_regs {d base w₁ w₂ pos rem : ℕ} {x y : Data (14 + d)}
    (hi : LimbInv d base w₁ w₂ pos rem x) (hy : y.Bounded w₂)
    (h0 : y.regs (hreg d 0) = base) (h35 : 0 < rem → y.regs (hreg d 3) = base + pos / w₂ ∧
      y.regs (hreg d 5) = pos % w₂)
    (hhi : ∀ i : Fin 14, 10 ≤ i.val → y.regs (hreg d i) = x.regs (hreg d i)) :
    LimbInv d base w₁ w₂ pos rem y :=
  ⟨hy, h0, (hhi 10 (by decide)).trans hi.r10, (hhi 11 (by decide)).trans hi.r11,
    (hhi 12 (by decide)).trans hi.r12, (hhi 13 (by decide)).trans hi.r13, h35⟩

private structure LimbsSetupPost (d base w₁ w₂ idx : ℕ) (x y : Data (14 + d)) : Prop where
  inv : LimbInv d base w₁ w₂ (idx * w₁) w₁ y
  mem : y.mem = x.mem
  r1 : y.regs (hreg d 1) = idx
  hi_eq : ∀ g : Fin (14 + d), 14 ≤ g.val → y.regs g = x.regs g

private theorem limbsSetup_execBounded {d base S w₁ w₂ idx : ℕ} {x : Data (14 + d)}
    (hw₂ : 2 ≤ w₂) (hidx : idx < S) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hx : x.Bounded w₂) (hr0 : x.regs (hreg d 0) = base) (hr1 : x.regs (hreg d 1) = idx)
    (hr10 : x.regs (hreg d 10) = w₁) :
    ∃ y : Data (14 + d), ExecBounded w₂ (base + packedWords S w₁ w₂) (limbsSetupCode d) x y 18 ∧
      LimbsSetupPost d base w₁ w₂ idx x y := by
  have hwpos : 0 < w₂ := by omega
  have htwo : Fits w₂ 2 := lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right two_pos hw₂)
  let x₁ : Data (14 + d) :=
    ((((x.set (hreg d 13) w₂).set (hreg d 4) 2).set (hreg d 12) (w₂ / 2)).set
      (hreg d 11) w₁).set (hreg d 9) w₁
  have hpre : ExecBounded w₂ (base + packedWords S w₁ w₂)
      (.seq (.op (.exactWidth (hreg d 13))) <| .seq (.op (.const (hreg d 4) 2)) <|
      .seq (.op (.exactBin .div (hreg d 12) (hreg d 13) (hreg d 4))) <|
      .seq (.op (.copy (hreg d 11) (hreg d 10))) (.op (.copy (hreg d 9) (hreg d 10)))) x x₁ 5 :=
    ExecBounded.of_execWithin_regOnly
      (by simp [IsRegOnlyCode, IsRegOnlyOp, Op.exactBin, Op.exactWidth])
      (WP.execWithin (by
        wram_exec [fits_self w₂, htwo, hr10]
        rfl))
  obtain ⟨z, hz, hpz⟩ := wideOffsetCode_execBounded
    (L := base + packedWords S w₁ w₂) (x := x₁.comap (embed10 d)) hwpos
    ((hpre.bounded hx).comap _) (by grind) (by grind)
    (by grind) (startOffset_fits hwpos hidx (hr0 ▸ hx.1 _) hfit)
  have hseq : ExecBounded w₂ (base + packedWords S w₁ w₂) (limbsSetupCode d) x
      (z.extend (embed10 d) x₁) 18 := hpre.seq (hz.rename (embed10_inj d))
  exact ⟨z.extend (embed10 d) x₁, hseq,
    ⟨⟨hseq.bounded hx, by grind [hpz.r0], by grind, by grind, by grind, by grind,
        fun _ => ⟨by grind [hpz.r3], by grind [hpz.r5]⟩⟩,
      hpz.mem, by grind [hpz.r1], by grind⟩⟩

private theorem limbStep_execBounded {d base S w₁ w₂ pos rem Tmid : ℕ}
    {zeroC mid : Code .exact (14 + d)} {x : Data (14 + d)} {Q : Data (14 + d) → Prop}
    (hw₂ : 2 ≤ w₂) (hend : pos + rem ≤ S * w₁)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (hi : LimbInv d base w₁ w₂ pos rem x)
    (hzero : rem = 0 → ∃ x₁, ExecBounded w₂ (base + packedWords S w₁ w₂) zeroC
        (x.set (hreg d 4) 0) x₁ 1 ∧
      (∀ i : Fin 14, i ≠ 4 → x₁.regs (hreg d i) = x.regs (hreg d i)) ∧ Q x₁)
    (hmid : 0 < rem → ∀ x₁, LimbInv d base w₁ w₂ pos rem x₁ → x₁.mem = x.mem →
      x₁.regs (hreg d 1) = x.regs (hreg d 1) → x₁.regs (hreg d 9) = min rem (w₂ / 2) →
      (∀ g : Fin (14 + d), 14 ≤ g.val → x₁.regs g = x.regs g) →
      ∃ x₃, ExecBounded w₂ (base + packedWords S w₁ w₂) mid x₁ x₃ Tmid ∧
        LimbInv d base w₁ w₂ pos rem x₃ ∧ x₃.regs (hreg d 1) = x.regs (hreg d 1) ∧
        ∀ x₄, x₄.mem = x₃.mem → (∀ g : Fin (14 + d), 14 ≤ g.val → x₄.regs g = x₃.regs g) →
          Q x₄) :
    let chunk := min rem (w₂ / 2)
    ∃ x₄ : Data (14 + d),
      ExecBounded w₂ (base + packedWords S w₁ w₂) (limbStepCode d zeroC mid) x x₄ (Tmid + 20) ∧
      LimbInv d base w₁ w₂ (pos + chunk) (rem - chunk) x₄ ∧
      x₄.regs (hreg d 1) = x.regs (hreg d 1) ∧ Q x₄ := by
  have hstep0 : ExecBounded (B := .exact) w₂ (base + packedWords S w₁ w₂)
      (.op (.const (hreg d 4) 0)) x (x.set (hreg d 4) 0) 1 := ExecBounded.const (fits_zero w₂)
  rcases Nat.eq_zero_or_pos rem with rfl | hrem
  · obtain ⟨x₁, hz, hkeep, hq⟩ := hzero rfl
    have hst : ExecBounded w₂ (base + packedWords S w₁ w₂) (limbStepCode d zeroC mid) x x₁
        (Tmid + 20) :=
      (hstep0.seq (ExecBounded.branch_pos (by simp [Cond.Holds, hi.r11]) hz)).mono (by omega)
    exact ⟨x₁, hst, hi.of_regs (hst.bounded hi.bdd) (by grind [hi.r0]) (by omega)
      (fun i hi' => hkeep i (by omega)), hkeep 1 (by decide), hq⟩
  · obtain ⟨x₁, hm1, h1m, h1_9, h1f⟩ := minRem_execBounded (rem := rem) (w₂ := w₂)
      (L := base + packedWords S w₁ w₂) (x := x.set (hreg d 4) 0)
      (by simp [hi.r11]) (by simp [hi.r12])
    obtain ⟨h3, h5⟩ := hi.cur hrem
    have hi₁ := hi.of_regs ((hstep0.seq hm1).bounded hi.bdd) (by grind [hi.r0])
      (fun _ => ⟨by grind, by grind⟩) (fun i hi' => by grind)
    obtain ⟨x₃, hmd, hi₃, h31, hq⟩ := hmid hrem x₁ hi₁ h1m (by grind) h1_9 (by grind)
    obtain ⟨x₃', hm2, h3'm, h3'_9, h3'f⟩ := minRem_execBounded (L := base + packedWords S w₁ w₂)
      hi₃.r11 hi₃.r12
    obtain ⟨h33, h35⟩ := hi₃.cur hrem
    obtain ⟨x₄, hadv, h4m11, h4cur, h4f⟩ := advanceCursor_execBounded (x := x₃') hw₂
      (hi.r11 ▸ hi.bdd.1 _) hend hfit (by grind) (by grind) h3'_9 (by grind [hi₃.r11])
      (by grind [hi₃.r13])
    have hst : ExecBounded w₂ (base + packedWords S w₁ w₂) (limbStepCode d zeroC mid) x x₄
        (Tmid + 20) :=
      (hstep0.seq (ExecBounded.branch_neg
        (by simp [Cond.Holds, hi.r11, Nat.ne_of_gt hrem])
        (hm1.seq (hmd.seq (hm2.seq hadv))))).mono (by omega)
    exact ⟨x₄, hst, ⟨hst.bounded hi.bdd, by grind [hi₃.r0],
      by grind [hi₃.r10], h4m11.2, by grind [hi₃.r12],
      by grind [hi₃.r13], h4cur⟩,
      by grind, hq x₄ (h4m11.1.trans h3'm) (by grind)⟩

private theorem readLimbs_execBounded {d base S w₁ w₂ : ℕ} (regs : List (Fin (14 + d)))
    (hw₂ : 2 ≤ w₂) (hdisj : ∀ g ∈ regs, 14 ≤ g.val) (hnodup : regs.Nodup)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) {pos rem : ℕ} (hcap : rem ≤ regs.length * (w₂ / 2))
    (hend : pos + rem ≤ S * w₁) {x : Data (14 + d)} (hi : LimbInv d base w₁ w₂ pos rem x) :
    ∃ y : Data (14 + d),
      ExecBounded w₂ (base + packedWords S w₁ w₂) (seqLimbs (readLimbStep d) regs) x y
        (51 * regs.length) ∧
      (y.mem = x.mem ∧ y.regs (hreg d 0) = base ∧ y.regs (hreg d 1) = x.regs (hreg d 1) ∧
        y.regs (hreg d 10) = w₁) ∧
      (Bounded (radix w₂) y regs ∧
        ∀ j, (value (radix w₂) y regs).testBit j =
          (decide (j < rem) && readBit base w₂ x.mem (pos + j))) ∧
      ∀ g : Fin (14 + d), 14 ≤ g.val → g ∉ regs → y.regs g = x.regs g := by
  have hwpos : 0 < w₂ := by omega
  induction regs generalizing pos rem x with
  | nil =>
    have hrz : rem = 0 := by simpa using hcap
    exact ⟨x, ExecBoundedExact.skip.within, ⟨rfl, hi.r0, rfl, hi.r10⟩,
      ⟨fun _ h => by simp at h, fun _ => by simp [value, hrz]⟩, fun _ _ _ => rfl⟩
  | cons reg gs ih =>
    simp only [List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hnodup hdisj
    set chunk := min rem (w₂ / 2)
    obtain ⟨x₄, hst, hi4, h41, h4q⟩ := limbStep_execBounded (Tmid := 31)
      (zeroC := .op (.const reg 0))
      (Q := fun x₄ => x₄.mem = x.mem ∧
        x₄.regs reg = BitPackedArray.readBitSlice base (pos / w₂) (pos % w₂) chunk w₂ x.mem ∧
        ∀ g : Fin (14 + d), 14 ≤ g.val → g ≠ reg → x₄.regs g = x.regs g)
      hw₂ hend hfit hi
      (fun hrz => ⟨(x.set (hreg d 4) 0).set reg 0, ExecBounded.const (fits_zero w₂),
        by grind, rfl, by simp [chunk, hrz, BitPackedArray.readBitSlice], by grind⟩)
      fun hrem x₁ hi₁ h1m _ h19 _ => by
        obtain ⟨h13, h15⟩ := hi₁.cur hrem
        obtain ⟨z, hz, hpz⟩ := readSliceCode_spec (by omega)
          (hi₁.bdd.comap (embed10 d)) h13 h15 h19 fun hk =>
            sliceBounds_of_interval hwpos hk (by omega) hfit
        let x₂ := z.extend (embed10 d) x₁
        have hstep := (hz.rename (embed10_inj d)).seq (ExecBounded.copy (d := reg) (s := hreg d 2))
        refine ⟨x₂.set reg (x₂.regs (hreg d 2)), hstep,
          hi₁.of_regs (hstep.bounded hi₁.bdd) (by grind [hi₁.r0, hpz.r0])
            (fun _ => ⟨by grind [hpz.r3], by grind [hpz.r5]⟩) (fun _ _ => by grind),
          by grind [hpz.r1], fun x₄ h4m h4f => ⟨h4m.trans (hpz.mem.trans h1m),
            (by grind : x₄.regs reg = z.regs 2).trans (by rw [hpz.r2, Data.comap_mem, h1m]),
            by grind⟩⟩
    obtain ⟨h4m, h4r, h4hi⟩ := h4q
    obtain ⟨y, hy, hyr, hyb, hyf⟩ := ih hdisj.2 hnodup.2
      (by grind [List.length_cons, Nat.add_one_mul]) (by omega) hi4
    obtain ⟨hym, hy0, hy1, hy10⟩ := hyr
    have hyr := (hyf reg hdisj.1 hnodup.1).trans h4r
    have hreg_lt : y.regs reg < 2 ^ (w₂ / 2) :=
      hyr ▸ (BitPackedArray.readBitSlice_lt _ _ _ _ _ _).trans_le
        (Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _))
    refine ⟨y, (hst.seq hy).mono (by grind [List.length_cons]),
      ⟨hym.trans h4m, hy0, hy1.trans h41, hy10⟩,
      ⟨fun g hg => (List.mem_cons.mp hg).elim (· ▸ hreg_lt) (hyb.1 g), fun j => ?_⟩,
      fun g hg hn => (hyf g hg (List.not_mem_of_not_mem_cons hn)).trans
        (h4hi g hg (List.ne_of_not_mem_cons hn))⟩
    rw [Multiword.value_cons, radix, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hreg_lt,
      ← radix, hyb.2, h4m, hyr, testBit_readBitSlice_eq hwpos (by omega)]
    split_ifs with hj
    · simp [show (j < chunk ↔ j < rem) by omega]
    · by_cases hjr : j < rem <;>
        simp [hjr, show j - w₂ / 2 < rem - min rem (w₂ / 2) ↔ j < rem by omega,
          show j < rem → pos + min rem (w₂ / 2) + (j - w₂ / 2) = pos + j by omega]

private theorem writeLimbs_execBounded {d base S w₁ w₂ : ℕ} (regs : List (Fin (14 + d)))
    (hw₂ : 2 ≤ w₂) (hdisj : ∀ g ∈ regs, 14 ≤ g.val)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) {pos rem : ℕ} (hcap : rem ≤ regs.length * (w₂ / 2))
    (hend : pos + rem ≤ S * w₁) {x : Data (14 + d)} (hi : LimbInv d base w₁ w₂ pos rem x)
    (hbd : Bounded (radix w₂) x regs) :
    ∃ y : Data (14 + d),
      ExecBounded w₂ (base + packedWords S w₁ w₂) (seqLimbs (writeLimbStep d) regs) x y
        (61 * regs.length) ∧
      ((∀ a, a < base ∨ base + packedWords S w₁ w₂ ≤ a → y.mem a = x.mem a) ∧
        ∀ bit, readBit base w₂ y.mem bit =
          if pos ≤ bit ∧ bit < pos + rem then (value (radix w₂) x regs).testBit (bit - pos)
          else readBit base w₂ x.mem bit) ∧
      (y.regs (hreg d 0) = base ∧ y.regs (hreg d 1) = x.regs (hreg d 1) ∧
        y.regs (hreg d 10) = w₁) ∧
      ∀ g : Fin (14 + d), 14 ≤ g.val → y.regs g = x.regs g := by
  have hwpos : 0 < w₂ := by omega
  induction regs generalizing pos rem x with
  | nil =>
    have hrz : rem = 0 := by simpa using hcap
    exact ⟨x, ExecBoundedExact.skip.within,
      ⟨fun _ _ => rfl, fun _ => by rw [hrz, Nat.add_zero, ite_eq_right (by omega)]⟩,
      ⟨hi.r0, rfl, hi.r10⟩, fun _ _ => rfl⟩
  | cons reg gs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hdisj
    have hreg_lt : x.regs reg < 2 ^ (w₂ / 2) := hbd reg (by simp)
    set chunk := min rem (w₂ / 2)
    obtain ⟨x₄, hst, hi4, h41, h4q⟩ := limbStep_execBounded (Tmid := 41) (zeroC := .skip)
      (Q := fun x₄ =>
        x₄.mem = BitPackedArray.writeBitSlice base (pos / w₂) (pos % w₂) chunk w₂ x.mem
          (x.regs reg) ∧
        ∀ g : Fin (14 + d), 14 ≤ g.val → x₄.regs g = x.regs g)
      hw₂ hend hfit hi
      (fun hrz => ⟨x.set (hreg d 4) 0, ExecBoundedExact.skip.within.mono (by omega),
        by grind, by simp [chunk, hrz, BitPackedArray.writeBitSlice], by grind⟩)
      fun hrem x₁ hi₁ h1m _ h19 h1hi => by
        obtain ⟨h13, h15⟩ := hi₁.cur hrem
        let x₂ := x₁.set (hreg d 2) (x₁.regs reg)
        obtain ⟨z, hz, hpz⟩ := writeSliceCode_spec
          (base := base) (wOff := pos / w₂) (bOff := pos % w₂) (k := chunk) (by omega)
          ((hi₁.bdd.set (i := hreg d 2) (hi₁.bdd.1 reg)).comap (embed10 d))
          (by simpa [Data.comap_regs, embed10, hreg] using h1hi reg hdisj.1)
          (by grind) (by grind) (by grind) fun hk =>
            sliceBounds_of_interval hwpos hk (by omega) hfit
        have hstep := ExecBounded.copy.seq (hz.rename (embed10_inj d))
        exact ⟨z.extend (embed10 d) x₂, hstep,
          hi₁.of_regs (hstep.bounded hi₁.bdd) (by grind [hi₁.r0, hpz.r0])
            (fun _ => ⟨by grind [hpz.r3], by grind [hpz.r5]⟩) (fun _ _ => by grind),
          by grind [hpz.r1], fun x₄ h4m h4f =>
          ⟨by rw [h4m, Data.extend_mem, hpz.mem, Data.comap_mem, Data.set_mem, h1m], by grind⟩⟩
    obtain ⟨h4m, h4hi⟩ := h4q
    obtain ⟨y, hy, hym, hyr, hyhi⟩ := ih hdisj.2 (by grind [List.length_cons, Nat.add_one_mul])
      (by omega) hi4 fun g hg => h4hi g (hdisj.2 g hg) ▸ hbd g (by simp [hg])
    obtain ⟨hy0, hy1, hy10⟩ := hyr
    have h4out : ∀ a, a < base ∨ base + packedWords S w₁ w₂ ≤ a → x₄.mem a = x.mem a := by
      rintro a (ha | ha)
      · have := Nat.le_add_right base (pos / w₂)
        exact h4m ▸ BitPackedArray.writeBitSlice_outside (by omega) (by omega)
      · obtain ⟨_, _, hex⟩ := hst
        exact hex.mem_eq_of_ge ha
    refine ⟨y, (hst.seq hy).mono (by grind [List.length_cons]),
      ⟨fun a ha => (hym.1 a ha).trans (h4out a ha), fun bit => ?_⟩,
      ⟨hy0, hy1.trans h41, hy10⟩, fun g hg => (hyhi g hg).trans (h4hi g hg)⟩
    rw [hym.2, h4m, Multiword.value_congr fun g hg => h4hi g (hdisj.2 g hg),
      readBit_writeBitSlice (Nat.mod_lt pos hwpos) (by omega),
      Nat.div_add_mod', Multiword.value_cons, radix,
      Nat.add_comm (x.regs reg), Nat.testBit_two_pow_mul_add _ hreg_lt]
    split_ifs <;> first | exact congrArg (value (radix w₂) x gs).testBit (by omega) | rfl | omega

/-- `readWordLimbsCode d` executes in at most `51 * d + 18` instructions under the tight frontier
`base + packedWords S w₁ w₂`, populating `limbRegs d` with bounded little-endian
`Multiword.radix w₂` digits whose value equals `readWord base w₁ w₂ x.mem idx`. -/
theorem readWordLimbsCode_execBounded {d base S w₁ w₂ idx : ℕ} {x : Data (14 + d)}
    (hw₂ : 2 ≤ w₂) (hcap : w₁ ≤ d * (w₂ / 2)) (hidx : idx < S)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (hx : x.Bounded w₂)
    (hr0 : x.regs (Fin.castAdd d 0) = base) (hr1 : x.regs (Fin.castAdd d 1) = idx)
    (hr10 : x.regs (Fin.castAdd d 10) = w₁) :
    ∃ y : Data (14 + d),
      ExecBounded w₂ (base + packedWords S w₁ w₂) (readWordLimbsCode d) x y (51 * d + 18) ∧
      y.mem = x.mem ∧ y.regs (Fin.castAdd d 0) = base ∧ y.regs (Fin.castAdd d 1) = idx ∧
      y.regs (Fin.castAdd d 10) = w₁ ∧
      Bounded (radix w₂) y (limbRegs d) ∧
      value (radix w₂) y (limbRegs d) = readWord base w₁ w₂ x.mem idx := by
  obtain ⟨x₁, hs, hp1⟩ := limbsSetup_execBounded hw₂ hidx hfit hx hr0 hr1 hr10
  obtain ⟨y, hy, hyr, hyb, -⟩ := readLimbs_execBounded (limbRegs d) hw₂
    (by grind) (limbRegs_nodup d) hfit (by simpa [limbRegs] using hcap) (by stride_omega) hp1.inv
  obtain ⟨hym, hy0, hy1, hy10⟩ := hyr
  exact ⟨y, (hs.seq hy).mono (by grind), hym.trans hp1.mem, hy0, hy1.trans hp1.r1,
    hy10, hyb.1, Nat.eq_of_testBit_eq fun j =>
      (hyb.2 j).trans (hp1.mem ▸ (testBit_readWord base w₁ w₂ x.mem idx j).symm)⟩

/-- `writeWordLimbsCode d` executes in at most `61 * d + 18` instructions under the tight frontier
`base + packedWords S w₁ w₂`, writing `writeWord base w₁ w₂ x.mem idx (value (radix w₂) x
(limbRegs d))` while preserving registers `0, 1, 10` and every limb register in `limbRegs d`. -/
theorem writeWordLimbsCode_execBounded {d base S w₁ w₂ idx : ℕ} {x : Data (14 + d)}
    (hw₂ : 2 ≤ w₂) (hcap : w₁ ≤ d * (w₂ / 2)) (hidx : idx < S)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (hx : x.Bounded w₂)
    (hbd : Bounded (radix w₂) x (limbRegs d))
    (hr0 : x.regs (Fin.castAdd d 0) = base) (hr1 : x.regs (Fin.castAdd d 1) = idx)
    (hr10 : x.regs (Fin.castAdd d 10) = w₁) :
    ∃ y : Data (14 + d),
      ExecBounded w₂ (base + packedWords S w₁ w₂) (writeWordLimbsCode d) x y (61 * d + 18) ∧
      y.mem = writeWord base w₁ w₂ x.mem idx (value (radix w₂) x (limbRegs d)) ∧
      y.regs (Fin.castAdd d 0) = base ∧ y.regs (Fin.castAdd d 1) = idx ∧
      y.regs (Fin.castAdd d 10) = w₁ ∧
      ∀ i : Fin d, y.regs (Fin.natAdd 14 i) = x.regs (Fin.natAdd 14 i) := by
  have hwpos : 0 < w₂ := by omega
  obtain ⟨x₁, hs, hp1⟩ := limbsSetup_execBounded hw₂ hidx hfit hx hr0 hr1 hr10
  obtain ⟨y, hy, hym, hyr, hyhi⟩ := writeLimbs_execBounded (limbRegs d) hw₂
    (by grind) hfit (by simpa [limbRegs] using hcap) (by stride_omega) hp1.inv
    fun g hg => hp1.hi_eq g (by grind) ▸ hbd g hg
  obtain ⟨hy0, hy1, hy10⟩ := hyr
  have hval : value (radix w₂) x₁ (limbRegs d) = value (radix w₂) x (limbRegs d) :=
    Multiword.value_congr fun g hg => hp1.hi_eq g (by grind)
  have hrun : ExecBounded w₂ (base + packedWords S w₁ w₂) (writeWordLimbsCode d) x y
      (61 * d + 18) := (hs.seq hy).mono (by grind)
  have hybdd := hrun.bounded hx
  refine ⟨y, hrun, funext fun a => ?_, hy0, hy1.trans hp1.r1, hy10,
    fun i => (hyhi _ (by simp)).trans (hp1.hi_eq _ (by simp))⟩
  by_cases ha : base ≤ a ∧ a < base + packedWords S w₁ w₂
  · refine Nat.eq_of_testBit_eq fun b => ?_
    by_cases hb : b < w₂
    · set bit := (a - base) * w₂ + b
      have hr (m : ℕ → ℕ) : readBit base w₂ m bit = (m a).testBit b := by
        rw [readBit_eq_testBit hwpos, show bit / w₂ = a - base by stride_omega,
          show bit % w₂ = b by stride_omega, Nat.add_sub_cancel' ha.1]
      rw [← hr y.mem, ← hr _, hym.2, hp1.mem, hval, readBit_writeWord hwpos, Nat.add_one_mul]
    · have hpow : 2 ^ w₂ ≤ 2 ^ b := Nat.pow_le_pow_right two_pos (Nat.not_lt.mp hb)
      rw [Nat.testBit_eq_false_of_lt ((hybdd.2 a).trans_le hpow),
        Nat.testBit_eq_false_of_lt ((writeWord_lt_two_pow hwpos idx _ (hx.2 a)).trans_le hpow)]
  · rw [hym.1 a (by omega), hp1.mem, writeWord_outside hwpos x.mem hidx _ (by omega)]

/-! ## Section 4: Packed-end address and tail-masking helpers (`Code .exact 10`) -/

/-- Runtime-width register-only routine computing the boundary word, bit remainder, and tight end
address `base + packedWords N w₁ w₂` on `Data 10`. Inputs: `reg 0 = base`, `reg 1 = N`,
`reg 9 = w₁`. Outputs: `reg 3 = base + (N * w₁) / w₂`, `reg 5 = (N * w₁) % w₂`,
`reg 6 = base + packedWords N w₁ w₂`. Executes `Op.exactWidth`. -/
def packedEndCode : Code .exact 10 :=
  .seq wideOffsetCode <|
  .seq (.op (.const 4 0)) <|
  .seq (.op (.copy 6 3)) <|
  .branch (.lt 4 5)
    (.seq (.op (.const 4 1)) (.op (.exactBin .add 6 6 4)))
    .skip

private def maskTailBody : Code .exact 10 :=
  .seq (.op (.load 7 3)) <|
  .seq (.op (.exactBin .and 7 7 6)) <|
  .op (.store 3 7)

/-- Conditionally clears the high `w₂ - rem` bits of the boundary word at `reg 3` when
`reg 5 = rem` is nonzero, performing no memory accesses when `rem = 0`. -/
def maskTailCode : Code .exact 10 :=
  .seq (.op (.const 4 0)) <|
  .branch (.lt 4 5)
    (.seq
      (.seq (.op (.const 6 1)) <|
      .seq (.op (.exactBin .shiftLeft 6 6 5)) <|
      .seq (.op (.const 4 1)) (.op (.exactBin .sub 6 6 4)))
      maskTailBody)
    .skip

/-- Pure memory update zeroing trailing bits `[N * w₁, packedWords N w₁ w₂ * w₂)` anchored at
`base` when `(N * w₁) % w₂ ≠ 0`, and leaving `mem` unchanged otherwise. -/
def clearTailMem (base N w₁ w₂ : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let rem := (N * w₁) % w₂
  if 0 < rem then
    Function.update mem (base + (N * w₁) / w₂) (mem (base + (N * w₁) / w₂) &&& (2 ^ rem - 1))
  else
    mem

/-- `clearTailMem` leaves words outside `[base, base + packedWords N w₁ w₂)` untouched, preserves
per-word boundedness and every bit below `N * w₁`, and establishes `TrailingZero`. -/
theorem clearTailMem_spec {base N w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (mem : ℕ → ℕ) :
    (∀ addr, addr < base → clearTailMem base N w₁ w₂ mem addr = mem addr) ∧
    (∀ addr, base + packedWords N w₁ w₂ ≤ addr → clearTailMem base N w₁ w₂ mem addr = mem addr) ∧
    (∀ addr, mem addr < 2 ^ w₂ → clearTailMem base N w₁ w₂ mem addr < 2 ^ w₂) ∧
    (∀ bit < N * w₁, readBit base w₂ (clearTailMem base N w₁ w₂ mem) bit =
      readBit base w₂ mem bit) ∧
    TrailingZero base N w₁ w₂ (clearTailMem base N w₁ w₂ mem) := by
  dsimp only [clearTailMem]
  set rem := (N * w₁) % w₂
  split_ifs with hrem
  · have hend : packedWords N w₁ w₂ = (N * w₁) / w₂ + 1 := by
      rw [packedWords_eq_div_add_ite hw₂, ite_eq_right (by omega)]
    refine ⟨fun a ha => by update_simp [Nat.zero_le ((N * w₁) / w₂)],
      fun a ha => by update_simp,
      fun a ha => ?_, fun bit hbit => ?_, fun bit hlo hhi => ?_⟩
    · rcases eq_or_ne a (base + (N * w₁) / w₂) with rfl | hne
      · update_simp
        exact (Nat.and_two_pow_sub_one_lt _ _).trans_le
          (Nat.pow_le_pow_right two_pos (Nat.le_of_lt (Nat.mod_lt _ hw₂)))
      · update_simp
        exact ha
    · rw [readBit_eq_testBit hw₂, readBit_eq_testBit hw₂]
      rcases eq_or_ne (bit / w₂) ((N * w₁) / w₂) with hq | hq
      · simp [hq, show bit % w₂ < rem by stride_omega]
      · update_simp
    · rw [readBit_eq_testBit hw₂]
      rw [hend, Nat.add_one_mul] at hhi
      simp [show bit / w₂ = (N * w₁) / w₂ by stride_omega,
        show ¬bit % w₂ < rem by stride_omega]
  · refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ ha => ha, fun _ _ => rfl,
      fun bit hlo hhi => ?_⟩
    have hpe : packedWords N w₁ w₂ = (N * w₁) / w₂ := by
      rw [packedWords_eq_div_add_ite hw₂, ite_eq_left (by omega), Nat.add_zero]
    rw [hpe] at hhi
    stride_omega

/-- Clearing the tail at `N` leaves every logical word `i < N` unchanged. -/
theorem readWord_clearTailMem_eq {base N w₁ w₂ i : ℕ} (hw₂ : 0 < w₂) (mem : ℕ → ℕ) (hi : i < N) :
    readWord base w₁ w₂ (clearTailMem base N w₁ w₂ mem) i = readWord base w₁ w₂ mem i := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_readWord, testBit_readWord]
  by_cases hj : j < w₁
  · obtain ⟨_, _, _, hbit, _⟩ := clearTailMem_spec (base := base) (N := N) (w₁ := w₁) hw₂ mem
    simp only [hj, decide_true, Bool.true_and]
    exact hbit (i * w₁ + j) (by stride_omega)
  · simp [hj]

/-- `packedEndCode` executes in at most `18` instructions under any frontier `L` (no memory access)
whenever `base + packedWords N w₁ w₂` fits in `w₂` bits, preserving `mem` and registers `0`, `1`,
and `9`. -/
theorem packedEndCode_execBounded {base N w₁ w₂ L : ℕ} {x : Data 10} (hw₂ : 0 < w₂)
    (hx : x.Bounded w₂) (hr0 : x.regs 0 = base) (hr1 : x.regs 1 = N) (hr9 : x.regs 9 = w₁)
    (hfit : Fits w₂ (base + packedWords N w₁ w₂)) :
    ∃ y : Data 10, ExecBounded w₂ L packedEndCode x y 18 ∧ y.mem = x.mem ∧
      y.regs 0 = base ∧ y.regs 1 = N ∧ y.regs 9 = w₁ ∧
      y.regs 3 = base + (N * w₁) / w₂ ∧ y.regs 5 = (N * w₁) % w₂ ∧
      y.regs 6 = base + packedWords N w₁ w₂ := by
  have hpe := packedWords_eq_div_add_ite (S := N) (w₁ := w₁) hw₂
  have hfit_div : Fits w₂ (base + wideWordOffset w₁ w₂ N) := by
    rw [wideWordOffset_eq_mul_div hw₂]
    have : base + N * w₁ / w₂ ≤ base + packedWords N w₁ w₂ := by
      rw [hpe]
      omega
    fits
  obtain ⟨x₁, h1, hp1⟩ :=
    wideOffsetCode_execBounded (L := L) hw₂ hx hr0 hr1 hr9 hfit_div
  have h1f : Fits w₂ 1 := Nat.one_lt_two_pow (by omega)
  unfold packedEndCode
  refine execBounded_seq_exists (T₂ := 5) h1 ?_ (by decide)
  refine ExecBounded.exists_of_wp_regOnly (by decide) ?_
  wram_exec [hp1.r3, hp1.r5, h1f]
  · wram_simp [hp1.mem, hp1.r0, hp1.r1, hp1.r9, hp1.r3, hp1.r5]
    rw [hpe, ite_eq_right (by omega), Nat.add_assoc]
  · wram_simp [hp1.mem, hp1.r0, hp1.r1, hp1.r9, hp1.r3, hp1.r5]
    rw [hpe, ite_eq_left (by omega), Nat.add_zero]
  · exact hfit.of_le (by
      rw [hpe, ite_eq_right (by omega)]
      omega)

/-- `maskTailCode` executes in at most `9` instructions under frontier
`base + packedWords N w₁ w₂`, realizing `clearTailMem` while preserving registers `0` and `9`. -/
theorem maskTailCode_execBounded {base N w₁ w₂ : ℕ} {x : Data 10} (hw₂ : 0 < w₂) (hx : x.Bounded w₂)
    (hr3 : x.regs 3 = base + (N * w₁) / w₂) (hr5 : x.regs 5 = (N * w₁) % w₂) :
    ∃ y : Data 10, ExecBounded w₂ (base + packedWords N w₁ w₂) maskTailCode x y 9 ∧
      y.mem = clearTailMem base N w₁ w₂ x.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 9 = x.regs 9 := by
  have h0 : ExecBounded (B := .exact) w₂ (base + packedWords N w₁ w₂)
      (.op (.const 4 0)) x (x.set 4 0) 1 := ExecBounded.const (fits_zero w₂)
  set rem := (N * w₁) % w₂
  unfold maskTailCode
  by_cases hrem : 0 < rem
  · have hpow : Fits w₂ (2 ^ rem) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.mod_lt _ hw₂)
    have h1f : Fits w₂ 1 := Nat.one_lt_two_pow (by omega)
    have hbd : base + (N * w₁) / w₂ < base + packedWords N w₁ w₂ := by
      have := packedWords_eq_div_add_ite (S := N) (w₁ := w₁) hw₂
      rw [ite_eq_right (by omega)] at this
      omega
    have hm_fit : Fits w₂ (x.mem (base + (N * w₁) / w₂)) := hx.2 _
    refine execBounded_seq_exists (T₂ := 8) h0
      (execBounded_branch_pos_exists (T := 7) (by simp [Cond.Holds, hr5, rem, hrem]) ?_) (by decide)
    unfold maskTailBody
    wram_exec bounded [hr3, hr5, h1f, hpow, hm_fit, hbd, Nat.one_shiftLeft,
      Nat.one_le_two_pow, clearTailMem, rem, hrem, Nat.and_two_pow_sub_one_eq_mod]
  · exact ⟨x.set 4 0, (h0.seq (ExecBounded.branch_neg (by simp [Cond.Holds, hr5, rem, hrem])
      ExecBoundedExact.skip.within)).mono (by omega), by simp [clearTailMem, rem, hrem], by simp,
      by simp⟩

end Cslib.WordRAM.WordSize
