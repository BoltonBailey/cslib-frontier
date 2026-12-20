/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.NatSqrt
public import CslibFrontier.Computability.WordRAM.Power
public import CslibFrontier.Computability.WordRAM.Signed.Arithmetic
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Tactic.WramOmega.Init
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structured `Basis.standard` Word-RAM rectangular butterfly program and shared frames

Defines the deterministic (`Code.IsRandFree`), width-oblivious (`¬Code.ReadsWidth`), caller-safe
`Basis.standard` structured Word-RAM subroutine `code` implementing the signed-integer rectangular
matrix multiplication butterfly of `RectSignedButterfly.Model`, together with its register
conventions, scratch-buffer layout, width-envelope fit lemmas, and signed-arithmetic wrappers.

## Main definitions

* `RectCallFrame`, `rectButterflySpace`, `rectButterflyWidth`: caller frame, contiguous scratch
  size, and physical word-width threshold.
* `rN`, `rD`, `rLevel`, `rLeftPtr`, `rRightPtr`, `rOutPtr`, `rScratchPtr`: caller argument
  registers `9..15`.
* `HoldsRectArgs`: register precondition passing a `RectCallFrame` in registers `9..15`.
* `code`: deterministic, width-oblivious `Code Basis.standard 48` butterfly subroutine.

## Main results

* `isRandFree_code`, `not_readsWidth_code`, `preserves_code_args`: determinism,
  width-obliviousness, and preservation of caller argument registers `9..15`.

## References

* Original `Cslib.WordRAM` realization of the Schönhage rectangular butterfly
  ([Schönhage][Schonhage1981]; [AlmanWilliams2026, Section 2]).
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.Algorithms.WordRAM

/-! ### Call-frame descriptor and space/width envelopes -/

/-- Caller frame and flat row-major pointer descriptor for `N × D` by `D × N` signed MM. -/
structure RectCallFrame where
  /-- Outer matrix dimension `N` (`≤ rectMMBlockSize level`). -/
  n : ℕ
  /-- Inner contraction dimension `D` (`≤ 4 ^ level`). -/
  d : ℕ
  /-- Recursive tensor level `k` (`10 * k` Kronecker butterfly stages). -/
  level : ℕ
  /-- Base memory address of the left `N × D` input matrix. -/
  leftPtr : ℕ
  /-- Base memory address of the right `D × N` input matrix. -/
  rightPtr : ℕ
  /-- Base memory address of the `N × N` output matrix. -/
  outPtr : ℕ
  /-- Base memory address of the scratch buffer region. -/
  scratchPtr : ℕ
  /-- Upper bound on absolute entries of the left input matrix. -/
  maxAbsLeft : ℕ
  /-- Upper bound on absolute entries of the right input matrix. -/
  maxAbsRight : ℕ
  deriving DecidableEq, Repr

/-- Contiguous scratch words required past `scratchPtr`. -/
@[expose, wram_arith] def rectButterflySpace (n k : ℕ) : ℕ :=
  4 * 10 ^ (10 * k) + 3 * n * (4 ^ k) + n ^ 2 + 64

/-- Combined address and leaf-magnitude envelope inside `rectButterflyWidth`. -/
@[expose, wram_arith] def Internal.widthEnv (f : RectCallFrame) : ℕ :=
  f.leftPtr + f.rightPtr + f.outPtr + f.scratchPtr + rectButterflySpace f.n f.level +
    7 ^ (20 * f.level) * 10 ^ (10 * f.level) * (f.maxAbsLeft + 1) * (f.maxAbsRight + 1) + 4

/-- Physical word-width threshold covering addresses and `(7^L)^2 * 10^L` leaf growth. -/
@[expose] def rectButterflyWidth (f : RectCallFrame) : ℕ :=
  64 + 2 * Nat.clog 2 (Internal.widthEnv f)

/-! ### Caller argument registers -/

/-- Matrix dimension `n` argument register. -/
abbrev rN : Fin 48 := ⟨9, by decide⟩
/-- Inner dimension `d` argument register. -/
abbrev rD : Fin 48 := ⟨10, by decide⟩
/-- Tensor-power level `k` argument register. -/
abbrev rLevel : Fin 48 := ⟨11, by decide⟩
/-- Base address of row-major `n × d` left input matrix. -/
abbrev rLeftPtr : Fin 48 := ⟨12, by decide⟩
/-- Base address of row-major `d × n` right input matrix. -/
abbrev rRightPtr : Fin 48 := ⟨13, by decide⟩
/-- Base address of row-major `n × n` output matrix. -/
abbrev rOutPtr : Fin 48 := ⟨14, by decide⟩
/-- Base address of contiguous scratch region. -/
abbrev rScratchPtr : Fin 48 := ⟨15, by decide⟩

namespace Internal

/-! ### Internal register aliases -/

/-- Register `16`: total stage count `L = 10 * level`. -/
abbrev rL : Fin 48 := ⟨16, by decide⟩
/-- Register `17`: `2 ^ L`. -/
abbrev rPow2 : Fin 48 := ⟨17, by decide⟩
/-- Register `18`: `7 ^ L`. -/
abbrev rPow7 : Fin 48 := ⟨18, by decide⟩
/-- Register `19`: `10 ^ L`. -/
abbrev rPow10 : Fin 48 := ⟨19, by decide⟩
/-- Register `20`: `3 ^ (9 * level)`. -/
abbrev rPow3 : Fin 48 := ⟨20, by decide⟩
/-- Register `21`: base pointer of scratch buffer `0`. -/
abbrev rBuf0 : Fin 48 := ⟨21, by decide⟩
/-- Register `22`: base pointer of scratch buffer `1`. -/
abbrev rBuf1 : Fin 48 := ⟨22, by decide⟩
/-- Register `23`: base pointer of scratch buffer `2`. -/
abbrev rBuf2 : Fin 48 := ⟨23, by decide⟩
/-- Register `24`: base pointer of the Hamming-shell mask lookup table. -/
abbrev rMaskTbl : Fin 48 := ⟨24, by decide⟩
/-- Register `25`: integer square root `s` of the shell count. -/
abbrev rS : Fin 48 := ⟨25, by decide⟩
/-- Register `26`: `s ^ 2`. -/
abbrev rS2 : Fin 48 := ⟨26, by decide⟩

/-- Register `27`: outer loop index `i`. -/
abbrev rI : Fin 48 := ⟨27, by decide⟩
/-- Register `28`: inner loop index `j`. -/
abbrev rJ : Fin 48 := ⟨28, by decide⟩
/-- Register `29`: primary temporary register. -/
abbrev rTmp : Fin 48 := ⟨29, by decide⟩
/-- Register `30`: secondary temporary register. -/
abbrev rTmp2 : Fin 48 := ⟨30, by decide⟩
/-- Register `31`: tertiary temporary register. -/
abbrev rTmp3 : Fin 48 := ⟨31, by decide⟩
/-- Register `32`: primary memory address register. -/
abbrev rAddr : Fin 48 := ⟨32, by decide⟩
/-- Register `33`: secondary memory address register. -/
abbrev rAddr2 : Fin 48 := ⟨33, by decide⟩
/-- Register `34`: Hamming-weight accumulator. -/
abbrev rWt : Fin 48 := ⟨34, by decide⟩
/-- Register `35`: bitmask accumulator. -/
abbrev rMask : Fin 48 := ⟨35, by decide⟩
/-- Register `36`: current bit-power `2 ^ j`. -/
abbrev rBitPow : Fin 48 := ⟨36, by decide⟩
/-- Register `37`: base-3 row-digit accumulator. -/
abbrev rI0 : Fin 48 := ⟨37, by decide⟩
/-- Register `38`: base-3 place-value accumulator. -/
abbrev rPow3Acc : Fin 48 := ⟨38, by decide⟩
/-- Register `39`: inner-index / column-digit accumulator. -/
abbrev rQ : Fin 48 := ⟨39, by decide⟩
/-- Register `40`: base-4 place-value accumulator. -/
abbrev rPow4Acc : Fin 48 := ⟨40, by decide⟩
/-- Register `41`: current extracted radix digit. -/
abbrev rDig : Fin 48 := ⟨41, by decide⟩
/-- Register `42`: loaded/packed signed matrix entry. -/
abbrev rVal : Fin 48 := ⟨42, by decide⟩
/-- Register `43`: scratch constant/temp register `0`. -/
abbrev rT0 : Fin 48 := ⟨43, by decide⟩
/-- Register `44`: scratch constant/temp register `1`. -/
abbrev rT1 : Fin 48 := ⟨44, by decide⟩
/-- Register `45`: scratch constant/temp register `2`. -/
abbrev rT2 : Fin 48 := ⟨45, by decide⟩
/-- Register `46`: scratch constant/temp register `3`. -/
abbrev rT3 : Fin 48 := ⟨46, by decide⟩
/-- Register `47`: scratch constant/temp register `4`. -/
abbrev rT4 : Fin 48 := ⟨47, by decide⟩

/-- Butterfly alias for stage counter (`rI`). -/
abbrev rStage : Fin 48 := rI
/-- Butterfly alias for stride register (`rJ`). -/
abbrev rStride : Fin 48 := rJ
/-- Butterfly alias for high-block count (`rTmp`). -/
abbrev rNumHi : Fin 48 := rTmp
/-- Butterfly alias for high-block index (`rTmp2`). -/
abbrev rHi : Fin 48 := rTmp2
/-- Butterfly alias for low-offset index (`rTmp3`). -/
abbrev rLo : Fin 48 := rTmp3
/-- Butterfly alias for current source buffer pointer (`rAddr`). -/
abbrev rSrc : Fin 48 := rAddr
/-- Butterfly alias for current destination buffer pointer (`rAddr2`). -/
abbrev rDst : Fin 48 := rAddr2
/-- Butterfly alias for slice input cursor (`rWt`). -/
abbrev rInAddr : Fin 48 := rWt
/-- Butterfly alias for slice output cursor (`rMask`). -/
abbrev rOutAddr : Fin 48 := rMask
/-- Butterfly alias for slice lane `0` (`rBitPow`). -/
abbrev rV0 : Fin 48 := rBitPow
/-- Butterfly alias for slice lane `1` (`rI0`). -/
abbrev rV1 : Fin 48 := rI0
/-- Butterfly alias for slice lane `2` (`rPow3Acc`). -/
abbrev rV2 : Fin 48 := rPow3Acc
/-- Butterfly alias for slice lane `3` (`rQ`). -/
abbrev rV3 : Fin 48 := rQ
/-- Butterfly alias for slice lane `4` (`rPow4Acc`). -/
abbrev rV4 : Fin 48 := rPow4Acc
/-- Butterfly alias for slice lane `5` (`rDig`). -/
abbrev rV5 : Fin 48 := rDig
/-- Butterfly alias for slice lane `6` (`rVal`). -/
abbrev rV6 : Fin 48 := rVal
/-- Butterfly alias for slice signed accumulator (`rT0`). -/
abbrev rAcc : Fin 48 := rT0
/-- Butterfly alias for constant `1` (`rT1`). -/
abbrev rC1 : Fin 48 := rT1
/-- Butterfly alias for radix constant `7` (`rT2`). -/
abbrev rC2 : Fin 48 := rT2
/-- Butterfly alias for radix constant `10` (`rT3`). -/
abbrev rC3 : Fin 48 := rT3
/-- Butterfly alias for buffer-swap temporary (`rT4`). -/
abbrev rC4 : Fin 48 := rT4

/-! ### Structured phase blocks -/

/-- Signed Word-RAM addition `dst := a + b` via `Signed.add`. -/
@[expose] def signedAdd (dst a b : Fin 48) : Code .standard 48 := ram[
  left ← a; right ← b; ⟪Signed.add (r := 39)⟫; dst ← result ]

/-- Signed Word-RAM subtraction `dst := a - b` via `Signed.subtract`. -/
@[expose] def signedSub (dst a b : Fin 48) : Code .standard 48 := ram[
  left ← a; right ← b; ⟪Signed.subtract (r := 39)⟫; dst ← result ]

/-- Signed Word-RAM multiplication `dst := a * b` via `Signed.multiply`. -/
@[expose] def signedMul (dst a b : Fin 48) : Code .standard 48 := ram[
  left ← a; right ← b; ⟪Signed.multiply (r := 39)⟫; dst ← result ]

/-- Repeat `c` sequentially `n + 1` times. -/
@[expose] def repeatCode (c : Code .standard 48) : ℕ → Code .standard 48
  | 0 => c
  | n + 1 => .seq c (repeatCode c n)

/-- Phase 0 loop A: compute `2^L`, `7^L`, and `10^L`. -/
@[expose] def setupPowsLoop : Code .standard 48 := ram[
  while rI < rL do [
    rPow2 ← rPow2 * rT1;
    rPow7 ← rPow7 * rT2;
    rPow10 ← rPow10 * rT0;
    rI ← rI + rT3 ] ]

/-- Register map placing `Power.program` onto `(rPow3, rI, rT1, rTmp, rT3)` for `3^(9*level)`. -/
@[expose] def setupPow3Map : Fin 5 → Fin 48
  | 0 => rPow3
  | 1 => rI
  | 2 => rT1
  | 3 => rTmp
  | 4 => rT3

/-- `setupPow3Map` is injective. -/
theorem setupPow3Map_injective : Function.Injective setupPow3Map := by decide

/-- Phase 0 code: compute `L, 2^L, 7^L, 10^L, 3^(9*level)` and scratch buffer pointers. -/
@[expose] def setupCode : Code .standard 48 := ram[
  rT0 ← #10; rL ← rLevel * rT0;
  rPow2 ← #1; rPow7 ← #1; rPow10 ← #1;
  rT1 ← #2; rT2 ← #7; rT3 ← #1;
  rI ← #0;
  ⟪setupPowsLoop⟫;
  rT0 ← #9; rTmp ← rLevel * rT0;
  rT1 ← #3;
  ⟪Power.program.rename setupPow3Map⟫;
  rBuf0 ← rScratchPtr;
  rBuf1 ← rBuf0 + rPow10;
  rBuf2 ← rBuf1 + rPow10;
  rMaskTbl ← rBuf2 + rPow10 ]

/-- Phase 1 popcount inner loop: compute `rWt := population L rI`. -/
@[expose] def phase1PopCode : Code .standard 48 := ram[
  while rJ < rL do [
    rTmp2 ← rTmp % rT0;
    rWt ← rWt + rTmp2;
    rTmp ← rTmp / rT0;
    rJ ← rJ + rT1 ] ]

/-- Phase 1 table scan loop: populate `maskTbl[0..2^L)` and count valid masks in `rVal`. -/
@[expose] def phase1ScanCode : Code .standard 48 := ram[
  while rI < rPow2 do [
    rJ ← #0; rTmp ← rI; rWt ← #0;
    ⟪phase1PopCode⟫;
    rAddr ← rMaskTbl + rI;
    if rWt = rLevel then [
      *rAddr ← rVal;
      rVal ← rVal + rT1 ]
    else [
      *rAddr ← rPow2 ];
    rI ← rI + rT1 ] ]

/-- Register map placing `NatSqrt.program` onto `(rVal, rS, rTmp3, rTmp, rT1, rTmp2)`. -/
@[expose] def phase1SqrtMap : Fin 6 → Fin 48
  | 0 => rVal
  | 1 => rS
  | 2 => rTmp3
  | 3 => rTmp
  | 4 => rT1
  | 5 => rTmp2

/-- `phase1SqrtMap` is injective. -/
theorem phase1SqrtMap_injective : Function.Injective phase1SqrtMap := by decide

/-- Phase 1 code: populate the Hamming-shell table `maskTbl[0..2^L)` and compute `s, s^2`. -/
@[expose] def phase1MaskCode : Code .standard 48 := ram[
  rI ← #0; rVal ← #0;
  rT0 ← #2; rT1 ← #1;
  ⟪phase1ScanCode⟫;
  ⟪NatSqrt.program.rename phase1SqrtMap⟫;
  rS2 ← rS * rS ]

/-- Shared digit-splitting loop parameterized by its per-digit branch block. -/
@[expose] def decodeLoopCode (branch : Code .standard 48) : Code .standard 48 := ram[
  while rJ < rL do [
    rDig ← rTmp % rT0;
    rTmp ← rTmp / rT0;
    ⟪branch⟫;
    rBitPow ← rBitPow + rBitPow;
    rJ ← rJ + rT3 ] ]

/-- Initialize base-7 digit decoder accumulators (part A). -/
@[expose] def decode7InitA : Code .standard 48 := ram[
  rJ ← #0; rTmp ← rI;
  rWt ← #0; rMask ← #0; rBitPow ← #1;
  rI0 ← #0; rPow3Acc ← #1 ]

/-- Initialize base-7 digit decoder constants (part B). -/
@[expose] def decode7InitB : Code .standard 48 := ram[
  rQ ← #0; rPow4Acc ← #1;
  rT0 ← #7; rT1 ← #3; rT2 ← #4; rT3 ← #1 ]

/-- Process one base-7 digit into either `(i0, pow3)` or `(wt, mask, q, pow4)`. -/
@[expose] def decode7BranchCode : Code .standard 48 := ram[
  if rDig < rT1 then [
    rTmp2 ← rDig * rPow3Acc;
    rI0 ← rI0 + rTmp2;
    rPow3Acc ← rPow3Acc * rT1 ]
  else [
    rWt ← rWt + rT3;
    rMask ← rMask + rBitPow;
    rTmp2 ← rDig - rT1;
    rTmp2 ← rTmp2 * rPow4Acc;
    rQ ← rQ + rTmp2;
    rPow4Acc ← rPow4Acc * rT2 ] ]

/-- Decode a radix-7 index `rI < 7^L` into `(wt, mask, i0, q)`. -/
@[expose] def decode7Code : Code .standard 48 := ram[
  ⟪decode7InitA⟫;
  ⟪decode7InitB⟫;
  ⟪decodeLoopCode decode7BranchCode⟫ ]

/-- Look up a packed matrix entry (`X[row, q]` when `useMod = false`, `Y[q, col]` when
`useMod = true`), or `0` outside the valid shell. -/
@[expose] def packLookupCode (useMod : Bool) : Code .standard 48 := ram[
  rVal ← #0;
  if rWt = rLevel then [
    rAddr ← rMaskTbl + rMask;
    rTmp ← *rAddr;
    if rTmp < rS2 then [
      ⟪if useMod then ram[rTmp2 ← rTmp % rS] else ram[rTmp2 ← rTmp / rS]⟫;
      rTmp2 ← rTmp2 * rPow3;
      rTmp2 ← rTmp2 + rI0;
      if rTmp2 < rN then [
        if rQ < rD then [
          ⟪if useMod then
            ram[rAddr ← rQ * rN; rAddr ← rAddr + rTmp2; rAddr ← rRightPtr + rAddr]
          else
            ram[rAddr ← rTmp2 * rD; rAddr ← rAddr + rQ; rAddr ← rLeftPtr + rAddr]⟫;
          rVal ← *rAddr ]
        else [ rVal ← rVal ] ]
      else [ rVal ← rVal ] ]
    else [ rVal ← rVal ] ]
  else [ rVal ← rVal ] ]

/-- Phase 2 code: pack the left input matrix `X` into radix-7 buffer `buf0[0..7^L)`. -/
@[expose] def phase2PackLeftCode : Code .standard 48 := ram[
  rI ← #0;
  while rI < rPow7 do [
    ⟪decode7Code⟫;
    ⟪packLookupCode false⟫;
    rAddr ← rBuf0 + rI;
    *rAddr ← rVal;
    rT3 ← #1;
    rI ← rI + rT3 ] ]

/-- Phase 3 code: pack the right input matrix `Y` into radix-7 buffer `buf2[0..7^L)`. -/
@[expose] def phase3PackRightCode : Code .standard 48 := ram[
  rI ← #0;
  while rI < rPow7 do [
    ⟪decode7Code⟫;
    ⟪packLookupCode true⟫;
    rAddr ← rBuf2 + rI;
    *rAddr ← rVal;
    rT3 ← #1;
    rI ← rI + rT3 ] ]

/-- Load 7 strided entries starting at `rInAddr` into `rV0..rV6`. -/
@[expose] def load7Code : Code .standard 48 := ram[
  rV0 ← *rInAddr; rInAddr ← rInAddr + rStride;
  rV1 ← *rInAddr; rInAddr ← rInAddr + rStride;
  rV2 ← *rInAddr; rInAddr ← rInAddr + rStride;
  rV3 ← *rInAddr; rInAddr ← rInAddr + rStride;
  rV4 ← *rInAddr; rInAddr ← rInAddr + rStride;
  rV5 ← *rInAddr; rInAddr ← rInAddr + rStride;
  rV6 ← *rInAddr ]

/-- Store `reg` at `rOutAddr` and advance `rOutAddr` by `rStride`. -/
@[expose] def storeBump (reg : Fin 48) : Code .standard 48 := ram[
  *rOutAddr ← reg; rOutAddr ← rOutAddr + rStride ]

/-- Left `7 → 10` signed slice map matching `DenseRect.phiCoeff` (lane 9 computes
`-(v0 + v1 + v2)`). -/
@[expose] def leftSliceCode : Code .standard 48 := ram[
  ⟪load7Code⟫;
  ⟪signedAdd rAcc rV0 rV3⟫; ⟪storeBump rAcc⟫;
  ⟪signedAdd rAcc rV0 rV4⟫; ⟪storeBump rAcc⟫;
  ⟪storeBump rV0⟫;
  ⟪signedAdd rAcc rV1 rV5⟫; ⟪storeBump rAcc⟫;
  ⟪signedAdd rAcc rV1 rV6⟫; ⟪storeBump rAcc⟫;
  ⟪storeBump rV1⟫;
  ⟪signedSub rAcc rV2 rV3⟫; ⟪signedSub rAcc rAcc rV5⟫; ⟪storeBump rAcc⟫;
  ⟪signedSub rAcc rV2 rV4⟫; ⟪signedSub rAcc rAcc rV6⟫; ⟪storeBump rAcc⟫;
  ⟪storeBump rV2⟫;
  rAcc ← #0;
  ⟪signedSub rAcc rAcc rV0⟫; ⟪signedSub rAcc rAcc rV1⟫; ⟪signedSub rAcc rAcc rV2⟫;
  *rOutAddr ← rAcc ]

/-- Right `7 → 10` signed slice map matching `DenseRect.psiCoeff`. -/
@[expose] def rightSliceCode : Code .standard 48 := ram[
  ⟪load7Code⟫;
  ⟪signedAdd rAcc rV0 rV3⟫; ⟪storeBump rAcc⟫;
  ⟪signedAdd rAcc rV1 rV4⟫; ⟪storeBump rAcc⟫;
  ⟪signedSub rAcc rV2 rV3⟫; ⟪signedSub rAcc rAcc rV4⟫; ⟪storeBump rAcc⟫;
  ⟪signedAdd rAcc rV0 rV5⟫; ⟪storeBump rAcc⟫;
  ⟪signedAdd rAcc rV1 rV6⟫; ⟪storeBump rAcc⟫;
  ⟪signedSub rAcc rV2 rV5⟫; ⟪signedSub rAcc rAcc rV6⟫; ⟪storeBump rAcc⟫;
  ⟪storeBump rV0⟫;
  ⟪storeBump rV1⟫;
  ⟪storeBump rV2⟫;
  ⟪signedAdd rAcc rV0 rV1⟫; ⟪signedAdd rAcc rAcc rV2⟫;
  *rOutAddr ← rAcc ]

/-- Compute strided address `dst := baseReg + (rHi * radixReg * rStride + rLo)`. -/
@[expose] def loadStridedAddr (dst radixReg baseReg : Fin 48) : Code .standard 48 := ram[
  dst ← rHi * radixReg;
  dst ← dst * rStride;
  dst ← dst + rLo;
  dst ← baseReg + dst ]

/-- Shared 2-level `(rHi, rLo)` Kronecker butterfly loop over `rHi < rNumHi` and `rLo < rStride`. -/
@[expose] def kronHiLoop (loBody : Code .standard 48) : Code .standard 48 := ram[
  while rHi < rNumHi do [
    rLo ← #0;
    while rLo < rStride do [
      ⟪loBody⟫;
      rLo ← rLo + rC1 ];
    rHi ← rHi + rC1 ] ]

/-- Shared 3-level `(rStage, rHi, rLo)` Kronecker butterfly loop over `rStage < rL`. -/
@[expose] def kronStageLoop (divReg : Fin 48) (loBody postHi : Code .standard 48) :
    Code .standard 48 := ram[
  while rStage < rL do [
    rNumHi ← rNumHi / divReg;
    rHi ← #0;
    ⟪kronHiLoop loBody⟫;
    ⟪postHi⟫;
    rStride ← rStride * rC3;
    rStage ← rStage + rC1 ] ]

/-- Inner `(hi, lo)` body of one `7 → 10` butterfly stage. -/
@[expose] def kron7to10LoBody (slice : Code .standard 48) : Code .standard 48 := ram[
  ⟪loadStridedAddr rInAddr rC2 rSrc⟫;
  ⟪loadStridedAddr rOutAddr rC3 rDst⟫;
  ⟪slice⟫ ]

/-- `L`-stage `7 → 10` Kronecker butterfly applying `slice` from `initSrc` using `rBuf1`. -/
@[expose] def kron7to10Code (slice : Code .standard 48) (initSrc : Fin 48) : Code .standard 48 :=
  ram[
    rSrc ← initSrc; rDst ← rBuf1;
    rStage ← #0; rStride ← #1; rNumHi ← rPow7;
    rC1 ← #1; rC2 ← #7; rC3 ← #10;
    ⟪kronStageLoop rC2 (kron7to10LoBody slice) ram[rC4 ← rSrc; rSrc ← rDst; rDst ← rC4]⟫ ]

/-- Phase 4 code: left `7 → 10` Kronecker butterfly on `buf0`. -/
@[expose] def phase4LeftButterflyCode : Code .standard 48 :=
  kron7to10Code leftSliceCode rBuf0

/-- Phase 5 code: right `7 → 10` Kronecker butterfly on `buf2`. -/
@[expose] def phase5RightButterflyCode : Code .standard 48 :=
  kron7to10Code rightSliceCode rBuf2

/-- Phase 6 code: pointwise signed multiplication `buf0[i] := buf0[i] * buf2[i]` over `0..10^L`. -/
@[expose] def phase6PointwiseMulCode : Code .standard 48 := ram[
  rI ← #0; rT3 ← #1;
  while rI < rPow10 do [
    rAddr ← rBuf0 + rI; rV0 ← *rAddr;
    rAddr2 ← rBuf2 + rI; rV1 ← *rAddr2;
    ⟪signedMul rAcc rV0 rV1⟫;
    *rAddr ← rAcc;
    rI ← rI + rT3 ] ]

/-- Single output-butterfly accumulation step `rAcc += *(rInAddr += rStride)`. -/
@[expose] def outAddStep : Code .standard 48 := ram[
  rInAddr ← rInAddr + rStride; rV0 ← *rInAddr; ⟪signedAdd rAcc rAcc rV0⟫ ]

/-- In-place `10 → 10` output slice matching `DenseRect.chiCoeff`: sums all 10 lanes with `+1`
weights into lane `9`. -/
@[expose] def outSliceCode : Code .standard 48 := ram[
  rAcc ← *rInAddr;
  ⟪repeatCode outAddStep 8⟫;
  *rInAddr ← rAcc ]

/-- Inner `(hi, lo)` body of one `10 → 10` output butterfly stage. -/
@[expose] def phase7OutLoBody : Code .standard 48 := ram[
  ⟪loadStridedAddr rInAddr rC3 rBuf0⟫;
  ⟪outSliceCode⟫ ]

/-- Phase 7 code: `L`-stage in-place `10 → 10` output Kronecker butterfly on `buf0`. -/
@[expose] def phase7OutButterflyCode : Code .standard 48 := ram[
  rStage ← #0; rStride ← #1; rNumHi ← rPow10;
  rC1 ← #1; rC3 ← #10;
  ⟪kronStageLoop rC3 phase7OutLoBody .skip⟫ ]

/-- Initialize base-10 digit decoder accumulators (part A). -/
@[expose] def decode10InitA : Code .standard 48 := ram[
  rJ ← #0; rTmp ← rI;
  rWt ← #0; rMask ← #0; rBitPow ← #1;
  rI0 ← #0; rQ ← #0; rPow3Acc ← #1 ]

/-- Initialize base-10 digit decoder constants (part B). -/
@[expose] def decode10InitB : Code .standard 48 := ram[
  rT0 ← #10; rT1 ← #9; rT2 ← #3; rT3 ← #1 ]

/-- Process one base-10 digit into either `(i0, q, pow3)` or `(wt, mask)`. -/
@[expose] def decode10BranchCode : Code .standard 48 := ram[
  if rDig < rT1 then [
    rTmp2 ← rDig / rT2;
    rTmp2 ← rTmp2 * rPow3Acc;
    rI0 ← rI0 + rTmp2;
    rTmp2 ← rDig % rT2;
    rTmp2 ← rTmp2 * rPow3Acc;
    rQ ← rQ + rTmp2;
    rPow3Acc ← rPow3Acc * rT2 ]
  else [
    rWt ← rWt + rT3;
    rMask ← rMask + rBitPow ] ]

/-- Decode a radix-10 index `rI < 10^L` into `(wt, mask, i0, q)`. -/
@[expose] def decode10Code : Code .standard 48 := ram[
  ⟪decode10InitA⟫;
  ⟪decode10InitB⟫;
  ⟪decodeLoopCode decode10BranchCode⟫ ]

/-- Write the unpacked signed output entry from `buf0[rI]` into `outPtr[row, col]` if in range. -/
@[expose] def unpackWriteCode : Code .standard 48 := ram[
  if rWt = rLevel then [
    rAddr ← rMaskTbl + rMask;
    rTmp ← *rAddr;
    if rTmp < rS2 then [
      rTmp2 ← rTmp / rS;
      rTmp2 ← rTmp2 * rPow3;
      rTmp2 ← rTmp2 + rI0;
      rTmp3 ← rTmp % rS;
      rTmp3 ← rTmp3 * rPow3;
      rTmp3 ← rTmp3 + rQ;
      if rTmp2 < rN then [
        if rTmp3 < rN then [
          rAddr ← rBuf0 + rI;
          rVal ← *rAddr;
          rAddr2 ← rTmp2 * rN;
          rAddr2 ← rAddr2 + rTmp3;
          rAddr2 ← rOutPtr + rAddr2;
          *rAddr2 ← rVal ]
        else [ rVal ← rVal ] ]
      else [ rVal ← rVal ] ]
    else [ rVal ← rVal ] ]
  else [ rVal ← rVal ] ]

/-- Phase 8 code: unpack valid Hamming-shell entries from `buf0[0..10^L)` into `outPtr`. -/
@[expose] def phase8UnpackCode : Code .standard 48 := ram[
  rI ← #0;
  while rI < rPow10 do [
    ⟪decode10Code⟫;
    ⟪unpackWriteCode⟫;
    rT3 ← #1;
    rI ← rI + rT3 ] ]

end Internal

/-! ### Public subroutine interface and static properties -/

/-- Register precondition passing a `RectCallFrame` in registers `9..15`. -/
structure HoldsRectArgs (f : RectCallFrame) (x : Data 48) : Prop where
  /-- `rN = f.n`. -/
  rN_eq : x.regs rN = f.n
  /-- `rD = f.d`. -/
  rD_eq : x.regs rD = f.d
  /-- `rLevel = f.level`. -/
  rLevel_eq : x.regs rLevel = f.level
  /-- `rLeftPtr = f.leftPtr`. -/
  rLeftPtr_eq : x.regs rLeftPtr = f.leftPtr
  /-- `rRightPtr = f.rightPtr`. -/
  rRightPtr_eq : x.regs rRightPtr = f.rightPtr
  /-- `rOutPtr = f.outPtr`. -/
  rOutPtr_eq : x.regs rOutPtr = f.outPtr
  /-- `rScratchPtr = f.scratchPtr`. -/
  rScratchPtr_eq : x.regs rScratchPtr = f.scratchPtr

/-- Deterministic (`Code.IsRandFree`), width-oblivious (`¬Code.ReadsWidth`) structured
`Basis.standard` rectangular signed matrix multiplication butterfly on `48` registers. -/
def code : Code Basis.standard 48 := ram[
  ⟪Internal.setupCode⟫;
  ⟪Internal.phase1MaskCode⟫;
  ⟪Internal.phase2PackLeftCode⟫;
  ⟪Internal.phase3PackRightCode⟫;
  ⟪Internal.phase4LeftButterflyCode⟫;
  ⟪Internal.phase5RightButterflyCode⟫;
  ⟪Internal.phase6PointwiseMulCode⟫;
  ⟪Internal.phase7OutButterflyCode⟫;
  ⟪Internal.phase8UnpackCode⟫ ]

private theorem isRandFree_setupCode : Internal.setupCode.IsRandFree := by decide
private theorem isRandFree_phase1MaskCode : Internal.phase1MaskCode.IsRandFree := by decide
private theorem isRandFree_phase2PackLeftCode : Internal.phase2PackLeftCode.IsRandFree := by decide
private theorem isRandFree_phase3PackRightCode : Internal.phase3PackRightCode.IsRandFree := by
  decide
private theorem isRandFree_phase4LeftButterflyCode :
    Internal.phase4LeftButterflyCode.IsRandFree := by decide
private theorem isRandFree_phase5RightButterflyCode :
    Internal.phase5RightButterflyCode.IsRandFree := by decide
private theorem isRandFree_phase6PointwiseMulCode :
    Internal.phase6PointwiseMulCode.IsRandFree := by decide
private theorem isRandFree_phase7OutButterflyCode :
    Internal.phase7OutButterflyCode.IsRandFree := by decide
private theorem isRandFree_phase8UnpackCode : Internal.phase8UnpackCode.IsRandFree := by decide

/-- `code` uses no random-bit instructions. -/
theorem isRandFree_code : code.IsRandFree :=
  ⟨isRandFree_setupCode, isRandFree_phase1MaskCode, isRandFree_phase2PackLeftCode,
   isRandFree_phase3PackRightCode, isRandFree_phase4LeftButterflyCode,
   isRandFree_phase5RightButterflyCode, isRandFree_phase6PointwiseMulCode,
   isRandFree_phase7OutButterflyCode, isRandFree_phase8UnpackCode⟩

private theorem not_readsWidth_setupCode : ¬Internal.setupCode.ReadsWidth := by decide
private theorem not_readsWidth_phase1MaskCode : ¬Internal.phase1MaskCode.ReadsWidth := by decide
private theorem not_readsWidth_phase2PackLeftCode : ¬Internal.phase2PackLeftCode.ReadsWidth := by
  decide
private theorem not_readsWidth_phase3PackRightCode : ¬Internal.phase3PackRightCode.ReadsWidth := by
  decide
private theorem not_readsWidth_phase4LeftButterflyCode :
    ¬Internal.phase4LeftButterflyCode.ReadsWidth := by decide
private theorem not_readsWidth_phase5RightButterflyCode :
    ¬Internal.phase5RightButterflyCode.ReadsWidth := by decide
private theorem not_readsWidth_phase6PointwiseMulCode :
    ¬Internal.phase6PointwiseMulCode.ReadsWidth := by decide
private theorem not_readsWidth_phase7OutButterflyCode :
    ¬Internal.phase7OutButterflyCode.ReadsWidth := by decide
private theorem not_readsWidth_phase8UnpackCode : ¬Internal.phase8UnpackCode.ReadsWidth := by
  decide

/-- `code` never inspects the machine word width. -/
theorem not_readsWidth_code : ¬code.ReadsWidth := by
  unfold code
  simp only [Code.ReadsWidth, not_or]
  exact ⟨not_readsWidth_setupCode, not_readsWidth_phase1MaskCode,
    not_readsWidth_phase2PackLeftCode, not_readsWidth_phase3PackRightCode,
    not_readsWidth_phase4LeftButterflyCode, not_readsWidth_phase5RightButterflyCode,
    not_readsWidth_phase6PointwiseMulCode, not_readsWidth_phase7OutButterflyCode,
    not_readsWidth_phase8UnpackCode⟩

namespace Internal

theorem code_eq : code = ram[
    ⟪setupCode⟫; ⟪phase1MaskCode⟫; ⟪phase2PackLeftCode⟫; ⟪phase3PackRightCode⟫;
    ⟪phase4LeftButterflyCode⟫; ⟪phase5RightButterflyCode⟫; ⟪phase6PointwiseMulCode⟫;
    ⟪phase7OutButterflyCode⟫; ⟪phase8UnpackCode⟫ ] := by rfl

private theorem preserves_phase2PackLeftCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 26 → phase2PackLeftCode.Preserves r := by decide
private theorem preserves_phase3PackRightCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 26 → phase3PackRightCode.Preserves r := by decide
private theorem preserves_phase8UnpackCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 26 → phase8UnpackCode.Preserves r := by decide
private theorem preserves_setupCode_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → setupCode.Preserves r := by decide
private theorem preserves_phase1_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → phase1MaskCode.Preserves r := by decide
private theorem preserves_phase4_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → phase4LeftButterflyCode.Preserves r := by decide
private theorem preserves_phase5_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → phase5RightButterflyCode.Preserves r := by decide
private theorem preserves_phase6_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → phase6PointwiseMulCode.Preserves r := by decide
private theorem preserves_phase7_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → phase7OutButterflyCode.Preserves r := by decide

/-! ### Shared width-envelope, signed-arithmetic, session-register, and block helpers -/

private theorem widthEnv_lt_two_pow_sub_three {f : RectCallFrame} {w : ℕ}
    (hw : rectButterflyWidth f ≤ w) : 16 * widthEnv f < 2 ^ (w - 3) := by
  have hw64 : 64 ≤ w := by unfold rectButterflyWidth at hw; omega
  have hclog : widthEnv f ≤ 2 ^ Nat.clog 2 (widthEnv f) := Nat.le_pow_clog (by decide) _
  have hexp : Nat.clog 2 (widthEnv f) + 5 ≤ w - 3 := by
    unfold rectButterflyWidth at hw
    change 64 + 2 * Nat.clog 2 (widthEnv f) ≤ w at hw
    omega
  have hpow : 2 ^ (Nat.clog 2 (widthEnv f) + 5) ≤ 2 ^ (w - 3) :=
    Nat.pow_le_pow_right (by decide) hexp
  have hpos : 0 < 2 ^ Nat.clog 2 (widthEnv f) := Nat.two_pow_pos _
  rw [Nat.pow_add] at hpow
  have h32 : 2 ^ 5 = 32 := by decide
  rw [h32] at hpow
  omega

theorem fits_of_le_widthEnv {f : RectCallFrame} {w v : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hv : v ≤ 16 * widthEnv f) : Fits w v := by
  have hlt := widthEnv_lt_two_pow_sub_three hw
  have hpow : 2 ^ (w - 3) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  exact lt_of_le_of_lt hv (lt_of_lt_of_le hlt hpow)

private theorem signedFits_of_natAbs_le_widthEnv {f : RectCallFrame} {w : ℕ} {z : ℤ}
    (hw : rectButterflyWidth f ≤ w) (hz : z.natAbs ≤ widthEnv f) :
    GenericRAM.Signed.Fits (w - 2) z := by
  have hw64 : 64 ≤ w := by unfold rectButterflyWidth at hw; omega
  have hlt := widthEnv_lt_two_pow_sub_three hw
  have hfitB : GenericRAM.Signed.Fits (w - 2) (widthEnv f : ℤ) := by
    refine ⟨by omega, ?_, ?_⟩
    · have : (0 : ℤ) ≤ 2 ^ (w - 2 - 1) := by positivity
      omega
    · have hsub : w - 2 - 1 = w - 3 := by omega
      rw [hsub]
      have hcast : ((widthEnv f : ℕ) : ℤ) < ((2 ^ (w - 3) : ℕ) : ℤ) := by
        exact_mod_cast (show widthEnv f < 2 ^ (w - 3) by omega)
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
  exact GenericRAM.Signed.Fits.of_natAbs_le hfitB hz

theorem fits_const {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {c : ℕ} (hc : c ≤ 64) : Fits w c :=
  fits_of_le_widthEnv hw (by wram_omega)

theorem pow_le_ten_pow_of_le {b e L : ℕ} (hb0 : 0 < b) (hb : b ≤ 10) (he : e ≤ L) :
    b ^ e ≤ 10 ^ L :=
  (Nat.pow_le_pow_right hb0 he).trans (Nat.pow_le_pow_left hb L)

theorem mat_idx_mem_footprint {base rows cols : ℕ} {i : Fin rows} {j : Fin cols} :
    base + i.val * cols + j.val ∈ (Block.mk base (rows * cols)).footprint := by
  simp only [Block.mem_footprint, Block.Owns]
  exact ⟨by omega, by stride_omega [i.isLt, j.isLt]⟩

private theorem exec_signedBinOp {f : RectCallFrame} {w T : ℕ} (hw : rectButterflyWidth f ≤ w)
    (inner : Code .standard 48) {dst a b : Fin 48} (hb9 : 9 ≤ b.val) {u v res : ℤ}
    (hinner : ∀ z : Data 48, z.regs left = Signed.encode u → z.regs right = Signed.encode v →
      ∃ y, ExecWithin (w - 2 + 2) inner z y T ∧ y.regs result = Signed.encode res ∧
        Signed.Frame z y)
    (x : Data 48) (ha : x.regs a = Signed.encode u) (hb : x.regs b = Signed.encode v) :
    ∃ y, ExecWithin w ram[ left ← a; right ← b; ⟪inner⟫; dst ← result ] x y (T + 3) ∧
      y.regs dst = Signed.encode res ∧ y.mem = x.mem ∧
      ∀ r : Fin 48, 9 ≤ r.val → r ≠ dst → y.regs r = x.regs r := by
  have hw64 : 64 ≤ w := by unfold rectButterflyWidth at hw; omega
  have hw_eq : w - 2 + 2 = w := by omega
  have hinner' : ∀ z : Data 48, z.regs left = Signed.encode u → z.regs right = Signed.encode v →
      ∃ y, ExecWithin w inner z y T ∧ y.regs result = Signed.encode res ∧ Signed.Frame z y := by
    intro z hzl hzr; obtain ⟨y, hy, hr, hfr⟩ := hinner z hzl hzr
    rw [hw_eq] at hy; exact ⟨y, hy, hr, hfr⟩
  have hbleft : b ≠ left := fun h => by rw [h] at hb9; exact absurd hb9 (by decide)
  refine (WP.seq ?_).exists_execWithin
  wram_exec [ha, hbleft, hb]
  wram_call (hinner' _ (by wram_simp) (by wram_simp)) with z ⟨hzres, hzfr⟩
  wram_exec [hzres]
  refine ⟨by wram_simp, hzfr.1, fun r hr hne => ?_⟩
  rw [Data.set_regs_of_ne hne, hzfr.2 r (Or.inr hr),
    Data.set_regs_of_ne (fun h => by rw [h] at hr; exact absurd hr (by decide)),
    Data.set_regs_of_ne (fun h => by rw [h] at hr; exact absurd hr (by decide))]

theorem exec_signedAdd {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {dst a b : Fin 48} (hb9 : 9 ≤ b.val)
    {u v : ℤ} (hu : u.natAbs ≤ widthEnv f) (hv : v.natAbs ≤ widthEnv f)
    (x : Data 48) (ha : x.regs a = Signed.encode u) (hb : x.regs b = Signed.encode v) :
    ∃ y, ExecWithin w (signedAdd dst a b) x y 18 ∧
      y.regs dst = Signed.encode (u + v) ∧ y.mem = x.mem ∧
      ∀ r : Fin 48, 9 ≤ r.val → r ≠ dst → y.regs r = x.regs r :=
  exec_signedBinOp hw (Signed.add (r := 39)) hb9
    (Signed.exec_add (r := 39) (signedFits_of_natAbs_le_widthEnv hw hu)
      (signedFits_of_natAbs_le_widthEnv hw hv)) x ha hb

theorem exec_signedSub {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {dst a b : Fin 48} (hb9 : 9 ≤ b.val)
    {u v : ℤ} (hu : u.natAbs ≤ widthEnv f) (hv : v.natAbs ≤ widthEnv f)
    (x : Data 48) (ha : x.regs a = Signed.encode u) (hb : x.regs b = Signed.encode v) :
    ∃ y, ExecWithin w (signedSub dst a b) x y 20 ∧
      y.regs dst = Signed.encode (u - v) ∧ y.mem = x.mem ∧
      ∀ r : Fin 48, 9 ≤ r.val → r ≠ dst → y.regs r = x.regs r :=
  exec_signedBinOp hw (Signed.subtract (r := 39)) hb9
    (Signed.exec_subtract (r := 39) (signedFits_of_natAbs_le_widthEnv hw hu)
      (signedFits_of_natAbs_le_widthEnv hw hv)) x ha hb

theorem exec_signedMul {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {dst a b : Fin 48} (hb9 : 9 ≤ b.val)
    {u v : ℤ} (hu : u.natAbs ≤ widthEnv f) (hv : v.natAbs ≤ widthEnv f)
    (huv : (u * v).natAbs ≤ widthEnv f)
    (x : Data 48) (ha : x.regs a = Signed.encode u) (hb : x.regs b = Signed.encode v) :
    ∃ y, ExecWithin w (signedMul dst a b) x y 17 ∧
      y.regs dst = Signed.encode (u * v) ∧ y.mem = x.mem ∧
      ∀ r : Fin 48, 9 ≤ r.val → r ≠ dst → y.regs r = x.regs r :=
  exec_signedBinOp hw (Signed.multiply (r := 39)) hb9
    (Signed.exec_multiply (r := 39) (signedFits_of_natAbs_le_widthEnv hw hu)
      (signedFits_of_natAbs_le_widthEnv hw hv) (signedFits_of_natAbs_le_widthEnv hw huv)) x ha hb

/-- Register invariant after Phase 0 setup (`rN..rMaskTbl`). -/
structure HoldsPows (f : RectCallFrame) (x : Data 48) : Prop where
  /-- Caller arguments in registers `9..15`. -/
  args : HoldsRectArgs f x
  /-- `rL = 10 * level`. -/
  rL_eq : x.regs rL = 10 * f.level
  /-- `rPow2 = 2 ^ (10 * level)`. -/
  rPow2_eq : x.regs rPow2 = 2 ^ (10 * f.level)
  /-- `rPow7 = 7 ^ (10 * level)`. -/
  rPow7_eq : x.regs rPow7 = 7 ^ (10 * f.level)
  /-- `rPow10 = 10 ^ (10 * level)`. -/
  rPow10_eq : x.regs rPow10 = 10 ^ (10 * f.level)
  /-- `rPow3 = 3 ^ (9 * level)`. -/
  rPow3_eq : x.regs rPow3 = 3 ^ (9 * f.level)
  /-- `rBuf0 = scratchPtr`. -/
  rBuf0_eq : x.regs rBuf0 = f.scratchPtr
  /-- `rBuf1 = scratchPtr + 10 ^ (10 * level)`. -/
  rBuf1_eq : x.regs rBuf1 = f.scratchPtr + 10 ^ (10 * f.level)
  /-- `rBuf2 = scratchPtr + 2 * 10 ^ (10 * level)`. -/
  rBuf2_eq : x.regs rBuf2 = f.scratchPtr + 2 * 10 ^ (10 * f.level)
  /-- `rMaskTbl = scratchPtr + 3 * 10 ^ (10 * level)`. -/
  rMaskTbl_eq : x.regs rMaskTbl = f.scratchPtr + 3 * 10 ^ (10 * f.level)

/-- Register invariant after Phase 1 (`rN..rS2`), preserved across Phases 2–8. -/
structure HoldsSession (f : RectCallFrame) (x : Data 48) : Prop extends HoldsPows f x where
  /-- `rS = Nat.sqrt ((10 * level).choose level)`. -/
  rS_eq : x.regs rS = Nat.sqrt ((10 * f.level).choose f.level)
  /-- `rS2 = rS * rS`. -/
  rS2_eq : x.regs rS2 =
    Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level)

theorem holdsRectArgs_of_eq {f : RectCallFrame} {x y : Data 48}
    (hx : HoldsRectArgs f x) (heq : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → y.regs r = x.regs r) :
    HoldsRectArgs f y :=
  ⟨(heq rN (by decide) (by decide)).trans hx.rN_eq,
   (heq rD (by decide) (by decide)).trans hx.rD_eq,
   (heq rLevel (by decide) (by decide)).trans hx.rLevel_eq,
   (heq rLeftPtr (by decide) (by decide)).trans hx.rLeftPtr_eq,
   (heq rRightPtr (by decide) (by decide)).trans hx.rRightPtr_eq,
   (heq rOutPtr (by decide) (by decide)).trans hx.rOutPtr_eq,
   (heq rScratchPtr (by decide) (by decide)).trans hx.rScratchPtr_eq⟩

private theorem holdsPows_of_eq {f : RectCallFrame} {x y : Data 48}
    (hx : HoldsPows f x) (heq : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 24 → y.regs r = x.regs r) :
    HoldsPows f y :=
  ⟨holdsRectArgs_of_eq hx.args fun r hr1 hr2 => heq r hr1 (by omega),
   (heq rL (by decide) (by decide)).trans hx.rL_eq,
   (heq rPow2 (by decide) (by decide)).trans hx.rPow2_eq,
   (heq rPow7 (by decide) (by decide)).trans hx.rPow7_eq,
   (heq rPow10 (by decide) (by decide)).trans hx.rPow10_eq,
   (heq rPow3 (by decide) (by decide)).trans hx.rPow3_eq,
   (heq rBuf0 (by decide) (by decide)).trans hx.rBuf0_eq,
   (heq rBuf1 (by decide) (by decide)).trans hx.rBuf1_eq,
   (heq rBuf2 (by decide) (by decide)).trans hx.rBuf2_eq,
   (heq rMaskTbl (by decide) (by decide)).trans hx.rMaskTbl_eq⟩

theorem holdsSession_of_eq {f : RectCallFrame} {x y : Data 48}
    (hx : HoldsSession f x) (heq : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 26 → y.regs r = x.regs r) :
    HoldsSession f y :=
  ⟨holdsPows_of_eq hx.toHoldsPows fun r hr1 hr2 => heq r hr1 (by omega),
   (heq rS (by decide) (by decide)).trans hx.rS_eq,
   (heq rS2 (by decide) (by decide)).trans hx.rS2_eq⟩

theorem stride_triple_inj {stride hi₁ d₁ lo₁ hi₂ d₂ lo₂ : ℕ}
    (hd₁ : d₁ < 10) (hd₂ : d₂ < 10) (hlo₁ : lo₁ < stride) (hlo₂ : lo₂ < stride)
    (h : (hi₁ * 10 + d₁) * stride + lo₁ = (hi₂ * 10 + d₂) * stride + lo₂) :
    hi₁ = hi₂ ∧ d₁ = d₂ ∧ lo₁ = lo₂ := by
  have hmod := congrArg (· % stride) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlo₁, Nat.mod_eq_of_lt hlo₂] at hmod
  have hdiv := congrArg (· / stride) h
  rw [Nat.mul_add_div_of_lt _ hlo₁, Nat.mul_add_div_of_lt _ hlo₂] at hdiv
  exact ⟨by omega, by omega, hmod⟩

theorem idx_decomp_ten {numHi stride idx : ℕ} (hstride : 0 < stride)
    (hidx : idx < numHi * 10 * stride) :
    ∃ hi' d' lo', hi' < numHi ∧ d' < 10 ∧ lo' < stride ∧
      idx = (hi' * 10 + d') * stride + lo' := by
  have hq : idx / stride < numHi * 10 := Nat.div_lt_of_lt_mul (by linarith)
  refine ⟨idx / stride / 10, idx / stride % 10, idx % stride,
    Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt _ (by decide), Nat.mod_lt _ hstride, ?_⟩
  calc idx = stride * (idx / stride) + idx % stride := (Nat.div_add_mod idx stride).symm
    _ = stride * (10 * (idx / stride / 10) + idx / stride % 10) + idx % stride := by
          rw [Nat.div_add_mod (idx / stride) 10]
    _ = (idx / stride / 10 * 10 + idx / stride % 10) * stride + idx % stride := by ring

/-- Scratch buffer `0` (`10 ^ (10 * level)` words at `scratchPtr`). -/
@[expose] def buf0Block (f : RectCallFrame) : Block :=
  Block.mk f.scratchPtr (10 ^ (10 * f.level))

/-- Scratch buffer `1` (`10 ^ (10 * level)` words at `scratchPtr + 10 ^ (10 * level)`). -/
@[expose] def buf1Block (f : RectCallFrame) : Block :=
  Block.mk (f.scratchPtr + 10 ^ (10 * f.level)) (10 ^ (10 * f.level))

/-- Scratch buffer `2` (`10 ^ (10 * level)` words at `scratchPtr + 2 * 10 ^ (10 * level)`). -/
@[expose] def buf2Block (f : RectCallFrame) : Block :=
  Block.mk (f.scratchPtr + 2 * 10 ^ (10 * f.level)) (10 ^ (10 * f.level))

/-- Hamming-shell mask lookup table (`2 ^ (10 * level)` words at
`scratchPtr + 3 * 10 ^ (10 * level)`). -/
@[expose] def maskBlock (f : RectCallFrame) : Block :=
  Block.mk (f.scratchPtr + 3 * 10 ^ (10 * f.level)) (2 ^ (10 * f.level))

/-- Enclosing scratch region block of size `rectButterflySpace`. -/
@[expose] def scratchBlock (f : RectCallFrame) : Block :=
  Block.mk f.scratchPtr (rectButterflySpace f.n f.level)

theorem ten_mul_le_ten_pow (k : ℕ) : 10 * k ≤ 10 ^ (10 * k) :=
  Nat.lt_two_pow_self.le.trans (pow_le_ten_pow_of_le (by decide) (by decide) le_rfl)

theorem buf_subset_scratch (f : RectCallFrame) :
    (buf0Block f).footprint ⊆ (scratchBlock f).footprint ∧
    (buf1Block f).footprint ⊆ (scratchBlock f).footprint ∧
    (buf2Block f).footprint ⊆ (scratchBlock f).footprint ∧
    (maskBlock f).footprint ⊆ (scratchBlock f).footprint := by
  have h2 := pow_le_ten_pow_of_le (b := 2) (by decide) (by decide) (le_refl (10 * f.level))
  exact ⟨Block.footprint_subset le_rfl (by wram_omega),
    Block.footprint_subset (Nat.le_add_right _ _) (by wram_omega),
    Block.footprint_subset (Nat.le_add_right _ _) (by wram_omega),
    Block.footprint_subset (Nat.le_add_right _ _) (by wram_omega)⟩

theorem le_widthEnv_basic (f : RectCallFrame) :
    f.scratchPtr + 4 * 10 ^ (10 * f.level) ≤ widthEnv f ∧
    f.outPtr + f.n * f.n ≤ widthEnv f ∧
    10 ^ (10 * f.level) ≤ widthEnv f := by
  have hsq : f.n * f.n = f.n ^ 2 := (sq f.n).symm
  wram_omega [hsq]

end Internal

/-- `code` preserves all caller argument registers `9..15` (`rN` through `rScratchPtr`). -/
theorem preserves_code_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → code.Preserves r := by
  intro r hr1 hr2
  exact ⟨Internal.preserves_setupCode_args r hr1 hr2, Internal.preserves_phase1_args r hr1 hr2,
    Internal.preserves_phase2PackLeftCode r hr1 (by omega),
    Internal.preserves_phase3PackRightCode r hr1 (by omega),
    Internal.preserves_phase4_args r hr1 hr2, Internal.preserves_phase5_args r hr1 hr2,
    Internal.preserves_phase6_args r hr1 hr2, Internal.preserves_phase7_args r hr1 hr2,
    Internal.preserves_phase8UnpackCode r hr1 (by omega)⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly
