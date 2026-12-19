/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.ThresholdLayer
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepMachine
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Catalytic counter program and low-level bank-cell primitives

This module defines the 254-instruction, 30-register `CatalyticCounterProgram`
(`Cslib.Complexity.SymCircuitValue.symCvpProgram`) deciding `symCircuitValueLang c`, establishes
block placement (`codeAt_sym_*`), and proves specifications for the four low-level catalytic
primitives reused throughout validation and evaluation:

* `symRippleBlock`: in-place ripple-carry increment / ripple-borrow decrement on a `k`-bit cell,
* `readCellBlock`: unsigned little-endian reader decoding a `k`-bit cell into register `r25`,
* `addCellBlock`: signed cell-to-cell addition/subtraction between disjoint cells, and
* `reaches_pow2_loop`: shared doubling loop computing `Nat.log2 L` and `Nat.log 2 m + 1`.

## Main definitions

* `Cslib.Complexity.SymCircuitValue.symCvpProgram`: complete 254-instruction, 30-register
  catalytic counter program deciding `symCircuitValueLang c`.
* `Cslib.Complexity.SymCircuitValue.symCatPoly`: catalytic tape length polynomial
  `(N + 1) * N * (2 * N + 4) * (N + 1)`.
* `Cslib.Complexity.SymCircuitValue.ValidHaltCfg`: halted-configuration postcondition record
  tracking register bounds, length, label range, catalytic-tape restoration, and halt bit.
* `Cslib.Complexity.SymCircuitValue.BankCellUpdate`: postcondition record for single-cell updates
  on `decodeBanks`.

## Main results

* `Cslib.Complexity.SymCircuitValue.decodeBanks_update_cell`: updating a single `k`-bit cell
  updates the matching entry of `decodeBanks` and preserves all other entries and tail bits.
* `Cslib.Complexity.SymCircuitValue.cat_eq_of_decodeBanks_eq`: bit-for-bit catalytic tape
  restoration from decoded-bank equality and tail agreement.
* `Cslib.Complexity.SymCircuitValue.reaches_symRippleBlock`,
  `Cslib.Complexity.SymCircuitValue.reaches_readCellBlock`,
  `Cslib.Complexity.SymCircuitValue.reaches_addCellBlock`,
  `Cslib.Complexity.SymCircuitValue.reaches_pow2_loop`: exact reachability specifications for the
  low-level catalytic and doubling blocks.

## Implementation notes

All 12 top-level block placements and all 8 embedded sub-block placements (`readCellBlock`,
`symRippleBlock`, `addCellBlock`) are proved once in this module so downstream proof modules never
unfold `symCvpProgram`. The cell-address evaluation hypotheses of `reaches_symRippleBlock`,
`reaches_readCellBlock`, and `reaches_addCellBlock` are kept unbundled to avoid nested projection
chains at call sites.
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

namespace Cslib.Complexity.SymCircuitValue

open Cslib.Complexity.CatalyticStep
open _root_.Turing _root_.Turing.CounterProgram _root_.Turing.CounterProgram.Expr
open Cslib.Catalytic
open CatalyticCounterProgram (Reaches)

/-! ### Instruction blocks of the 254-instruction catalytic counter program -/

/-- Flat bit address `((ℓ * s + g) * (2 ^ k + 2) + slot) * k + b` in `CounterProgram.Expr`
(`r1 = s`, `r11 = k`, `r12 = 2 ^ k`). -/
@[expose] def bankAddrExpr (ℓE gE slotE bE : Expr) : Expr :=
  add (mul (add (mul (add (mul ℓE (reg 1)) gE) (add (reg 12) (const 2))) slotE) (reg 11)) bE

/-- 7-instruction ripple-carry (`r20 = 1`) / ripple-borrow (`r20 = 0`) block on `(ℓE, gE, slotE)`
using `r29` as the bit index. Preserves `r0..r28`. -/
@[expose] def symRippleBlock (base ret : ℕ) (ℓE gE slotE : Expr) : List CatInstr :=
  let a := bankAddrExpr ℓE gE slotE (reg 29)
  [ .lt (reg 29) (reg 11) (base + 1) ret,
    .catRead a (base + 2) (base + 4) ret,
    .catFlip a (base + 3),
    .lt (const 0) (reg 20) (base + 6) ret,
    .catFlip a (base + 5),
    .lt (const 0) (reg 20) ret (base + 6),
    .assign 29 (add (reg 29) (const 1)) base ]

/-- 8-instruction cell reader placing `(cell(ℓE, gE, slotE)).val < 2 ^ k` into `r25` (using
`r26 = pow2`, `r27 = b`). Preserves `r0..r24` and `cat`. -/
@[expose] def readCellBlock (base ret : ℕ) (ℓE gE slotE : Expr) : List CatInstr :=
  [ .assign 25 (const 0) (base + 1),
    .assign 26 (const 1) (base + 2),
    .assign 27 (const 0) (base + 3),
    .lt (reg 27) (reg 11) (base + 4) ret,
    .catRead (bankAddrExpr ℓE gE slotE (reg 27)) (base + 5) (base + 6) (base + 6),
    .assign 25 (add (reg 25) (reg 26)) (base + 6),
    .assign 26 (mul (const 2) (reg 26)) (base + 7),
    .assign 27 (add (reg 27) (const 1)) (base + 3) ]

/-- 12-instruction cell add/sub block: adds `signedOne (r20 ≠ 0) * cell(sL, sG, sSlot)` into
disjoint target `cell(dL, dG, dSlot)`, using `r28, r29`. Preserves `r0..r27`. -/
@[expose] def addCellBlock (base ret : ℕ) (sL sG sSlot dL dG dSlot : Expr) : List CatInstr :=
  [ .assign 28 (const 0) (base + 1),
    .lt (reg 28) (reg 11) (base + 2) ret,
    .catRead (bankAddrExpr sL sG sSlot (reg 28)) (base + 3) (base + 4) (base + 4),
    .assign 29 (reg 28) (base + 5),
    .assign 28 (add (reg 28) (const 1)) (base + 1) ] ++
  symRippleBlock (base + 5) (base + 4) dL dG dSlot

/-- 10-instruction unary header parser for `d (r0), s (r1), m (r2), n (r3), out (r4)`. -/
@[expose] def hdrBlock (base lRej : ℕ) : List CatInstr :=
  [ .inRead (reg 0) (base + 1) (base + 2) lRej,
    .assign 0 (add (reg 0) (const 1)) base,
    .inRead (add (add (reg 0) (const 1)) (reg 1)) (base + 3) (base + 4) lRej,
    .assign 1 (add (reg 1) (const 1)) (base + 2),
    .inRead (add (add (add (reg 0) (reg 1)) (const 2)) (reg 2)) (base + 5) (base + 6) lRej,
    .assign 2 (add (reg 2) (const 1)) (base + 4),
    .inRead (add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)) (reg 3))
      (base + 7) (base + 8) lRej,
    .assign 3 (add (reg 3) (const 1)) (base + 6),
    .inRead (add (add (add (add (add (reg 0) (reg 1)) (reg 2)) (reg 3)) (const 4)) (reg 4))
      (base + 9) (base + 10) lRej,
    .assign 4 (add (reg 4) (const 1)) (base + 8) ]

/-- 15-instruction setup block: checks `out < s`, computes section offsets `r5..r10`, verifies
`w.length = totalLen`, computes `Nat.log2 totalLen`, and checks `d ≤ c * (Nat.log2 w.length + 1)`.
-/
@[expose] def setupBlock (c base lRej : ℕ) : List CatInstr :=
  [ .lt (reg 4) (reg 1) (base + 1) lRej,
    .assign 5 (add (add (add (add (add (reg 0) (reg 1)) (reg 2)) (reg 3)) (reg 4)) (const 5))
      (base + 2),
    .assign 6 (add (reg 5) (mul (reg 1) (reg 0))) (base + 3),
    .assign 7 (add (reg 6) (mul (reg 1) (add (reg 3) (const 2)))) (base + 4),
    .assign 8 (add (reg 7) (mul (mul (reg 1) (reg 2)) (reg 1))) (base + 5),
    .assign 9 (add (reg 8) (mul (reg 1) (add (reg 2) (const 1)))) (base + 6),
    .assign 10 (add (reg 9) (reg 3)) (base + 7),
    .inRead (sub (reg 10) (const 1)) (base + 8) (base + 8) lRej,
    .inRead (reg 10) lRej lRej (base + 9),
    .assign 22 (const 0) (base + 10),
    .assign 23 (const 2) (base + 11),
    .lt (reg 10) (reg 23) (base + 14) (base + 12),
    .assign 22 (add (reg 22) (const 1)) (base + 13),
    .assign 23 (mul (const 2) (reg 23)) (base + 11),
    .lt (mul (const c) (add (reg 22) (const 1))) (reg 0) lRej (base + 15) ]

/-- 8-instruction validator for thermometer monotonicity of `depthBits`. -/
@[expose] def valDepthBlock (base lRej : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) (base + 8),
    .assign 23 (const 0) (base + 3),
    .lt (add (reg 23) (const 1)) (reg 0) (base + 4) (base + 7),
    .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (add (reg 23) (const 1)))
      (base + 5) (base + 6) lRej,
    .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 23)) (base + 6) lRej lRej,
    .assign 23 (add (reg 23) (const 1)) (base + 3),
    .assign 22 (add (reg 22) (const 1)) (base + 1) ]

/-- 14-instruction validator for `leafBits` (one-hot on depth-0 leaves, all zero on internal). -/
@[expose] def valLeafBlock (base lRej : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) (base + 14),
    .assign 23 (const 0) (base + 3),
    .assign 24 (const 0) (base + 4),
    .lt (reg 24) (add (reg 3) (const 2)) (base + 5) (base + 8),
    .inRead (add (add (reg 6) (mul (reg 22) (add (reg 3) (const 2)))) (reg 24))
      (base + 6) (base + 7) lRej,
    .assign 23 (add (reg 23) (const 1)) (base + 7),
    .assign 24 (add (reg 24) (const 1)) (base + 4),
    .lt (const 0) (reg 0) (base + 9) (base + 10),
    .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 12) (base + 10) lRej,
    .lt (const 0) (reg 23) (base + 11) lRej,
    .lt (reg 23) (const 2) (base + 13) lRej,
    .lt (const 0) (reg 23) lRej (base + 13),
    .assign 22 (add (reg 22) (const 1)) (base + 1) ]

/-- 39-instruction validator for `childBits` and `acceptBits` (strict DAG depths, contiguous
slot-indexed children, and accepting weights bounded by gate fan-in). -/
@[expose] def valCABlock (base lRej : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) (base + 39),
    .lt (const 0) (reg 0) (base + 3) (base + 4),
    .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 12) (base + 4) lRej,
    -- 4..11: depth-0 gate checks
    .assign 23 (const 0) (base + 5),
    .lt (reg 23) (mul (reg 2) (reg 1)) (base + 6) (base + 8),
    .inRead (add (add (reg 7) (mul (mul (reg 22) (reg 2)) (reg 1))) (reg 23))
      lRej (base + 7) lRej,
    .assign 23 (add (reg 23) (const 1)) (base + 5),
    .assign 23 (const 0) (base + 9),
    .lt (reg 23) (add (reg 2) (const 1)) (base + 10) (base + 38),
    .inRead (add (add (reg 8) (mul (reg 22) (add (reg 2) (const 1)))) (reg 23))
      lRej (base + 11) lRej,
    .assign 23 (add (reg 23) (const 1)) (base + 9),
    -- 12..37: internal gate checks
    .assign 23 (const 0) (base + 13),
    .assign 24 (const 0) (base + 14),
    .assign 25 (const 0) (base + 15),
    .lt (reg 25) (reg 2) (base + 16) (base + 34),
    .assign 26 (const 0) (base + 17),
    .assign 27 (const 0) (base + 18),
    .lt (reg 27) (reg 1) (base + 19) (base + 30),
    .inRead (add (add (reg 7) (mul (add (mul (reg 22) (reg 2)) (reg 25)) (reg 1))) (reg 27))
      (base + 20) (base + 29) lRej,
    .lt (const 0) (reg 23) lRej (base + 21),
    .lt (const 0) (reg 26) lRej (base + 22),
    .assign 26 (const 1) (base + 23),
    .assign 28 (const 0) (base + 24),
    .lt (reg 28) (reg 0) (base + 25) (base + 29),
    .inRead (add (add (reg 5) (mul (reg 27) (reg 0))) (reg 28)) (base + 26) (base + 28) lRej,
    .lt (add (reg 28) (const 1)) (reg 0) (base + 27) lRej,
    .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (add (reg 28) (const 1)))
      (base + 28) lRej lRej,
    .assign 28 (add (reg 28) (const 1)) (base + 24),
    .assign 27 (add (reg 27) (const 1)) (base + 18),
    .lt (const 0) (reg 26) (base + 32) (base + 31),
    .assign 23 (const 1) (base + 33),
    .assign 24 (add (reg 24) (const 1)) (base + 33),
    .assign 25 (add (reg 25) (const 1)) (base + 15),
    .assign 25 (add (reg 24) (const 1)) (base + 35),
    .lt (reg 25) (add (reg 2) (const 1)) (base + 36) (base + 38),
    .inRead (add (add (reg 8) (mul (reg 22) (add (reg 2) (const 1)))) (reg 25))
      lRej (base + 37) lRej,
    .assign 25 (add (reg 25) (const 1)) (base + 35),
    .assign 22 (add (reg 22) (const 1)) (base + 1) ]

/-- 5-instruction bit-width setup computing `r11 = minBitWidth m`, `r12 = 2 ^ k`. -/
@[expose] def kSetupBlock (base : ℕ) : List CatInstr :=
  [ .assign 11 (const 1) (base + 1),
    .assign 12 (const 2) (base + 2),
    .lt (reg 2) (reg 12) (base + 5) (base + 3),
    .assign 11 (add (reg 11) (const 1)) (base + 4),
    .assign 12 (mul (const 2) (reg 12)) (base + 2) ]

/-- 29-instruction top-level driver: saves `ρ`, runs `symLayerIterStep` forward (`+`), reads
`ans := (ρ' ≠ ρ)`, runs `symLayerIterStep` backward (`-`) to restore `cat`, and halts. -/
@[expose] def driverBlock (base lDispatch lAcc lRej : ℕ) : List CatInstr :=
  readCellBlock base (base + 8) (reg 0) (reg 4) (const 0) ++
  [ .assign 13 (reg 25) (base + 9),
    .assign 14 (const 0) (base + 10),
    .assign 15 (const 0) (base + 11),
    .assign 16 (const 10) (base + 12),
    .assign 17 (const 0) lDispatch,
    .lt (const 0) (reg 15) (base + 28) (base + 14) ] ++
  readCellBlock (base + 14) (base + 22) (reg 0) (reg 4) (const 0) ++
  [ .lt (reg 25) (reg 13) (base + 24) (base + 23),
    .lt (reg 13) (reg 25) (base + 24) (base + 25),
    .assign 14 (const 1) (base + 25),
    .assign 15 (const 1) (base + 26),
    .assign 16 (const 1) (base + 27),
    .assign 17 (const 0) lDispatch,
    .lt (const 0) (reg 14) lAcc lRej ]

/-- 23-instruction `symLayerIterStep` base-19 stack dispatcher. -/
@[expose] def dispatchBlock (base lDriverRet lApply lAddCh : ℕ) : List CatInstr :=
  [ .lt (const 0) (reg 16) (base + 1) lDriverRet,
    .assign 18 (sub (mod (reg 16) (const 19)) (const 1)) (base + 2),
    .assign 16 (div (reg 16) (const 19)) (base + 3),
    .assign 19 (sub (reg 0) (reg 17)) (base + 4),
    .lt (const 0) (reg 19) (base + 7) (base + 5),
    .assign 20 (div (reg 18) (const 9)) (base + 6),
    .assign 21 (const 0) lApply,
    .lt (mod (reg 18) (const 9)) (const 8) (base + 10) (base + 8),
    .assign 20 (const 1) (base + 9),
    .assign 21 (const 4) lAddCh,
    .lt (const 0) (mod (mod (reg 18) (const 9)) (const 2)) (base + 16) (base + 11),
    .lt (const 0) (mod (reg 18) (const 9)) (base + 14) (base + 12),
    .assign 20 (div (reg 18) (const 9)) (base + 13),
    .assign 21 (const 1) lApply,
    .assign 20 (const 1) (base + 15),
    .assign 21 (div (mod (reg 18) (const 9)) (const 2)) lAddCh,
    .assign 16 (add (mul (reg 16) (const 19)) (add (reg 18) (const 2))) (base + 17),
    .lt (const 0) (mod (div (mod (reg 18) (const 9)) (const 2)) (const 2))
      (base + 19) (base + 18),
    .assign 16 (add (mul (reg 16) (const 19)) (const 10)) (base + 20),
    .assign 16 (add (mul (reg 16) (const 19)) (const 1)) (base + 20),
    .assign 17 (add (reg 17) (const 1)) base,
    .assign 16 (add (mul (reg 16) (const 19)) (add (reg 18) (const 2))) base,
    .assign 17 (sub (reg 17) (const 1)) base ]

/-- 22-instruction `applyLeaves` block. -/
@[expose] def applyLeavesBlock (base lPopRest lBump : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) (base + 20),
    .lt (const 0) (reg 0) (base + 3) (base + 4),
    .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 19) (base + 4) (base + 19),
    .inRead (add (add (reg 6) (mul (reg 22) (add (reg 3) (const 2)))) (const 1))
      (base + 5) (base + 7) (base + 7),
    .assign 23 (reg 3) (base + 6),
    .assign 29 (const 0) (base + 12),
    .assign 23 (const 0) (base + 8),
    .lt (reg 23) (reg 3) (base + 9) (base + 19),
    .inRead (add (add (reg 6) (mul (reg 22) (add (reg 3) (const 2)))) (add (reg 23) (const 2)))
      (base + 10) (base + 11) (base + 11),
    .inRead (add (reg 9) (reg 23)) (base + 6) (base + 11) (base + 11),
    .assign 23 (add (reg 23) (const 1)) (base + 8) ] ++
  symRippleBlock (base + 12) (base + 11) (reg 19) (reg 22) (const 0) ++
  [ .assign 22 (add (reg 22) (const 1)) (base + 1),
    .lt (const 0) (reg 21) (base + 21) lPopRest,
    .assign 20 (const 1) lBump ]

/-- 22-instruction `bumpTbl` block. -/
@[expose] def bumpTblBlock (base lAfterMid : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) lAfterMid,
    .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 3) (base + 21) (base + 21),
    .lt (reg 19) (reg 0) (base + 4) (base + 5),
    .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 19))
      (base + 21) (base + 5) (base + 21) ] ++
  readCellBlock (base + 5) (base + 13) (reg 19) (reg 22) (const 1) ++
  [ .assign 29 (const 0) (base + 14) ] ++
  symRippleBlock (base + 14) (base + 21) (reg 19) (reg 22) (add (const 2) (reg 25)) ++
  [ .assign 22 (add (reg 22) (const 1)) (base + 1) ]

/-- 32-instruction `addChildSums` block plus 5-way caller return dispatch. -/
@[expose] def addChildSumsBlock (base lPushNext lPopRest lBump lAccum : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) (base + 25),
    .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 3) (base + 24) (base + 24),
    .lt (reg 19) (reg 0) (base + 4) (base + 5),
    .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 19)) (base + 24) (base + 5) (base + 24),
    .assign 23 (const 0) (base + 6),
    .lt (reg 23) (reg 2) (base + 7) (base + 24),
    .assign 24 (const 0) (base + 8),
    .lt (reg 24) (reg 1) (base + 9) (base + 23),
    .inRead (add (add (reg 7) (mul (add (mul (reg 22) (reg 2)) (reg 23)) (reg 1))) (reg 24))
      (base + 10) (base + 22) (base + 22) ] ++
  addCellBlock (base + 10) (base + 22) (sub (reg 19) (const 1)) (reg 24) (const 0)
    (reg 19) (reg 22) (const 1) ++
  [ .assign 24 (add (reg 24) (const 1)) (base + 8),
    .assign 23 (add (reg 23) (const 1)) (base + 6),
    .assign 22 (add (reg 22) (const 1)) (base + 1),
    .lt (const 0) (reg 21) (base + 26) lPushNext,
    .lt (reg 21) (const 2) (base + 29) (base + 27),
    .lt (reg 21) (const 3) (base + 30) (base + 28),
    .lt (reg 21) (const 4) (base + 31) lPopRest,
    .assign 20 (div (reg 18) (const 9)) lAccum,
    .assign 20 (const 0) lBump,
    .assign 20 (sub (const 1) (div (reg 18) (const 9))) lAccum ]

/-- 33-instruction `accumLookup` block plus 2-instruction shared `lAfterMid` trailer. -/
@[expose] def accumLookupBlock (base lAddCh : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) (base + 31),
    .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 3) (base + 30) (base + 30),
    .lt (reg 19) (reg 0) (base + 4) (base + 5),
    .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 19))
      (base + 30) (base + 5) (base + 30) ] ++
  readCellBlock (base + 5) (base + 13) (reg 19) (reg 22) (const 1) ++
  [ .assign 26 (const 0) (base + 14),
    .lt (reg 26) (add (reg 2) (const 1)) (base + 15) (base + 30),
    .inRead (add (add (reg 8) (mul (reg 22) (add (reg 2) (const 1)))) (reg 26))
      (base + 16) (base + 29) (base + 29),
    .assign 27 (add (const 2) (mod (sub (add (reg 25) (reg 12)) (reg 26)) (reg 12)))
      (base + 17) ] ++
  addCellBlock (base + 17) (base + 29) (reg 19) (reg 22) (reg 27) (reg 19) (reg 22) (const 0) ++
  [ .assign 26 (add (reg 26) (const 1)) (base + 14),
    .assign 22 (add (reg 22) (const 1)) (base + 1),
    .assign 20 (const 0) (base + 32),
    .assign 21 (const 0) lAddCh ]

/-! ### Fixed label table and assembled counter program -/

/-- Entry label of `hdrBlock`. -/
abbrev lblHdr : ℕ := 0
/-- Entry label of `setupBlock`. -/
abbrev lblSetup : ℕ := 10
/-- Entry label of `valDepthBlock`. -/
abbrev lblValDepth : ℕ := 25
/-- Entry label of `valLeafBlock`. -/
abbrev lblValLeaf : ℕ := 33
/-- Entry label of `valCABlock`. -/
abbrev lblValCA : ℕ := 47
/-- Entry label of `kSetupBlock`. -/
abbrev lblKSetup : ℕ := 86
/-- Entry label of `driverBlock`. -/
abbrev lblDriver : ℕ := 91
/-- Return label inside `driverBlock` after a full stack pass. -/
abbrev lblDriverRet : ℕ := 104
/-- Entry label of `dispatchBlock`. -/
abbrev lblDispatch : ℕ := 120
/-- Push-next-phase label inside `dispatchBlock`. -/
abbrev lblPushNext : ℕ := 141
/-- Pop-frame label inside `dispatchBlock`. -/
abbrev lblPopRest : ℕ := 142
/-- Entry label of `applyLeavesBlock`. -/
abbrev lblApply : ℕ := 143
/-- Exit-dispatch label inside `applyLeavesBlock`. -/
abbrev lblApplyExit : ℕ := 163
/-- Entry label of `bumpTblBlock`. -/
abbrev lblBump : ℕ := 165
/-- Entry label of `addChildSumsBlock`. -/
abbrev lblAddCh : ℕ := 187
/-- Exit-dispatch label inside `addChildSumsBlock`. -/
abbrev lblAddChExit : ℕ := 212
/-- Entry label of `accumLookupBlock`. -/
abbrev lblAccum : ℕ := 219
/-- Shared post-midpoint uncompute label inside `accumLookupBlock`. -/
abbrev lblAfterMid : ℕ := 250
/-- Accepting halt label. -/
abbrev lblAcc : ℕ := 252
/-- Rejecting halt label. -/
abbrev lblRej : ℕ := 253
/-- Total instruction count of `symCvpProgram`. -/
abbrev lblCodeLen : ℕ := 254

/-- Complete 254-instruction, 30-register catalytic counter program deciding
`symCircuitValueLang c`. -/
@[expose] def symCvpProgram (c : ℕ) : CatalyticCounterProgram where
  registers := 30
  code := List.flatten
    [ hdrBlock lblHdr lblRej,
      setupBlock c lblSetup lblRej,
      valDepthBlock lblValDepth lblRej,
      valLeafBlock lblValLeaf lblRej,
      valCABlock lblValCA lblRej,
      kSetupBlock lblKSetup,
      driverBlock lblDriver lblDispatch lblAcc lblRej,
      dispatchBlock lblDispatch lblDriverRet lblApply lblAddCh,
      applyLeavesBlock lblApply lblPopRest lblBump,
      bumpTblBlock lblBump lblAfterMid,
      addChildSumsBlock lblAddCh lblPushNext lblPopRest lblBump lblAccum,
      accumLookupBlock lblAccum lblAddCh,
      [ .halt true, .halt false ] ]

/-- Catalytic tape length polynomial `(N + 1) * N * (2 * N + 4) * (N + 1)`. -/
noncomputable def symCatPoly : Polynomial ℕ :=
  (Polynomial.X + 1) * Polynomial.X * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) *
    (Polynomial.X + 1)

theorem symCatPoly_eval (N : ℕ) :
    symCatPoly.eval N = (N + 1) * N * (2 * N + 4) * (N + 1) := by
  simp [symCatPoly]

/-! ### Block placement and halted-configuration contract -/

section ProgramPlacement

variable (c : ℕ)

@[simp] theorem symCvpProgram_registers : (symCvpProgram c).registers = 30 := by rfl

theorem symCvpProgram_code_length : (symCvpProgram c).code.length = lblCodeLen := by
  dsimp only [symCvpProgram]
  rw [List.length_flatten]
  simp [hdrBlock, setupBlock, valDepthBlock, valLeafBlock, valCABlock, kSetupBlock,
    driverBlock, dispatchBlock, applyLeavesBlock, bumpTblBlock, addChildSumsBlock,
    accumLookupBlock, readCellBlock, addCellBlock, symRippleBlock]

theorem codeAt_sym_hdr : (symCvpProgram c).CodeAt lblHdr (hdrBlock lblHdr lblRej) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_setup : (symCvpProgram c).CodeAt lblSetup (setupBlock c lblSetup lblRej) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_valDepth :
    (symCvpProgram c).CodeAt lblValDepth (valDepthBlock lblValDepth lblRej) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_valLeaf : (symCvpProgram c).CodeAt lblValLeaf (valLeafBlock lblValLeaf lblRej) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_valCA : (symCvpProgram c).CodeAt lblValCA (valCABlock lblValCA lblRej) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_kSetup : (symCvpProgram c).CodeAt lblKSetup (kSetupBlock lblKSetup) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_driver :
    (symCvpProgram c).CodeAt lblDriver (driverBlock lblDriver lblDispatch lblAcc lblRej) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_dispatch :
    (symCvpProgram c).CodeAt lblDispatch
      (dispatchBlock lblDispatch lblDriverRet lblApply lblAddCh) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_apply :
    (symCvpProgram c).CodeAt lblApply (applyLeavesBlock lblApply lblPopRest lblBump) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_bump : (symCvpProgram c).CodeAt lblBump (bumpTblBlock lblBump lblAfterMid) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_addCh :
    (symCvpProgram c).CodeAt lblAddCh
      (addChildSumsBlock lblAddCh lblPushNext lblPopRest lblBump lblAccum) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_accum :
    (symCvpProgram c).CodeAt lblAccum (accumLookupBlock lblAccum lblAddCh) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_apply_ripple :
    (symCvpProgram c).CodeAt (lblApply + 12)
      (symRippleBlock (lblApply + 12) (lblApply + 11) (reg 19) (reg 22) (const 0)) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_bump_read :
    (symCvpProgram c).CodeAt (lblBump + 5)
      (readCellBlock (lblBump + 5) (lblBump + 13) (reg 19) (reg 22) (const 1)) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_bump_ripple :
    (symCvpProgram c).CodeAt (lblBump + 14)
      (symRippleBlock (lblBump + 14) (lblBump + 21) (reg 19) (reg 22) (add (const 2) (reg 25))) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_addCh_addCell :
    (symCvpProgram c).CodeAt (lblAddCh + 10)
      (addCellBlock (lblAddCh + 10) (lblAddCh + 22) (sub (reg 19) (const 1)) (reg 24) (const 0)
        (reg 19) (reg 22) (const 1)) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_accum_read :
    (symCvpProgram c).CodeAt (lblAccum + 5)
      (readCellBlock (lblAccum + 5) (lblAccum + 13) (reg 19) (reg 22) (const 1)) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_accum_addCell :
    (symCvpProgram c).CodeAt (lblAccum + 17)
      (addCellBlock (lblAccum + 17) (lblAccum + 29) (reg 19) (reg 22) (reg 27)
        (reg 19) (reg 22) (const 0)) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_driver_read0 :
    (symCvpProgram c).CodeAt lblDriver
      (readCellBlock lblDriver (lblDriver + 8) (reg 0) (reg 4) (const 0)) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem codeAt_sym_driver_read1 :
    (symCvpProgram c).CodeAt (lblDriver + 14)
      (readCellBlock (lblDriver + 14) (lblDriver + 22) (reg 0) (reg 4) (const 0)) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

theorem sym_instr_acc : (symCvpProgram c).instr lblAcc = .halt true := by rfl

theorem sym_instr_rej : (symCvpProgram c).instr lblRej = .halt false := by rfl

end ProgramPlacement

/-- Postcondition for a halted configuration of `symCvpProgram c`: registers stay bounded by `B`
with length `30`, label stays within `lblCodeLen`, the catalytic tape equals `τ`, and the terminal
instruction halts with Boolean `ans`. -/
structure ValidHaltCfg (c B : ℕ) (τ : List Bool) (ans : Bool) (cEnd : CatCounterCfg) : Prop where
  /-- Every register value is bounded by `B`. -/
  regs_le : ∀ x ∈ cEnd.regs, x ≤ B
  /-- Register file has length `30`. -/
  regs_length : cEnd.regs.length = 30
  /-- Terminal label lies within the program bounds. -/
  label_le : cEnd.label ≤ lblCodeLen
  /-- Catalytic tape matches the initial tape `τ` bit-for-bit. -/
  cat_eq : cEnd.cat = τ
  /-- Program halts with answer `ans` at `cEnd.label`. -/
  instr_halt : (symCvpProgram c).instr cEnd.label = .halt ans

theorem rej_halt_cfg (c : ℕ) {w : List Bool} {B : ℕ} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30) :
    ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨lblRej, regs, cat⟩ cEnd ∧
      ValidHaltCfg c B cat false cEnd :=
  ⟨⟨lblRej, regs, cat⟩, .refl _,
    { regs_le := hB
      regs_length := hlen
      label_le := Nat.le_succ _
      cat_eq := rfl
      instr_halt := sym_instr_rej c }⟩

/-! ### Bank-cell bit access and low-level catalytic primitives -/

/-- Slice of `k` bits at `(ℓ, g, slot)` on catalytic tape `cat`. -/
@[expose] def cellBits (s k : ℕ) (cat : List Bool) (ℓ g slot : ℕ) : Fin k → Bool :=
  fun b => cat.getD (bankBitAddr s k ℓ g slot b.val) false

theorem decodeBanks_out_eq (d s k : ℕ) (cat : List Bool) (ℓ : Fin (d + 1)) (g : Fin s) :
    (decodeBanks d s k cat).out ℓ g = ofBits (cellBits s k cat ℓ.val g.val 0) := rfl

theorem decodeBanks_tbl_eq (d s k : ℕ) (cat : List Bool) (ℓ : Fin (d + 1)) (g : Fin s)
    (y : ZMod (2 ^ k)) :
    (decodeBanks d s k cat).tbl ℓ g y = ofBits (cellBits s k cat ℓ.val g.val (2 + y.val)) := rfl

private theorem bankAddrExpr_eval {ℓE gE slotE bE : Expr} {rg : List ℕ} {s k ℓ g slot b : ℕ}
    (hℓ : ℓE.eval rg = ℓ) (hg : gE.eval rg = g) (hs : slotE.eval rg = slot) (hb : bE.eval rg = b)
    (h1 : rg.getD 1 0 = s) (h11 : rg.getD 11 0 = k) (h12 : rg.getD 12 0 = 2 ^ k) :
    (bankAddrExpr ℓE gE slotE bE).eval rg = bankBitAddr s k ℓ g slot b := by
  simp only [bankAddrExpr, bankBitAddr, eval_add, eval_mul, eval_reg, eval_const,
    hℓ, hg, hs, hb, h1, h11, h12]

/-- Effect of adding `δ` to cell `(ℓ, g, slot)` on all three decoded banks (`out`, `sum`, `tbl`)
and on tail bits at indices `≥ flatBitCount d s k`. -/
structure BankCellUpdate (d s k ℓ g slot : ℕ) (ct ct' : List Bool) (δ : ZMod (2 ^ k)) : Prop where
  /-- Updated `out` bank entries. -/
  out_eq : ∀ (ℓ' : Fin (d + 1)) (g' : Fin s),
    (decodeBanks d s k ct').out ℓ' g' =
      (decodeBanks d s k ct).out ℓ' g' + if ℓ'.val = ℓ ∧ g'.val = g ∧ slot = 0 then δ else 0
  /-- Updated `sum` bank entries. -/
  sum_eq : ∀ (ℓ' : Fin (d + 1)) (g' : Fin s),
    (decodeBanks d s k ct').sum ℓ' g' =
      (decodeBanks d s k ct).sum ℓ' g' + if ℓ'.val = ℓ ∧ g'.val = g ∧ slot = 1 then δ else 0
  /-- Updated `tbl` bank entries. -/
  tbl_eq : ∀ (ℓ' : Fin (d + 1)) (g' : Fin s) (y : ZMod (2 ^ k)),
    (decodeBanks d s k ct').tbl ℓ' g' y =
      (decodeBanks d s k ct).tbl ℓ' g' y +
        if ℓ'.val = ℓ ∧ g'.val = g ∧ slot = 2 + y.val then δ else 0
  /-- Tail bits beyond `flatBitCount d s k` are untouched. -/
  tail_eq : ∀ idx, flatBitCount d s k ≤ idx → ct'.getD idx false = ct.getD idx false

/-- Updating only the `k` bits of cell `(ℓ, g, slot)` by `+ δ` over `ZMod (2 ^ k)` updates the
matching entry of `decodeBanks`, leaves all other entries unchanged, and preserves all tail bits
`idx ≥ flatBitCount d s k`. -/
theorem decodeBanks_update_cell {d s k ℓ g slot : ℕ} {ct ct' : List Bool}
    {δ : ZMod (2 ^ k)} (hℓ : ℓ < d + 1) (hg : g < s) (hslot : slot < 2 ^ k + 2)
    (hof : ofBits (cellBits s k ct' ℓ g slot) = ofBits (cellBits s k ct ℓ g slot) + δ)
    (hoth : ∀ idx, (∀ b < k, idx ≠ bankBitAddr s k ℓ g slot b) →
      ct'.getD idx false = ct.getD idx false) :
    BankCellUpdate d s k ℓ g slot ct ct' δ := by
  have hcell : ∀ (ℓ' : Fin (d + 1)) (g' : Fin s) (slot' : ℕ), slot' < 2 ^ k + 2 →
      ofBits (cellBits s k ct' ℓ'.val g'.val slot') =
        ofBits (cellBits s k ct ℓ'.val g'.val slot') +
          if ℓ'.val = ℓ ∧ g'.val = g ∧ slot = slot' then δ else 0 := by
    intro ℓ' g' slot' hslot'
    by_cases h : ℓ'.val = ℓ ∧ g'.val = g ∧ slot = slot'
    · rcases h with ⟨h1, h2, h3⟩
      simp only [h1, h2, ← h3, and_self, ↓reduceIte, hof]
    · simp only [h, ↓reduceIte, add_zero]
      congr 1
      funext b
      exact hoth _ fun b' hb' heq => by
        obtain ⟨h1, h2, h3, _⟩ := bankBitAddr_inj g'.isLt hslot' b.isLt hg hslot hb' heq
        exact h ⟨h1, h2, h3.symm⟩
  exact
    { out_eq := fun ℓ' g' => hcell ℓ' g' 0 (Nat.zero_lt_succ _)
      sum_eq := fun ℓ' g' => hcell ℓ' g' 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))
      tbl_eq := fun ℓ' g' y => by
        have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
        have hy : y.val < 2 ^ k := ZMod.val_lt y
        exact hcell ℓ' g' (2 + y.val) (by omega)
      tail_eq := fun idx hidx => hoth idx fun b hb heq =>
        absurd (heq ▸ bankBitAddr_lt (d := d) hℓ hg hslot hb) (not_lt_of_ge hidx) }

/-- Exact bit-for-bit restoration from bank equality and tail agreement via `ofBits_injective`. -/
theorem cat_eq_of_decodeBanks_eq {d s k : ℕ} {cat₁ cat₂ : List Bool}
    (hlen : cat₁.length = cat₂.length)
    (hdec : decodeBanks d s k cat₁ = decodeBanks d s k cat₂)
    (htail : ∀ idx, flatBitCount d s k ≤ idx → cat₁.getD idx false = cat₂.getD idx false) :
    cat₁ = cat₂ := by
  refine List.ext_getElem hlen fun idx h1 h2 => ?_
  have hgetD : cat₁.getD idx false = cat₂.getD idx false := by
    by_cases hlt : idx < flatBitCount d s k
    · have hk : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        simp [flatBitCount, hk0] at hlt
      have hs : 0 < s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        simp [flatBitCount, bankCellCount, hs0] at hlt
      let b := idx % k
      let q1 := idx / k
      let slot := q1 % (2 ^ k + 2)
      let q2 := q1 / (2 ^ k + 2)
      let g := q2 % s
      let ℓ := q2 / s
      have hb : b < k := Nat.mod_lt _ hk
      have hq1 : q1 < (d + 1) * s * (2 ^ k + 2) :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm _ _))
      have hslot : slot < 2 ^ k + 2 := Nat.mod_lt _ (Nat.zero_lt_succ _)
      have hq2 : q2 < (d + 1) * s :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq1 (Nat.mul_comm _ _))
      have hg : g < s := Nat.mod_lt _ hs
      have hℓ : ℓ < d + 1 :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq2 (Nat.mul_comm _ _))
      have hidx : bankBitAddr s k ℓ g slot b = idx := by
        unfold bankBitAddr
        have hdm1 : k * q1 + b = idx := Nat.div_add_mod idx k
        have hdm2 : (2 ^ k + 2) * q2 + slot = q1 := Nat.div_add_mod q1 (2 ^ k + 2)
        have hdm3 : s * ℓ + g = q2 := Nat.div_add_mod q2 s
        rw [Nat.mul_comm ℓ s, hdm3, Nat.mul_comm q2 (2 ^ k + 2), hdm2, Nat.mul_comm q1 k, hdm1]
      have hcell : cellBits s k cat₁ ℓ g slot = cellBits s k cat₂ ℓ g slot := by
        refine ofBits_injective ?_
        by_cases hs0 : slot = 0
        · rw [hs0]
          exact congrFun (congrFun (congrArg LayerBankState.out hdec) ⟨ℓ, hℓ⟩) ⟨g, hg⟩
        · by_cases hs1 : slot = 1
          · rw [hs1]
            exact congrFun (congrFun (congrArg LayerBankState.sum hdec) ⟨ℓ, hℓ⟩) ⟨g, hg⟩
          · have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
            let y : ZMod (2 ^ k) := ((slot - 2 : ℕ) : ZMod (2 ^ k))
            have hy : y.val = slot - 2 := ZMod.val_natCast_of_lt (by omega)
            have ht := congrFun (congrFun (congrFun (congrArg LayerBankState.tbl hdec) ⟨ℓ, hℓ⟩)
              ⟨g, hg⟩) y
            simpa only [decodeBanks_tbl_eq, hy, show 2 + (slot - 2) = slot by omega] using ht
      have := congrFun hcell ⟨b, hb⟩
      simpa only [cellBits, hidx] using this
    · exact htail idx (by omega)
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some] using hgetD

private theorem cellBits_flip_self {s k : ℕ} {cat : List Bool} {ℓ g slot p : ℕ}
    (hp : p < k) (hidx : bankBitAddr s k ℓ g slot p < cat.length) :
    cellBits s k (flipBitList cat (bankBitAddr s k ℓ g slot p)) ℓ g slot =
      Function.update (cellBits s k cat ℓ g slot) ⟨p, hp⟩
        (!(cellBits s k cat ℓ g slot ⟨p, hp⟩)) := by
  funext b
  simp only [cellBits, getD_flipBitList hidx]
  by_cases hb : b.val = p
  · obtain rfl : b = ⟨p, hp⟩ := Fin.ext hb
    simp
  · have hne : bankBitAddr s k ℓ g slot b.val ≠ bankBitAddr s k ℓ g slot p := fun heq =>
      hb (Nat.add_left_cancel heq)
    have hbe : b ≠ ⟨p, hp⟩ := fun h => hb (congrArg Fin.val h)
    simp [cellBits, hne, hbe, -List.getD_eq_getElem?_getD]

section LowLevelBlocks

variable {P : CatalyticCounterProgram} {w : List Bool}

/-- Specification of `symRippleBlock base ret ℓE gE slotE`: updates cell `(ℓ, g, slot)` via
`rippleAddBit` (`sgn = true`) or `rippleSubBit` (`sgn = false`), leaving every other catalytic bit
and registers `0..28` unchanged. -/
theorem reaches_symRippleBlock {B base ret d s k ℓ g slot : ℕ} {ℓE gE slotE : Expr}
    (hcode : P.CodeAt base (symRippleBlock base ret ℓE gE slotE))
    (hregLen : P.registers = 30)
    (hℓ : ℓ < d + 1) (hg : g < s) (hslot : slot < 2 ^ k + 2) (sgn : Bool)
    (RegCtx : List ℕ → Prop)
    (hCtxPres : ∀ rg rg', (∀ i < 29, rg'.getD i 0 = rg.getD i 0) → RegCtx rg → RegCtx rg')
    (hEvalL : ∀ rg, RegCtx rg → ℓE.eval rg = ℓ)
    (hEvalG : ∀ rg, RegCtx rg → gE.eval rg = g)
    (hEvalS : ∀ rg, RegCtx rg → slotE.eval rg = slot) :
    ∀ (rem p : ℕ) (regs : List ℕ) (cat : List Bool),
      p + rem = k → (∀ x ∈ regs, x ≤ B) → regs.length = 30 →
      regs.getD 1 0 = s → regs.getD 11 0 = k → regs.getD 12 0 = 2 ^ k →
      regs.getD 20 0 = (if sgn then 1 else 0) → regs.getD 29 0 = p →
      RegCtx regs → flatBitCount d s k ≤ cat.length →
      ∃ regs' cat',
        P.Reaches w (P.Running B) ⟨base, regs, cat⟩ ⟨ret, regs', cat'⟩ ∧
        (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 30 ∧
        (∀ i < 29, regs'.getD i 0 = regs.getD i 0) ∧
        cat'.length = cat.length ∧
        cellBits s k cat' ℓ g slot =
          (if sgn then rippleAddBit k p else rippleSubBit k p) (cellBits s k cat ℓ g slot) ∧
        (∀ idx, (∀ b < k, idx ≠ bankBitAddr s k ℓ g slot b) →
          cat'.getD idx false = cat.getD idx false) := by
  have hi0 : P.instr base = .lt (reg 29) (reg 11) (base + 1) ret :=
    hcode 0 (by simp [symRippleBlock])
  have hi1 : P.instr (base + 1) =
      .catRead (bankAddrExpr ℓE gE slotE (reg 29)) (base + 2) (base + 4) ret :=
    hcode 1 (by simp [symRippleBlock])
  have hi2 : P.instr (base + 2) =
      .catFlip (bankAddrExpr ℓE gE slotE (reg 29)) (base + 3) :=
    hcode 2 (by simp [symRippleBlock])
  have hi3 : P.instr (base + 3) = .lt (const 0) (reg 20) (base + 6) ret :=
    hcode 3 (by simp [symRippleBlock])
  have hi4 : P.instr (base + 4) =
      .catFlip (bankAddrExpr ℓE gE slotE (reg 29)) (base + 5) :=
    hcode 4 (by simp [symRippleBlock])
  have hi5 : P.instr (base + 5) = .lt (const 0) (reg 20) ret (base + 6) :=
    hcode 5 (by simp [symRippleBlock])
  have hi6 : P.instr (base + 6) = .assign 29 (add (reg 29) (const 1)) base :=
    hcode 6 (by simp [symRippleBlock])
  intro rem
  induction rem with
  | zero =>
    intro p regs cat hp hB hlen _ h11 _ _ h29 _ _
    have hpk : p = k := by omega
    subst hpk
    have hs0 := Reaches.lt (w := w) (cat := cat) hB (hregLen ▸ hlen) hi0
    simp only [eval_reg, h29, h11, Nat.lt_irrefl, ↓reduceIte] at hs0
    refine ⟨regs, cat, hs0, hB, hlen, fun _ _ => rfl, rfl, ?_, fun _ _ => rfl⟩
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [rippleSubBit_eq]
      simp
    · simp only [↓reduceIte]
      rw [rippleAddBit_eq]
      simp
  | succ rem ih =>
    intro p regs cat hp hB hlen h1 h11 h12 h20 h29 hCtx hclen
    have hkB : k ≤ B := by
      rw [← h11, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hB _ (List.getElem_mem _)
    -- Phase 1: read and flip bit `p` of cell `(ℓ, g, slot)`.
    have hpk : p < k := by omega
    have haddr_lt : bankBitAddr s k ℓ g slot p < cat.length :=
      (bankBitAddr_lt hℓ hg hslot hpk).trans_le hclen
    have ha_eval : (bankAddrExpr ℓE gE slotE (reg 29)).eval regs = bankBitAddr s k ℓ g slot p :=
      bankAddrExpr_eval (hEvalL regs hCtx) (hEvalG regs hCtx) (hEvalS regs hCtx) h29 h1 h11 h12
    have hs0 := Reaches.lt (w := w) (cat := cat) hB (hregLen ▸ hlen) hi0
    simp only [eval_reg, h29, h11, hpk, ↓reduceIte] at hs0
    let oldBit := cat.getD (bankBitAddr s k ℓ g slot p) false
    have hcat_get : cat[bankBitAddr s k ℓ g slot p]? = some oldBit := by
      simp [oldBit, List.getD_eq_getElem?_getD, haddr_lt]
    let cat1 := flipBitList cat (bankBitAddr s k ℓ g slot p)
    have hcat1_len : cat1.length = cat.length := length_flipBitList _ _
    have hcat1_other : ∀ idx, (∀ b < k, idx ≠ bankBitAddr s k ℓ g slot b) →
        cat1.getD idx false = cat.getD idx false := fun idx hidx => by
      simp [cat1, -List.getD_eq_getElem?_getD, getD_flipBitList haddr_lt, hidx p hpk]
    have hcat1_cell : cellBits s k cat1 ℓ g slot =
        Function.update (cellBits s k cat ℓ g slot) ⟨p, hpk⟩ (!oldBit) :=
      cellBits_flip_self hpk haddr_lt
    have hs1 := Reaches.catRead (w := w) (cat := cat) hB (hregLen ▸ hlen) hi1
    rw [ha_eval, hcat_get] at hs1
    have hstep : P.Reaches w (P.Running B) ⟨base, regs, cat⟩
        ⟨if oldBit = sgn then base + 6 else ret, regs, cat1⟩ := by
      cases hold : oldBit
      · simp only [hold] at hs1
        have hs4 := Reaches.catFlip (w := w) (cat := cat) hB (hregLen ▸ hlen) hi4
        rw [ha_eval] at hs4
        have hs5 := Reaches.lt (w := w) (cat := cat1) hB (hregLen ▸ hlen) hi5
        cases sgn <;>
          simpa only [eval_const, eval_reg, h20, Bool.false_eq_true, ↓reduceIte,
            Nat.lt_irrefl, Nat.zero_lt_one] using ((hs0.trans hs1).trans hs4).trans hs5
      · simp only [hold] at hs1
        have hs2 := Reaches.catFlip (w := w) (cat := cat) hB (hregLen ▸ hlen) hi2
        rw [ha_eval] at hs2
        have hs3 := Reaches.lt (w := w) (cat := cat1) hB (hregLen ▸ hlen) hi3
        cases sgn <;>
          simpa only [eval_const, eval_reg, h20, Bool.false_eq_true, Bool.true_eq_false,
            ↓reduceIte, Nat.lt_irrefl, Nat.zero_lt_one] using ((hs0.trans hs1).trans hs2).trans hs3
    -- Phase 2: either propagate carry/borrow to `p + 1` or exit immediately.
    by_cases hcont : oldBit = sgn
    · simp only [hcont, ↓reduceIte] at hstep
      obtain ⟨hs6, hB1, hlen1, hne1, hself1⟩ := Reaches.assign_bound (w := w) (cat := cat1)
        (v := p + 1) hB (hregLen ▸ hlen) hi6
        (by simp only [eval_add, eval_reg, eval_const, h29]) (by omega)
      have hlt29 : ∀ i < 29, (regs.set 29 (p + 1)).getD i 0 = regs.getD i 0 :=
        fun i hi => hne1 i (by omega)
      obtain ⟨regs', cat', hrest, hB', hlen', hreg', hclen', hcell', hoth'⟩ :=
        ih (p + 1) (regs.set 29 (p + 1)) cat1 (by omega) hB1 (hregLen ▸ hlen1)
          ((hlt29 1 (by omega)).trans h1) ((hlt29 11 (by omega)).trans h11)
          ((hlt29 12 (by omega)).trans h12) ((hlt29 20 (by omega)).trans h20)
          (hself1 (by omega)) (hCtxPres regs _ hlt29 hCtx) (by omega)
      refine ⟨regs', cat', (hstep.trans hs6).trans hrest, hB', hlen',
        fun i hi => (hreg' i hi).trans (hlt29 i hi), hclen'.trans hcat1_len, ?_,
        fun idx hidx => (hoth' idx hidx).trans (hcat1_other idx hidx)⟩
      have hob : cellBits s k cat ℓ g slot ⟨p, hpk⟩ = sgn := hcont
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcell' hob hcont ⊢
        rw [hcell', hcat1_cell, hcont]
        conv_rhs => rw [rippleSubBit_eq]
        simp only [hpk, ↓reduceDIte, hob, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte] at hcell' hob hcont ⊢
        rw [hcell', hcat1_cell, hcont]
        conv_rhs => rw [rippleAddBit_eq]
        simp only [hpk, ↓reduceDIte, hob, ↓reduceIte]
    · simp only [hcont, ↓reduceIte] at hstep
      refine ⟨regs, cat1, hstep, hB, hlen, fun _ _ => rfl, hcat1_len, ?_, hcat1_other⟩
      have hob : cellBits s k cat ℓ g slot ⟨p, hpk⟩ = !sgn := by
        cases h : oldBit <;> cases sgn <;> simp_all [oldBit, cellBits]
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hcat1_cell]
        conv_rhs => rw [rippleSubBit_eq]
        simp [hpk, hob, show oldBit = true from hob]
      · simp only [↓reduceIte]
        rw [hcat1_cell]
        conv_rhs => rw [rippleAddBit_eq]
        simp [hpk, hob, show oldBit = false from hob]

/-- Specification of `readCellBlock base ret ℓE gE slotE`: reads `(ofBits (cellBits ...)).val`
into `r25`, leaving `r0..r24` and `cat` untouched. -/
theorem reaches_readCellBlock {B base ret d s k ℓ g slot : ℕ} {ℓE gE slotE : Expr}
    (hcode : P.CodeAt base (readCellBlock base ret ℓE gE slotE))
    (hregLen : P.registers = 30)
    (hℓ : ℓ < d + 1) (hg : g < s) (hslot : slot < 2 ^ k + 2)
    (RegCtx : List ℕ → Prop)
    (hCtxPres : ∀ rg rg', (∀ i < 25, rg'.getD i 0 = rg.getD i 0) → RegCtx rg → RegCtx rg')
    (hEvalL : ∀ rg, RegCtx rg → ℓE.eval rg = ℓ)
    (hEvalG : ∀ rg, RegCtx rg → gE.eval rg = g)
    (hEvalS : ∀ rg, RegCtx rg → slotE.eval rg = slot)
    (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30)
    (h1 : regs.getD 1 0 = s) (h11 : regs.getD 11 0 = k) (h12 : regs.getD 12 0 = 2 ^ k)
    (hCtx : RegCtx regs) (hclen : flatBitCount d s k ≤ cat.length) :
    ∃ regs',
      P.Reaches w (P.Running B) ⟨base, regs, cat⟩ ⟨ret, regs', cat⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 30 ∧
      (∀ i < 25, regs'.getD i 0 = regs.getD i 0) ∧
      regs'.getD 25 0 = (ofBits (cellBits s k cat ℓ g slot)).val := by
  have hkB : k ≤ B := by
    rw [← h11, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hB _ (List.getElem_mem _)
  have h2kB : 2 ^ k ≤ B := by
    rw [← h12, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hB _ (List.getElem_mem _)
  have hi0 : P.instr base = .assign 25 (const 0) (base + 1) := hcode 0 (by simp [readCellBlock])
  have hi1 : P.instr (base + 1) = .assign 26 (const 1) (base + 2) :=
    hcode 1 (by simp [readCellBlock])
  have hi2 : P.instr (base + 2) = .assign 27 (const 0) (base + 3) :=
    hcode 2 (by simp [readCellBlock])
  have hi3 : P.instr (base + 3) = .lt (reg 27) (reg 11) (base + 4) ret :=
    hcode 3 (by simp [readCellBlock])
  have hi4 : P.instr (base + 4) =
      .catRead (bankAddrExpr ℓE gE slotE (reg 27)) (base + 5) (base + 6) (base + 6) :=
    hcode 4 (by simp [readCellBlock])
  have hi5 : P.instr (base + 5) = .assign 25 (add (reg 25) (reg 26)) (base + 6) :=
    hcode 5 (by simp [readCellBlock])
  have hi6 : P.instr (base + 6) = .assign 26 (mul (const 2) (reg 26)) (base + 7) :=
    hcode 6 (by simp [readCellBlock])
  have hi7 : P.instr (base + 7) = .assign 27 (add (reg 27) (const 1)) (base + 3) :=
    hcode 7 (by simp [readCellBlock])
  -- Phase 1: relate prefix bit-weighted sum to `(ofBits bits).val`.
  let bits := cellBits s k cat ℓ g slot
  let pfxSum (b : ℕ) : ℕ :=
    ∑ i ∈ Finset.range b, if h : i < k then (if bits ⟨i, h⟩ then 2 ^ i else 0) else 0
  have hpfx_lt : ∀ b ≤ k, pfxSum b < 2 ^ b := by
    intro b hb
    induction b with
    | zero => simp [pfxSum]
    | succ b ih =>
      have h1' : pfxSum b < 2 ^ b := ih (by omega)
      simp only [pfxSum] at h1' ⊢
      rw [Finset.sum_range_succ, pow_succ]
      split_ifs <;> omega
  have hpfx_k : pfxSum k = (ofBits bits).val := by
    have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
    have hcast : ((pfxSum k : ℕ) : ZMod (2 ^ k)) = ofBits bits := by
      simp only [pfxSum, ofBits, Nat.cast_sum]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [i.isLt, ↓reduceDIte]
      cases bits i <;> simp
    rw [← hcast, ZMod.val_natCast_of_lt (hpfx_lt k le_rfl)]
  -- Phase 2: run the bit-accumulation loop for `b = 0 .. k - 1`.
  obtain ⟨hs01, hB2, hlen2, h2_ne, h2_25, h2_26⟩ := Reaches.assign_pair (w := w) (cat := cat)
    (v₁ := 0) (v₂ := 1) hB (hregLen ▸ hlen) hi0 hi1 rfl (Nat.zero_le _) rfl
    (Nat.one_le_two_pow.trans h2kB)
  let Inv (b : ℕ) (rg : List ℕ) (ct : List Bool) : Prop :=
    (∀ i < 25, rg.getD i 0 = regs.getD i 0) ∧
      rg.getD 25 0 = pfxSum b ∧ rg.getD 26 0 = 2 ^ b ∧ ct = cat
  obtain ⟨rg', ct', hloop, hB', hlen', hlt25', h25', _, hct'⟩ :=
    Reaches.forLoop_init (P := P) (w := w) (B := B) (lInit := base + 2) (lHead := base + 3)
      (lBody := base + 4) (lInc := base + 7) (lExit := ret) (idxReg := 27) (bound := k)
      (boundE := reg 11) hi2 hi3 hi7 (by omega) hkB Inv
      (fun _ _ rg ct ⟨hlt, h25, h26, hct⟩ =>
        ⟨fun i hi => (getD_set_ne (by omega)).trans (hlt i hi),
         (getD_set_ne (by decide)).trans h25,
         (getD_set_ne (by decide)).trans h26, hct⟩)
      (fun _ _ rg _ hI => (hI.1 11 (by omega)).trans h11)
      (fun b hbk rg ct hBg hlg h27 ⟨hlt25, h25, h26, hct⟩ => by
        subst ct
        have hCtxG := hCtxPres regs rg hlt25 hCtx
        have haddr_lt : bankBitAddr s k ℓ g slot b < cat.length :=
          (bankBitAddr_lt hℓ hg hslot hbk).trans_le hclen
        have hs4 := Reaches.catRead (w := w) (cat := cat) hBg hlg hi4
        have ha_eval : (bankAddrExpr ℓE gE slotE (reg 27)).eval rg =
            bankBitAddr s k ℓ g slot b :=
          bankAddrExpr_eval (hEvalL rg hCtxG) (hEvalG rg hCtxG) (hEvalS rg hCtxG) h27
            ((hlt25 1 (by omega)).trans h1) ((hlt25 11 (by omega)).trans h11)
            ((hlt25 12 (by omega)).trans h12)
        have hget : cat[bankBitAddr s k ℓ g slot b]? = some (bits ⟨b, hbk⟩) := by
          simp [bits, cellBits, List.getD_eq_getElem?_getD, haddr_lt]
        rw [ha_eval, hget] at hs4
        have hvNext : pfxSum (b + 1) = pfxSum b + if bits ⟨b, hbk⟩ then 2 ^ b else 0 := by
          simp [pfxSum, Finset.sum_range_succ, hbk]
        have h2b1_B : 2 ^ (b + 1) ≤ B :=
          (Nat.pow_le_pow_right (by decide) (by omega)).trans h2kB
        have hvNext_B : pfxSum (b + 1) ≤ B := (hpfx_lt (b + 1) (by omega)).le.trans h2b1_B
        let rg6 := if bits ⟨b, hbk⟩ then rg.set 25 (pfxSum (b + 1)) else rg
        have hto6 : P.Reaches w (P.Running B) ⟨base + 4, rg, cat⟩ ⟨base + 6, rg6, cat⟩ := by
          cases hbb : bits ⟨b, hbk⟩
          · simp only [hbb, rg6, Bool.false_eq_true, ↓reduceIte] at hs4 ⊢
            exact hs4
          · simp only [hbb] at hs4
            have hs5 := Reaches.assign (w := w) (cat := cat) hBg hlg hi5
            simp only [eval_add, eval_reg, h25, h26,
              show pfxSum b + 2 ^ b = pfxSum (b + 1) by simp [hvNext, hbb]] at hs5
            simpa only [rg6, hbb, ↓reduceIte] using hs4.trans hs5
        have hB6 : ∀ x ∈ rg6, x ≤ B := by
          dsimp only [rg6]
          split_ifs
          · exact List.forall_mem_set_of_forall_mem hBg hvNext_B
          · exact hBg
        have hlen6 : rg6.length = P.registers := by
          dsimp only [rg6]
          split_ifs <;> simp [hlg]
        have h6_lt25 : ∀ i < 25, rg6.getD i 0 = regs.getD i 0 := fun i hi => by
          dsimp only [rg6]
          split_ifs
          · exact (getD_set_ne (by omega)).trans (hlt25 i hi)
          · exact hlt25 i hi
        have h6_25 : rg6.getD 25 0 = pfxSum (b + 1) := by
          cases hbb : bits ⟨b, hbk⟩
          · simp only [rg6, hbb, Bool.false_eq_true, ↓reduceIte, hvNext, add_zero, h25]
          · simp only [rg6, hbb, ↓reduceIte, getD_set_self (show 25 < rg.length by omega)]
        have h6_26 : rg6.getD 26 0 = 2 ^ b := by
          dsimp only [rg6]
          split_ifs
          · exact (getD_set_ne (by decide)).trans h26
          · exact h26
        have h6_27 : rg6.getD 27 0 = b := by
          dsimp only [rg6]
          split_ifs
          · exact (getD_set_ne (by decide)).trans h27
          · exact h27
        obtain ⟨hs6, hB7, hlen7, h7_ne, h7_26⟩ := Reaches.assign_bound (w := w) (cat := cat)
          (v := 2 ^ (b + 1)) hB6 hlen6 hi6
          (by simp only [eval_mul, eval_const, eval_reg, h6_26, ← pow_succ']) h2b1_B
        exact ⟨rg6.set 26 (2 ^ (b + 1)), cat, hto6.trans hs6, hB7, hlen7,
          (h7_ne 27 (by decide)).trans h6_27,
          fun i hi => (h7_ne i (by omega)).trans (h6_lt25 i hi),
          (h7_ne 25 (by decide)).trans h6_25, h7_26 (by omega), rfl⟩)
      ((regs.set 25 0).set 26 1) cat hB2 hlen2
      ⟨fun i hi => h2_ne i (by omega) (by omega),
       by simpa [pfxSum] using h2_25 (by decide) (by omega),
       by simpa using h2_26 (by omega), rfl⟩
  subst ct'
  exact ⟨rg', hs01.trans hloop, hB', hregLen ▸ hlen', hlt25', h25'.trans hpfx_k⟩

/-- Specification of `addCellBlock base ret sL sG sSlot dL dG dSlot`: adds
`signedOne sgn * ofBits (cellBits s k cat sℓ sg ss)` to disjoint cell `(dℓ, dg, ds)` over
`ZMod (2 ^ k)`, leaving all other catalytic bits and `r0..r27` unchanged. -/
theorem reaches_addCellBlock {B base ret d s k sℓ sg ss dℓ dg ds : ℕ}
    {sL sG sSlot dL dG dSlot : Expr}
    (hcode : P.CodeAt base (addCellBlock base ret sL sG sSlot dL dG dSlot))
    (hregLen : P.registers = 30)
    (hsℓ : sℓ < d + 1) (hsg : sg < s) (hss : ss < 2 ^ k + 2)
    (hdℓ : dℓ < d + 1) (hdg : dg < s) (hds : ds < 2 ^ k + 2)
    (hdisj : (sℓ, sg, ss) ≠ (dℓ, dg, ds)) (sgn : Bool)
    (RegCtx : List ℕ → Prop)
    (hCtxPres : ∀ rg rg', (∀ i < 28, rg'.getD i 0 = rg.getD i 0) → RegCtx rg → RegCtx rg')
    (hSrcL : ∀ rg, RegCtx rg → sL.eval rg = sℓ)
    (hSrcG : ∀ rg, RegCtx rg → sG.eval rg = sg)
    (hSrcS : ∀ rg, RegCtx rg → sSlot.eval rg = ss)
    (hDstL : ∀ rg, RegCtx rg → dL.eval rg = dℓ)
    (hDstG : ∀ rg, RegCtx rg → dG.eval rg = dg)
    (hDstS : ∀ rg, RegCtx rg → dSlot.eval rg = ds)
    (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30)
    (h1 : regs.getD 1 0 = s) (h11 : regs.getD 11 0 = k) (h12 : regs.getD 12 0 = 2 ^ k)
    (h20 : regs.getD 20 0 = if sgn then 1 else 0)
    (hCtx : RegCtx regs) (hclen : flatBitCount d s k ≤ cat.length) :
    ∃ regs' cat',
      P.Reaches w (P.Running B) ⟨base, regs, cat⟩ ⟨ret, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 30 ∧
      (∀ i < 28, regs'.getD i 0 = regs.getD i 0) ∧
      cat'.length = cat.length ∧
      ofBits (cellBits s k cat' dℓ dg ds) =
        ofBits (cellBits s k cat dℓ dg ds) + signedOne sgn * ofBits (cellBits s k cat sℓ sg ss) ∧
      (∀ idx, (∀ b < k, idx ≠ bankBitAddr s k dℓ dg ds b) →
        cat'.getD idx false = cat.getD idx false) := by
  have hkB : k ≤ B := by
    rw [← h11, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hB _ (List.getElem_mem _)
  have hi0 : P.instr base = .assign 28 (const 0) (base + 1) :=
    hcode 0 (by simp [addCellBlock, symRippleBlock])
  have hi1 : P.instr (base + 1) = .lt (reg 28) (reg 11) (base + 2) ret :=
    hcode 1 (by simp [addCellBlock, symRippleBlock])
  have hi2 : P.instr (base + 2) =
      .catRead (bankAddrExpr sL sG sSlot (reg 28)) (base + 3) (base + 4) (base + 4) :=
    hcode 2 (by simp [addCellBlock, symRippleBlock])
  have hi3 : P.instr (base + 3) = .assign 29 (reg 28) (base + 5) :=
    hcode 3 (by simp [addCellBlock, symRippleBlock])
  have hi4 : P.instr (base + 4) = .assign 28 (add (reg 28) (const 1)) (base + 1) :=
    hcode 4 (by simp [addCellBlock, symRippleBlock])
  have hrip : P.CodeAt (base + 5) (symRippleBlock (base + 5) (base + 4) dL dG dSlot) :=
    (CatalyticCounterProgram.codeAt_append.mp hcode).2
  let srcBits := cellBits s k cat sℓ sg ss
  have hsrc_ne_dst : ∀ b < k, ∀ b' < k,
      bankBitAddr s k sℓ sg ss b ≠ bankBitAddr s k dℓ dg ds b' := fun b hb b' hb' heq => by
    obtain ⟨h1', h2', h3', _⟩ := bankBitAddr_inj hsg hss hb hdg hds hb' heq
    exact hdisj (by simp [h1', h2', h3'])
  let Inv (b : ℕ) (rg : List ℕ) (ct : List Bool) : Prop :=
    (∀ i < 28, rg.getD i 0 = regs.getD i 0) ∧ ct.length = cat.length ∧
      ofBits (cellBits s k ct dℓ dg ds) =
        ofBits (cellBits s k cat dℓ dg ds) +
          (∑ j ∈ Finset.range b, if hj : j < k then
            (if srcBits ⟨j, hj⟩ then signedOne sgn * (2 ^ j : ZMod (2 ^ k)) else 0)
          else 0) ∧
      (∀ idx, (∀ b' < k, idx ≠ bankBitAddr s k dℓ dg ds b') →
        ct.getD idx false = cat.getD idx false)
  obtain ⟨regs', cat', hrun, hB', hlen', hreg', hcl', hof', hoth'⟩ :=
    Reaches.forLoop_init (P := P) (w := w) (B := B) (lInit := base) (lHead := base + 1)
      (lBody := base + 2) (lInc := base + 4) (lExit := ret) (idxReg := 28) (bound := k)
      (boundE := reg 11) hi0 hi1 hi4 (by omega) hkB Inv
      (fun _ _ rg ct ⟨hreg, hcl, hof, hoth⟩ =>
        ⟨fun i hi => (getD_set_ne (by omega)).trans (hreg i hi), hcl, hof, hoth⟩)
      (fun _ _ rg _ hI => (hI.1 11 (by omega)).trans h11)
      (fun b hbk rg ct hBg hlg h28 ⟨hreg, hcl, hof, hoth⟩ => by
        have hCtxG := hCtxPres regs rg hreg hCtx
        have h1_ : rg.getD 1 0 = s := (hreg 1 (by omega)).trans h1
        have h11_ : rg.getD 11 0 = k := (hreg 11 (by omega)).trans h11
        have h12_ : rg.getD 12 0 = 2 ^ k := (hreg 12 (by omega)).trans h12
        have h20_ : rg.getD 20 0 = if sgn then 1 else 0 := (hreg 20 (by omega)).trans h20
        have hs2 := Reaches.catRead (w := w) (cat := ct) hBg hlg hi2
        have hsa : (bankAddrExpr sL sG sSlot (reg 28)).eval rg = bankBitAddr s k sℓ sg ss b :=
          bankAddrExpr_eval (hSrcL rg hCtxG) (hSrcG rg hCtxG) (hSrcS rg hCtxG) h28 h1_ h11_ h12_
        have hslt : bankBitAddr s k sℓ sg ss b < ct.length :=
          (bankBitAddr_lt hsℓ hsg hss hbk).trans_le (hcl.symm ▸ hclen)
        have hget : ct[bankBitAddr s k sℓ sg ss b]? = some (srcBits ⟨b, hbk⟩) := by
          have hsrc := hoth _ (hsrc_ne_dst b hbk)
          simpa only [srcBits, cellBits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hslt,
            Option.getD_some] using congrArg some hsrc
        rw [hsa, hget] at hs2
        cases hsb : srcBits ⟨b, hbk⟩
        · simp only [hsb] at hs2
          refine ⟨rg, ct, hs2, hBg, hlg, h28, hreg, hcl, ?_, hoth⟩
          rw [hof, Finset.sum_range_succ]
          simp [hbk, hsb]
        · simp only [hsb] at hs2
          obtain ⟨hs3, hB3, hlen3, h3_ne, h3_29⟩ := Reaches.assign_bound (w := w) (cat := ct)
            (v := b) hBg hlg hi3 (by simp only [eval_reg, h28]) (by omega)
          have h3_lt29 : ∀ i < 29, (rg.set 29 b).getD i 0 = rg.getD i 0 :=
            fun i hi => h3_ne i (by omega)
          obtain ⟨rg1, ct1, hripRun, hB1, hlen1, hreg1, hcl1, hcell1, hoth1⟩ :=
            reaches_symRippleBlock hrip hregLen hdℓ hdg hds sgn RegCtx
              (fun a b heq h => hCtxPres a b (fun i hi => heq i (by omega)) h)
              hDstL hDstG hDstS
              (k - b) b (rg.set 29 b) ct (by omega) hB3 (hregLen ▸ hlen3)
              ((h3_lt29 1 (by omega)).trans h1_) ((h3_lt29 11 (by omega)).trans h11_)
              ((h3_lt29 12 (by omega)).trans h12_) ((h3_lt29 20 (by omega)).trans h20_)
              (h3_29 (by omega)) (hCtxPres regs _ (fun i hi => (h3_lt29 i (by omega)).trans
                (hreg i hi)) hCtx) (hcl.symm ▸ hclen)
          have hof1 : ofBits (cellBits s k ct1 dℓ dg ds) =
              ofBits (cellBits s k ct dℓ dg ds) + signedOne sgn * (2 ^ b : ZMod (2 ^ k)) := by
            rw [hcell1]
            cases sgn
            · simp [ofBits_rippleSubBit, sub_eq_add_neg]
            · simp [ofBits_rippleAddBit]
          refine ⟨rg1, ct1, (hs2.trans hs3).trans hripRun, hB1, hregLen.symm ▸ hlen1,
            (hreg1 28 (by omega)).trans ((h3_lt29 28 (by omega)).trans h28),
            fun i hi => (hreg1 i (by omega)).trans ((h3_lt29 i (by omega)).trans (hreg i hi)),
            hcl1.trans hcl, ?_, fun idx hidx => (hoth1 idx hidx).trans (hoth idx hidx)⟩
          rw [hof1, hof, Finset.sum_range_succ, add_assoc]
          simp [hbk, hsb])
      regs cat hB (hregLen ▸ hlen) ⟨fun _ _ => rfl, rfl, by simp, fun _ _ => rfl⟩
  refine ⟨regs', cat', hrun, hB', hregLen ▸ hlen', hreg', hcl', ?_, hoth'⟩
  rw [hof']
  congr 1
  rw [← Fin.sum_univ_eq_sum_range, ofBits, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [j.isLt, ↓reduceDIte]
  cases hb : srcBits j <;> simp [srcBits, hb]

end LowLevelBlocks

/-- Shared 3-instruction power-of-two doubling loop (`lHead`: `rTarget < rPow → lExit / lInc1`,
`lInc1`: `rCnt := rCnt + 1 → lInc2`, `lInc2`: `rPow := 2 * rPow → lHead`) used by both
`setupBlock` (`Nat.log2 L`) and `kSetupBlock` (`Nat.log 2 m + 1`). -/
theorem reaches_pow2_loop (c : ℕ) {w : List Bool}
    {B lHead lInc1 lInc2 lExit targetReg cntReg powReg val baseCnt steps : ℕ}
    (hiH : (symCvpProgram c).instr lHead = .lt (reg targetReg) (reg powReg) lExit lInc1)
    (hi1 : (symCvpProgram c).instr lInc1 = .assign cntReg (add (reg cntReg) (const 1)) lInc2)
    (hi2 : (symCvpProgram c).instr lInc2 = .assign powReg (mul (const 2) (reg powReg)) lHead)
    (hcnt_lt : cntReg < 30) (hpow_lt : powReg < 30)
    (hne_tc : targetReg ≠ cntReg) (hne_tp : targetReg ≠ powReg) (hne_cp : cntReg ≠ powReg)
    (hstep_le : ∀ j < steps, 2 ^ (j + 1) ≤ val) (hstep_lt : val < 2 ^ (steps + 1))
    (hcntB : baseCnt + steps ≤ B) (hpowB : 2 ^ (steps + 1) ≤ B)
    (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30)
    (htgt : rg.getD targetReg 0 = val)
    (hcnt : rg.getD cntReg 0 = baseCnt) (hpow : rg.getD powReg 0 = 2) :
    ∃ rg', (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
        ⟨lHead, rg, cat⟩ ⟨lExit, rg', cat⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i, i ≠ cntReg → i ≠ powReg → rg'.getD i 0 = rg.getD i 0) ∧
      rg'.getD cntReg 0 = baseCnt + steps ∧ rg'.getD powReg 0 = 2 ^ (steps + 1) := by
  have hloop : ∀ (rem j : ℕ) (rgJ : List ℕ),
      j + rem = steps → (∀ x ∈ rgJ, x ≤ B) → rgJ.length = 30 →
      (∀ i, i ≠ cntReg → i ≠ powReg → rgJ.getD i 0 = rg.getD i 0) →
      rgJ.getD cntReg 0 = baseCnt + j → rgJ.getD powReg 0 = 2 ^ (j + 1) →
      ∃ rg', (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨lHead, rgJ, cat⟩ ⟨lExit, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
        (∀ i, i ≠ cntReg → i ≠ powReg → rg'.getD i 0 = rg.getD i 0) ∧
        rg'.getD cntReg 0 = baseCnt + steps ∧ rg'.getD powReg 0 = 2 ^ (steps + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro j rgJ hj hBJ hlenJ hpres hc hp
      have hjs : j = steps := by omega
      rw [hjs] at hc hp
      have hsH := Reaches.lt (w := w) (cat := cat) hBJ hlenJ hiH
      simp only [eval_reg, (hpres targetReg hne_tc hne_tp).trans htgt, hp, hstep_lt,
        ↓reduceIte] at hsH
      exact ⟨rgJ, hsH, hBJ, hlenJ, hpres, hc, hp⟩
    | succ rem ih =>
      intro j rgJ hj hBJ hlenJ hpres hc hp
      have hnlt : ¬ val < 2 ^ (j + 1) := not_lt_of_ge (hstep_le j (by omega))
      have hsH := Reaches.lt (w := w) (cat := cat) hBJ hlenJ hiH
      simp only [eval_reg, (hpres targetReg hne_tc hne_tp).trans htgt, hp, hnlt, ↓reduceIte] at hsH
      have h2j2B : 2 ^ (j + 2) ≤ B :=
        (Nat.pow_le_pow_right (by decide) (by omega : j + 2 ≤ steps + 1)).trans hpowB
      obtain ⟨hs12, hB2, hlen2, h2_ne, h2_c, h2_p⟩ := Reaches.assign_pair (w := w) (cat := cat)
        (v₁ := baseCnt + (j + 1)) (v₂ := 2 ^ (j + 2)) hBJ hlenJ hi1 hi2
        (by simp only [eval_add, eval_reg, eval_const, hc]; omega) (by omega)
        (by simp only [eval_mul, eval_const, eval_reg, getD_set_ne hne_cp, hp, ← pow_succ'])
        h2j2B
      obtain ⟨rg', htail, hB', hlen', hpres', hc', hp'⟩ :=
        ih (j + 1) _ (by omega) hB2 hlen2
          (fun i h1 h2 => (h2_ne i h1 h2).trans (hpres i h1 h2))
          (h2_c hne_cp hcnt_lt) (h2_p hpow_lt)
      exact ⟨rg', (hsH.trans hs12).trans htail, hB', hlen', hpres', hc', hp'⟩
  exact hloop steps 0 rg (Nat.zero_add steps) hB hlen (fun _ _ _ => rfl) (by simpa using hcnt) hpow

end Cslib.Complexity.SymCircuitValue
