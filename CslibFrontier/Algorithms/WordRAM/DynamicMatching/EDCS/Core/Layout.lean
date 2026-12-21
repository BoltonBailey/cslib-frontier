/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Spec
public import CslibFrontier.Computability.WordRAM.GhostLoop

import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.IntervalCases

/-!
# Word-RAM Register Map, Memory Layout, and Step Micro-Helpers for Dynamic EDCS

This module defines the `48`-register allocation, `58`-word header slot layout, contiguous array
base addresses inside `[base, base + P.space)`, and reusable `Basis.standard` Word-RAM micro-helpers
(`loadHdr`, `storeHdr`, `loadArr`, `storeArr`) together with their compositional step certificates.

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.rEDCS`, `encodeParams`, `initParamMap`, `hkMap`:
  register count (`48`), parameter vector encoding, and register-embedding maps.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.sNL` .. `sEpochTau`, `pUEnd` .. `pHK`: header
  scalar slots (`0..20`) and array base-pointer slots (`21..57`).
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.aUEnd` .. `aHK`, `ptrSlotVal`: contiguous array
  base addresses inside `[base, base + P.space)`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.loadHdr`, `storeHdr`, `loadArr`, `storeArr`:
  header and pointer-indirected array load/store subroutines.

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_loadHdr_step`, `exec_storeHdr_step`,
  `exec_loadArr_step`, `exec_storeArr_step`, `exec_mulAdd_step`: compositional step certificates
  with exact register and memory frame guarantees.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.ptrSlotVal_edge`, `ptrSlotVal_left`,
  `ptrSlotVal_right`, `aHK_end_eq`: address-layout arithmetic identities.

## Implementation notes

All array base addresses (`aUEnd` .. `aHK`) and `ptrSlotVal` are `@[expose]` so address disjointness
and bounds proofs reduce to linear arithmetic (`omega`). Header/array subroutines (`loadHdr`,
`storeHdr`, `loadArr`, `storeArr`) stay opaque outside this module; downstream modules reason
exclusively through the `exec_*_step` certificates.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM

/-! ## Registers and Parameter Embeddings -/

/-- Register count for the EDCS Word-RAM subroutine (`0..33` reserved for Hopcroft–Karp,
`34..47` for persistent base/frontier, I/O, and control). -/
abbrev rEDCS : ℕ := 48

/-- Parameter vector passed to `initFresh` / `initClear` in registers `0..7`. -/
@[expose] def encodeParams (P : Params) : Fin 8 → ℕ :=
  ![P.nL, P.nR, P.maxEdges, P.beta, P.betaScan, P.gamma, P.phasesK, P.epochR]

/-- Initialization parameter register `0` (`nL`). -/
abbrev rP0 : Fin 48 := 0
/-- Initialization parameter register `1` (`nR`). -/
abbrev rP1 : Fin 48 := 1
/-- Initialization parameter register `2` (`maxEdges`). -/
abbrev rP2 : Fin 48 := 2
/-- Initialization parameter register `3` (`beta`). -/
abbrev rP3 : Fin 48 := 3
/-- Initialization parameter register `4` (`betaScan`). -/
abbrev rP4 : Fin 48 := 4
/-- Initialization parameter register `5` (`gamma`). -/
abbrev rP5 : Fin 48 := 5
/-- Initialization parameter register `6` (`phasesK`). -/
abbrev rP6 : Fin 48 := 6
/-- Initialization parameter register `7` (`epochR`). -/
abbrev rP7 : Fin 48 := 7

/-- Edge-handle working register (`8`). -/
abbrev rH : Fin 48 := 8
/-- Left-endpoint working register (`9`). -/
abbrev rU : Fin 48 := 9
/-- Right-endpoint working register (`10`). -/
abbrev rV : Fin 48 := 10
/-- Loop-index scratch register (`11`). -/
abbrev rIdx : Fin 48 := 11
/-- Loop-limit scratch register (`12`). -/
abbrev rLim : Fin 48 := 12
/-- Memory pointer working register (`13`). -/
abbrev rPtr : Fin 48 := 13
/-- Primary scratch value register (`15`). -/
abbrev rVal : Fin 48 := 15
/-- Secondary scratch value register (`16`). -/
abbrev rVal2 : Fin 48 := 16
/-- Tertiary scratch value register (`17`). -/
abbrev rVal3 : Fin 48 := 17
/-- Quaternary scratch value register (`18`), used by `EDCS.Maintenance`. -/
abbrev rVal4 : Fin 48 := 18
/-- Register caching `beta` (`19`). -/
abbrev rBeta : Fin 48 := 19
/-- Register caching `betaScan` (`20`), used by `EDCS.Maintenance` and `EDCS`. -/
abbrev rBetaScan : Fin 48 := 20
/-- Register caching `gamma` (`21`), used by `EDCS.Maintenance` and `EDCS`. -/
abbrev rGamma : Fin 48 := 21
/-- Work-queue / scan vertex register (`22`). -/
abbrev rWork : Fin 48 := 22
/-- Current edge-handle cursor register (`23`). -/
abbrev rEdge : Fin 48 := 23
/-- Next edge-handle cursor register (`24`). -/
abbrev rNext : Fin 48 := 24
/-- Scratch register (`25`), used by `EDCS.Maintenance`. -/
abbrev rTmp1 : Fin 48 := 25
/-- Scratch register (`26`), used by `EDCS.Maintenance`. -/
abbrev rTmp2 : Fin 48 := 26
/-- Scratch register (`28`). -/
abbrev rTmp4 : Fin 48 := 28
/-- Scratch register (`29`). -/
abbrev rTmp5 : Fin 48 := 29
/-- Scratch register (`30`). -/
abbrev rTmp6 : Fin 48 := 30
/-- Scratch register (`31`). -/
abbrev rTmp7 : Fin 48 := 31
/-- Scratch register (`32`). -/
abbrev rTmp8 : Fin 48 := 32
/-- Scratch register (`33`). -/
abbrev rTmp9 : Fin 48 := 33

/-- Persistent base-address register (`34`). -/
abbrev rBase : Fin 48 := 34
/-- Persistent memory-frontier register (`35`). -/
abbrev rFrontier : Fin 48 := 35
/-- Dispatch operation-tag register (`36`). -/
abbrev rTag : Fin 48 := 36
/-- First operation-argument register (`37`). -/
abbrev rArg0 : Fin 48 := 37
/-- Second operation-argument register (`38`). -/
abbrev rArg1 : Fin 48 := 38
/-- Primary operation-output register (`39`). -/
abbrev rOut0 : Fin 48 := 39
/-- Secondary operation-output register (`40`). -/
abbrev rOut1 : Fin 48 := 40
/-- Cursor register (`41`). -/
abbrev rCur : Fin 48 := 41
/-- Constant-`0` register (`42`). -/
abbrev rZero : Fin 48 := 42
/-- Constant-`1` register (`43`). -/
abbrev rOne : Fin 48 := 43
/-- Hopcroft–Karp phase-index register (`44`). -/
abbrev rPhaseIdx : Fin 48 := 44
/-- Hopcroft–Karp phase-limit register (`45`). -/
abbrev rPhaseLim : Fin 48 := 45

/-- Embedding of the 34 Hopcroft–Karp registers into `Fin 48`. -/
@[expose] def hkMap : Fin 34 → Fin 48 := Fin.castLE (by decide)
/-- Embedding of the 8 initialization parameter registers into `Fin 48`. -/
@[expose] def initParamMap : Fin 8 → Fin 48 := Fin.castLE (by decide)

/-- `hkMap` is injective. -/
theorem hkMap_injective : Function.Injective hkMap := by
  intro a b h
  exact Fin.ext (by simpa [hkMap] using congrArg Fin.val h)

/-- Every register in the image of `hkMap` lies strictly below `34`. -/
theorem hkMap_lt (i : Fin 34) : (hkMap i).val < 34 := i.isLt

/-! ## Header Slots (`0..57`) and Array Base Addresses -/

/-- Header slot `0`: left bipartition size `nL`. -/
abbrev sNL : ℕ := 0
/-- Header slot `1`: right bipartition size `nR`. -/
abbrev sNR : ℕ := 1
/-- Header slot `2`: handle capacity `maxEdges`. -/
abbrev sMaxE : ℕ := 2
/-- Header slot `3`: EDCS upper threshold `beta`. -/
abbrev sBeta : ℕ := 3
/-- Header slot `4`: EDCS scan threshold `betaScan`. -/
abbrev sBetaScan : ℕ := 4
/-- Header slot `5`: EDCS slack parameter `gamma`. -/
abbrev sGamma : ℕ := 5
/-- Header slot `6`: Hopcroft–Karp phase cap `phasesK`. -/
abbrev sPhasesK : ℕ := 6
/-- Header slot `7`: lazy-epoch divisor `epochR`. -/
abbrev sEpochR : ℕ := 7
/-- Header slot `8`: handle-pool bump watermark `bump`. -/
abbrev sBump : ℕ := 8
/-- Header slot `9`: handle-pool free-stack top `freeTop`. -/
abbrev sFreeTop : ℕ := 9
/-- Header slot `10`: alive graph edge count `numG`. -/
abbrev sNumG : ℕ := 10
/-- Header slot `11`: EDCS subgraph edge count `numH`. -/
abbrev sNumH : ℕ := 11
/-- Header slot `12`: active left-vertex count `actLCnt`. -/
abbrev sActLCnt : ℕ := 12
/-- Header slot `13`: active right-vertex count `actRCnt`. -/
abbrev sActRCnt : ℕ := 13
/-- Header slot `14`: left overflow-stack length `ovLLen`. -/
abbrev sOvLLen : ℕ := 14
/-- Header slot `15`: right overflow-stack length `ovRLen`. -/
abbrev sOvRLen : ℕ := 15
/-- Header slot `16`: left scan-stack length `scLLen`. -/
abbrev sScLLen : ℕ := 16
/-- Header slot `17`: right scan-stack length `scRLen`. -/
abbrev sScRLen : ℕ := 17
/-- Header slot `18`: maintained matching cardinality `matchCard`. -/
abbrev sMatchCard : ℕ := 18
/-- Header slot `19`: remaining updates before epoch rebuild `epochRem`. -/
abbrev sEpochRem : ℕ := 19
/-- Header slot `20`: initial epoch length `epochTau`. -/
abbrev sEpochTau : ℕ := 20

/-- Header pointer slot `21`: base address of `uEnd`. -/
abbrev pUEnd : ℕ := 21
/-- Header pointer slot `22`: base address of `vEnd`. -/
abbrev pVEnd : ℕ := 22
/-- Header pointer slot `23`: base address of `alive`. -/
abbrev pAlive : ℕ := 23
/-- Header pointer slot `24`: base address of `inH`. -/
abbrev pInH : ℕ := 24
/-- Header pointer slot `25`: base address of `prevL`. -/
abbrev pPrevL : ℕ := 25
/-- Header pointer slot `26`: base address of `nextL`. -/
abbrev pNextL : ℕ := 26
/-- Header pointer slot `27`: base address of `prevR`. -/
abbrev pPrevR : ℕ := 27
/-- Header pointer slot `28`: base address of `nextR`. -/
abbrev pNextR : ℕ := 28
/-- Header pointer slot `29`: base address of `posHL`. -/
abbrev pPosHL : ℕ := 29
/-- Header pointer slot `30`: base address of `posHR`. -/
abbrev pPosHR : ℕ := 30
/-- Header pointer slot `31`: base address of `inM`. -/
abbrev pInM : ℕ := 31
/-- Header pointer slot `32`: base address of `posM`. -/
abbrev pPosM : ℕ := 32
/-- Header pointer slot `33`: base address of `matchEdges`. -/
abbrev pMatchEdges : ℕ := 33
/-- Header pointer slot `34`: base address of `freeStack`. -/
abbrev pFreeStack : ℕ := 34

/-- Header pointer slot `35`: base address of `headL`. -/
abbrev pHeadL : ℕ := 35
/-- Header pointer slot `36`: base address of `degHL`. -/
abbrev pDegHL : ℕ := 36
/-- Header pointer slot `37`: base address of `scanDegL`. -/
abbrev pScanDegL : ℕ := 37
/-- Header pointer slot `38`: base address of `actL`. -/
abbrev pActL : ℕ := 38
/-- Header pointer slot `39`: base address of `actLPos`. -/
abbrev pActLPos : ℕ := 39
/-- Header pointer slot `40`: base address of `matchL`. -/
abbrev pMatchL : ℕ := 40
/-- Header pointer slot `41`: base address of `ovStackL`. -/
abbrev pOvStackL : ℕ := 41
/-- Header pointer slot `42`: base address of `inOvL`. -/
abbrev pInOvL : ℕ := 42
/-- Header pointer slot `43`: base address of `scStackL`. -/
abbrev pScStackL : ℕ := 43
/-- Header pointer slot `44`: base address of `inScL`. -/
abbrev pInScL : ℕ := 44

/-- Header pointer slot `45`: base address of `headR`. -/
abbrev pHeadR : ℕ := 45
/-- Header pointer slot `46`: base address of `degHR`. -/
abbrev pDegHR : ℕ := 46
/-- Header pointer slot `47`: base address of `scanDegR`. -/
abbrev pScanDegR : ℕ := 47
/-- Header pointer slot `48`: base address of `actR`. -/
abbrev pActR : ℕ := 48
/-- Header pointer slot `49`: base address of `actRPos`. -/
abbrev pActRPos : ℕ := 49
/-- Header pointer slot `50`: base address of `matchR`. -/
abbrev pMatchR : ℕ := 50
/-- Header pointer slot `51`: base address of `ovStackR`. -/
abbrev pOvStackR : ℕ := 51
/-- Header pointer slot `52`: base address of `inOvR`. -/
abbrev pInOvR : ℕ := 52
/-- Header pointer slot `53`: base address of `scStackR`. -/
abbrev pScStackR : ℕ := 53
/-- Header pointer slot `54`: base address of `inScR`. -/
abbrev pInScR : ℕ := 54

/-- Header pointer slot `55`: base address of `adjHL`. -/
abbrev pAdjHL : ℕ := 55
/-- Header pointer slot `56`: base address of `adjHR`. -/
abbrev pAdjHR : ℕ := 56
/-- Header pointer slot `57`: base address of the Hopcroft–Karp scratch region. -/
abbrev pHK : ℕ := 57

/-- Base address of the edge left-endpoint array `uEnd[0..maxEdges)`. -/
@[expose] def aUEnd (_P : Params) (base : ℕ) : ℕ := base + 64
/-- Base address of the edge right-endpoint array `vEnd[0..maxEdges)`. -/
@[expose] def aVEnd (P : Params) (base : ℕ) : ℕ := base + 64 + P.maxEdges
/-- Base address of the edge-liveness flag array `alive[0..maxEdges)`. -/
@[expose] def aAlive (P : Params) (base : ℕ) : ℕ := base + 64 + 2 * P.maxEdges
/-- Base address of the EDCS-membership flag array `inH[0..maxEdges)`. -/
@[expose] def aInH (P : Params) (base : ℕ) : ℕ := base + 64 + 3 * P.maxEdges
/-- Base address of the left-adjacency doubly-linked `prevL[0..maxEdges)` array. -/
@[expose] def aPrevL (P : Params) (base : ℕ) : ℕ := base + 64 + 4 * P.maxEdges
/-- Base address of the left-adjacency doubly-linked `nextL[0..maxEdges)` array. -/
@[expose] def aNextL (P : Params) (base : ℕ) : ℕ := base + 64 + 5 * P.maxEdges
/-- Base address of the right-adjacency doubly-linked `prevR[0..maxEdges)` array. -/
@[expose] def aPrevR (P : Params) (base : ℕ) : ℕ := base + 64 + 6 * P.maxEdges
/-- Base address of the right-adjacency doubly-linked `nextR[0..maxEdges)` array. -/
@[expose] def aNextR (P : Params) (base : ℕ) : ℕ := base + 64 + 7 * P.maxEdges
/-- Base address of the handle-position array `posHL[0..maxEdges)` in `adjHL`. -/
@[expose] def aPosHL (P : Params) (base : ℕ) : ℕ := base + 64 + 8 * P.maxEdges
/-- Base address of the handle-position array `posHR[0..maxEdges)` in `adjHR`. -/
@[expose] def aPosHR (P : Params) (base : ℕ) : ℕ := base + 64 + 9 * P.maxEdges
/-- Base address of the matching-membership flag array `inM[0..maxEdges)`. -/
@[expose] def aInM (P : Params) (base : ℕ) : ℕ := base + 64 + 10 * P.maxEdges
/-- Base address of the matching-index array `posM[0..maxEdges)`. -/
@[expose] def aPosM (P : Params) (base : ℕ) : ℕ := base + 64 + 11 * P.maxEdges
/-- Base address of the packed matched-handle array `matchEdges[0..maxEdges)`. -/
@[expose] def aMatchEdges (P : Params) (base : ℕ) : ℕ := base + 64 + 12 * P.maxEdges
/-- Base address of the recycled-handle stack `freeStack[0..maxEdges)`. -/
@[expose] def aFreeStack (P : Params) (base : ℕ) : ℕ := base + 64 + 13 * P.maxEdges

/-- Start address of the 10 left-vertex arrays (`headL`..`inScL`). -/
@[expose] def aLeftBase (P : Params) (base : ℕ) : ℕ := base + 64 + 14 * P.maxEdges
/-- Base address of the left-adjacency list-head array `headL[0..nL)`. -/
@[expose] def aHeadL (P : Params) (base : ℕ) : ℕ := aLeftBase P base
/-- Base address of the left EDCS-degree array `degHL[0..nL)`. -/
@[expose] def aDegHL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + P.nL
/-- Base address of the left lazy-scan degree array `scanDegL[0..nL)`. -/
@[expose] def aScanDegL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 2 * P.nL
/-- Base address of the active left-vertex array `actL[0..nL)`. -/
@[expose] def aActL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 3 * P.nL
/-- Base address of the active left-vertex position array `actLPos[0..nL)`. -/
@[expose] def aActLPos (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 4 * P.nL
/-- Base address of the left matched-partner array `matchL[0..nL)` (`v + 1` or `0`). -/
@[expose] def aMatchL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 5 * P.nL
/-- Base address of the left overflow work stack `ovStackL[0..nL)`. -/
@[expose] def aOvStackL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 6 * P.nL
/-- Base address of the left overflow-stack membership flag array `inOvL[0..nL)`. -/
@[expose] def aInOvL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 7 * P.nL
/-- Base address of the left scan work stack `scStackL[0..nL)`. -/
@[expose] def aScStackL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 8 * P.nL
/-- Base address of the left scan-stack membership flag array `inScL[0..nL)`. -/
@[expose] def aInScL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 9 * P.nL

/-- Start address of the 10 right-vertex arrays (`headR`..`inScR`). -/
@[expose] def aRightBase (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 10 * P.nL
/-- Base address of the right-adjacency list-head array `headR[0..nR)`. -/
@[expose] def aHeadR (P : Params) (base : ℕ) : ℕ := aRightBase P base
/-- Base address of the right EDCS-degree array `degHR[0..nR)`. -/
@[expose] def aDegHR (P : Params) (base : ℕ) : ℕ := aRightBase P base + P.nR
/-- Base address of the right lazy-scan degree array `scanDegR[0..nR)`. -/
@[expose] def aScanDegR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 2 * P.nR
/-- Base address of the active right-vertex array `actR[0..nR)`. -/
@[expose] def aActR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 3 * P.nR
/-- Base address of the active right-vertex position array `actRPos[0..nR)`. -/
@[expose] def aActRPos (P : Params) (base : ℕ) : ℕ := aRightBase P base + 4 * P.nR
/-- Base address of the right matched-partner array `matchR[0..nR)` (`u + 1` or `0`). -/
@[expose] def aMatchR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 5 * P.nR
/-- Base address of the right overflow work stack `ovStackR[0..nR)`. -/
@[expose] def aOvStackR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 6 * P.nR
/-- Base address of the right overflow-stack membership flag array `inOvR[0..nR)`. -/
@[expose] def aInOvR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 7 * P.nR
/-- Base address of the right scan work stack `scStackR[0..nR)`. -/
@[expose] def aScStackR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 8 * P.nR
/-- Base address of the right scan-stack membership flag array `inScR[0..nR)`. -/
@[expose] def aInScR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 9 * P.nR

/-- Base address of the left EDCS packed-adjacency matrix `adjHL[0..nL * betaScan)`. -/
@[expose] def aAdjHL (P : Params) (base : ℕ) : ℕ := aRightBase P base + 10 * P.nR
/-- Base address of the right EDCS packed-adjacency matrix `adjHR[0..nR * betaScan)`. -/
@[expose] def aAdjHR (P : Params) (base : ℕ) : ℕ := aAdjHL P base + P.nL * P.betaScan
/-- Base address of the Hopcroft–Karp scratch region `hk[0..hkSpace)`. -/
@[expose] def aHK (P : Params) (base : ℕ) : ℕ := aAdjHR P base + P.nR * P.betaScan

/-- Exact end of the Hopcroft–Karp scratch region matches `base + P.space`. -/
theorem aHK_end_eq (P : Params) (base : ℕ) :
    aHK P base + 7 * P.nL + 5 * P.nR + P.nL * P.betaScan + 16 = base + P.space := by
  simp only [aHK, aAdjHR, aAdjHL, aRightBase, aLeftBase, Params.space]
  ring

/-- Lookup table mapping header slot `21..57` to its concrete array base address. -/
@[expose] def ptrSlotVal (P : Params) (base : ℕ) : ℕ → ℕ
  | 21 => aUEnd P base
  | 22 => aVEnd P base
  | 23 => aAlive P base
  | 24 => aInH P base
  | 25 => aPrevL P base
  | 26 => aNextL P base
  | 27 => aPrevR P base
  | 28 => aNextR P base
  | 29 => aPosHL P base
  | 30 => aPosHR P base
  | 31 => aInM P base
  | 32 => aPosM P base
  | 33 => aMatchEdges P base
  | 34 => aFreeStack P base
  | 35 => aHeadL P base
  | 36 => aDegHL P base
  | 37 => aScanDegL P base
  | 38 => aActL P base
  | 39 => aActLPos P base
  | 40 => aMatchL P base
  | 41 => aOvStackL P base
  | 42 => aInOvL P base
  | 43 => aScStackL P base
  | 44 => aInScL P base
  | 45 => aHeadR P base
  | 46 => aDegHR P base
  | 47 => aScanDegR P base
  | 48 => aActR P base
  | 49 => aActRPos P base
  | 50 => aMatchR P base
  | 51 => aOvStackR P base
  | 52 => aInOvR P base
  | 53 => aScStackR P base
  | 54 => aInScR P base
  | 55 => aAdjHL P base
  | 56 => aAdjHR P base
  | 57 => aHK P base
  | _ => 0

section PointerSlotArithmetic

variable (P : Params) (base : ℕ)

/-- Linear progression formula for edge-array pointer slots `21..34`. -/
theorem ptrSlotVal_edge {s : ℕ} (h1 : 21 ≤ s) (h2 : s < 35) :
    base + 64 + (s - 21) * P.maxEdges = ptrSlotVal P base s := by
  interval_cases s <;>
    simp only [ptrSlotVal, aUEnd, aVEnd, aAlive, aInH, aPrevL, aNextL, aPrevR, aNextR,
      aPosHL, aPosHR, aInM, aPosM, aMatchEdges, aFreeStack] <;>
    omega

/-- Linear progression formula for left-vertex pointer slots `35..44`. -/
theorem ptrSlotVal_left {s : ℕ} (h1 : 35 ≤ s) (h2 : s < 45) :
    aLeftBase P base + (s - 35) * P.nL = ptrSlotVal P base s := by
  interval_cases s <;>
    simp only [ptrSlotVal, aHeadL, aDegHL, aScanDegL, aActL, aActLPos, aMatchL,
      aOvStackL, aInOvL, aScStackL, aInScL] <;>
    omega

/-- Linear progression formula for right-vertex pointer slots `45..54`. -/
theorem ptrSlotVal_right {s : ℕ} (h1 : 45 ≤ s) (h2 : s < 55) :
    aRightBase P base + (s - 45) * P.nR = ptrSlotVal P base s := by
  interval_cases s <;>
    simp only [ptrSlotVal, aHeadR, aDegHR, aScanDegR, aActR, aActRPos, aMatchR,
      aOvStackR, aInOvR, aScStackR, aInScR] <;>
    omega

end PointerSlotArithmetic

/-! ## Header and Array Access Micro-Helpers -/

/-- Load header slot `slot` (at `mem[base + slot]`) into register `dst`. -/
def loadHdr (dst : Fin 48) (slot : ℕ) : Code .standard 48 :=
  ram[ rPtr ← #slot; rPtr ← rBase + rPtr; dst ← *rPtr ]

/-- Store register `src` into header slot `slot` (at `mem[base + slot]`). -/
def storeHdr (slot : ℕ) (src : Fin 48) : Code .standard 48 :=
  ram[ rPtr ← #slot; rPtr ← rBase + rPtr; *rPtr ← src ]

/-- Load array entry `mem[mem[base + ptrSlot] + idx]` into register `dst`. -/
def loadArr (dst : Fin 48) (ptrSlot : ℕ) (idx : Fin 48) : Code .standard 48 :=
  ram[ rPtr ← #ptrSlot; rPtr ← rBase + rPtr; rPtr ← *rPtr; rPtr ← rPtr + idx; dst ← *rPtr ]

/-- Store register `src` into array entry `mem[mem[base + ptrSlot] + idx]`. -/
def storeArr (ptrSlot : ℕ) (idx src : Fin 48) : Code .standard 48 :=
  ram[ rPtr ← #ptrSlot; rPtr ← rBase + rPtr; rPtr ← *rPtr; rPtr ← rPtr + idx; *rPtr ← src ]

private theorem exec_loadHdr {w base slot : ℕ} {dst : Fin 48} {x : Data 48}
    (hb : x.regs rBase = base) (hfit : Fits w (base + slot)) :
    ExecWithin w (loadHdr dst slot) x ((x.set rPtr (base + slot)).set dst (x.mem (base + slot)))
      3 := by
  refine WP.execWithin ?_
  have hslot : Fits w slot := hfit.of_le (by omega)
  wram_exec [loadHdr, hb, hslot, hfit]
  ext i
  · by_cases hi : i = dst
    · subst hi
      simp [Data.set]
    · by_cases hp : i = rPtr
      · subst hp
        simp [Data.set, hi]
      · simp [Data.set, hi, hp]
  · rfl

/-- Direct execution semantics of `storeHdr slot src` (3 steps). -/
theorem exec_storeHdr {w base slot : ℕ} {src : Fin 48} {x : Data 48}
    (hsrc : src ≠ rPtr) (hb : x.regs rBase = base) (hfit : Fits w (base + slot)) :
    ExecWithin w (storeHdr slot src) x
      ((x.set rPtr (base + slot)).write (base + slot) (x.regs src)) 3 := by
  refine WP.execWithin ?_
  have hslot : Fits w slot := hfit.of_le (by omega)
  wram_exec [storeHdr, hb, hslot, hfit, hsrc]
  ext i
  · simp [Data.set, Data.write]
  · simp [Data.set, Data.write]

private theorem exec_loadArr {w base ptrSlot : ℕ} {dst idx : Fin 48} {x : Data 48}
    (hidx : idx ≠ rPtr) (hb : x.regs rBase = base)
    (hfit_slot : Fits w (base + ptrSlot))
    (hfit_addr : Fits w (x.mem (base + ptrSlot) + x.regs idx)) :
    ExecWithin w (loadArr dst ptrSlot idx) x
      ((x.set rPtr (x.mem (base + ptrSlot) + x.regs idx)).set dst
        (x.mem (x.mem (base + ptrSlot) + x.regs idx))) 5 := by
  refine WP.execWithin ?_
  have hslot : Fits w ptrSlot := hfit_slot.of_le (by omega)
  wram_exec [loadArr, hb, hslot, hfit_slot, hfit_addr, hidx]
  ext i
  · by_cases hi : i = dst
    · subst hi
      simp [Data.set]
    · by_cases hp : i = rPtr
      · subst hp
        simp [Data.set, hi]
      · simp [Data.set, hi, hp]
  · rfl

private theorem exec_storeArr {w base ptrSlot : ℕ} {idx src : Fin 48} {x : Data 48}
    (hidx : idx ≠ rPtr) (hsrc : src ≠ rPtr) (hb : x.regs rBase = base)
    (hfit_slot : Fits w (base + ptrSlot))
    (hfit_addr : Fits w (x.mem (base + ptrSlot) + x.regs idx)) :
    ExecWithin w (storeArr ptrSlot idx src) x
      ((x.set rPtr (x.mem (base + ptrSlot) + x.regs idx)).write
        (x.mem (base + ptrSlot) + x.regs idx) (x.regs src)) 5 := by
  refine WP.execWithin ?_
  have hslot : Fits w ptrSlot := hfit_slot.of_le (by omega)
  wram_exec [storeArr, hb, hslot, hfit_slot, hfit_addr, hidx, hsrc]
  ext i
  · simp [Data.set, Data.write]
  · simp [Data.set, Data.write]

/-- Compositional execution step for `loadHdr`. -/
theorem exec_loadHdr_step {w base slot : ℕ} {dst : Fin 48} {x : Data 48}
    (hdst : dst ≠ rBase) (hb : x.regs rBase = base) (hfit : Fits w (base + slot)) :
    ∃ y, ExecWithin w (loadHdr dst slot) x y 3 ∧
      y.mem = x.mem ∧ y.regs rBase = base ∧ y.regs dst = x.mem (base + slot) ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → y.regs i = x.regs i) := by
  refine ⟨(x.set rPtr (base + slot)).set dst (x.mem (base + slot)),
    exec_loadHdr hb hfit, rfl, ?_, by simp [Data.set],
    fun i hi1 hi2 => by simp [Data.set, hi1, hi2]⟩
  have hbp : rBase ≠ rPtr := by decide
  simp [Data.set, hdst.symm, hbp, hb]

/-- Compositional execution step for `storeHdr`. -/
theorem exec_storeHdr_step {w base slot val : ℕ} {src : Fin 48} {x : Data 48}
    (hsrc : src ≠ rPtr) (hb : x.regs rBase = base) (hv : x.regs src = val)
    (hfit : Fits w (base + slot)) :
    ∃ y, ExecWithin w (storeHdr slot src) x y 3 ∧
      (∀ i : Fin 48, i ≠ rPtr → y.regs i = x.regs i) ∧
      y.mem (base + slot) = val ∧
      (∀ a, a ≠ base + slot → y.mem a = x.mem a) := by
  refine ⟨(x.set rPtr (base + slot)).write (base + slot) (x.regs src),
    exec_storeHdr hsrc hb hfit, fun i hi => by simp [Data.write, Data.set, hi],
    by simp [Data.write, Data.set, hv], fun a ha => by simp [Data.write, Data.set, ha]⟩

/-- Compositional execution step for `loadArr`. -/
theorem exec_loadArr_step {w base ptrSlot idxVal : ℕ} {dst idx : Fin 48} {x : Data 48}
    (hdst : dst ≠ rBase) (hidx : idx ≠ rPtr) (hb : x.regs rBase = base)
    (hidx_eq : x.regs idx = idxVal)
    (hfit_slot : Fits w (base + ptrSlot))
    (hfit_addr : Fits w (x.mem (base + ptrSlot) + idxVal)) :
    ∃ y, ExecWithin w (loadArr dst ptrSlot idx) x y 5 ∧
      y.mem = x.mem ∧ y.regs rBase = base ∧
      y.regs dst = x.mem (x.mem (base + ptrSlot) + idxVal) ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → y.regs i = x.regs i) := by
  refine ⟨(x.set rPtr (x.mem (base + ptrSlot) + x.regs idx)).set dst
      (x.mem (x.mem (base + ptrSlot) + x.regs idx)),
    exec_loadArr hidx hb hfit_slot (by rwa [hidx_eq]), rfl, ?_, by simp [Data.set, hidx_eq],
    fun i hi1 hi2 => by simp [Data.set, hi1, hi2]⟩
  have hbp : rBase ≠ rPtr := by decide
  simp [Data.set, hdst.symm, hbp, hb]

/-- Compositional execution step for `storeArr`. -/
theorem exec_storeArr_step {w base ptrSlot idxVal val : ℕ} {idx src : Fin 48} {x : Data 48}
    (hidx : idx ≠ rPtr) (hsrc : src ≠ rPtr) (hb : x.regs rBase = base)
    (hidx_eq : x.regs idx = idxVal) (hval_eq : x.regs src = val)
    (hfit_slot : Fits w (base + ptrSlot))
    (hfit_addr : Fits w (x.mem (base + ptrSlot) + idxVal)) :
    ∃ y, ExecWithin w (storeArr ptrSlot idx src) x y 5 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → y.regs i = x.regs i) ∧
      y.mem (x.mem (base + ptrSlot) + idxVal) = val ∧
      (∀ a, a ≠ x.mem (base + ptrSlot) + idxVal → y.mem a = x.mem a) := by
  refine ⟨(x.set rPtr (x.mem (base + ptrSlot) + x.regs idx)).write
      (x.mem (base + ptrSlot) + x.regs idx) (x.regs src),
    exec_storeArr hidx hsrc hb hfit_slot (by rwa [hidx_eq]), ?_,
    fun i hi => by simp [Data.write, Data.set, hi],
    by simp [Data.write, Data.set, hidx_eq, hval_eq],
    fun a ha => by simp [Data.write, Data.set, hidx_eq, ha]⟩
  have hbp : rBase ≠ rPtr := by decide
  simp [Data.write, Data.set, hbp, hb]

/-- Single-step no-op (`r ← r`). -/
theorem exec_nop_step {w : ℕ} (r : Fin 48) (x : Data 48) :
    ExecWithin w (ram[ r ← r ] : Code .standard 48) x x 1 := by
  refine WP.execWithin ?_
  wram_exec
  ext i
  · by_cases hi : i = r
    · subst hi
      simp [Data.set]
    · simp [Data.set]
  · rfl

/-- Single-step register increment (`dst ← src + rOne`). -/
theorem exec_addOne_step {w v : ℕ} {dst src : Fin 48} {x : Data 48}
    (hs : x.regs src = v) (h1 : x.regs rOne = 1) (hfit : Fits w (v + 1)) :
    ExecWithin w (ram[ dst ← src + rOne ] : Code .standard 48) x (x.set dst (v + 1)) 1 := by
  refine WP.execWithin ?_
  wram_exec [hs, h1, hfit]
  rfl

/-- Single-step register decrement (`dst ← src - rOne`). -/
theorem exec_subOne_step {w v : ℕ} {dst src : Fin 48} {x : Data 48}
    (hs : x.regs src = v) (h1 : x.regs rOne = 1) (hfit : Fits w (v - 1)) :
    ExecWithin w (ram[ dst ← src - rOne ] : Code .standard 48) x (x.set dst (v - 1)) 1 := by
  refine WP.execWithin ?_
  wram_exec [hs, h1, hfit]
  rfl

/-- Two-instruction multiply-and-add stride index step `dst1 ← vReg * rBetaScan;
dst2 ← dst1 + offReg`. -/
theorem exec_mulAdd_step {w v bs off : ℕ} {vReg offReg dst1 dst2 : Fin 48} {x : Data 48}
    (hv : x.regs vReg = v) (hbs : x.regs rBetaScan = bs) (hoff : x.regs offReg = off)
    (hne : offReg ≠ dst1) (hf2 : Fits w (v * bs + off)) :
    ExecWithin w (ram[ dst1 ← vReg * rBetaScan; dst2 ← dst1 + offReg ] : Code .standard 48) x
      ((x.set dst1 (v * bs)).set dst2 (v * bs + off)) 2 := by
  refine WP.execWithin ?_
  wram_exec [hv, hbs, hoff, hne, (by fits : Fits w (v * bs)), hf2]
  rfl

private theorem exec_set_storeHdr_step {w base slot v' t : ℕ} {c : Code .standard 48}
    {dst : Fin 48} {x : Data 48}
    (hdst_p : dst ≠ rPtr) (hdst_b : dst ≠ rBase) (hb : x.regs rBase = base)
    (e1 : ExecWithin w c x (x.set dst v') t) (hfit_s : Fits w (base + slot)) :
    ∃ x' y, ExecWithin w c x x' t ∧
      ExecWithin w (storeHdr slot dst) x' y 3 ∧
      y.regs rBase = base ∧ y.regs dst = v' ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → y.regs i = x.regs i) ∧
      y.mem (base + slot) = v' ∧
      (∀ a, a ≠ base + slot → y.mem a = x.mem a) := by
  obtain ⟨y, e2, rry, my, fmy⟩ := exec_storeHdr_step (w := w) (base := base)
    (slot := slot) (val := v') (src := dst) (x := x.set dst v')
    hdst_p (by simp [Data.set, hdst_b.symm, hb]) (by simp [Data.set]) hfit_s
  exact ⟨x.set dst v', y, e1, e2,
    (rry rBase (by decide)).trans (by simp [Data.set, hdst_b.symm, hb]),
    (rry dst hdst_p).trans (by simp [Data.set]),
    fun i hi1 hi2 => (rry i hi1).trans (by simp [Data.set, hi2]), my, fmy⟩

/-- Increment `src` into `dst` and store into header slot `slot`. -/
theorem exec_addOne_storeHdr_step {w base slot v : ℕ} {dst src : Fin 48} {x : Data 48}
    (hdst_p : dst ≠ rPtr) (hdst_b : dst ≠ rBase) (hb : x.regs rBase = base)
    (hs : x.regs src = v) (h1 : x.regs rOne = 1)
    (hfit_v : Fits w (v + 1)) (hfit_s : Fits w (base + slot)) :
    ∃ x' y, ExecWithin w (ram[ dst ← src + rOne ] : Code .standard 48) x x' 1 ∧
      ExecWithin w (storeHdr slot dst) x' y 3 ∧
      y.regs rBase = base ∧ y.regs dst = v + 1 ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → y.regs i = x.regs i) ∧
      y.mem (base + slot) = v + 1 ∧
      (∀ a, a ≠ base + slot → y.mem a = x.mem a) :=
  exec_set_storeHdr_step hdst_p hdst_b hb (exec_addOne_step hs h1 hfit_v) hfit_s

/-- Decrement `src` into `dst` and store into header slot `slot`. -/
theorem exec_subOne_storeHdr_step {w base slot v : ℕ} {dst src : Fin 48} {x : Data 48}
    (hdst_p : dst ≠ rPtr) (hdst_b : dst ≠ rBase) (hb : x.regs rBase = base)
    (hs : x.regs src = v) (h1 : x.regs rOne = 1)
    (hfit_v : Fits w (v - 1)) (hfit_s : Fits w (base + slot)) :
    ∃ x' y, ExecWithin w (ram[ dst ← src - rOne ] : Code .standard 48) x x' 1 ∧
      ExecWithin w (storeHdr slot dst) x' y 3 ∧
      y.regs rBase = base ∧ y.regs dst = v - 1 ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → y.regs i = x.regs i) ∧
      y.mem (base + slot) = v - 1 ∧
      (∀ a, a ≠ base + slot → y.mem a = x.mem a) :=
  exec_set_storeHdr_step hdst_p hdst_b hb (exec_subOne_step hs h1 hfit_v) hfit_s

/-- Load header slot `slot` into `dst`, apply a 1-step update `c`, and store back to `slot`. -/
theorem exec_load_modify_storeHdr_step {w base slot v v' : ℕ} {c : Code .standard 48}
    {dst : Fin 48} {x : Data 48}
    (hdst_p : dst ≠ rPtr) (hdst_b : dst ≠ rBase) (hb : x.regs rBase = base)
    (hmem : x.mem (base + slot) = v) (hfit_s : Fits w (base + slot))
    (hstep : ∀ x', x'.regs dst = v →
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → x'.regs i = x.regs i) →
      ExecWithin w c x' (x'.set dst v') 1) :
    ∃ y, ExecWithin w (.seq (loadHdr dst slot) (.seq c (storeHdr slot dst))) x y 7 ∧
      y.regs rBase = base ∧ y.regs dst = v' ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → y.regs i = x.regs i) ∧
      y.mem (base + slot) = v' ∧
      (∀ a, a ≠ base + slot → y.mem a = x.mem a) := by
  obtain ⟨x1, e1, m1, hrest1⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := slot) (dst := dst) hdst_b hb hfit_s
  obtain ⟨b1, rv1, rr1⟩ := hrest1
  rw [hmem] at rv1
  obtain ⟨_, y, e2, e3, hrest2⟩ := exec_set_storeHdr_step hdst_p hdst_b b1
    (hstep x1 rv1 rr1) hfit_s
  obtain ⟨by_, rvy, rry, my, fmy⟩ := hrest2
  exact ⟨y, e1.seq (e2.seq e3), by_, rvy,
    fun i hi1 hi2 => (rry i hi1 hi2).trans (rr1 i hi1 hi2), my,
    fun a ha => (fmy a ha).trans (congrFun m1 a)⟩

/-- Convert 1-based index `idxSrc = v + 1` to 0-based `idx = v` and store `valReg` in `ptrSlot`. -/
theorem exec_subOne_storeArr_step {w base ptrSlot v val : ℕ}
    {idx idxSrc valReg : Fin 48} {x : Data 48}
    (hidx_p : idx ≠ rPtr) (hidx_b : idx ≠ rBase) (hval_p : valReg ≠ rPtr) (hval_i : valReg ≠ idx)
    (hb : x.regs rBase = base) (hs : x.regs idxSrc = v + 1) (h1 : x.regs rOne = 1)
    (hval : x.regs valReg = val) (hfit_s : Fits w (base + ptrSlot))
    (hfit_a : Fits w (x.mem (base + ptrSlot) + v)) :
    ∃ x' y, ExecWithin w (ram[ idx ← idxSrc - rOne ] : Code .standard 48) x x' 1 ∧
      ExecWithin w (storeArr ptrSlot idx valReg) x' y 5 ∧
      y.regs rBase = base ∧ y.regs idx = v ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ idx → y.regs i = x.regs i) ∧
      y.mem (x.mem (base + ptrSlot) + v) = val ∧
      (∀ a, a ≠ x.mem (base + ptrSlot) + v → y.mem a = x.mem a) := by
  have e1 : ExecWithin w (ram[ idx ← idxSrc - rOne ] : Code .standard 48) x (x.set idx v) 1 := by
    simpa using exec_subOne_step (dst := idx) hs h1
      (by simpa using hfit_a.of_le (Nat.le_add_left _ _))
  obtain ⟨y, e2, by_, hrest⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := ptrSlot) (idxVal := v) (val := val) (idx := idx) (src := valReg)
    (x := x.set idx v) hidx_p hval_p (by simp [Data.set, hidx_b.symm, hb]) (by simp [Data.set])
    (by simp [Data.set, hval_i, hval]) hfit_s hfit_a
  obtain ⟨rry, my, fmy⟩ := hrest
  exact ⟨x.set idx v, y, e1, e2, by_, (rry idx hidx_p).trans (by simp [Data.set]),
    fun i hi1 hi2 => (rry i hi1).trans (by simp [Data.set, hi2]), my, fmy⟩

/-- Take the non-zero else branch of `.branch (.eq idxSrc rZero)` to write array entry `v`. -/
theorem exec_branch_eqZero_neg_subOne_storeArr {w base ptrSlot aBase v val : ℕ}
    {idx idxSrc valReg : Fin 48} {thenCode : Code .standard 48} {x : Data 48}
    (hidx_p : idx ≠ rPtr) (hidx_b : idx ≠ rBase) (hval_p : valReg ≠ rPtr) (hval_i : valReg ≠ idx)
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (hs : x.regs idxSrc = v + 1)
    (h1 : x.regs rOne = 1) (hval : x.regs valReg = val) (hptr : x.mem (base + ptrSlot) = aBase)
    (hfit_s : Fits w (base + ptrSlot)) (hfit_a : Fits w (aBase + v)) :
    ∃ y, ExecWithin w
      (.branch (.eq idxSrc rZero) thenCode
        (.seq (ram[ idx ← idxSrc - rOne ]) (storeArr ptrSlot idx valReg))) x y 8 ∧
      y.regs rBase = base ∧ y.regs idx = v ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ idx → y.regs i = x.regs i) ∧
      y.mem (aBase + v) = val ∧ (∀ a, a ≠ aBase + v → y.mem a = x.mem a) := by
  have hnc : ¬(Cond.eq idxSrc rZero).Holds x := by
    rw [Cond.holds_eq, hs, h0]
    omega
  obtain ⟨_, y, e1, e2, hrest⟩ := exec_subOne_storeArr_step hidx_p hidx_b hval_p hval_i hb hs h1
    hval hfit_s (hptr ▸ hfit_a)
  obtain ⟨hb', hidx', hrr, hw, hfm⟩ := hrest
  exact ⟨y, (e1.seq e2).branch_neg hnc, hb', hidx', hrr, hptr ▸ hw, hptr ▸ hfm⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
