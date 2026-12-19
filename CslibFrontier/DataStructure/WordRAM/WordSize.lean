/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.WordSize.Lanes
public import CslibFrontier.DataStructure.WordRAM.WordSize.UniformInit
public import CslibFrontier.DataStructure.WordRAM.WordSize.Deterministic

/-!
# Bidirectional Word-Size Adjustment for Fixed-Memory Word-RAM Data Structures

This umbrella module re-exports the deterministic bidirectional word-size compiler lift for
fixed-memory Word-RAM data-structure interfaces (`wordBasis isExact` → `Basis.exact`, valid across
both growing `w₁ ≤ w₂` and shrinking `w₂ < w₁ ≤ C * w₂` for `2 ≤ w₂` and `Fits w₂ w₁`, packing `S`
logical `w₁`-bit words tightly into `packedWords S w₁ w₂` contiguous `w₂`-bit words) across three
focused submodules:

* `WordSize.Lanes`: shared single-word lane layout (`lane`, `packSteps`, `unpackSteps`,
  `ioOverhead`, `detStepFactor`, `detBodyOverhead`), register-only lane packing/unpacking
  (`packSelectedRegs`, `unpackSelectedRegs`), calling-convention adapters (`laneInput`,
  `laneEncode`, `laneArgMatch`, `laneDecode`, `prepare_lane_spec`), fixed-memory decoding and
  representation (`fixedDecode`, `fixedRep`, `modifies_packed`), persistent subroutine register
  slots (`subBaseReg`, `subWidthReg`, `subFrontierReg`, `subCurReg`, `subZeroReg`, `subOneReg`,
  `uniformInitParams`), and overflow-free packed-end / frontier gadgets (`packedEndReg`,
  `packedEndWithWidthRule`, `setFrontierFromLimb`).
* `WordSize.UniformInit`: basis-parametric trailing initialization-parameter binding combinators
  (`SubroutineCode.bindLastInitParam`, `SubroutineBase.bindLastInitParam`,
  `StateTransitionImpl.bindLastInitParam`), uniform runtime span/allocation preludes
  (`SpanAccessHyp`, `uniformSpanPrefix`, `uniformAllocSpan`), and parameterized body/subroutine
  builders (`wrapBidirBodyWith`, `uniformInitSetupWith`, `adjustSubroutineCodeWith`).
* `WordSize.Deterministic`: deterministic compiled bodies (`wrapBidirBody`), standalone
  `DynamicProgram` and `DynamicCertificate` wrappers (`dynamicProgramToStandard`,
  `adjustDynamicProgram`, `initBidirData`, `bidirDynamicRep`, `adjustDynamicCertificate`, native
  `Amortized` and `Bound` lifts), and uniform `SubroutineCode` / `StateTransitionImpl` wrappers
  (`adjustSubroutineCode`, `adjustStateTransition`).

Combined word-size and register-count reduction lives in the companion module
`CslibFrontier.DataStructure.WordRAM.WordSizeRegisterReduce`.
-/
