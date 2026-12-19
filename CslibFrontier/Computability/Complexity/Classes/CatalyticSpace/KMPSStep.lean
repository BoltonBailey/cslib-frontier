/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.TransparentProgram.ZModBitwise
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.PTMForest
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# KMPS compress-or-compute `CatalyticStepMachine` transition and space certificate

Defines the modular clean-state representation (`KMPSState`) and deterministic macro-step
transition (`kmpsStepMachine`) implementing the Koucký–Mertz–Pyne–Sami compress-or-compute
algorithm with on-the-fly `ZMod (2 ^ m)` transparent matrix powering ([KouckyMertzPyneSami2025],
arXiv:2504.08444v1, §1.3, Theorem 2):

- **Global head-alignment layer**: a single guard at the top of `kmpsStep` moves `(inPos, catPos)`
  to `(tgtIn, tgtCat)` for all non-measuring modes.
- **Modular phases**: startup parameter computation (`kmpsStepInit`, modes `0..4`), global
  reversible Euler-tour step and bounded loops (`kmpsStepTour`, modes `5..13`), bit-slice catalytic
  read/write (`kmpsStepBits`, modes `14..17`), on-the-fly bounded-unwind matrix entry oracle
  (`kmpsStepQuery`, modes `18..24`), ripple-carry/borrow and iterative `ZMod (2 ^ m)` matrix
  powering (`kmpsStepMat`, modes `25..32`), 1-clean-carry-bit streaming threshold evaluation
  (`kmpsStepSolve`, modes `33..39`), and outer compress-or-compute + brute-force search + exact
  unwinding (`kmpsStepComp`, modes `40..56`).
- **Linear-space transition certificate** (`kmpsStep_inSpace`) and **polynomial catalytic /
  logarithmic clean-state bounds** (`exists_poly_kmpsRegBound`, `length_eKMPSState_le`) ready for
  `CatalyticStepMachine.mem_CL` in `CompressOrCompute.lean`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §1.3, Theorem 2, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
open _root_.Turing.MultiTapeNTM.ConfigurationGraph

/-! ### Sub-records and `enc_structure` encodings for `KMPSState` -/

/-- Control mode and physical head tracking. -/
structure KMPSHead where
  /-- Current finite-control mode (`0..56`). -/
  mode : ℕ
  /-- Current physical input-head position (`0..n + 1`). -/
  inPos : ℕ
  /-- Target input-head position before the next mode step executes. -/
  tgtIn : ℕ
  /-- Current physical catalytic-head position. -/
  catPos : ℕ
  /-- Target catalytic-head position before the next mode step executes. -/
  tgtCat : ℕ

/-- Instance parameters computed once during Phase 0. -/
structure KMPSParams where
  /-- Input word length `n = w.length`. -/
  n : ℕ
  /-- Clean work-tape half-window radius `s = dM * (Nat.log2 n + 1)`. -/
  s : ℕ
  /-- Active catalytic slice length `c = pM.eval n`. -/
  c : ℕ
  /-- Base-3 clean-tape code cardinality `3 ^ (2 * s + 1)`. -/
  pow3 : ℕ
  /-- Clean-configuration cardinality `ptmWCard k |State| n s c`. -/
  wCard : ℕ
  /-- Per-level compression bit width `b = Nat.clog 2 (wCard + 1) + 1`. -/
  b : ℕ
  /-- Small-tree size threshold `kThr = 2 ^ (2 * b)`. -/
  kThr : ℕ
  /-- Maximum compression depth `mSteps = c / b + 2`. -/
  mSteps : ℕ
  /-- Matrix-powering exponent `dPow = Nat.clog 2 (kThr + 1)`. -/
  dPow : ℕ
  /-- Matrix power `lPow = 2 ^ dPow`. -/
  lPow : ℕ
  /-- Per-entry `ZMod (2 ^ bitW)` bit width
  `bitW = ptmBitWidth kThr = lPow * (dPow + 1) + lPow + 2`. -/
  bitW : ℕ
  /-- Catalytic offset where region `C` (matrix registers) begins. -/
  extraBase : ℕ
  /-- Encoded clean-configuration index of the initial PTM configuration. -/
  initCode : ℕ

/-- Outer compress-or-compute and brute-force search state. -/
structure KMPSComp where
  /-- Remaining recursive compression steps `compT`. -/
  compT : ℕ
  /-- Catalytic tape offset of the currently active `c`-bit slice. -/
  actOff : ℕ
  /-- Current candidate catalyst index during brute-force fallback search. -/
  brIdx : ℕ
  /-- Whether the solver is currently executing the brute-force fallback branch. -/
  inBrute : Bool
  /-- Computed decision bit to output once the catalytic tape is fully unwound. -/
  ans : Bool

/-- Reversible Euler-tour step and bounded-loop state. -/
structure KMPSTour where
  /-- Direction of Euler-tour movement (`true` = `tourNext`, `false` = `tourPrev`). -/
  fwd : Bool
  /-- Encoded clean vertex (`0` for root `none`, `w + 1` for `some w`). -/
  node : ℕ
  /-- Euler-tour edge orientation (`true` = entering, `false` = leaving). -/
  dir : Bool
  /-- Child-scan direction (`true` = upward `firstChildFrom`,
  `false` = downward `lastChildBelow`). -/
  scanUp : Bool
  /-- Current candidate child index during child scan. -/
  scanIdx : ℕ
  /-- Return mode after a single `tourNext`/`tourPrev` step completes. -/
  ret : ℕ
  /-- Remaining or elapsed tour steps in bounded walk / size test / rank / unwind loops. -/
  steps : ℕ
  /-- Pre-order discovery rank counter. -/
  cnt : ℕ
  /-- Target discovery rank or step limit for the active tour loop. -/
  goal : ℕ
  /-- Return mode after a bounded tour loop completes. -/
  loopRet : ℕ

/-- Catalytic bit-slice read/write state. -/
structure KMPSBits where
  /-- Starting catalytic bit offset of the slice being read or written. -/
  off : ℕ
  /-- Number of bits in the slice. -/
  len : ℕ
  /-- Current bit index `0..len` within the slice. -/
  idx : ℕ
  /-- Accumulated integer value being read from or written to the slice. -/
  acc : ℕ
  /-- Current power of two `2 ^ idx` used during LSB-first reading. -/
  pow2 : ℕ
  /-- Whether `kmpsStepBits` clears the read bits to `false` as it reads them. -/
  clear : Bool
  /-- Return mode after the bit-slice operation completes. -/
  ret : ℕ

/-- On-the-fly matrix-entry oracle state. -/
structure KMPSQuery where
  /-- Matrix row index `u` (`0..kThr`). -/
  u : ℕ
  /-- Matrix column index `v` (`0..kThr`). -/
  v : ℕ
  /-- Accumulated matrix entry value in `{0, 1, 2}` across both coins. -/
  val : ℕ
  /-- Currently simulated coin value (`false`, then `true`). -/
  coin : Bool
  /-- Saved vertex code at rank `u` while unwinding the coin successor. -/
  savedNode : ℕ
  /-- Saved tour-step count used to rewind back to the root after inspecting rank `u`. -/
  savedSteps : ℕ
  /-- Whether the simulated PTM step toggled a catalytic cell that must be restored. -/
  savedFlip : Bool
  /-- Catalytic cell index toggled by the simulated PTM step, when `savedFlip = true`. -/
  savedCell : ℕ

/-- Streaming LSB-to-MSB threshold extraction state. -/
structure KMPSStream where
  /-- Discovery rank of the initial PTM configuration inside the active small tree. -/
  iStart : ℕ
  /-- Current bit position `0..bitW` being streamed from the `(iStart, kThr)` matrix entry. -/
  jBit : ℕ
  /-- Target entry bit read from register `0` before the forward/backward powering passes. -/
  tBit : Bool
  /-- Single clean carry bit tracking `entry_after - entry_before` across bit positions. -/
  carry : Bool
  /-- Whether any non-zero bit strictly below `lPow - 2` has been seen. -/
  seenLo : Bool
  /-- Value of bit `lPow - 2` of the streamed entry. -/
  bitThr : Bool
  /-- Whether any non-zero bit strictly above `lPow - 2` has been seen. -/
  seenHi : Bool
  /-- Sign of the current powering pass (`true` = `+A ^ lPow`, `false` = `-A ^ lPow`). -/
  passSign : Bool

/-- Iterative `matPowIterStep` stack and matrix loop state. -/
structure KMPSPow where
  /-- Base-37 encoded frame stack for iterative transparent matrix powering. -/
  stk : ℕ
  /-- Number of frames currently pushed on `stk`. -/
  stkLen : ℕ
  /-- Destination matrix register index in region `C`. -/
  dst : ℕ
  /-- Left source matrix register index for multiply-accumulate. -/
  regA : ℕ
  /-- Right source matrix register index for multiply-accumulate. -/
  regB : ℕ
  /-- Sign of the active matrix addition or multiply-accumulate (`true` = add, `false` = sub). -/
  sign : Bool
  /-- Outer row index `u` in matrix addition/multiplication loops. -/
  u : ℕ
  /-- Inner column index `v` in matrix addition/multiplication loops. -/
  v : ℕ
  /-- Shared summation index `w` in matrix multiplication loops. -/
  w : ℕ
  /-- Bit position `bi` of the left operand in schoolbook bitwise multiplication. -/
  bi : ℕ
  /-- Bit position `bj` of the right operand in schoolbook bitwise multiplication. -/
  bj : ℕ

/-- Single-bit catalytic ripple-add / ripple-sub state. -/
structure KMPSRip where
  /-- Base catalytic offset of the `bitW`-bit integer register being rippled. -/
  base : ℕ
  /-- Current bit position `pos < bitW` during carry/borrow propagation. -/
  pos : ℕ
  /-- Ripple direction (`true` = add `2 ^ pos`, `false` = subtract `2 ^ pos`). -/
  sign : Bool
  /-- Return mode after ripple propagation finishes. -/
  ret : ℕ

/-- Full clean state of the KMPS compress-or-compute `CatalyticStepMachine`. -/
structure KMPSState where
  /-- Control mode and physical head tracking. -/
  head : KMPSHead
  /-- Precomputed instance parameters. -/
  params : KMPSParams
  /-- Outer compress-or-compute and brute-force state. -/
  comp : KMPSComp
  /-- Reversible Euler-tour and bounded-loop state. -/
  tour : KMPSTour
  /-- Catalytic bit-slice read/write state. -/
  bits : KMPSBits
  /-- On-the-fly matrix-entry oracle state. -/
  query : KMPSQuery
  /-- Streaming threshold extraction state. -/
  stream : KMPSStream
  /-- Iterative transparent matrix powering state. -/
  pow : KMPSPow
  /-- Ripple-carry / ripple-borrow state. -/
  rip : KMPSRip

/-- Binary structure encoding for `KMPSHead` (fields serialized in declaration order via
`encProd`). -/
enc_structure eKMPSHead : KMPSHead where
  mode : encNat, inPos : encNat, tgtIn : encNat, catPos : encNat, tgtCat : encNat

/-- Binary structure encoding for `KMPSParams` (fields serialized in declaration order via
`encProd`). -/
enc_structure eKMPSParams : KMPSParams where
  n : encNat, s : encNat, c : encNat, pow3 : encNat, wCard : encNat, b : encNat, kThr : encNat,
  mSteps : encNat, dPow : encNat, lPow : encNat, bitW : encNat, extraBase : encNat,
  initCode : encNat

/-- Binary structure encoding for `KMPSComp` (fields serialized in declaration order via
`encProd`). -/
enc_structure eKMPSComp : KMPSComp where
  compT : encNat, actOff : encNat, brIdx : encNat, inBrute : encBool, ans : encBool

/-- Binary structure encoding for `KMPSTour` (fields serialized in declaration order via
`encProd`). -/
enc_structure eKMPSTour : KMPSTour where
  fwd : encBool, node : encNat, dir : encBool, scanUp : encBool, scanIdx : encNat, ret : encNat,
  steps : encNat, cnt : encNat, goal : encNat, loopRet : encNat

/-- Binary structure encoding for `KMPSBits` (fields serialized in declaration order via
`encProd`). -/
enc_structure eKMPSBits : KMPSBits where
  off : encNat, len : encNat, idx : encNat, acc : encNat, pow2 : encNat, clear : encBool,
  ret : encNat

/-- Binary structure encoding for `KMPSQuery` (fields serialized in declaration order via
`encProd`). -/
enc_structure eKMPSQuery : KMPSQuery where
  u : encNat, v : encNat, val : encNat, coin : encBool, savedNode : encNat, savedSteps : encNat,
  savedFlip : encBool, savedCell : encNat

/-- Binary structure encoding for `KMPSStream` (fields serialized in declaration order via
`encProd`). -/
enc_structure eKMPSStream : KMPSStream where
  iStart : encNat, jBit : encNat, tBit : encBool, carry : encBool, seenLo : encBool,
  bitThr : encBool, seenHi : encBool, passSign : encBool

/-- Binary structure encoding for `KMPSPow` (fields serialized in declaration order via
`encProd`). -/
enc_structure eKMPSPow : KMPSPow where
  stk : encNat, stkLen : encNat, dst : encNat, regA : encNat, regB : encNat, sign : encBool,
  u : encNat, v : encNat, w : encNat, bi : encNat, bj : encNat

/-- Binary structure encoding for `KMPSRip` (fields serialized in declaration order via
`encProd`). -/
enc_structure eKMPSRip : KMPSRip where
  base : encNat, pos : encNat, sign : encBool, ret : encNat

/-- Binary structure encoding for `KMPSState` (sub-records serialized in declaration order via
`encProd`). -/
enc_structure eKMPSState : KMPSState where
  head : eKMPSHead, params : eKMPSParams, comp : eKMPSComp, tour : eKMPSTour, bits : eKMPSBits,
  query : eKMPSQuery, stream : eKMPSStream, pow : eKMPSPow, rip : eKMPSRip

/-! ### Flattened `ptmStepCode` result record and initial state -/

/-- Flattened result of one `ptmStepCode` transition: `ok = false` encodes `none`,
`⟨true, 0, flip⟩` encodes `some (none, flip)`, and `⟨true, nx + 1, flip⟩` encodes
`some (some nx, flip)`. -/
structure PTMFlatStep where
  /-- Whether the step succeeded (`true`) or exited the valid window (`false`). -/
  ok : Bool
  /-- Encoded next node (`0` = root, `nx + 1` = clean vertex `nx`). -/
  nextNode : ℕ
  /-- Whether the active catalytic cell is flipped. -/
  flip : Bool

/-- Binary structure encoding for `PTMFlatStep` (fields serialized in declaration order via
`encProd`). -/
private enc_structure ePTMFlatStep : PTMFlatStep where
  ok : encBool, nextNode : encNat, flip : encBool

/-- Flattened `PTMFlatStep` representation of `ptmStepCode`. -/
@[expose] def ptmStepFlat {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (n s c pow3Val : ℕ) (forForest bit : Bool) (wCode : ℕ)
    (inSym catSym : Option Bool) : PTMFlatStep :=
  match ptmStepCode M eS n s c pow3Val forForest bit wCode inSym catSym with
  | none => ⟨false, 0, false⟩
  | some (none, flip) => ⟨true, 0, flip⟩
  | some (some nx, flip) => ⟨true, nx + 1, flip⟩

/-- Initial `KMPSState` (`mode = 0`, `inPos = 1`, `catPos = 0`). -/
@[expose] def kmpsInitState : KMPSState where
  head := ⟨0, 1, 1, 0, 0⟩
  params := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  comp := ⟨0, 0, 0, false, false⟩
  tour := ⟨true, 0, true, true, 0, 0, 0, 0, 0, 0⟩
  bits := ⟨0, 0, 0, 0, 1, false, 0⟩
  query := ⟨0, 0, 0, false, 0, 0, false, 0⟩
  stream := ⟨0, 0, false, false, false, false, false, true⟩
  pow := ⟨0, 0, 0, 0, 0, false, 0, 0, 0, 0, 0⟩
  rip := ⟨0, 0, true, 0⟩

/-! ### Phase transition functions (`modes 0..56`) -/

/-- Shared Phase 0 parameter-derivation modes (`modes 2..4`): computes `pow3 = 3 ^ (2 * s + 1)`,
`wCard`, `initCode`, `b`, `kThr`, `mSteps`, `extraBase`, `dPow`, `lPow`, and (when
`computeBitW = true`) `bitW = lPow * (dPow + 1) + lPow + 2`, then enters `mode 40`. -/
@[expose] def kmpsStepInitParams {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (computeBitW : Bool) (st : KMPSState) : StepAction KMPSState :=
  let p := st.params
  if st.head.mode = 2 then
    if st.tour.steps < 2 * p.s + 1 then
      .cont { st with
        params := { p with pow3 := 3 * p.pow3 },
        tour := { st.tour with steps := st.tour.steps + 1 } } .stay false .stay
    else
      let tapeB := (2 * p.s + 1) * p.pow3
      let wc := (Fintype.card State + 1) * 3 * (p.n + 2) * (p.c + 2) * tapeB ^ k
      let ic := packW (Fintype.card State) p.n p.c ((eS M.initial).val + 1) 0 1 1
        (Nat.ofDigits tapeB (List.replicate k (packCleanTape p.s p.s 0)))
      .cont { st with
        head := { st.head with mode := 3 },
        params := { p with wCard := wc, b := 1, kThr := 1, initCode := ic } } .stay false .stay
  else if st.head.mode = 3 then
    if p.kThr < p.wCard + 1 then
      .cont { st with params := { p with b := p.b + 1, kThr := 2 * p.kThr } } .stay false .stay
    else
      let twoB := 2 * p.kThr
      let kt := twoB * twoB
      let ms := p.c / p.b + 2
      .cont { st with
        head := { st.head with mode := 4 },
        params := { p with
          kThr := kt, mSteps := ms, extraBase := p.c + ms * p.b,
          dPow := 0, lPow := 1 } } .stay false .stay
  else
    if p.lPow < p.kThr + 1 then
      .cont { st with params := { p with dPow := p.dPow + 1, lPow := 2 * p.lPow } }
        .stay false .stay
    else
      let bw := if computeBitW then p.lPow * (p.dPow + 1) + p.lPow + 2 else 0
      .cont { st with
        head := { st.head with mode := 40 },
        params := { p with bitW := bw },
        comp := { st.comp with compT := 0, actOff := 0, inBrute := false } } .stay false .stay

/-- Phase 0 startup (`modes 0..4`): measure `n`, compute `s, c, pow3, wCard, b, kThr, mSteps, dPow,
lPow, bitW, extraBase, initCode`. -/
@[expose] def kmpsStepInit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  let p := st.params
  if st.head.mode = 0 then
    if x.inSym.isSome then
      .cont { st with
        head := { st.head with inPos := st.head.inPos + 1 },
        params := { p with n := p.n + 1 } } .right false .stay
    else
      .cont { st with
        head := { st.head with mode := 1, tgtIn := 1, tgtCat := 0 },
        params := { p with s := 0, c := pM.eval p.n, pow3 := 1 } } .stay false .stay
  else if st.head.mode = 1 then
    if 2 * p.pow3 ≤ p.n then
      .cont { st with params := { p with s := p.s + 1, pow3 := 2 * p.pow3 } } .stay false .stay
    else
      let sVal := dM * (p.s + 1)
      .cont { st with
        head := { st.head with mode := 2 },
        params := { p with s := sVal, pow3 := 1 },
        tour := { st.tour with steps := 0 } } .stay false .stay
  else
    kmpsStepInitParams M eS true st

/-- Bounded-loop drivers of the reversible Euler tour (`modes 9..13`). -/
@[expose] def kmpsStepTourLoops (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  let t := st.tour
  if st.head.mode = 9 then
    if t.steps < t.goal then
      .cont { st with
        head := { st.head with mode := 5 },
        tour := { t with steps := t.steps + 1, ret := 9 } } .stay false .stay
    else
      .cont { st with head := { st.head with mode := t.loopRet } } .stay false .stay
  else if st.head.mode = 10 then
    if decide (0 < t.steps) && decide (t.node = 0) && t.dir then
      .cont { st with head := { st.head with mode := t.loopRet } } .stay false .stay
    else if t.steps < t.goal then
      .cont { st with
        head := { st.head with mode := 5 },
        tour := { t with steps := t.steps + 1, ret := 10 } } .stay false .stay
    else
      .cont { st with head := { st.head with mode := t.loopRet } } .stay false .stay
  else if st.head.mode = 11 then
    if t.dir && decide (t.cnt = t.goal) then
      .cont { st with head := { st.head with mode := t.loopRet } } .stay false .stay
    else if decide (0 < t.steps) && decide (t.node = 0) && t.dir then
      .cont { st with head := { st.head with mode := t.loopRet } } .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 5 },
        tour := { t with steps := t.steps + 1, ret := 12 } } .stay false .stay
  else if st.head.mode = 12 then
    .cont { st with
      head := { st.head with mode := 11 },
      tour := { t with cnt := t.cnt + if t.dir then 1 else 0 } } .stay false .stay
  else
    if (decide (t.node = 0) && t.dir) || decide (t.steps = t.goal) then
      .cont { st with head := { st.head with mode := t.loopRet } } .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 5 },
        tour := { t with
          fwd := false, cnt := t.cnt + if t.dir then 1 else 0,
          steps := t.steps + 1, ret := 13 } } .stay false .stay

/-- Reversible Euler-tour step and bounded-loop drivers (`modes 5..13`). -/
@[expose] def kmpsStepTour {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  let p := st.params
  let t := st.tour
  let cardS := Fintype.card State
  if st.head.mode = 5 then
    if t.fwd && t.dir then
      .cont { st with
        head := { st.head with mode := 7 },
        tour := { t with scanUp := true, scanIdx := 0 } } .stay false .stay
    else if !t.fwd && !t.dir then
      .cont { st with
        head := { st.head with mode := 7 },
        tour := { t with scanUp := false, scanIdx := 2 * p.wCard } } .stay false .stay
    else if t.node = 0 then
      .cont { st with
        head := { st.head with mode := t.ret },
        tour := { t with dir := !t.dir } } .stay false .stay
    else
      let w := t.node - 1
      let ip := wInPos cardS p.n w
      let cp := wCatPos cardS p.n p.c w
      let onCell := decide (wState cardS w ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
      let tc := if onCell then st.comp.actOff + (cp - 1) else st.head.catPos
      .cont { st with head := { st.head with mode := 6, tgtIn := ip, tgtCat := tc } }
        .stay false .stay
  else if st.head.mode = 6 then
    let w := t.node - 1
    let cp := wCatPos cardS p.n p.c w
    let onCell := decide (wState cardS w ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
    let simCat := if onCell then x.catSym else none
    let res := ptmStepFlat M eS p.n p.s p.c p.pow3 true false w x.inSym simCat
    if res.ok && decide (res.nextNode ≤ p.wCard) then
      let flip := res.flip
      let idx := 2 * w + flip.toNat
      .cont { st with
        head := { st.head with mode := 7 },
        tour := { t with
          node := res.nextNode, scanUp := t.fwd,
          scanIdx := if t.fwd then idx + 1 else idx } } .stay flip .stay
    else
      .cont { st with
        head := { st.head with mode := t.ret },
        tour := { t with dir := !t.dir } } .stay false .stay
  else if st.head.mode = 7 then
    if (t.scanUp && decide (t.scanIdx < 2 * p.wCard)) || (!t.scanUp && decide (0 < t.scanIdx)) then
      let curIdx := if t.scanUp then t.scanIdx else t.scanIdx - 1
      let w := curIdx / 2
      let ip := wInPos cardS p.n w
      let cp := wCatPos cardS p.n p.c w
      let onCell := decide (wState cardS w ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
      let tc := if onCell then st.comp.actOff + (cp - 1) else st.head.catPos
      .cont { st with head := { st.head with mode := 8, tgtIn := ip, tgtCat := tc } }
        .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := t.ret },
        tour := { t with dir := !t.scanUp } } .stay false .stay
  else if st.head.mode = 8 then
    let curIdx := if t.scanUp then t.scanIdx else t.scanIdx - 1
    let w := curIdx / 2
    let flip := decide (curIdx % 2 = 1)
    let cp := wCatPos cardS p.n p.c w
    let onCell := decide (wState cardS w ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
    let simCat := if onCell then x.catSym else none
    let preSym := simCat.map fun b => b ^^ flip
    let res := ptmStepFlat M eS p.n p.s p.c p.pow3 true false w x.inSym preSym
    let isHit := !(flip && !onCell) && res.ok && decide (res.nextNode = t.node) &&
      decide (res.flip = flip)
    if isHit then
      .cont { st with
        head := { st.head with mode := t.ret },
        tour := { t with node := w + 1, dir := t.scanUp } } .stay flip .stay
    else
      .cont { st with
        head := { st.head with mode := 7 },
        tour := { t with scanIdx := if t.scanUp then t.scanIdx + 1 else t.scanIdx - 1 } }
        .stay false .stay
  else kmpsStepTourLoops x

/-- Catalytic bit-slice read/write subroutines (`modes 14..17`). -/
@[expose] def kmpsStepBits (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  let bs := st.bits
  if st.head.mode = 14 then
    if bs.idx < bs.len then
      .cont { st with head := { st.head with mode := 15, tgtCat := bs.off + bs.idx } }
        .stay false .stay
    else
      .cont { st with head := { st.head with mode := bs.ret } } .stay false .stay
  else if st.head.mode = 15 then
    let bit := x.catSym.getD false
    let acc' := bs.acc + if bit then bs.pow2 else 0
    .cont { st with
      head := { st.head with mode := 14 },
      bits := { bs with acc := acc', pow2 := 2 * bs.pow2, idx := bs.idx + 1 } }
      .stay (bs.clear && bit) .stay
  else if st.head.mode = 16 then
    if bs.idx < bs.len then
      .cont { st with head := { st.head with mode := 17, tgtCat := bs.off + bs.idx } }
        .stay false .stay
    else
      .cont { st with head := { st.head with mode := bs.ret } } .stay false .stay
  else
    let flip := bs.acc.testBit bs.idx
    .cont { st with
      head := { st.head with mode := 16 },
      bits := { bs with idx := bs.idx + 1 } } .stay flip .stay

/-- Tail modes of the bounded-unwind matrix entry oracle (`modes 21..24`). -/
@[expose] def kmpsStepQueryTail {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  let p := st.params
  let t := st.tour
  let q := st.query
  let cardS := Fintype.card State
  if st.head.mode = 21 then
    let w := q.savedNode - 1
    let cp := wCatPos cardS p.n p.c w
    let onCell := decide (wState cardS w ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
    let simCat := if onCell then x.catSym else none
    let res := ptmStepFlat M eS p.n p.s p.c p.pow3 false q.coin w x.inSym simCat
    if res.ok && decide (0 < res.nextNode) && decide (res.nextNode ≤ p.wCard) then
      .cont { st with
        head := { st.head with mode := 13 },
        query := { q with savedFlip := res.flip },
        tour := { t with
          fwd := false, node := res.nextNode, dir := true, steps := 0, cnt := 0,
          goal := 2 * p.kThr, loopRet := 22 } } .stay res.flip .stay
    else if !q.coin then
      .cont { st with
        head := { st.head with mode := 20 },
        query := { q with coin := true } } .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 9 },
        tour := { t with
          fwd := false, node := q.savedNode, dir := true,
          goal := q.savedSteps, steps := 0, loopRet := 27 } } .stay false .stay
  else if st.head.mode = 22 then
    let hit := decide (t.node = 0) && t.dir && decide (t.cnt = q.v)
    .cont { st with
      head := { st.head with mode := 9 },
      query := { q with val := q.val + hit.toNat },
      tour := { t with fwd := true, goal := t.steps, steps := 0, loopRet := 23 } }
      .stay false .stay
  else if st.head.mode = 23 then
    .cont { st with head := { st.head with mode := 24, tgtCat := q.savedCell } } .stay false .stay
  else
    if !q.coin then
      .cont { st with
        head := { st.head with mode := 20 },
        query := { q with coin := true } } .stay q.savedFlip .stay
    else
      .cont { st with
        head := { st.head with mode := 9 },
        tour := { t with
          fwd := false, node := q.savedNode, dir := true,
          goal := q.savedSteps, steps := 0, loopRet := 27 } } .stay q.savedFlip .stay

/-- On-the-fly bounded-unwind matrix entry oracle (`modes 18..24`). -/
@[expose] def kmpsStepQuery {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  let p := st.params
  let t := st.tour
  let q := st.query
  let cardS := Fintype.card State
  if st.head.mode = 18 then
    if q.u = p.kThr then
      .cont { st with
        head := { st.head with mode := 27 },
        query := { q with val := 0, coin := false } } .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 11 },
        query := { q with val := 0, coin := false },
        tour := { t with
          fwd := true, node := 0, dir := true, steps := 0, cnt := 0,
          goal := q.u, loopRet := 19 } } .stay false .stay
  else if st.head.mode = 19 then
    if t.cnt ≠ q.u then
      .cont { st with head := { st.head with mode := 27 } } .stay false .stay
    else if t.node = 0 then
      .cont { st with head := { st.head with mode := 27 } } .stay false .stay
    else if q.v = p.kThr then
      let w := t.node - 1
      let accVal := if wState cardS w = 0 ∧ wOut cardS w = 1 then 1 else 0
      .cont { st with
        head := { st.head with mode := 9 },
        query := { q with val := accVal },
        tour := { t with fwd := false, goal := t.steps, steps := 0, loopRet := 27 } }
        .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 20 },
        query := { q with savedNode := t.node, savedSteps := t.steps, coin := false } }
        .stay false .stay
  else if st.head.mode = 20 then
    let w := q.savedNode - 1
    let ip := wInPos cardS p.n w
    let cp := wCatPos cardS p.n p.c w
    let onCell := decide (wState cardS w ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
    let cell := if onCell then st.comp.actOff + (cp - 1) else st.head.catPos
    .cont { st with
      head := { st.head with mode := 21, tgtIn := ip, tgtCat := cell },
      query := { q with savedCell := cell } } .stay false .stay
  else kmpsStepQueryTail M eS x

/-- Iterative `matPowIterStep` stack-machine dispatcher (`mode 32`). -/
@[expose] def kmpsStepMatMode32 (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  let p := st.params
  let pw := st.pow
  if pw.stk = 0 then
    .cont { st with head := { st.head with mode := if st.stream.passSign then 37 else 39 } }
      .stay false .stay
  else
    let code := pw.stk % 37 - 1
    let rest := pw.stk / 37
    let restLen := pw.stkLen - 1
    let ph := code % 9
    let fSign := decide ((code / 9) % 2 = 1)
    let fWT := decide (code / 18 = 1)
    let dst := if restLen = 0 then 0
      else if restLen ≤ p.dPow then
        if fWT then 2 * (p.dPow - restLen) + 2 else 2 * (p.dPow - restLen) + 1
      else 0
    let kLvl := p.dPow - restLen
    if kLvl = 0 then
      .cont { st with
        head := { st.head with mode := 28 },
        pow := { pw with
          stk := rest, stkLen := restLen, dst := dst, sign := fSign,
          u := 0, v := 0 } } .stay false .stay
    else if ph = 8 then
      .cont { st with pow := { pw with stk := rest, stkLen := restLen } } .stay false .stay
    else if ph % 2 = 0 then
      let newCode := (if fWT then 18 else 0) + (if fSign then 9 else 0) + (ph + 1)
      let mulSign := if ph = 0 ∨ ph = 4 then fSign else !fSign
      let k' := kLvl - 1
      .cont { st with
        head := { st.head with mode := 29 },
        pow := { pw with
          stk := rest * 37 + newCode + 1, dst := dst,
          regA := 2 * k' + 1, regB := 2 * k' + 2, sign := mulSign,
          u := 0, v := 0, w := 0, bi := 0, bj := 0 } } .stay false .stay
    else
      let newCode := (if fWT then 18 else 0) + (if fSign then 9 else 0) + (ph + 1)
      let cWT := decide (ph = 3 ∨ ph = 7)
      let cSign := decide (ph = 1 ∨ ph = 3)
      let cCode := (if cWT then 18 else 0) + (if cSign then 9 else 0)
      .cont { st with
        pow := { pw with
          stk := (rest * 37 + newCode + 1) * 37 + cCode + 1,
          stkLen := pw.stkLen + 1 } } .stay false .stay

/-- Ripple-add/sub, matrix add/multiply, and iterative `matPowIterStep` dispatcher
(`modes 25..32`). -/
@[expose] def kmpsStepMat (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  let p := st.params
  let pw := st.pow
  let rp := st.rip
  if st.head.mode = 25 then
    if rp.pos < p.bitW then
      .cont { st with head := { st.head with mode := 26, tgtCat := rp.base + rp.pos } }
        .stay false .stay
    else
      .cont { st with head := { st.head with mode := rp.ret } } .stay false .stay
  else if st.head.mode = 26 then
    let bit := x.catSym.getD false
    let contRip := if rp.sign then bit else !bit
    .cont { st with
      head := { st.head with mode := if contRip then 25 else rp.ret },
      rip := { rp with pos := rp.pos + 1 } } .stay true .stay
  else if st.head.mode = 27 then
    if 0 < st.query.val then
      let base := flatMatAddr p.extraBase (p.kThr + 1) p.bitW pw.dst pw.u pw.v 0
      .cont { st with
        head := { st.head with mode := 25 },
        query := { st.query with val := st.query.val - 1 },
        rip := { base := base, pos := 0, sign := pw.sign, ret := 27 } } .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 28 },
        pow := { pw with v := pw.v + 1 } } .stay false .stay
  else if st.head.mode = 28 then
    if pw.u < p.kThr + 1 then
      if pw.v < p.kThr + 1 then
        .cont { st with
          head := { st.head with mode := 18 },
          query := { st.query with u := pw.u, v := pw.v } } .stay false .stay
      else
        .cont { st with pow := { pw with u := pw.u + 1, v := 0 } } .stay false .stay
    else
      .cont { st with head := { st.head with mode := 32 } } .stay false .stay
  else if st.head.mode = 29 then
    if pw.u = p.kThr + 1 then
      .cont { st with head := { st.head with mode := 32 } } .stay false .stay
    else if pw.v = p.kThr + 1 then
      .cont { st with pow := { pw with u := pw.u + 1, v := 0 } } .stay false .stay
    else if pw.w = p.kThr + 1 then
      .cont { st with pow := { pw with v := pw.v + 1, w := 0 } } .stay false .stay
    else if pw.bi = p.bitW then
      .cont { st with pow := { pw with w := pw.w + 1, bi := 0 } } .stay false .stay
    else if pw.bj = p.bitW then
      .cont { st with pow := { pw with bi := pw.bi + 1, bj := 0 } } .stay false .stay
    else
      let addrA := flatMatAddr p.extraBase (p.kThr + 1) p.bitW pw.regA pw.u pw.w pw.bi
      .cont { st with head := { st.head with mode := 30, tgtCat := addrA } } .stay false .stay
  else if st.head.mode = 30 then
    if x.catSym.getD false then
      let addrB := flatMatAddr p.extraBase (p.kThr + 1) p.bitW pw.regB pw.w pw.v pw.bj
      .cont { st with head := { st.head with mode := 31, tgtCat := addrB } } .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 29 },
        pow := { pw with bi := pw.bi + 1, bj := 0 } } .stay false .stay
  else if st.head.mode = 31 then
    if x.catSym.getD false then
      let base := flatMatAddr p.extraBase (p.kThr + 1) p.bitW pw.dst pw.u pw.v 0
      .cont { st with
        head := { st.head with mode := 25 },
        pow := { pw with bj := pw.bj + 1 },
        rip := { base := base, pos := pw.bi + pw.bj, sign := pw.sign, ret := 29 } }
        .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 29 },
        pow := { pw with bj := pw.bj + 1 } } .stay false .stay
  else kmpsStepMatMode32 x

/-- Small-tree solver driver and 1-clean-carry-bit streaming threshold evaluator
(`modes 33..39`). -/
@[expose] def kmpsStepSolve (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  let p := st.params
  let sr := st.stream
  if st.head.mode = 33 then
    .cont { st with
      head := { st.head with mode := 13 },
      tour := { st.tour with
        fwd := false, node := p.initCode + 1, dir := true,
        steps := 0, cnt := 0, goal := 2 * p.kThr, loopRet := 34 } } .stay false .stay
  else if st.head.mode = 34 then
    .cont { st with
      head := { st.head with mode := 35 },
      stream := {
        iStart := st.tour.cnt, jBit := 0, tBit := false, carry := false,
        seenLo := false, bitThr := false, seenHi := false, passSign := true } } .stay false .stay
  else if st.head.mode = 35 then
    if sr.jBit < p.bitW then
      let addr := flatMatAddr p.extraBase (p.kThr + 1) p.bitW 0 sr.iStart p.kThr sr.jBit
      .cont { st with head := { st.head with mode := 36, tgtCat := addr } } .stay false .stay
    else
      let verdict := sr.seenHi || (sr.bitThr && sr.seenLo)
      .cont { st with
        head := { st.head with mode := 51 },
        comp := { st.comp with ans := verdict } } .stay false .stay
  else if st.head.mode = 36 then
    .cont { st with
      head := { st.head with mode := 32 },
      stream := { sr with tBit := x.catSym.getD false, passSign := true },
      pow := { st.pow with stk := 10, stkLen := 1 } } .stay false .stay
  else if st.head.mode = 37 then
    let addr := flatMatAddr p.extraBase (p.kThr + 1) p.bitW 0 sr.iStart p.kThr sr.jBit
    .cont { st with head := { st.head with mode := 38, tgtCat := addr } } .stay false .stay
  else if st.head.mode = 38 then
    let sBit := x.catSym.getD false
    let xBit := sBit ^^ sr.tBit ^^ sr.carry
    let carry' := (sr.tBit && xBit) || (sr.tBit && sr.carry) || (xBit && sr.carry)
    let thr := p.lPow - 2
    .cont { st with
      head := { st.head with mode := 32 },
      stream := { sr with
        carry := carry',
        seenLo := sr.seenLo || (decide (sr.jBit < thr) && xBit),
        bitThr := sr.bitThr || (decide (sr.jBit = thr) && xBit),
        seenHi := sr.seenHi || (decide (thr < sr.jBit) && xBit),
        passSign := false },
      pow := { st.pow with stk := 1, stkLen := 1 } } .stay false .stay
  else
    .cont { st with
      head := { st.head with mode := 35 },
      stream := { sr with jBit := sr.jBit + 1 } } .stay false .stay

/-- Outer compress-or-compute loop, brute-force search, and exact unwinding (`modes 40..56`). -/
@[expose] def kmpsStepComp (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  let p := st.params
  let cp := st.comp
  let t := st.tour
  if st.head.mode = 40 then
    .cont { st with
      head := { st.head with mode := 10 },
      tour := { t with
        fwd := true, node := 0, dir := true, steps := 0, goal := 2 * p.kThr,
        loopRet := 41 } } .stay false .stay
  else if st.head.mode = 41 then
    if t.steps < 2 * p.kThr then
      .cont { st with head := { st.head with mode := 33 } } .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 9 },
        tour := { t with fwd := false, goal := 2 * p.kThr, steps := 0, loopRet := 42 } }
        .stay false .stay
  else if st.head.mode = 42 then
    if cp.compT + 1 < p.mSteps then
      .cont { st with
        head := { st.head with mode := 14 },
        bits := {
          off := p.c + cp.compT * p.b, len := 2 * p.b, idx := 0, acc := 0, pow2 := 1,
          clear := true, ret := 43 } } .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 46 },
        comp := { cp with actOff := p.c, inBrute := true } } .stay false .stay
  else if st.head.mode = 43 then
    .cont { st with
      head := { st.head with mode := 11 },
      tour := { t with
        fwd := true, node := 0, dir := true, steps := 0, cnt := 0,
        goal := st.bits.acc, loopRet := 44 } } .stay false .stay
  else if st.head.mode = 44 then
    .cont { st with
      head := { st.head with mode := 16 },
      bits := {
        off := p.c + (cp.compT + 1) * p.b, len := p.b, idx := 0, acc := t.node,
        pow2 := 1, clear := false, ret := 45 } } .stay false .stay
  else if st.head.mode = 45 then
    .cont { st with
      head := { st.head with mode := 40 },
      comp := { cp with compT := cp.compT + 1 } } .stay false .stay
  else if st.head.mode = 46 then
    .cont { st with
      head := { st.head with mode := 10 },
      tour := { t with
        fwd := true, node := 0, dir := true, steps := 0, goal := 2 * p.kThr,
        loopRet := 47 } } .stay false .stay
  else if st.head.mode = 47 then
    if t.steps < 2 * p.kThr then
      .cont { st with head := { st.head with mode := 33 } } .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 9 },
        tour := { t with fwd := false, goal := 2 * p.kThr, steps := 0, loopRet := 48 } }
        .stay false .stay
  else if st.head.mode = 48 then
    .cont { st with
      head := { st.head with mode := 49 },
      comp := { cp with brIdx := 0 } } .stay false .stay
  else if st.head.mode = 49 then
    if cp.brIdx < p.c then
      .cont { st with head := { st.head with mode := 50, tgtCat := p.c + cp.brIdx } }
        .stay false .stay
    else
      .halt false
  else if st.head.mode = 50 then
    if x.catSym.getD false then
      .cont { st with
        head := { st.head with mode := 49 },
        comp := { cp with brIdx := cp.brIdx + 1 } } .stay true .stay
    else
      .cont { st with head := { st.head with mode := 46 } } .stay true .stay
  else if st.head.mode = 51 then
    if cp.inBrute then
      .cont { st with
        head := { st.head with mode := 52 },
        comp := { cp with brIdx := 0 } } .stay false .stay
    else
      .cont { st with head := { st.head with mode := 54 } } .stay false .stay
  else if st.head.mode = 52 then
    if cp.brIdx < p.c then
      .cont { st with head := { st.head with mode := 53, tgtCat := p.c + cp.brIdx } }
        .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 54 },
        comp := { cp with actOff := 0, inBrute := false } } .stay false .stay
  else if st.head.mode = 53 then
    .cont { st with
      head := { st.head with mode := 52 },
      comp := { cp with brIdx := cp.brIdx + 1 } } .stay (x.catSym.getD false) .stay
  else if st.head.mode = 54 then
    if cp.compT = 0 then
      .halt cp.ans
    else
      let t' := cp.compT - 1
      .cont { st with
        head := { st.head with mode := 14 },
        comp := { cp with compT := t' },
        bits := {
          off := p.c + (t' + 1) * p.b, len := p.b, idx := 0, acc := 0, pow2 := 1,
          clear := true, ret := 55 } } .stay false .stay
  else if st.head.mode = 55 then
    .cont { st with
      head := { st.head with mode := 13 },
      tour := { t with
        fwd := false, node := st.bits.acc, dir := true, steps := 0, cnt := 0,
        goal := 2 * p.kThr, loopRet := 56 } } .stay false .stay
  else
    .cont { st with
      head := { st.head with mode := 16 },
      bits := {
        off := p.c + cp.compT * p.b, len := 2 * p.b, idx := 0, acc := t.cnt, pow2 := 1,
        clear := false, ret := 54 } } .stay false .stay

/-- Full macro-step transition with global physical head alignment. -/
@[expose] def kmpsStep {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  if st.head.mode = 0 then kmpsStepInit M eS dM pM x
  else if st.head.inPos < st.head.tgtIn then
    .cont { st with head := { st.head with inPos := st.head.inPos + 1 } } .right false .stay
  else if st.head.tgtIn < st.head.inPos then
    .cont { st with head := { st.head with inPos := st.head.inPos - 1 } } .left false .stay
  else if st.head.catPos < st.head.tgtCat then
    .cont { st with head := { st.head with catPos := st.head.catPos + 1 } } .stay false .right
  else if st.head.tgtCat < st.head.catPos then
    .cont { st with head := { st.head with catPos := st.head.catPos - 1 } } .stay false .left
  else if st.head.mode ≤ 4 then kmpsStepInit M eS dM pM x
  else if st.head.mode ≤ 13 then kmpsStepTour M eS x
  else if st.head.mode ≤ 17 then kmpsStepBits x
  else if st.head.mode ≤ 24 then kmpsStepQuery M eS x
  else if st.head.mode ≤ 32 then kmpsStepMat x
  else if st.head.mode ≤ 39 then kmpsStepSolve x
  else kmpsStepComp x

/-- The KMPS compress-or-compute `CatalyticStepMachine` for a `CPrL` decider `M`. -/
@[expose] def kmpsStepMachine {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) : CatalyticStepMachine KMPSState where
  init := kmpsInitState
  step := kmpsStep M eS dM pM

/-! ### Linear-space transition certificate (`kmpsStep_inSpace`) -/

/-- Compute `Nat.ofDigits base (List.replicate k val)` in linear space for any fixed `k`. -/
theorem budget_ofDigits_replicate {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {base : α → ℕ} (hbase : ComputableInSpaceWithOutput base encIn encNat Bs) :
    ∀ (k : ℕ) {val : α → ℕ}, ComputableInSpaceWithOutput val encIn encNat Bs →
      ComputableInSpaceWithOutput (fun x => Nat.ofDigits (base x) (List.replicate k (val x)))
        encIn encNat Bs
  | 0, _, _ => by
    simpa using (by space : ComputableInSpaceWithOutput (fun _ => 0) encIn encNat Bs)
  | k + 1, val, hval => by
    have ih := budget_ofDigits_replicate hbase k hval
    simpa [List.replicate_succ, Nat.ofDigits_cons] using
      (by space : ComputableInSpaceWithOutput (fun x =>
        val x + base x * Nat.ofDigits (base x) (List.replicate k (val x))) encIn encNat Bs)

private theorem budget_pow3_min {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {pos pow3Val : α → ℕ}
    (hpos : ComputableInSpaceWithOutput pos encIn encNat Bs)
    (hpow3 : ComputableInSpaceWithOutput pow3Val encIn encNat Bs)
    (hbd : (fun x => (encNat (pow3Val x)).length) ≼ Bs) :
    ComputableInSpaceWithOutput (fun x => 3 ^ min (pos x) (pow3Val x).size) encIn encNat Bs := by
  refine ComputableInSpaceWithOutput.budget_natPow_constBase 3 ?_ ?_
  · have hsz : ComputableInSpaceWithOutput (fun x => (pow3Val x).size) encIn encNat Bs := by space
    space
  · refine BigOLe.trans (.of_le fun x => ?_) hbd
    rw [length_encNat_eq_size]
    exact Nat.min_le_right _ _

private theorem budget_readCleanSyms_entry {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {s pow3Val tapeB : α → ℕ}
    (hs : ComputableInSpaceWithOutput s encIn encNat Bs)
    (hpow3 : ComputableInSpaceWithOutput pow3Val encIn encNat Bs)
    (htb : ComputableInSpaceWithOutput tapeB encIn encNat Bs)
    (hbd : (fun x => (encNat (pow3Val x)).length) ≼ Bs) :
    ∀ (k : ℕ) {tp : α → ℕ} (_ : ComputableInSpaceWithOutput tp encIn encNat Bs) (i : Fin k),
      ComputableInSpaceWithOutput
        (fun x => readCleanSyms (s x) (pow3Val x).size (tapeB x) k (tp x) i)
        encIn (encOption encBool) Bs
  | 0, _, _, i => i.elim0
  | k + 1, tp, htp, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · have hpos : ComputableInSpaceWithOutput (fun x => unpackCleanPos (s x) (tp x % tapeB x))
          encIn encNat Bs := by space [unpackCleanPos]
      have hcnt : ComputableInSpaceWithOutput (fun x => unpackCleanContent (s x) (tp x % tapeB x))
          encIn encNat Bs := by space [unpackCleanContent]
      have hp3 := budget_pow3_min hpos hpow3 hbd
      have hdig : ComputableInSpaceWithOutput
          (fun x => readCleanDigit (unpackCleanContent (s x) (tp x % tapeB x))
            (min (unpackCleanPos (s x) (tp x % tapeB x)) (pow3Val x).size)) encIn encNat Bs := by
        space [readCleanDigit]
      refine (by space : ComputableInSpaceWithOutput
          (fun x => if readCleanDigit (unpackCleanContent (s x) (tp x % tapeB x))
              (min (unpackCleanPos (s x) (tp x % tapeB x)) (pow3Val x).size) = 0 then none
            else if readCleanDigit (unpackCleanContent (s x) (tp x % tapeB x))
              (min (unpackCleanPos (s x) (tp x % tapeB x)) (pow3Val x).size) = 1 then some false
            else some true) encIn (encOption encBool) Bs).of_enc_eq fun x => ?_
      congr 1
      simp only [readCleanSyms, Fin.cases_zero]
      rcases readCleanDigit (unpackCleanContent (s x) (tp x % tapeB x))
          (min (unpackCleanPos (s x) (tp x % tapeB x)) (pow3Val x).size) with _ | _ | _ <;> rfl
    · have hdiv : ComputableInSpaceWithOutput (fun x => tp x / tapeB x) encIn encNat Bs := by space
      exact (budget_readCleanSyms_entry hs hpow3 htb hbd k hdiv j).of_enc_eq fun x => by
        simp [readCleanSyms]

private theorem budget_readCleanSyms_tuple {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {s pow3Val tapeB : α → ℕ}
    (hs : ComputableInSpaceWithOutput s encIn encNat Bs)
    (hpow3 : ComputableInSpaceWithOutput pow3Val encIn encNat Bs)
    (htb : ComputableInSpaceWithOutput tapeB encIn encNat Bs)
    (hbd : (fun x => (encNat (pow3Val x)).length) ≼ Bs)
    (k : ℕ) {tp : α → ℕ} (htp : ComputableInSpaceWithOutput tp encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => readCleanSyms (s x) (pow3Val x).size (tapeB x) k (tp x))
      encIn (encFinite (Fin k → Option Bool)) Bs := by
  have hentry : ∀ i : Fin k, ComputableInSpaceWithOutput
      (fun x => readCleanSyms (s x) (pow3Val x).size (tapeB x) k (tp x) i)
      encIn (encOption encBool) Bs :=
    fun i => budget_readCleanSyms_entry hs hpow3 htb hbd k htp i
  have hrec : ∀ (m : ℕ) (f : α → Fin m → Option Bool),
      (∀ i : Fin m, ComputableInSpaceWithOutput (fun x => f x i) encIn (encOption encBool) Bs) →
      ComputableInSpaceWithOutput f encIn (encFinite (Fin m → Option Bool)) Bs := by
    intro m
    induction m with
    | zero =>
      intro f _
      have heq : f = fun _ => Fin.elim0 := funext fun _ => funext fun i => i.elim0
      rw [heq]; space
    | succ m ih =>
      intro f hf
      have h0 := hf 0
      have htl := ih (fun x j => f x j.succ) fun j => hf j.succ
      exact (ComputableInSpaceWithOutput.budget_finite
        (encB := encProd (encOption encBool) (encFinite (Fin m → Option Bool)))
        (encC := encFinite (Fin (m + 1) → Option Bool))
        (fun p : Option Bool × (Fin m → Option Bool) => Fin.cons p.1 p.2)
        (ComputableInSpaceWithOutput.budget_prod h0 htl)).of_enc_eq fun x => by
          congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i
  exact hrec k _ hentry

private theorem budget_stepOneCleanTape {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {s pow3Val code : α → ℕ} {act : α → Option (Option Bool) × SignType}
    (hs : ComputableInSpaceWithOutput s encIn encNat Bs)
    (hpow3 : ComputableInSpaceWithOutput pow3Val encIn encNat Bs)
    (hcode : ComputableInSpaceWithOutput code encIn encNat Bs)
    (hact : ComputableInSpaceWithOutput act encIn (encFinite (Option (Option Bool) × SignType)) Bs)
    (hbd : (fun x => (encNat (pow3Val x)).length) ≼ Bs) :
    ComputableInSpaceWithOutput (fun x => stepOneCleanTape (s x) (pow3Val x).size (code x) (act x))
      encIn (encOption encNat) Bs := by
  have hpos :
    ComputableInSpaceWithOutput (fun x => unpackCleanPos (s x) (code x)) encIn encNat Bs := by
    space [unpackCleanPos]
  have hcnt :
    ComputableInSpaceWithOutput (fun x => unpackCleanContent (s x) (code x)) encIn encNat Bs := by
    space [unpackCleanContent]
  have hp3 := budget_pow3_min hpos hpow3 hbd
  have hwrFlag : ComputableInSpaceWithOutput (fun x => (act x).1.isSome) encIn encBool Bs :=
    ComputableInSpaceWithOutput.budget_finite
      (fun a : Option (Option Bool) × SignType => a.1.isSome) hact
  have hwrDig :
    ComputableInSpaceWithOutput (fun x => symbolCode ((act x).1.getD none)) encIn encNat Bs :=
    ComputableInSpaceWithOutput.budget_finite
      (fun a : Option (Option Bool) × SignType => symbolCode (a.1.getD none)) hact
  have hdirCode : ComputableInSpaceWithOutput (fun x => match (act x).2 with
      | .neg => (0 : ℕ) | .zero => 1 | .pos => 2) encIn encNat Bs :=
    ComputableInSpaceWithOutput.budget_finite
      (fun a : Option (Option Bool) × SignType =>
        match a.2 with | .neg => 0 | .zero => 1 | .pos => 2)
      hact
  have hcnt' : ComputableInSpaceWithOutput (fun x =>
      if (act x).1.isSome then
        writeCleanDigit (unpackCleanContent (s x) (code x))
          (min (unpackCleanPos (s x) (code x)) (pow3Val x).size) (symbolCode ((act x).1.getD none))
      else unpackCleanContent (s x) (code x)) encIn encNat Bs := by
    space [writeCleanDigit]
  have hres : ComputableInSpaceWithOutput (fun x =>
      let pos := unpackCleanPos (s x) (code x)
      let cnt' := if (act x).1.isSome then
          writeCleanDigit (unpackCleanContent (s x) (code x))
            (min pos (pow3Val x).size) (symbolCode ((act x).1.getD none))
        else unpackCleanContent (s x) (code x)
      let dc := match (act x).2 with | .neg => (0 : ℕ) | .zero => 1 | .pos => 2
      if dc = 0 then if pos = 0 then none else some (packCleanTape (s x) (pos - 1) cnt')
      else if dc = 1 then some (packCleanTape (s x) pos cnt')
      else if pos < 2 * s x then some (packCleanTape (s x) (pos + 1) cnt') else none)
      encIn (encOption encNat) Bs := by
    space [packCleanTape]
  refine hres.of_enc_eq fun x => ?_
  congr 1
  unfold stepOneCleanTape
  cases hw : (act x).1 <;> cases hd : (act x).2 <;> simp [shiftBounded] <;> split_ifs <;> rfl

private theorem budget_stepCleanTapes {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {s pow3Val tapeB : α → ℕ}
    (hs : ComputableInSpaceWithOutput s encIn encNat Bs)
    (hpow3 : ComputableInSpaceWithOutput pow3Val encIn encNat Bs)
    (htb : ComputableInSpaceWithOutput tapeB encIn encNat Bs)
    (hbd : (fun x => (encNat (pow3Val x)).length) ≼ Bs) :
    ∀ (k : ℕ) {tp : α → ℕ} {acts : α → Fin k → Option (Option Bool) × SignType},
      ComputableInSpaceWithOutput tp encIn encNat Bs →
      (∀ i : Fin k, ComputableInSpaceWithOutput (fun x => acts x i)
        encIn (encFinite (Option (Option Bool) × SignType)) Bs) →
      ComputableInSpaceWithOutput
        (fun x => stepCleanTapes (s x) (pow3Val x).size (tapeB x) k (tp x) (acts x))
        encIn (encOption encNat) Bs
  | 0, _, _, _, _ => by
    simpa [stepCleanTapes] using
      (by space :
        ComputableInSpaceWithOutput (fun _ => (some 0 : Option ℕ)) encIn (encOption encNat) Bs)
  | k + 1, tp, acts, htp, hacts => by
    have h0 := budget_stepOneCleanTape hs hpow3 (by space : ComputableInSpaceWithOutput
      (fun x => tp x % tapeB x) encIn encNat Bs) (hacts 0) hbd
    have hrest := budget_stepCleanTapes hs hpow3 htb hbd k
      (by space : ComputableInSpaceWithOutput (fun x => tp x / tapeB x) encIn encNat Bs)
      (fun i => hacts i.succ)
    have hcomb : ComputableInSpaceWithOutput (fun x =>
        match stepOneCleanTape (s x) (pow3Val x).size (tp x % tapeB x) (acts x 0),
          stepCleanTapes (s x) (pow3Val x).size (tapeB x) k (tp x / tapeB x)
            (fun i => acts x i.succ) with
        | some c0, some r => some (c0 + tapeB x * r)
        | _, _ => none) encIn (encOption encNat) Bs := by
      have hok : ComputableInSpaceWithOutput (fun x =>
          (stepOneCleanTape (s x) (pow3Val x).size (tp x % tapeB x) (acts x 0)).isSome &&
          (stepCleanTapes (s x) (pow3Val x).size (tapeB x) k (tp x / tapeB x)
            (fun i => acts x i.succ)).isSome) encIn encBool Bs := by space
      have hv0 : ComputableInSpaceWithOutput (fun x =>
          (stepOneCleanTape (s x) (pow3Val x).size (tp x % tapeB x) (acts x 0)).getD 0)
          encIn encNat Bs := by space
      have hvr : ComputableInSpaceWithOutput (fun x =>
          (stepCleanTapes (s x) (pow3Val x).size (tapeB x) k (tp x / tapeB x)
            (fun i => acts x i.succ)).getD 0) encIn encNat Bs := by space
      refine (by space : ComputableInSpaceWithOutput (fun x =>
          if (stepOneCleanTape (s x) (pow3Val x).size (tp x % tapeB x) (acts x 0)).isSome &&
              (stepCleanTapes (s x) (pow3Val x).size (tapeB x) k (tp x / tapeB x)
                (fun i => acts x i.succ)).isSome then
            some ((stepOneCleanTape (s x) (pow3Val x).size (tp x % tapeB x) (acts x 0)).getD 0 +
              tapeB x * (stepCleanTapes (s x) (pow3Val x).size (tapeB x) k (tp x / tapeB x)
                (fun i => acts x i.succ)).getD 0)
          else none) encIn (encOption encNat) Bs).of_enc_eq fun x => ?_
      congr 1
      cases stepOneCleanTape (s x) (pow3Val x).size (tp x % tapeB x) (acts x 0) <;>
        cases stepCleanTapes (s x) (pow3Val x).size (tapeB x) k (tp x / tapeB x)
          (fun i => acts x i.succ) <;> rfl
    exact hcomb

private def ptmStepAct {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State)) :
    Fin (Fintype.card State + 1) × Option Bool × Option Bool ×
      (Fin k → Option Bool) × Bool → Turing.Action (k + 1) Bool State
  | (qIdx, inSym, catSym, cleanSyms, bit) =>
    if h : 0 < qIdx.val then
      Action.emptyOracleEquiv (M.tr (eS.symm ⟨qIdx.val - 1, by omega⟩) inSym
        (Fin.lastCases catSym cleanSyms) Empty.elim bit)
    else Turing.Action.idle none

private theorem budget_ptmStepFlat_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (n s c pow3Val wCode : ℕ) (forForest bit : Bool) (inSym catSym : Option Bool) :
    let cardS := Fintype.card State
    let st := wState cardS wCode
    let tapeB := (2 * s + 1) * pow3Val
    let tp := wTapes cardS n c wCode
    let cp := wCatPos cardS n c wCode
    let onCell := decide (1 ≤ cp ∧ cp ≤ c)
    let act := ptmStepAct M eS (⟨st % (cardS + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
      inSym, catSym, readCleanSyms s pow3Val.size tapeB k tp, bit)
    ptmStepFlat M eS n s c pow3Val forForest bit wCode inSym catSym =
      if st = 0 then
        if forForest then ⟨true, 0, false⟩ else ⟨true, wCode + 1, false⟩
      else
        let mvC := match (act.workTapes (Fin.last k)).2 with
          | .neg => (0 : ℕ) | .zero => 1 | .pos => 2
        let cpOk := if mvC = 0 then decide (cp ≠ 0) else if mvC = 1 then true
          else decide (cp < c + 1)
        let cp' := if mvC = 0 then cp - 1 else if mvC = 1 then cp else cp + 1
        let tpOpt := stepCleanTapes s pow3Val.size tapeB k tp (fun i => act.workTapes i.castSucc)
        let flOpt := catFlipOpt onCell catSym (act.workTapes (Fin.last k)).1
        if flOpt.isSome && cpOk && tpOpt.isSome then
          let st' := match act.state with | none => 0 | some q' => (eS q').val + 1
          let oc := match act.output with
            | none => (0 : ℕ) | some false => 1 | some true => 2
          let outC := wOut cardS wCode
          let out' := if oc = 0 then outC else if oc = 2 then (if outC = 0 then 1 else 2) else 2
          let imv := match act.inputTape with | .neg => (0 : ℕ) | .zero => 1 | .pos => 2
          let ip := wInPos cardS n wCode
          let ip' := if imv = 0 then (if ip = 0 then 0 else ip - 1)
            else if imv = 1 then ip else (if ip < n + 1 then ip + 1 else n + 1)
          ⟨true, packW cardS n c st' out' ip' cp' (tpOpt.getD 0) + 1, flOpt.getD false⟩
        else ⟨false, 0, false⟩ := by
  intro cardS st tapeB tp cp onCell act
  unfold ptmStepFlat ptmStepCode
  by_cases h0 : wState (Fintype.card State) wCode = 0
  · simp only [st, cardS, h0, ↓reduceIte]
    cases forForest <;> rfl
  · have hlt : wState (Fintype.card State) wCode - 1 < Fintype.card State := by
      have : wState (Fintype.card State) wCode < Fintype.card State + 1 :=
        Nat.mod_lt _ (Nat.succ_pos _)
      omega
    have hact_eq : act = Action.emptyOracleEquiv
        (M.tr (eS.symm ⟨wState (Fintype.card State) wCode - 1, hlt⟩) inSym
          (Fin.lastCases catSym (readCleanSyms s pow3Val.size tapeB k tp)) Empty.elim bit) := by
      have hmod : st % (cardS + 1) = wState (Fintype.card State) wCode :=
        Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.succ_pos _))
      have hpos : 0 < wState (Fintype.card State) wCode := by omega
      simp only [act, ptmStepAct, hmod, hpos, ↓reduceDIte]
    dsimp only [st, cardS, tapeB, tp, cp, onCell] at hact_eq ⊢
    simp only [h0, ↓reduceIte, hlt, ↓reduceDIte, hact_eq]
    generalize Action.emptyOracleEquiv _ = A
    rcases A with ⟨inMv, work, out', st'⟩
    dsimp only
    cases hfl : catFlipOpt (decide (1 ≤ wCatPos (Fintype.card State) n c wCode ∧
        wCatPos (Fintype.card State) n c wCode ≤ c)) catSym (work (Fin.last k)).1 with
    | none => simp
    | some fl =>
      have hout : outputStep (wOut (Fintype.card State) wCode) out' =
          let oc := match out' with | none => (0 : ℕ) | some false => 1 | some true => 2
          let outC := wOut (Fintype.card State) wCode
          if oc = 0 then outC else if oc = 2 then (if outC = 0 then 1 else 2) else 2 := by
        rcases out' with _ | (_ | _) <;> simp [outputStep]
      have himv : moveInputPosNat n (wInPos (Fintype.card State) n wCode) inMv =
          let imv := match inMv with | .neg => (0 : ℕ) | .zero => 1 | .pos => 2
          let ip := wInPos (Fintype.card State) n wCode
          if imv = 0 then (if ip = 0 then 0 else ip - 1)
          else if imv = 1 then ip else (if ip < n + 1 then ip + 1 else n + 1) := by
        have hip : wInPos (Fintype.card State) n wCode < n + 2 := Nat.mod_lt _ (Nat.succ_pos _)
        cases inMv
        · simp only [moveInputPosNat, SignType.zero_eq_zero, SignType.coe_zero, add_zero,
            max_eq_right (Int.natCast_nonneg _), Nat.one_ne_zero, ↓reduceIte]
          omega
        · by_cases h : wInPos (Fintype.card State) n wCode = 0
          · simp [moveInputPosNat, h]
          · simp only [moveInputPosNat, SignType.neg_eq_neg_one, SignType.coe_neg_one, h,
              ↓reduceIte]
            omega
        · by_cases h : wInPos (Fintype.card State) n wCode < n + 1
          · simp only [moveInputPosNat, SignType.pos_eq_one, SignType.coe_one, h,
              show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            omega
          · simp only [moveInputPosNat, SignType.pos_eq_one, SignType.coe_one, h,
              show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            omega
      rw [hout, himv]
      cases st' <;>
        cases htp : stepCleanTapes s pow3Val.size ((2 * s + 1) * pow3Val) k
          (wTapes (Fintype.card State) n c wCode) (fun i => work i.castSucc)
      all_goals
        cases hsh : (work (Fin.last k)).2 with
        | neg => by_cases hcp : wCatPos (Fintype.card State) n c wCode = 0 <;>
            simp [shiftBounded, hcp]
        | zero => simp [shiftBounded]
        | pos => by_cases hcp : wCatPos (Fintype.card State) n c wCode < c + 1 <;>
            simp [shiftBounded, hcp]

private theorem budget_ptmStepFlat {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n s c pow3Val wCode : α → ℕ} {forForest bit : α → Bool} {inSym catSym : α → Option Bool}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hs : ComputableInSpaceWithOutput s encIn encNat Bs)
    (hc : ComputableInSpaceWithOutput c encIn encNat Bs)
    (hpow3 : ComputableInSpaceWithOutput pow3Val encIn encNat Bs)
    (hff : ComputableInSpaceWithOutput forForest encIn encBool Bs)
    (hbit : ComputableInSpaceWithOutput bit encIn encBool Bs)
    (hw : ComputableInSpaceWithOutput wCode encIn encNat Bs)
    (hin : ComputableInSpaceWithOutput inSym encIn (encOption encBool) Bs)
    (hcat : ComputableInSpaceWithOutput catSym encIn (encOption encBool) Bs)
    (hbd : (fun x => (encNat (pow3Val x)).length) ≼ Bs) :
    ComputableInSpaceWithOutput (fun x =>
      ptmStepFlat M eS (n x) (s x) (c x) (pow3Val x) (forForest x) (bit x) (wCode x)
        (inSym x) (catSym x))
      encIn ePTMFlatStep Bs := by
  let cardS := Fintype.card State
  have hpackW {st out ip cp tp : α → ℕ}
      (h1 : ComputableInSpaceWithOutput st encIn encNat Bs)
        (h2 : ComputableInSpaceWithOutput out encIn encNat Bs)
      (h3 : ComputableInSpaceWithOutput ip encIn encNat Bs)
        (h4 : ComputableInSpaceWithOutput cp encIn encNat Bs)
      (h5 : ComputableInSpaceWithOutput tp encIn encNat Bs) :
      ComputableInSpaceWithOutput
        (fun x => packW cardS (n x) (c x) (st x) (out x) (ip x) (cp x) (tp x))
        encIn encNat Bs := by space [packW]
  let stF : α → ℕ := fun x => wState cardS (wCode x)
  let tapeBF : α → ℕ := fun x => (2 * s x + 1) * pow3Val x
  let tpF : α → ℕ := fun x => wTapes cardS (n x) (c x) (wCode x)
  let cpF : α → ℕ := fun x => wCatPos cardS (n x) (c x) (wCode x)
  have hstF : ComputableInSpaceWithOutput stF encIn encNat Bs := by space [stF, wState]
  have htbF : ComputableInSpaceWithOutput tapeBF encIn encNat Bs := by space [tapeBF]
  have htpF : ComputableInSpaceWithOutput tpF encIn encNat Bs := by space [tpF, wTapes]
  have hcpF : ComputableInSpaceWithOutput cpF encIn encNat Bs := by space [cpF, wCatPos]
  have hcs := budget_readCleanSyms_tuple hs hpow3 htbF hbd k htpF
  have hqIdx := ComputableInSpaceWithOutput.budget_finMod (Nat.succ_pos cardS) hstF
  let inpF : α → Fin (cardS + 1) × Option Bool × Option Bool ×
      (Fin k → Option Bool) × Bool := fun x =>
    (⟨stF x % (cardS + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, inSym x, catSym x,
      readCleanSyms (s x) (pow3Val x).size (tapeBF x) k (tpF x), bit x)
  have hinpF :=
    ComputableInSpaceWithOutput.budget_prod hqIdx (ComputableInSpaceWithOutput.budget_prod hin
    (ComputableInSpaceWithOutput.budget_prod hcat
      (ComputableInSpaceWithOutput.budget_prod hcs hbit)))
  have hact (i : Fin k) := ComputableInSpaceWithOutput.budget_finite
    (encC := encFinite (Option (Option Bool) × SignType))
    (fun p => (ptmStepAct M eS p).workTapes i.castSucc) hinpF
  let tpOptF : α → Option ℕ := fun x =>
    stepCleanTapes (s x) (pow3Val x).size (tapeBF x) k (tpF x)
      (fun i => (ptmStepAct M eS (inpF x)).workTapes i.castSucc)
  let flOptF : α → Option Bool := fun x =>
    catFlipOpt (decide (1 ≤ cpF x ∧ cpF x ≤ c x)) (catSym x)
      ((ptmStepAct M eS (inpF x)).workTapes (Fin.last k)).1
  have hstp : ComputableInSpaceWithOutput tpOptF encIn (encOption encNat) Bs :=
    budget_stepCleanTapes hs hpow3 htbF hbd k htpF hact
  have hcatWr := ComputableInSpaceWithOutput.budget_finite
    (encC := encFinite (Option (Option Bool)))
    (fun p => ((ptmStepAct M eS p).workTapes (Fin.last k)).1) hinpF
  let signCode : SignType → ℕ | .neg => 0 | .zero => 1 | .pos => 2
  let st'Fn : _ → ℕ := fun p => match (ptmStepAct M eS p).state with
    | none => 0 | some q' => (eS q').val + 1
  let ocFn : _ → ℕ := fun p => match (ptmStepAct M eS p).output with
    | none => 0 | some false => 1 | some true => 2
  let mvCF : α → ℕ := fun x => signCode ((ptmStepAct M eS (inpF x)).workTapes (Fin.last k)).2
  let imvF : α → ℕ := fun x => signCode (ptmStepAct M eS (inpF x)).inputTape
  have hactN (g : _ → ℕ) := ComputableInSpaceWithOutput.budget_finite (encC := encNat) g hinpF
  have hcatMv : ComputableInSpaceWithOutput mvCF encIn encNat Bs :=
    hactN fun p => signCode ((ptmStepAct M eS p).workTapes (Fin.last k)).2
  have hst' : ComputableInSpaceWithOutput (fun x => st'Fn (inpF x)) encIn encNat Bs := hactN st'Fn
  have houtCode : ComputableInSpaceWithOutput (fun x => ocFn (inpF x)) encIn encNat Bs := hactN ocFn
  have hinMv : ComputableInSpaceWithOutput imvF encIn encNat Bs :=
    hactN fun p => signCode (ptmStepAct M eS p).inputTape
  have hflIn := ComputableInSpaceWithOutput.budget_prod
    (by space :
      ComputableInSpaceWithOutput (fun x => decide (1 ≤ cpF x ∧ cpF x ≤ c x)) encIn encBool Bs)
    (ComputableInSpaceWithOutput.budget_prod hcat hcatWr)
  have hflOk : ComputableInSpaceWithOutput (fun x => (flOptF x).isSome) encIn encBool Bs :=
    ComputableInSpaceWithOutput.budget_finite
      (fun (onC, cSym, cWr) => (catFlipOpt onC cSym cWr).isSome) hflIn
  have hflVal : ComputableInSpaceWithOutput (fun x => (flOptF x).getD false) encIn encBool Bs :=
    ComputableInSpaceWithOutput.budget_finite
      (fun (onC, cSym, cWr) => (catFlipOpt onC cSym cWr).getD false) hflIn
  let cpOkF : α → Bool := fun x =>
    if mvCF x = 0 then decide (cpF x ≠ 0) else if mvCF x = 1 then true
    else decide (cpF x < c x + 1)
  let cp'F : α → ℕ := fun x =>
    if mvCF x = 0 then cpF x - 1 else if mvCF x = 1 then cpF x else cpF x + 1
  let out'F : α → ℕ := fun x =>
    let outC := wOut cardS (wCode x)
    if ocFn (inpF x) = 0 then outC else if ocFn (inpF x) = 2 then (if outC = 0 then 1 else 2) else 2
  let ip'F : α → ℕ := fun x =>
    let ip := wInPos cardS (n x) (wCode x)
    if imvF x = 0 then (if ip = 0 then 0 else ip - 1)
    else if imvF x = 1 then ip else (if ip < n x + 1 then ip + 1 else n x + 1)
  have hcpOk : ComputableInSpaceWithOutput cpOkF encIn encBool Bs := by
    dsimp only [cpOkF]
    generalize mvCF = mv at hcatMv ⊢
    space
  have hcp' : ComputableInSpaceWithOutput cp'F encIn encNat Bs := by
    dsimp only [cp'F]
    generalize mvCF = mv at hcatMv ⊢
    space
  have hout' : ComputableInSpaceWithOutput out'F encIn encNat Bs := by space [out'F, wOut]
  have hip' : ComputableInSpaceWithOutput ip'F encIn encNat Bs := by space [ip'F, wInPos]
  have htpVal : ComputableInSpaceWithOutput (fun x => (tpOptF x).getD 0) encIn encNat Bs := by space
  have hpack := hpackW hst' hout' hip' hcp' htpVal
  refine (by space : ComputableInSpaceWithOutput (fun x =>
      if stF x = 0 then
        if forForest x then ⟨true, 0, false⟩ else ⟨true, wCode x + 1, false⟩
      else if (flOptF x).isSome && cpOkF x && (tpOptF x).isSome then
        ⟨true, packW cardS (n x) (c x) (st'Fn (inpF x)) (out'F x) (ip'F x) (cp'F x)
          ((tpOptF x).getD 0) + 1, (flOptF x).getD false⟩
      else ⟨false, 0, false⟩)
      encIn ePTMFlatStep Bs).of_enc_eq fun x => by
    congr 1
    exact budget_ptmStepFlat_eq M eS (n x) (s x) (c x) (pow3Val x) (wCode x) (forForest x)
      (bit x) (inSym x) (catSym x)

private theorem kmpsContConst_inSpace (inD : StepDir) (fl : Bool)
    {f : StepInput KMPSState → KMPSState}
    (hf : ComputableInSpaceWithOutput f (encStepInput eKMPSState) eKMPSState
      fun x => (encStepInput eKMPSState x).length) :
    ComputableInSpaceWithOutput (fun x => StepAction.cont (f x) inD fl .stay)
      (encStepInput eKMPSState) (encStepAction eKMPSState)
      fun x => (encStepInput eKMPSState x).length :=
  computableInSpace_stepAction_cont_const eKMPSState hf inD fl .stay

private theorem kmpsContDyn_inSpace {f : StepInput KMPSState → KMPSState}
    {fl : StepInput KMPSState → Bool}
    (hf : ComputableInSpaceWithOutput f (encStepInput eKMPSState) eKMPSState
      fun x => (encStepInput eKMPSState x).length)
    (hfl : ComputableInSpaceWithOutput fl (encStepInput eKMPSState) encBool
      fun x => (encStepInput eKMPSState x).length) :
    ComputableInSpaceWithOutput (fun x => StepAction.cont (f x) .stay (fl x) .stay)
      (encStepInput eKMPSState) (encStepAction eKMPSState)
      fun x => (encStepInput eKMPSState x).length := by
  have hc : ComputableInSpaceWithOutput (fun _ : StepInput KMPSState => false)
      (encStepInput eKMPSState) encBool fun x => (encStepInput eKMPSState x).length := by space
  exact computableInSpace_stepAction_cont eKMPSState hf hc hc hfl hc hc

private theorem kmpsStepInit_inSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) :
    ComputableInSpaceWithOutput (kmpsStepInit M eS dM pM) (encStepInput eKMPSState)
      (encStepAction eKMPSState) fun x => (encStepInput eKMPSState x).length := by
  let Bs : StepInput KMPSState → ℕ := fun x => (encStepInput eKMPSState x).length
  have hst := computableInSpace_stepInput_state eKMPSState
  have hin := computableInSpace_stepInput_inSym eKMPSState
  have hpoly : ComputableInSpaceWithOutput (fun x : StepInput KMPSState => pM.eval x.state.params.n)
      (encStepInput eKMPSState) encNat Bs :=
    budget_polyEval pM (by space)
  have htp := budget_ofDigits_replicate
    (by space : ComputableInSpaceWithOutput (fun x : StepInput KMPSState =>
      (2 * x.state.params.s + 1) * x.state.params.pow3) (encStepInput eKMPSState) encNat Bs)
    k (by space [packCleanTape] : ComputableInSpaceWithOutput (fun x : StepInput KMPSState =>
      packCleanTape x.state.params.s x.state.params.s 0) (encStepInput eKMPSState) encNat Bs)
  have hcont_stay := @kmpsContConst_inSpace .stay false
  have hcont_right := @kmpsContConst_inSpace .right false
  space [kmpsStepInit, kmpsStepInitParams, packW, packCleanTape]

private theorem pow3_length_le_stepInput :
    (fun x : StepInput KMPSState => (encNat x.state.params.pow3).length) ≼
      fun x => (encStepInput eKMPSState x).length := by
  refine .of_le fun x => ?_
  have h1 := eKMPSParams_pow3_length_le x.state.params
  have h2 := eKMPSState_params_length_le x.state
  rw [length_encStepInput]
  omega

private theorem kmpsStepFlat_inSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {useParent coin : StepInput KMPSState → Bool} {wCode : StepInput KMPSState → ℕ}
    {catSym : StepInput KMPSState → Option Bool}
    (hup : ComputableInSpaceWithOutput useParent (encStepInput eKMPSState) encBool
      fun x => (encStepInput eKMPSState x).length)
    (hcoin : ComputableInSpaceWithOutput coin (encStepInput eKMPSState) encBool
      fun x => (encStepInput eKMPSState x).length)
    (hw : ComputableInSpaceWithOutput wCode (encStepInput eKMPSState) encNat
      fun x => (encStepInput eKMPSState x).length)
    (hcat : ComputableInSpaceWithOutput catSym (encStepInput eKMPSState) (encOption encBool)
      fun x => (encStepInput eKMPSState x).length) :
    ComputableInSpaceWithOutput (fun x => ptmStepFlat M eS x.state.params.n x.state.params.s
      x.state.params.c x.state.params.pow3 (useParent x) (coin x) (wCode x) x.inSym (catSym x))
      (encStepInput eKMPSState) ePTMFlatStep
      fun x => (encStepInput eKMPSState x).length := by
  have hst := computableInSpace_stepInput_state eKMPSState
  exact budget_ptmStepFlat M eS (by space) (by space) (by space) (by space) hup hcoin hw
    (computableInSpace_stepInput_inSym eKMPSState) hcat pow3_length_le_stepInput

private theorem simCat_inSpace (cardS : ℕ) {w : StepInput KMPSState → ℕ}
    (hw : ComputableInSpaceWithOutput w (encStepInput eKMPSState) encNat
      fun x => (encStepInput eKMPSState x).length) :
    ComputableInSpaceWithOutput (fun x : StepInput KMPSState =>
      let cp := wCatPos cardS x.state.params.n x.state.params.c (w x)
      if decide (wState cardS (w x) ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ x.state.params.c) then x.catSym else none)
      (encStepInput eKMPSState) (encOption encBool)
      fun x => (encStepInput eKMPSState x).length := by
  have hst := computableInSpace_stepInput_state eKMPSState
  have hcat := computableInSpace_stepInput_catSym eKMPSState
  space [wState, wCatPos]

private theorem budget_optionMap_xor {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {o : α → Option Bool} {fl : α → Bool}
    (ho : ComputableInSpaceWithOutput o encIn (encOption encBool) Bs)
    (hfl : ComputableInSpaceWithOutput fl encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun x => (o x).map fun b => b ^^ fl x) encIn
      (encOption encBool) Bs :=
  ComputableInSpaceWithOutput.budget_finite (encC := encOption encBool)
    (fun p : Option Bool × Bool => p.1.map fun b => b ^^ p.2)
    (ComputableInSpaceWithOutput.budget_prod ho hfl)

/-- Linear-space certificate for the KMPS Euler-tour phase (`modes 5..13`). -/
theorem kmpsStepTour_inSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State)) :
    ComputableInSpaceWithOutput (kmpsStepTour M eS) (encStepInput eKMPSState)
      (encStepAction eKMPSState) fun x => (encStepInput eKMPSState x).length := by
  let Bs : StepInput KMPSState → ℕ := fun x => (encStepInput eKMPSState x).length
  have hst := computableInSpace_stepInput_state eKMPSState
  have hcont_dyn := @kmpsContDyn_inSpace
  have hw6 : ComputableInSpaceWithOutput (fun x : StepInput KMPSState => x.state.tour.node - 1)
      (encStepInput eKMPSState) encNat Bs := by space
  have hw8 : ComputableInSpaceWithOutput (fun x : StepInput KMPSState =>
      (if x.state.tour.scanUp then x.state.tour.scanIdx else x.state.tour.scanIdx - 1) / 2)
      (encStepInput eKMPSState) encNat Bs := by space
  have hres6 := kmpsStepFlat_inSpace M eS
    (ComputableInSpaceWithOutput.budget_const true) (ComputableInSpaceWithOutput.budget_const false)
    hw6 (simCat_inSpace (Fintype.card State) hw6)
  have hpre8 := budget_optionMap_xor (simCat_inSpace (Fintype.card State) hw8)
    (by space : ComputableInSpaceWithOutput (fun x : StepInput KMPSState =>
      let curIdx := if x.state.tour.scanUp then x.state.tour.scanIdx else x.state.tour.scanIdx - 1
      decide (curIdx % 2 = 1)) (encStepInput eKMPSState) encBool Bs)
  have hres8 := kmpsStepFlat_inSpace M eS
    (ComputableInSpaceWithOutput.budget_const true)
      (ComputableInSpaceWithOutput.budget_const false) hw8 hpre8
  clear hw6 hw8 hpre8
  have hloops : ComputableInSpaceWithOutput kmpsStepTourLoops (encStepInput eKMPSState)
      (encStepAction eKMPSState) Bs := by space [kmpsStepTourLoops]
  space [kmpsStepTour, wState, wInPos, wCatPos]

/-- Linear-space certificate for the KMPS bit-slice read/write phase (`modes 14..17`). -/
theorem kmpsStepBits_inSpace :
    ComputableInSpaceWithOutput kmpsStepBits (encStepInput eKMPSState)
      (encStepAction eKMPSState) fun x => (encStepInput eKMPSState x).length := by
  have hst := computableInSpace_stepInput_state eKMPSState
  have hcat := computableInSpace_stepInput_catSym eKMPSState
  have hcont_dyn := @kmpsContDyn_inSpace
  space [kmpsStepBits]

/-- Linear-space certificate for the KMPS matrix-entry query phase (`modes 18..24`). -/
theorem kmpsStepQuery_inSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State)) :
    ComputableInSpaceWithOutput (kmpsStepQuery M eS) (encStepInput eKMPSState)
      (encStepAction eKMPSState) fun x => (encStepInput eKMPSState x).length := by
  have hst := computableInSpace_stepInput_state eKMPSState
  have hcont_dyn := @kmpsContDyn_inSpace
  have hw21 :
    ComputableInSpaceWithOutput (fun x : StepInput KMPSState => x.state.query.savedNode - 1)
      (encStepInput eKMPSState) encNat fun x => (encStepInput eKMPSState x).length := by space
  have hres21 := kmpsStepFlat_inSpace M eS (ComputableInSpaceWithOutput.budget_const false)
    (by space : ComputableInSpaceWithOutput (fun x : StepInput KMPSState => x.state.query.coin)
      (encStepInput eKMPSState) encBool _)
    hw21 (simCat_inSpace (Fintype.card State) hw21)
  clear hw21
  have htail : ComputableInSpaceWithOutput (kmpsStepQueryTail M eS) (encStepInput eKMPSState)
      (encStepAction eKMPSState) fun x => (encStepInput eKMPSState x).length := by
    space [kmpsStepQueryTail, wState, wCatPos]
  space [kmpsStepQuery, wState, wOut, wInPos, wCatPos]

private theorem kmpsStepMat_inSpace :
    ComputableInSpaceWithOutput kmpsStepMat (encStepInput eKMPSState)
      (encStepAction eKMPSState) fun x => (encStepInput eKMPSState x).length := by
  let Bs : StepInput KMPSState → ℕ := fun x => (encStepInput eKMPSState x).length
  have hst := computableInSpace_stepInput_state eKMPSState
  have hcat := computableInSpace_stepInput_catSym eKMPSState
  have hcont_stay := @kmpsContConst_inSpace .stay false
  have hcont_flip := @kmpsContConst_inSpace .stay true
  have hmode32 : ComputableInSpaceWithOutput kmpsStepMatMode32 (encStepInput eKMPSState)
      (encStepAction eKMPSState) Bs := by space [kmpsStepMatMode32]
  space [kmpsStepMat, flatMatAddr]

private theorem kmpsStepSolve_inSpace :
    ComputableInSpaceWithOutput kmpsStepSolve (encStepInput eKMPSState)
      (encStepAction eKMPSState) fun x => (encStepInput eKMPSState x).length := by
  let Bs : StepInput KMPSState → ℕ := fun x => (encStepInput eKMPSState x).length
  have hst := computableInSpace_stepInput_state eKMPSState
  have hcat := computableInSpace_stepInput_catSym eKMPSState
  have hxor {a b : StepInput KMPSState → Bool}
      (ha : ComputableInSpaceWithOutput a (encStepInput eKMPSState) encBool Bs)
      (hb : ComputableInSpaceWithOutput b (encStepInput eKMPSState) encBool Bs) :
      ComputableInSpaceWithOutput (fun x => a x ^^ b x) (encStepInput eKMPSState) encBool Bs :=
    ComputableInSpaceWithOutput.budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 ^^ p.2)
      (ComputableInSpaceWithOutput.budget_prod ha hb)
  have hcont_stay := @kmpsContConst_inSpace .stay false
  space [kmpsStepSolve, flatMatAddr]

/-- Linear-space certificate for the KMPS compress-or-compute outer loop (`modes 40..56`). -/
theorem kmpsStepComp_inSpace :
    ComputableInSpaceWithOutput kmpsStepComp (encStepInput eKMPSState)
      (encStepAction eKMPSState) fun x => (encStepInput eKMPSState x).length := by
  let Bs : StepInput KMPSState → ℕ := fun x => (encStepInput eKMPSState x).length
  have hst := computableInSpace_stepInput_state eKMPSState
  have hcat := computableInSpace_stepInput_catSym eKMPSState
  have hcont_dyn := @kmpsContDyn_inSpace
  have hhalt_f := computableInSpace_stepAction_halt eKMPSState
    (ComputableInSpaceWithOutput.budget_const (encIn := encStepInput eKMPSState) (Bs := Bs) false)
  have hhalt_ans := computableInSpace_stepAction_halt eKMPSState
    (by space : ComputableInSpaceWithOutput (fun x : StepInput KMPSState => x.state.comp.ans)
      (encStepInput eKMPSState) encBool Bs)
  space [kmpsStepComp]

/-- **Linear-space transition certificate** for `kmpsStepMachine`. -/
theorem kmpsStep_inSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) :
    ComputableInSpaceWithOutput (kmpsStepMachine M eS dM pM).step (encStepInput eKMPSState)
      (encStepAction eKMPSState) fun x => (encStepInput eKMPSState x).length := by
  have hst := computableInSpace_stepInput_state eKMPSState
  have := kmpsStepInit_inSpace M eS dM pM
  have := kmpsStepTour_inSpace M eS
  have := kmpsStepBits_inSpace
  have := kmpsStepQuery_inSpace M eS
  have := kmpsStepMat_inSpace
  have := kmpsStepSolve_inSpace
  have := kmpsStepComp_inSpace
  have hcont_dir (id cd : StepDir) {f : StepInput KMPSState → KMPSState}
      (hf : ComputableInSpaceWithOutput f (encStepInput eKMPSState) eKMPSState
        fun x => (encStepInput eKMPSState x).length) :
      ComputableInSpaceWithOutput (fun x => StepAction.cont (f x) id false cd)
        (encStepInput eKMPSState) (encStepAction eKMPSState)
        fun x => (encStepInput eKMPSState x).length :=
    computableInSpace_stepAction_cont_const eKMPSState hf id false cd
  space [kmpsStepMachine, kmpsStep]

/-! ### Clean-state encoding length and polynomial catalytic space bounds -/

/-- Uniform numeric register bound on a `KMPSState`. -/
@[expose] def KMPSState.Bounded (st : KMPSState) (B : ℕ) : Prop :=
  st.head.mode ≤ B ∧ st.head.inPos ≤ B ∧ st.head.tgtIn ≤ B ∧ st.head.catPos ≤ B ∧
  st.head.tgtCat ≤ B ∧
  st.params.n ≤ B ∧ st.params.s ≤ B ∧ st.params.c ≤ B ∧ st.params.pow3 ≤ B ∧
  st.params.wCard ≤ B ∧ st.params.b ≤ B ∧ st.params.kThr ≤ B ∧ st.params.mSteps ≤ B ∧
  st.params.dPow ≤ B ∧ st.params.lPow ≤ B ∧ st.params.bitW ≤ B ∧ st.params.extraBase ≤ B ∧
  st.params.initCode ≤ B ∧
  st.comp.compT ≤ B ∧ st.comp.actOff ≤ B ∧ st.comp.brIdx ≤ B ∧
  st.tour.node ≤ B ∧ st.tour.scanIdx ≤ B ∧ st.tour.ret ≤ B ∧ st.tour.steps ≤ B ∧
  st.tour.cnt ≤ B ∧ st.tour.goal ≤ B ∧ st.tour.loopRet ≤ B ∧
  st.bits.off ≤ B ∧ st.bits.len ≤ B ∧ st.bits.idx ≤ B ∧ st.bits.acc ≤ B ∧
  st.bits.pow2 ≤ B ∧ st.bits.ret ≤ B ∧
  st.query.u ≤ B ∧ st.query.v ≤ B ∧ st.query.val ≤ B ∧ st.query.savedNode ≤ B ∧
  st.query.savedSteps ≤ B ∧ st.query.savedCell ≤ B ∧
  st.stream.iStart ≤ B ∧ st.stream.jBit ≤ B ∧
  st.pow.stk ≤ B ∧ st.pow.stkLen ≤ B ∧ st.pow.dst ≤ B ∧ st.pow.regA ≤ B ∧
  st.pow.regB ≤ B ∧ st.pow.u ≤ B ∧ st.pow.v ≤ B ∧ st.pow.w ≤ B ∧
  st.pow.bi ≤ B ∧ st.pow.bj ≤ B ∧
  st.rip.base ≤ B ∧ st.rip.pos ≤ B ∧ st.rip.ret ≤ B

/-- Encoding length of any `KMPSState` bounded by `B` is linear in `(encNat B).length + 1`. -/
theorem length_eKMPSState_le {st : KMPSState} {B : ℕ} (hB : st.Bounded B) :
    (eKMPSState st).length ≤ 256 * ((encNat B).length + 1) := by
  rcases hB with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55⟩
  have hbool (b : Bool) : (encBool b).length = 1 := by simp [encBool]
  simp only [eKMPSState_apply, eKMPSHead_apply, eKMPSParams_apply, eKMPSComp_apply,
    eKMPSTour_apply, eKMPSBits_apply, eKMPSQuery_apply, eKMPSStream_apply, eKMPSPow_apply,
    eKMPSRip_apply, length_encProd, hbool]
  linarith [length_encNat_mono h1, length_encNat_mono h2, length_encNat_mono h3,
    length_encNat_mono h4, length_encNat_mono h5, length_encNat_mono h6, length_encNat_mono h7,
    length_encNat_mono h8, length_encNat_mono h9, length_encNat_mono h10, length_encNat_mono h11,
    length_encNat_mono h12, length_encNat_mono h13, length_encNat_mono h14, length_encNat_mono h15,
    length_encNat_mono h16, length_encNat_mono h17, length_encNat_mono h18, length_encNat_mono h19,
    length_encNat_mono h20, length_encNat_mono h21, length_encNat_mono h22, length_encNat_mono h23,
    length_encNat_mono h24, length_encNat_mono h25, length_encNat_mono h26, length_encNat_mono h27,
    length_encNat_mono h28, length_encNat_mono h29, length_encNat_mono h30, length_encNat_mono h31,
    length_encNat_mono h32, length_encNat_mono h33, length_encNat_mono h34, length_encNat_mono h35,
    length_encNat_mono h36, length_encNat_mono h37, length_encNat_mono h38, length_encNat_mono h39,
    length_encNat_mono h40, length_encNat_mono h41, length_encNat_mono h42, length_encNat_mono h43,
    length_encNat_mono h44, length_encNat_mono h45, length_encNat_mono h46, length_encNat_mono h47,
    length_encNat_mono h48, length_encNat_mono h49, length_encNat_mono h50, length_encNat_mono h51,
    length_encNat_mono h52, length_encNat_mono h53, length_encNat_mono h54, length_encNat_mono h55]

/-- Catalytic tape length required by `kmpsStepMachine` on input length `n`. -/
@[expose] def kmpsCNeed (k cardS dM : ℕ) (pM : Polynomial ℕ) (n : ℕ) : ℕ :=
  let s := dM * (Nat.log2 n + 1)
  let c := pM.eval n
  let wCard := ptmWCard k cardS n s c
  let b := Nat.clog 2 (wCard + 1) + 1
  let kThr := 2 ^ (2 * b)
  let mSteps := c / b + 2
  let dPow := Nat.clog 2 (kThr + 1)
  let bitW := ptmBitWidth kThr
  c + mSteps * b + (2 * dPow + 1) * (kThr + 1) ^ 2 * bitW

/-- Register-value ceiling covering both `kmpsCNeed` and the base-37 `matPowIterStep` stack. -/
@[expose] def kmpsRegBound (k cardS dM : ℕ) (pM : Polynomial ℕ) (n : ℕ) : ℕ :=
  let s := dM * (Nat.log2 n + 1)
  let c := pM.eval n
  let wCard := ptmWCard k cardS n s c
  let b := Nat.clog 2 (wCard + 1) + 1
  let kThr := 2 ^ (2 * b)
  let dPow := Nat.clog 2 (kThr + 1)
  kmpsCNeed k cardS dM pM n + 37 ^ (dPow + 1) + pow3Window s + 64

/-- **Polynomial catalytic space & register-value bound**: both `kmpsCNeed` and `kmpsRegBound`
are bounded by a single `Polynomial ℕ` in `n`. -/
theorem exists_poly_kmpsRegBound (k cardS dM : ℕ) (pM : Polynomial ℕ) :
    ∃ (pTot : Polynomial ℕ) (cL : ℕ),
      (∀ n, kmpsCNeed k cardS dM pM n ≤ pTot.eval n) ∧
      (∀ n, kmpsRegBound k cardS dM pM n ≤ pTot.eval n) ∧
      (∀ n, 256 * ((encNat (kmpsRegBound k cardS dM pM n)).length + 1) ≤
        cL * (Nat.log2 n + 1)) := by
  let s : ℕ → ℕ := fun n => dM * (Nat.log2 n + 1)
  let c : ℕ → ℕ := fun n => pM.eval n
  let p3 : ℕ → ℕ := fun n => pow3Window (s n)
  let wCard : ℕ → ℕ := fun n => ptmWCard k cardS n (s n) (c n)
  let b : ℕ → ℕ := fun n => Nat.clog 2 (wCard n + 1) + 1
  let kThr : ℕ → ℕ := fun n => 2 ^ (2 * b n)
  let dPow : ℕ → ℕ := fun n => Nat.clog 2 (kThr n + 1)
  let lPow : ℕ → ℕ := fun n => 2 ^ dPow n
  have hs : PolynomiallyBounded s := polynomiallyBounded_mul_log2_add_one dM
  have hc : PolynomiallyBounded c := PolynomiallyBounded.polynomial_eval pM
  have hp3 : PolynomiallyBounded p3 :=
    ((PolynomiallyBounded.const 4).mul (polynomiallyBounded_two_pow_mul_log (4 * dM))).mono_of_le
      fun n => by
        calc pow3Window (s n) = 3 ^ (2 * (dM * (Nat.log 2 n + 1)) + 1) := by
              dsimp only [s]
              rw [pow3Window, Nat.log2_eq_log_two]
          _ ≤ (2 ^ 2) ^ (2 * (dM * (Nat.log 2 n + 1)) + 1) :=
              Nat.pow_le_pow_left (by decide) _
          _ = 4 * 2 ^ (4 * dM * (Nat.log 2 n + 1)) := by
              rw [pow_succ, mul_comm _ (2 ^ 2), ← pow_mul]
              congr 1
              congr 1
              ring
  have hwCard : PolynomiallyBounded wCard := by
    change PolynomiallyBounded fun n =>
      (cardS + 1) * 3 * (n + 2) * (c n + 2) * ((2 * s n + 1) * p3 n) ^ k
    fun_prop
  have hb : PolynomiallyBounded b := by
    change PolynomiallyBounded fun n => Nat.clog 2 (wCard n + 1) + 1
    fun_prop
  have hkThr : PolynomiallyBounded kThr :=
    (show PolynomiallyBounded fun n => 4 * (2 * (wCard n + 2)) ^ 2 by fun_prop).mono_of_le
      fun n => by
        calc 2 ^ (2 * (Nat.clog 2 (wCard n + 1) + 1))
            = 4 * (2 ^ Nat.clog 2 (wCard n + 1)) ^ 2 := by
              rw [mul_add, pow_add, mul_comm 2, pow_mul, mul_comm]
              rfl
          _ ≤ 4 * (2 * (wCard n + 2)) ^ 2 :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.two_pow_clog_two_le _) 2)
  have hdPow : PolynomiallyBounded dPow := by
    change PolynomiallyBounded fun n => Nat.clog 2 (kThr n + 1)
    fun_prop
  have hlPow : PolynomiallyBounded lPow :=
    (show PolynomiallyBounded fun n => 2 * (kThr n + 2) by fun_prop).mono_of_le
      fun n => Nat.two_pow_clog_two_le (kThr n + 1)
  have h37 : PolynomiallyBounded fun n => 37 ^ (dPow n + 1) :=
    (show PolynomiallyBounded fun n => 64 * (lPow n) ^ 6 by fun_prop).mono_of_le
      fun n => by
        calc 37 ^ (dPow n + 1) ≤ (2 ^ 6) ^ (dPow n + 1) := Nat.pow_le_pow_left (by decide) _
          _ = 64 * (lPow n) ^ 6 := by
              rw [pow_succ, mul_comm _ (2 ^ 6), ← pow_mul, mul_comm 6, pow_mul]
              rfl
  have hbitW : PolynomiallyBounded fun n => ptmBitWidth (kThr n) := by
    change PolynomiallyBounded fun n => lPow n * (dPow n + 1) + lPow n + 2
    fun_prop
  have hCNeed : PolynomiallyBounded (kmpsCNeed k cardS dM pM) := by
    change PolynomiallyBounded fun n =>
      c n + (c n / b n + 2) * b n + (2 * dPow n + 1) * (kThr n + 1) ^ 2 * ptmBitWidth (kThr n)
    fun_prop
  have hReg : PolynomiallyBounded (kmpsRegBound k cardS dM pM) := by
    change PolynomiallyBounded fun n =>
      kmpsCNeed k cardS dM pM n + 37 ^ (dPow n + 1) + p3 n + 64
    fun_prop
  obtain ⟨pTot, hpTot⟩ := hReg.exists_polynomial_le
  obtain ⟨e, he⟩ := (hReg.add (PolynomiallyBounded.const 1)).exists_clog_le_mul_log
  refine ⟨pTot, 256 * (e + 1), fun n => ?_, fun n => (hpTot n).2, fun n => ?_⟩
  · refine (show kmpsCNeed k cardS dM pM n ≤ kmpsRegBound k cardS dM pM n from ?_).trans (hpTot n).2
    unfold kmpsRegBound
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  · rw [length_encNat_eq_size]
    have hsz : (kmpsRegBound k cardS dM pM n).size ≤
        Nat.clog 2 (kmpsRegBound k cardS dM pM n + 1) := by
      refine Nat.size_le.mpr ?_
      have := Nat.le_pow_clog Nat.one_lt_two (kmpsRegBound k cardS dM pM n + 1)
      omega
    have hlog := he n
    rw [← Nat.log2_eq_log_two] at hlog
    have h1 : 1 ≤ Nat.log2 n + 1 := Nat.succ_pos _
    nlinarith

end Cslib.Complexity.CatalyticStep
