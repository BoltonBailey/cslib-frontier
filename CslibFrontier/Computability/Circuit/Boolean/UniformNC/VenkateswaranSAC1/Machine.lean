/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.VenkateswaranSAC1.BitLayout
public import CslibFrontier.Computability.Machines.AuxPDA.CountingStackMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.IntervalCases

/-!
# Proof-tree `CountingStackMachine` evaluator and deterministic-run combinators

Defines the 15-phase proof-tree evaluator `sacEvalMachine : CountingStackMachine SacEvalState`
for semi-unbounded negation-normal circuits, its `enc_structure` encoding `eSacEval`, linear-space
callback certificates, bounded-state predicate `SacBounded`, and unified `DetRun` / `SacEvalSpec`
combinators that simultaneously track halting, exact acceptance positivity, and reachable state
bounds.

## Main definitions

* `Cslib.Circuits.Boolean.VenkateswaranSAC1.SacEvalState`, `eSacEval`: 12-field evaluator state
  record and binary structure encoding.
* `Cslib.Circuits.Boolean.VenkateswaranSAC1.sacEvalMachine`, `sacEvalStart`, `sacEvalState`,
  `sacPop`, `sacHalt`: the proof-tree `CountingStackMachine` (branching solely at phase 9).
* `Cslib.Circuits.Boolean.VenkateswaranSAC1.SacBounded`: named-field register bound predicate.
* `Cslib.Circuits.Boolean.VenkateswaranSAC1.DetRun`, `SacEvalSpec`: bounded deterministic
  execution and unified halting/acceptance/space specification.

## Main results

* `Cslib.Circuits.Boolean.VenkateswaranSAC1.sacEvalQuery_inSpace`, `sacEvalNext_inSpace`,
  `sacEvalStart_inSpace`, `length_eSacEval_le`: space certificates for `sacEvalMachine`.
* `Cslib.Circuits.Boolean.VenkateswaranSAC1.SacEvalSpec.of_detRun`, `SacEvalSpec.branch`,
  `SacEvalSpec.halt`: compositional verification combinators.
-/

namespace Cslib.Circuits.Boolean.VenkateswaranSAC1

open Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open scoped Cslib.Circuits.Boolean.VenkateswaranSAC1

/-! ### 1. State record, encoding, and `SacBounded` -/

/-- State record of the proof-tree evaluator `CountingStackMachine`. Phases `0..14` are live;
phase `15` is halted-reject and phase `16` is halted-accept. -/
public structure SacEvalState where
  /-- Current control phase (`0..14` live, `15` reject, `16` accept). -/
  phase : ℕ
  /-- Input bit-length `n`. -/
  n : ℕ
  /-- Current scan position inside the framed input or gate encoding. -/
  pos : ℕ
  /-- Starting offset of the current gate inside `gatesBits C`. -/
  base : ℕ
  /-- General-purpose counter (gate index, opcode count, read mode, or remaining OR children). -/
  cnt : ℕ
  /-- Little-endian natural-number accumulator while reading wire indices. -/
  acc : ℕ
  /-- Current power of two while reading wire indices. -/
  pow2 : ℕ
  /-- Active wire index being verified (or reconstructed during stack pop). -/
  curWire : ℕ
  /-- Remaining depth budget for the active wire (or reconstructed during stack pop). -/
  remDepth : ℕ
  /-- Pending second child wire being pushed onto the stack for an `.and 2` gate. -/
  pushWire : ℕ
  /-- Pending second child depth budget being pushed onto the stack for an `.and 2` gate. -/
  pushDepth : ℕ
  /-- Stack operation executed upon entering this state. -/
  op : AuxPDA.StackOp BitStackSym

/-- Binary structure encoding of `SacEvalState`. -/
public enc_structure eSacEval : SacEvalState where
  phase : encNat, n : encNat, pos : encNat, base : encNat, cnt : encNat,
  acc : encNat, pow2 : encNat, curWire : encNat, remDepth : encNat,
  pushWire : encNat, pushDepth : encNat, op : encStackOp

/-- Uniform upper bound `B` on every natural-number register of a `SacEvalState`. -/
public structure SacBounded (B : ℕ) (s : SacEvalState) : Prop where
  /-- Bound on `phase`. -/
  phase_le : s.phase ≤ B
  /-- Bound on `n`. -/
  n_le : s.n ≤ B
  /-- Bound on `pos`. -/
  pos_le : s.pos ≤ B
  /-- Bound on `base`. -/
  base_le : s.base ≤ B
  /-- Bound on `cnt`. -/
  cnt_le : s.cnt ≤ B
  /-- Bound on `acc`. -/
  acc_le : s.acc ≤ B
  /-- Bound on `pow2`. -/
  pow2_le : s.pow2 ≤ B
  /-- Bound on `curWire`. -/
  curWire_le : s.curWire ≤ B
  /-- Bound on `remDepth`. -/
  remDepth_le : s.remDepth ≤ B
  /-- Bound on `pushWire`. -/
  pushWire_le : s.pushWire ≤ B
  /-- Bound on `pushDepth`. -/
  pushDepth_le : s.pushDepth ≤ B

/-- Constructor helper for `SacBounded` discharging each field inequality via `omega`. -/
public theorem sacBounded_mk {B ph n pos base cnt acc pow2 cw rd pw pd : ℕ}
    {op : AuxPDA.StackOp BitStackSym}
    (h1 : ph ≤ B := by omega) (h2 : n ≤ B := by omega) (h3 : pos ≤ B := by omega)
    (h4 : base ≤ B := by omega) (h5 : cnt ≤ B := by omega) (h6 : acc ≤ B := by omega)
    (h7 : pow2 ≤ B := by omega) (h8 : cw ≤ B := by omega) (h9 : rd ≤ B := by omega)
    (h10 : pw ≤ B := by omega) (h11 : pd ≤ B := by omega) :
    SacBounded B ⟨ph, n, pos, base, cnt, acc, pow2, cw, rd, pw, pd, op⟩ :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Length bound on `eSacEval s` from `SacBounded B s`. -/
public theorem length_eSacEval_le {B : ℕ} {s : SacEvalState} (h : SacBounded B s) :
    (eSacEval s).length ≤ 22 * (encNat B).length + 20 := by
  have h1 := length_encNat_mono h.phase_le
  have h2 := length_encNat_mono h.n_le
  have h3 := length_encNat_mono h.pos_le
  have h4 := length_encNat_mono h.base_le
  have h5 := length_encNat_mono h.cnt_le
  have h6 := length_encNat_mono h.acc_le
  have h7 := length_encNat_mono h.pow2_le
  have h8 := length_encNat_mono h.curWire_le
  have h9 := length_encNat_mono h.remDepth_le
  have h10 := length_encNat_mono h.pushWire_le
  have h11 := length_encNat_mono h.pushDepth_le
  have hp := length_encStackOp_le s.op
  enc_len [eSacEval_apply, eSacEvalFields]

/-! ### 2. Transition table and `sacEvalMachine` -/

/-- Transition to the halted accepting (`phase = 16`) or rejecting (`phase = 15`) state. -/
@[expose] public def sacHalt (s : SacEvalState) (acc : Bool) : SacEvalState :=
  { s with phase := if acc then 16 else 15, op := .stay }

/-- Transition to the stack-popping phase (`phase = 13`) after discharging the active wire. -/
@[expose] public def sacPop (s : SacEvalState) : SacEvalState :=
  ⟨13, s.n, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay⟩

/-- Canonical phase-3 wire-evaluation state for wire `w` with depth budget `d`. -/
@[expose] public def sacEvalState (n w d : ℕ) (op : AuxPDA.StackOp BitStackSym) : SacEvalState :=
  ⟨3, n, 0, 0, 0, 0, 1, w, d, 0, 0, op⟩

/-- Halting preserves `SacBounded B` whenever `16 ≤ B`. -/
public theorem sacBounded_sacHalt {B : ℕ} {s : SacEvalState} {af : Bool}
    (h : SacBounded B s) (h16 : 16 ≤ B := by omega) :
    SacBounded B (sacHalt s af) :=
  ⟨by cases af <;> simp only [sacHalt, Bool.false_eq_true, ↓reduceIte] <;> omega,
    h.n_le, h.pos_le, h.base_le, h.cnt_le, h.acc_le, h.pow2_le, h.curWire_le, h.remDepth_le,
    h.pushWire_le, h.pushDepth_le⟩

/-- Phase-indexed input-bit query function. -/
@[expose] public def sacPhaseQuery : ℕ → SacEvalState → ℕ
  | 0, s => 4 * s.n + 2 + 2 * s.pos
  | 1, s => s.pos
  | 2, s => s.pos
  | 3, s => 2 * s.curWire + 1
  | 4, s => 4 * s.n + 2 + 2 * s.pos + 1
  | 5, s => sacGateBit s.n s.base s.pos
  | 6, s => sacGateBit s.n s.base s.pos
  | 7, s => sacGateBit s.n s.base s.pos
  | 8, s => 2 * s.curWire + 1
  | 10, s => sacGateBit s.n s.base s.pos
  | _, _ => 0

/-- Bounded-dispatch query function of `sacEvalMachine`. -/
@[expose] public def sacEvalQuery (s : SacEvalState) : ℕ :=
  sacPhaseQuery ((List.range 11).getD s.phase 11) s

/-- Phase-indexed transition table of `sacEvalMachine`. -/
@[expose] public def sacPhaseStep : ℕ → SacEvalState → StepEnv → SacEvalState
  | 0, s, env =>
    if env.readBit = some true then { s with pos := s.pos + 1, op := .stay }
    else if env.readBit = some false then
      ⟨1, s.n, 4 * s.n + 2 + 2 * s.pos + 1, s.base, s.cnt, 0, 1, s.curWire, s.remDepth,
        s.pushWire, s.pushDepth, .stay⟩
    else sacHalt s false
  | 1, s, env =>
    if env.readBit = some true then { s with phase := 2, pos := s.pos + 1, op := .stay }
    else if env.readBit = some false then sacEvalState s.n s.acc s.remDepth .stay
    else sacHalt s false
  | 2, s, env =>
    if env.readBit = some true then
      ⟨1, s.n, s.pos + 1, s.base, s.cnt, s.acc + s.pow2, 2 * s.pow2, s.curWire, s.remDepth,
        s.pushWire, s.pushDepth, .stay⟩
    else if env.readBit = some false then
      ⟨1, s.n, s.pos + 1, s.base, s.cnt, s.acc, 2 * s.pow2, s.curWire, s.remDepth,
        s.pushWire, s.pushDepth, .stay⟩
    else sacHalt s false
  | 3, s, env =>
    if s.curWire < s.n then
      if env.readBit = some true then sacPop s else sacHalt s false
    else if s.remDepth = 0 then sacHalt s false
    else ⟨4, s.n, 0, 0, 0, 0, 1, s.curWire, s.remDepth, 0, 0, .stay⟩
  | 4, s, env =>
    if s.cnt = s.curWire - s.n then
      ⟨5, s.n, 0, s.pos, 0, 0, 1, s.curWire, s.remDepth, 0, 0, .stay⟩
    else if env.readBit = some true then { s with pos := s.pos + 2, op := .stay }
    else if env.readBit = some false then { s with pos := s.pos + 1, cnt := s.cnt + 1, op := .stay }
    else sacHalt s false
  | 5, s, env =>
    if env.readBit = some true then { s with pos := s.pos + 2, cnt := s.cnt + 1, op := .stay }
    else if env.readBit = some false then
      if s.cnt = 0 then
        ⟨6, s.n, s.pos + 1, s.base, 0, 0, 1, s.curWire, s.remDepth, s.pushWire, s.pushDepth, .stay⟩
      else if s.cnt = 1 then sacPop s
      else if s.cnt = 3 then
        ⟨6, s.n, s.pos + 1, s.base, 1, 0, 1, s.curWire, s.remDepth, s.pushWire, s.pushDepth, .stay⟩
      else if s.cnt = 5 then
        ⟨6, s.n, s.pos + 1, s.base, 2, 0, 1, s.curWire, s.remDepth, s.pushWire, s.pushDepth, .stay⟩
      else if !(s.cnt < 4) && s.cnt % 2 = 0 then
        ⟨9, s.n, s.pos + 1, s.base, (s.cnt - 2) / 2, 0, 1, s.curWire, s.remDepth, s.pushWire,
          s.pushDepth, .stay⟩
      else sacHalt s false
    else sacHalt s false
  | 6, s, env =>
    if env.readBit = some true then { s with phase := 7, pos := s.pos + 1, op := .stay }
    else if env.readBit = some false then
      if s.cnt = 0 then ⟨8, s.n, 0, 0, 0, 0, 1, s.acc, s.remDepth, 0, 0, .stay⟩
      else if s.cnt = 1 then sacEvalState s.n s.acc (s.remDepth - 1) .stay
      else if s.cnt = 2 then
        ⟨6, s.n, s.pos + 1, s.base, 3, 0, 1, s.acc, s.remDepth, s.pushWire, s.pushDepth, .stay⟩
      else if s.cnt = 3 then
        ⟨11, s.n, 0, 0, 0, 0, 1, s.curWire, s.remDepth - 1, s.acc, s.remDepth - 1, .push none⟩
      else sacHalt s false
    else sacHalt s false
  | 7, s, env =>
    if env.readBit = some true then
      ⟨6, s.n, s.pos + 1, s.base, s.cnt, s.acc + s.pow2, 2 * s.pow2, s.curWire, s.remDepth,
        s.pushWire, s.pushDepth, .stay⟩
    else if env.readBit = some false then
      ⟨6, s.n, s.pos + 1, s.base, s.cnt, s.acc, 2 * s.pow2, s.curWire, s.remDepth,
        s.pushWire, s.pushDepth, .stay⟩
    else sacHalt s false
  | 8, s, env =>
    if s.curWire < s.n then
      if env.readBit = some false then sacPop s else sacHalt s false
    else sacHalt s false
  | 9, s, env =>
    if s.cnt = 0 then sacHalt s false
    else if s.cnt = 1 || env.choice then
      ⟨6, s.n, s.pos, s.base, 1, 0, 1, s.curWire, s.remDepth, s.pushWire, s.pushDepth, .stay⟩
    else { s with phase := 10, op := .stay }
  | 10, s, env =>
    if env.readBit = some true then { s with pos := s.pos + 2, op := .stay }
    else if env.readBit = some false then
      ⟨9, s.n, s.pos + 1, s.base, s.cnt - 1, s.acc, s.pow2, s.curWire, s.remDepth, s.pushWire,
        s.pushDepth, .stay⟩
    else sacHalt s false
  | 11, s, _ =>
    if s.pushDepth = 0 then { s with phase := 12, op := .push none }
    else
      { s with
        pushDepth := s.pushDepth / 2
        op := if s.pushDepth % 2 = 1 then .push (some true) else .push (some false) }
  | 12, s, _ =>
    if s.pushWire = 0 then sacEvalState s.n s.curWire s.remDepth .stay
    else
      { s with
        pushWire := s.pushWire / 2
        op := if s.pushWire % 2 = 1 then .push (some true) else .push (some false) }
  | 13, s, env =>
    match env.topStack with
    | none => sacHalt s true
    | some none => { s with phase := 14, op := .pop }
    | some (some b) => { s with curWire := 2 * s.curWire + b.toNat, op := .pop }
  | 14, s, env =>
    match env.topStack with
    | some none => sacEvalState s.n s.curWire s.remDepth .pop
    | some (some b) => { s with remDepth := 2 * s.remDepth + b.toNat, op := .pop }
    | none => sacHalt s false
  | _, s, _ => sacHalt s false

/-- Bounded-dispatch transition function of `sacEvalMachine`. -/
@[expose] public def sacEvalNext (p : SacEvalState × StepEnv) : SacEvalState :=
  sacPhaseStep ((List.range 15).getD p.1.phase 15) p.1 p.2

/-- Initial evaluator state for input `x` with depth multiplier `c`. -/
@[expose] public def sacEvalStart (c : ℕ) (x : List Bool) : SacEvalState :=
  ⟨0, x.length, 0, 0, 0, 0, 1, 0, c * (Nat.size x.length + 1), 0, 0, .stay⟩

/-- Proof-tree `CountingStackMachine` evaluator for semi-unbounded NNF circuits. Only phase `9`
(OR-gate child selection) branches; all other phases are deterministic. -/
@[expose] public def sacEvalMachine : CountingStackMachine SacEvalState where
  init := sacEvalStart 0 []
  query := sacEvalQuery
  halted s := decide (15 ≤ s.phase)
  accept s := decide (s.phase = 16)
  branches s := decide (s.phase = 9)
  stackOp s := s.op
  next := sacEvalNext

/-! ### 3. Linear-space callback certificates -/

/-- `sacEvalMachine.query` is computable in linear space in `(eSacEval s).length`. -/
public theorem sacEvalQuery_inSpace :
    ComputableInSpaceWithOutput sacEvalMachine.query eSacEval encNat
      fun s => (eSacEval s).length := by
  refine dispatch (List.range 11) 11 sacPhaseQuery (fun k hk => ?_) (by space)
  have hle : k ≤ 11 := by
    simp only [List.mem_cons, List.mem_range] at hk
    omega
  change ComputableInSpaceWithOutput (fun s => sacPhaseQuery k s) _ _ _
  interval_cases k <;> simp only [sacPhaseQuery, sacGateBit] <;> space

private theorem sacPhaseStep_inSpace {k : ℕ} (hk : k ≤ 15) :
    ComputableInSpaceWithOutput (fun p : SacEvalState × StepEnv => sacPhaseStep k p.1 p.2)
      (encProd eSacEval encStepEnv) eSacEval
      fun p => (encProd eSacEval encStepEnv p).length := by
  have henv := snd eSacEval encStepEnv
  have _ : ComputableInSpaceWithOutput (fun p : SacEvalState × StepEnv => p.2.readBit)
      (encProd eSacEval encStepEnv) (encOption encBool)
      (fun p => (encProd eSacEval encStepEnv p).length) :=
    budget_finite (encC := encOption encBool) (fun e : StepEnv => e.readBit) henv
  have _ : ComputableInSpaceWithOutput (fun p : SacEvalState × StepEnv =>
      match p.2.topStack with | some (some _) => true | _ => false)
      (encProd eSacEval encStepEnv) encBool
      (fun p => (encProd eSacEval encStepEnv p).length) :=
    budget_finite (encC := encBool)
      (fun e : StepEnv => match e.topStack with | some (some _) => true | _ => false) henv
  have _ : ComputableInSpaceWithOutput (fun p : SacEvalState × StepEnv =>
      match p.2.topStack with | some (some b) => b.toNat | _ => 0)
      (encProd eSacEval encStepEnv) encNat
      (fun p => (encProd eSacEval encStepEnv p).length) :=
    budget_finite (encC := encNat)
      (fun e : StepEnv => match e.topStack with | some (some b) => b.toNat | _ => 0) henv
  have _ : ComputableInSpaceWithOutput (fun p : SacEvalState × StepEnv =>
      decide (p.2.topStack = some none))
      (encProd eSacEval encStepEnv) encBool
      (fun p => (encProd eSacEval encStepEnv p).length) :=
    budget_finite (encC := encBool) (fun e : StepEnv => decide (e.topStack = some none)) henv
  have _ : ComputableInSpaceWithOutput (fun p : SacEvalState × StepEnv =>
      p.2.topStack.isNone)
      (encProd eSacEval encStepEnv) encBool
      (fun p => (encProd eSacEval encStepEnv p).length) :=
    budget_finite (encC := encBool) (fun e : StepEnv => e.topStack.isNone) henv
  by_cases hk13 : k < 13
  · interval_cases k <;> simp only [sacPhaseStep, sacHalt, sacPop, sacEvalState] <;> space
  · by_cases hk15 : k < 15
    · interval_cases k
      · refine (show ComputableInSpaceWithOutput (fun p : SacEvalState × StepEnv =>
            if p.2.topStack.isNone then sacHalt p.1 true
            else if decide (p.2.topStack = some none) then { p.1 with phase := 14, op := .pop }
            else { p.1 with
              curWire := 2 * p.1.curWire +
                match p.2.topStack with | some (some b) => b.toNat | _ => 0
              op := .pop })
            (encProd eSacEval encStepEnv) eSacEval
            (fun p => (encProd eSacEval encStepEnv p).length) by
          simp only [sacHalt]
          space).of_enc_eq fun ⟨s, env⟩ => congrArg eSacEval <| by
            rcases env with ⟨rb, top, ch⟩
            rcases top with _ | _ | b <;> simp [sacPhaseStep]
      · refine (show ComputableInSpaceWithOutput (fun p : SacEvalState × StepEnv =>
            if decide (p.2.topStack = some none) then
              sacEvalState p.1.n p.1.curWire p.1.remDepth .pop
            else if (match p.2.topStack with | some (some _) => true | _ => false) then
              { p.1 with
                remDepth := 2 * p.1.remDepth +
                  match p.2.topStack with | some (some b) => b.toNat | _ => 0
                op := .pop }
            else sacHalt p.1 false)
            (encProd eSacEval encStepEnv) eSacEval
            (fun p => (encProd eSacEval encStepEnv p).length) by
          simp only [sacHalt, sacEvalState]
          space).of_enc_eq fun ⟨s, env⟩ => congrArg eSacEval <| by
            rcases env with ⟨rb, top, ch⟩
            rcases top with _ | _ | b <;> simp [sacPhaseStep]
    · obtain rfl : k = 15 := by omega
      simp only [sacPhaseStep, sacHalt]
      space

/-- `sacEvalMachine.next` is computable in linear space in the encoded `(state, StepEnv)` pair. -/
public theorem sacEvalNext_inSpace :
    ComputableInSpaceWithOutput sacEvalMachine.next (encProd eSacEval encStepEnv) eSacEval
      fun p => (encProd eSacEval encStepEnv p).length :=
  dispatch (List.range 15) 15 (fun k (p : SacEvalState × StepEnv) => sacPhaseStep k p.1 p.2)
    (fun _ hk => sacPhaseStep_inSpace (by
      simp only [List.mem_cons, List.mem_range] at hk
      omega))
    (by space)

/-- `sacEvalStart c` is computable in logarithmic space from `x : List Bool`. -/
public theorem sacEvalStart_inSpace (c : ℕ) :
    ComputableInSpaceWithOutput (sacEvalStart c) encBits eSacEval fun x => Nat.log2 x.length + 1 :=
      by
  have : ComputableInSpaceWithOutput (fun x : List Bool => x.length) encBits encNat
      fun x => Nat.log2 x.length + 1 := inputLength_inSpace encBits
  space [sacEvalStart]

/-! ### 4. Step equations, `ReachFrom`, `DetRun`, and `SacEvalSpec` -/

/-- Query simplification for live phases `s.phase < 11`. -/
public theorem sacEvalQuery_of_lt {s : SacEvalState} (hph : s.phase < 11) :
    sacEvalQuery s = sacPhaseQuery s.phase s := by
  have hget : (List.range 11).getD s.phase 11 = s.phase := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range hph]
    rfl
  simp only [sacEvalQuery, hget]

/-- Transition simplification for live phases `s.phase < 15`. -/
public theorem sacEval_stepState_of_lt {input : List Bool} {s : SacEvalState}
    {stk : List BitStackSym} {b : Bool} (hph : s.phase < 15) :
    sacEvalMachine.stepState input s stk b =
      sacPhaseStep s.phase s ⟨input[sacEvalQuery s]?, stk.head?, b⟩ := by
  have hget : (List.range 15).getD s.phase 15 = s.phase := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range hph]
    rfl
  simp only [CountingStackMachine.stepState, sacEvalMachine, sacEvalNext, hget]

/-- Deterministic `L`-step execution of `sacEvalMachine` with all intermediate states bounded
by `B`. -/
public inductive DetRun (y : List Bool) (B : ℕ) :
    ℕ → SacEvalState → List BitStackSym → SacEvalState → List BitStackSym → Prop
  | refl {s stk} (hbd : SacBounded B s) : DetRun y B 0 s stk s stk
  | step {L s s1 s2 stk stk1 stk2} (hbd : SacBounded B s)
      (hlive : sacEvalMachine.halted s = false) (hdet : sacEvalMachine.branches s = false)
      (hstep : sacEvalMachine.stepState y s stk false = s1)
      (hstk : applySafeStackOp s1.op stk = stk1)
      (hrest : DetRun y B L s1 stk1 s2 stk2) :
      DetRun y B (L + 1) s stk s2 stk2

/-- Single deterministic step constructor for `DetRun`. -/
public theorem DetRun.single {y : List Bool} {B : ℕ} {s s1 : SacEvalState}
    {stk stk1 : List BitStackSym}
    (hbd : SacBounded B s) (hbd1 : SacBounded B s1)
    (hlive : sacEvalMachine.halted s = false) (hdet : sacEvalMachine.branches s = false)
    (hstep : sacEvalMachine.stepState y s stk false = s1)
    (hstk : applySafeStackOp s1.op stk = stk1) :
    DetRun y B 1 s stk s1 stk1 :=
  .step hbd hlive hdet hstep hstk (.refl hbd1)

/-- Sequential composition of deterministic `DetRun` segments. -/
public theorem DetRun.trans {y : List Bool} {B L₁ L₂ : ℕ} {s0 s1 s2 : SacEvalState}
    {st0 st1 st2 : List BitStackSym}
    (h1 : DetRun y B L₁ s0 st0 s1 st1) (h2 : DetRun y B L₂ s1 st1 s2 st2) :
    DetRun y B (L₁ + L₂) s0 st0 s2 st2 := by
  induction h1 with
  | refl => simpa only [Nat.zero_add] using h2
  | step hbd hlive hdet hstep hstk _ ih =>
    rw [Nat.succ_add]
    exact .step hbd hlive hdet hstep hstk (ih h2)

/-- Build a `DetRun` of length `L` from an indexed trajectory
`f : ℕ → SacEvalState × List BitStackSym`. -/
public theorem DetRun.of_steps {y : List Bool} {B L : ℕ}
    {f : ℕ → SacEvalState × List BitStackSym} {s0 sEnd : SacEvalState}
    {st0 stEnd : List BitStackSym}
    (hf0 : f 0 = (s0, st0)) (hfL : f L = (sEnd, stEnd))
    (hbd : ∀ i ≤ L, SacBounded B (f i).1)
    (hlive : ∀ i < L, sacEvalMachine.halted (f i).1 = false)
    (hdet : ∀ i < L, sacEvalMachine.branches (f i).1 = false)
    (hstep : ∀ i < L,
      let s' := sacEvalMachine.stepState y (f i).1 (f i).2 false
      (s', applySafeStackOp s'.op (f i).2) = f (i + 1)) :
    DetRun y B L s0 st0 sEnd stEnd := by
  have hgo : ∀ k ≤ L, DetRun y B k (f (L - k)).1 (f (L - k)).2 sEnd stEnd := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, hfL]
      exact .refl (hfL ▸ hbd L le_rfl)
    | succ k ih =>
      intro hk
      have hlt : L - (k + 1) < L := by omega
      have hsucc : L - (k + 1) + 1 = L - k := by omega
      have hs := hstep (L - (k + 1)) hlt
      rw [hsucc] at hs
      have hfst : sacEvalMachine.stepState y (f (L - (k + 1))).1 (f (L - (k + 1))).2 false =
          (f (L - k)).1 := congrArg Prod.fst hs
      have hsnd : applySafeStackOp (f (L - k)).1.op (f (L - (k + 1))).2 = (f (L - k)).2 := by
        rw [← hfst]
        exact congrArg Prod.snd hs
      exact .step (hbd _ (by omega)) (hlive _ hlt) (hdet _ hlt) hfst hsnd (ih (by omega))
  have h := hgo L le_rfl
  rw [Nat.sub_self, hf0] at h
  exact h

/-- Combined halting, acceptance-positivity, and reachable-state-bound certificate for
`sacEvalMachine` from `(s, stk)`. -/
public structure SacEvalSpec (y : List Bool) (B T : ℕ)
    (s : SacEvalState) (stk : List BitStackSym) (P : Prop) : Prop where
  /-- Every branch from `(s, stk)` halts within `T` steps. -/
  haltsIn : sacEvalMachine.HaltsIn y T s stk
  /-- Positive accepting-branch count characterizes `P`. -/
  accept_pos_iff : 0 < sacEvalMachine.countAccept y T s stk ↔ P
  /-- Every configuration reachable from `(s, stk)` has registers bounded by `B`. -/
  bounded : ∀ s' stk', sacEvalMachine.ReachFrom y s stk s' stk' → SacBounded B s'

/-- Halted-state base case for `SacEvalSpec`. -/
public theorem SacEvalSpec.halt {y : List Bool} {B T : ℕ} {s : SacEvalState}
    {stk : List BitStackSym} {P : Prop}
    (hh : sacEvalMachine.halted s = true) (hbd : SacBounded B s)
    (hacc : sacEvalMachine.accept s = true ↔ P) :
    SacEvalSpec y B T s stk P where
  haltsIn := .halt hh
  accept_pos_iff := by
    unfold CountingStackMachine.countAccept
    cases T <;> cases ha : sacEvalMachine.accept s <;> simp [hh, ha, ← hacc]
  bounded := by
    intro s' stk' hr
    cases hr with
    | refl => exact hbd
    | det hlive => exact absurd (hh.symm.trans hlive) (by decide)
    | branch hlive => exact absurd (hh.symm.trans hlive) (by decide)

/-- Time-budget monotonicity for `SacEvalSpec`. -/
public theorem SacEvalSpec.mono {y : List Bool} {B T T' : ℕ} {s : SacEvalState}
    {stk : List BitStackSym} {P : Prop} (h : SacEvalSpec y B T s stk P) (hle : T ≤ T') :
    SacEvalSpec y B T' s stk P where
  haltsIn := CountingStackMachine.HaltsIn.mono _ _ h.haltsIn hle
  accept_pos_iff := by
    rw [CountingStackMachine.HaltsIn.countAccept_eq _ _ h.haltsIn hle]
    exact h.accept_pos_iff
  bounded := h.bounded

/-- Lift a `SacEvalSpec` backward across a deterministic `DetRun`. -/
public theorem SacEvalSpec.of_detRun {y : List Bool} {B L T : ℕ} {s0 s1 : SacEvalState}
    {st0 st1 : List BitStackSym} {P : Prop}
    (hrun : DetRun y B L s0 st0 s1 st1) (hspec : SacEvalSpec y B T s1 st1 P) :
    SacEvalSpec y B (L + T) s0 st0 P := by
  induction hrun with
  | refl => simpa only [Nat.zero_add] using hspec
  | @step L s s1 s2 stk stk1 stk2 hbd hlive hdet hstep hstk _ ih =>
    have ih' := ih hspec
    rw [Nat.succ_add]
    have hstk' : applySafeStackOp (sacEvalMachine.stackOp s1) stk = stk1 := hstk
    refine ⟨.det hlive hdet ?_, ?_, ?_⟩
    · simpa only [hstep, hstk'] using ih'.haltsIn
    · conv_lhs => unfold CountingStackMachine.countAccept
      simp only [hlive, Bool.false_eq_true, ↓reduceIte, hdet, hstep, hstk']
      exact ih'.accept_pos_iff
    · intro s' stk' hr
      cases hr with
      | refl => exact hbd
      | det _ _ hrest =>
        rw [hstep, hstk'] at hrest
        exact ih'.bounded _ _ hrest
      | branch _ hbr => exact absurd (hdet.symm.trans hbr) (by decide)

/-- Combine the two branches of a nondeterministic step (`branches s = true`) into a single
`SacEvalSpec` whose acceptance predicate is the disjunction `P0 ∨ P1`. -/
public theorem SacEvalSpec.branch {y : List Bool} {B T : ℕ} {s s0 s1 : SacEvalState}
    {stk st0 st1 : List BitStackSym} {P0 P1 : Prop}
    (hbd : SacBounded B s) (hlive : sacEvalMachine.halted s = false)
    (hbr : sacEvalMachine.branches s = true)
    (hstep0 : sacEvalMachine.stepState y s stk false = s0)
    (hstk0 : applySafeStackOp s0.op stk = st0)
    (h0 : SacEvalSpec y B T s0 st0 P0)
    (hstep1 : sacEvalMachine.stepState y s stk true = s1)
    (hstk1 : applySafeStackOp s1.op stk = st1)
    (h1 : SacEvalSpec y B T s1 st1 P1) :
    SacEvalSpec y B (T + 1) s stk (P0 ∨ P1) where
  haltsIn := .branch hlive hbr fun b => by
    cases b
    · have hstk0' : applySafeStackOp (sacEvalMachine.stackOp s0) stk = st0 := hstk0
      simpa only [hstep0, hstk0'] using h0.haltsIn
    · have hstk1' : applySafeStackOp (sacEvalMachine.stackOp s1) stk = st1 := hstk1
      simpa only [hstep1, hstk1'] using h1.haltsIn
  accept_pos_iff := by
    have hstk0' : applySafeStackOp (sacEvalMachine.stackOp s0) stk = st0 := hstk0
    have hstk1' : applySafeStackOp (sacEvalMachine.stackOp s1) stk = st1 := hstk1
    conv_lhs => unfold CountingStackMachine.countAccept
    simp only [hlive, Bool.false_eq_true, ↓reduceIte, hbr, hstep0, hstk0', hstep1, hstk1']
    rw [Nat.add_pos_iff_pos_or_pos, h0.accept_pos_iff, h1.accept_pos_iff]
  bounded := by
    intro s' stk' hr
    cases hr with
    | refl => exact hbd
    | det _ hdet => exact absurd (hbr.symm.trans hdet) (by decide)
    | branch _ _ b hrest =>
      cases b
      · have hstk0' : applySafeStackOp (sacEvalMachine.stackOp s0) stk = st0 := hstk0
        rw [hstep0, hstk0'] at hrest
        exact h0.bounded _ _ hrest
      · have hstk1' : applySafeStackOp (sacEvalMachine.stackOp s1) stk = st1 := hstk1
        rw [hstep1, hstk1'] at hrest
        exact h1.bounded _ _ hrest

/-- Phase-5 transition entering phase `6` (modes 0, 1, 2 for `.not`, `.and 1`, `.and 2`). -/
public theorem sacEval_step_phase5_read {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k d mode : ℕ} (hk : k < C.size)
    (stk : List BitStackSym) (b : Bool)
    (hmode : let g := C.code.1[k]'(C.length_code_fst ▸ hk)
      (g.1 = .not ∧ mode = 0) ∨ (g.1 = .and 1 ∧ mode = 1) ∨ (g.1 = .and 2 ∧ mode = 2)) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    sacEvalMachine.stepState (sacInput x C)
        ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0, .stay⟩
        stk b =
      ⟨6, x.length, wireOff g 0, gateOff C k, mode, 0, 1, x.length + k, d, 0, 0, .stay⟩ := by
  intro g
  have hof_y := sacInput_opFalse (x := x) hk
  rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
  dsimp only [g] at *
  simp only [sacPhaseQuery, hof_y]
  rcases hmode with ⟨hop, rfl⟩ | ⟨hop, rfl⟩ | ⟨hop, rfl⟩ <;>
    simp [sacPhaseStep, hop, Unbounded.Op.toNat, wireOff_zero]

/-- Phase-5 transition entering phase `9` for an `.or m` gate (`1 ≤ m`). -/
public theorem sacEval_step_phase5_or {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k m d : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .or m) (hm : 1 ≤ m)
    (stk : List BitStackSym) (b : Bool) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    sacEvalMachine.stepState (sacInput x C)
        ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0, .stay⟩
        stk b =
      ⟨9, x.length, wireOff g 0, gateOff C k, m - 0, 0, 1, x.length + k, d, 0, 0, .stay⟩ := by
  intro g
  have hof_y := sacInput_opFalse (x := x) hk
  have htoNat : g.1.toNat = 2 * m + 2 := by simp [g, hop, Unbounded.Op.toNat]
  rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
  have hcond : (!(2 * m + 2 < 4) && (2 * m + 2) % 2 = 0) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  dsimp only [g] at htoNat ⊢
  simp only [sacPhaseQuery, hof_y]
  simp only [sacPhaseStep, Option.some.injEq, Bool.false_eq_true, ↓reduceIte, htoNat,
    show 2 * m + 2 ≠ 0 by omega, show 2 * m + 2 ≠ 1 by omega, show 2 * m + 2 ≠ 3 by omega,
    show 2 * m + 2 ≠ 5 by omega, hcond, show (2 * m + 2 - 2) / 2 = m - 0 by omega, wireOff_zero]

/-- Phase-6 terminating step at the end of reading child wire `r` in mode `mode`. -/
public theorem sacEval_step_phase6 {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k r mode cw rd : ℕ} (hk : k < C.size)
    (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (stk : List BitStackSym) (b : Bool) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    let w := g.2[r]'hr
    let s6 : SacEvalState :=
      ⟨6, x.length, wireOff g r + 2 * (encNat w).length, gateOff C k, mode, w,
        2 ^ (encNat w).length, cw, rd, 0, 0, .stay⟩
    sacEvalMachine.stepState (sacInput x C) s6 stk b =
      sacPhaseStep 6 s6 ⟨some false, stk.head?, b⟩ := by
  intro g w s6
  rw [sacEval_stepState_of_lt (by simp [s6]), sacEvalQuery_of_lt (by simp [s6])]
  simp only [s6, sacPhaseQuery, g, w, sacInput_wireEnd (x := x) hk hr]

end Cslib.Circuits.Boolean.VenkateswaranSAC1
