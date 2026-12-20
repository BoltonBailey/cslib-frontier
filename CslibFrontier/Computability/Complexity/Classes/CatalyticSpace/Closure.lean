/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Logspace-reduction closure of `CL`

This module proves that deterministic catalytic logarithmic space (`Cslib.Complexity.CL`) is closed
under logspace many-one reductions (`Cslib.Complexity.LogSpaceReducible.mem_CL`) via a two-phase
on-the-fly simulation on `CatalyticStepMachine`:

1. **Phase 0**: simulates the logspace transducer `f` via `Universal.stepWith` while measuring the
   output length `|encB (f a)|` without storing it, then sets `cY := pB.eval |encB (f a)|`.
2. **Phase 1**: simulates the clean tapes of the catalytic decider `tmB` via `Universal.stepWith` on
   the stripped machine `stripCatTM tmB`, recomputing each symbol of `encB (f a)` on demand via
   `Universal.emitScan` while gating physical catalytic reads and flips strictly inside `[0, cY)`.

## Main results

* `Cslib.Complexity.LogSpaceReducible.mem_CL`: logspace-reduction closure of `CL`.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Complexity

open Cslib.Complexity.CatalyticStep

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal

/-! ### Stripped universal interface for the clean tapes of a catalytic machine -/

private def optBoolCode : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

private def codeOptBool : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

private def signToStepDir : SignType → StepDir
  | -1 => .left
  | 0 => .stay
  | 1 => .right

private theorem signToStepDir_toInt (d : SignType) : (signToStepDir d).toInt = (d : ℤ) := by
  rcases d with _ | _ | _ <;> rfl

private def stepDirCode : StepDir → Fin 3
  | .left => 0
  | .stay => 1
  | .right => 2

private def codeToStepDir : ℕ → StepDir
  | 0 => .left
  | 1 => .stay
  | _ => .right

private def boolToSym54 : Option Bool → Option (Fin 54)
  | none => none
  | some false => some ⟨0, by decide⟩
  | some true => some ⟨1, by decide⟩

private def sym54ToBool : Option (Fin 54) → Option Bool
  | some ⟨0, _⟩ => some false
  | some ⟨1, _⟩ => some true
  | _ => none

private def encodeIn9 (inB catB : Option Bool) : Fin 54 :=
  ⟨(optBoolCode inB).val * 3 + (optBoolCode catB).val, by
    have := (optBoolCode inB).isLt
    have := (optBoolCode catB).isLt
    omega⟩

private def encodeAction54 (out : Option Bool) (flip : Bool) (cdir idir : StepDir) : Fin 54 :=
  ⟨(((optBoolCode out).val * 2 + flip.toNat) * 3 + (stepDirCode cdir).val) * 3 +
      (stepDirCode idir).val, by
    have := (optBoolCode out).isLt
    have := (stepDirCode cdir).isLt
    have := (stepDirCode idir).isLt
    cases flip <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩

/-- Strip the catalytic work tape `Fin.last kB` out of a `(kB + 1)`-tape machine `tmB`, leaving a
`kB`-tape machine over `Fin 54` whose input symbol packs `(inB, catB)` and whose output symbol packs
`(out, flip, catDir, inDir)`. -/
private noncomputable def stripCatTM {kB : ℕ} {StateB : Type}
    (tmB : MultiTapeTM (kB + 1) Bool StateB) :
    MultiTapeTM kB (Fin 54) StateB :=
  MultiTapeTM.ofTr tmB.q₀ fun q inp work =>
    let inB := match inp with
      | some c => codeOptBool (c.val / 3)
      | none => none
    let catB := match inp with
      | some c => codeOptBool (c.val % 3)
      | none => none
    let act := tmB.tr q inB (Fin.lastCases catB (fun j => sym54ToBool (work j)))
    let newCat := (act.workTapes (Fin.last kB)).1.getD catB
    let flip := match catB, newCat with
      | some b, some b' => b != b'
      | _, _ => false
    let cdir := signToStepDir (act.workTapes (Fin.last kB)).2
    let idir := signToStepDir act.inputTape
    { inputTape := 0
      workTapes := fun j =>
        let p := act.workTapes j.castSucc
        (p.1.map boolToSym54, p.2)
      output := some (encodeAction54 act.output flip cdir idir)
      state := act.state }

/-! ### Two-phase catalytic step machine state and encoding -/

/-- State of the two-phase on-the-fly simulator `reduceStepMachine dF dB pB`. -/
private structure ReduceSimState : Type where
  /-- `false` while computing `yLen = |f(a)|`; `true` while simulating `tmB` on `f(a)`. -/
  phase : Bool
  /-- Output length `|f(a)|`. -/
  yLen : ℕ
  /-- Virtual input head position `1..yLen + 1` of `tmB`. -/
  yPos : ℕ
  /-- Catalytic tape length `pB.eval yLen` used by `tmB`. -/
  cY : ℕ
  /-- Physical catalytic head position shifted by `+ 1` (`0..cY + 1`). -/
  catPosP1 : ℕ
  /-- Simulated clean-tape configuration of `stripCatTM tmB`. -/
  cfgB : SCfg
  /-- Simulated configuration of `tmF` (during length scan or symbol recomputation). -/
  cfgF : SCfg
  /-- Tracked position `0..|enc a| + 1` of the physical read-only input head. -/
  inOff : ℕ
  /-- Current unary accumulator during `emitScan` (`0` or `1`). -/
  cur : ℕ
  /-- Countdown counter during `emitScan` (starts at `yPos`). -/
  count : ℕ
  /-- Accepted/rejected output bit recorded from `tmB`. -/
  outBit : Option Bool

private enc_structure eReduceState : ReduceSimState where
  phase : encBool, yLen : encNat, yPos : encNat, cY : encNat, catPosP1 : encNat,
  cfgB : eCfg, cfgF : eCfg, inOff : encNat, cur : encNat, count : encNat,
  outBit : (encOption encBool)

/-! ### Transition function and `ComputableInSpaceWithOutput` certificates -/

private def unaryOptMap (o : Option Bool) : Option ℕ := o.map eBit

private def encodeIn9FinSym (p : Option Bool × Option Bool × Bool) : Option ℕ :=
  some (encodeIn9 p.1 (if p.2.2 then p.2.1 else none)).val

private def moveInPos (yLen yPos : ℕ) (idir : StepDir) : ℕ :=
  match idir with
  | .left => yPos - 1
  | .stay => yPos
  | .right => min (yPos + 1) (yLen + 1)

private def moveCatPos (catPosP1 : ℕ) (cdir : StepDir) : ℕ :=
  match cdir with
  | .left => catPosP1 - 1
  | .stay => catPosP1
  | .right => catPosP1 + 1

/-- Phase 0 macro-step: walk physical input head to `cfgF.inputPos`, step `dF`, and count output
symbols in `yLen`; once `cfgF` halts, transition to `phase = true` with `cY = pB.eval yLen`. -/
private def stepPhase0 (dF : Desc) (pB : Polynomial ℕ) (x : StepInput ReduceSimState) :
    StepAction ReduceSimState :=
  let st := x.state
  if st.cfgF.state.isNone then
    .cont { st with
      phase := true
      yPos := 1
      cY := pB.eval st.yLen
      cfgF := init dF
      cur := 0
      count := 1 } .stay false .stay
  else if st.inOff < st.cfgF.inputPos then
    .cont { st with inOff := st.inOff + 1 } .right false .stay
  else if st.cfgF.inputPos < st.inOff then
    .cont { st with inOff := st.inOff - 1 } .left false .stay
  else
    let res := stepWith dF st.cfgF (unaryOptMap x.inSym)
    let yLen' := if res.2.isSome then st.yLen + 1 else st.yLen
    .cont { st with yLen := yLen', cfgF := res.1 } .stay false .stay

/-- Phase 1 recomputation macro-step: walk physical input head to `cfgF.inputPos`, step `dF`, and
advance the `emitScan` countdown `(count, cur)`. -/
private def stepRecomputeF (dF : Desc) (x : StepInput ReduceSimState) :
    StepAction ReduceSimState :=
  let st := x.state
  if st.inOff < st.cfgF.inputPos then
    .cont { st with inOff := st.inOff + 1 } .right false .stay
  else if st.cfgF.inputPos < st.inOff then
    .cont { st with inOff := st.inOff - 1 } .left false .stay
  else
    let res := stepWith dF st.cfgF (unaryOptMap x.inSym)
    let count' := if res.2.isSome then st.count - 1 else st.count
    let cur' := if res.2.isSome && decide (st.count = 1) then st.cur + res.2.getD 0 else st.cur
    .cont { st with cfgF := res.1, cur := cur', count := count' } .stay false .stay

/-- Phase 1 `tmB` macro-step (once `cfgF` has halted): decode virtual input bit from `(yPos, count,
cur)`, gate physical catalytic read/flip inside `[1, cY]`, step `dB`, and reset `cfgF` for the next
input lookup (or halt on the subsequent macro-step). -/
private def stepSimB (dF dB : Desc) (x : StepInput ReduceSimState) : StepAction ReduceSimState :=
  let st := x.state
  let inSymB : Option Bool :=
    if st.yPos = 0 || decide (st.count ≠ 0) then none else some (decide (st.cur ≠ 0))
  let inBounds : Bool := decide (1 ≤ st.catPosP1) && decide (st.catPosP1 ≤ st.cY)
  let resB := stepWith dB st.cfgB (encodeIn9FinSym (inSymB, x.catSym, inBounds))
  let code := resB.2.getD 0
  let idir := codeToStepDir (code % 3)
  let cdir := codeToStepDir ((code / 3) % 3)
  let rawFlip := decide ((code / 9) % 2 = 1)
  let realFlip := rawFlip && inBounds
  let outB := codeOptBool (code / 18)
  let yPos' := moveInPos st.yLen st.yPos idir
  let catPosP1' := moveCatPos st.catPosP1 cdir
  let outBit' := if outB.isSome then outB else st.outBit
  .cont { st with
    yPos := yPos'
    catPosP1 := catPosP1'
    cfgB := resB.1
    cfgF := init dF
    cur := 0
    count := yPos'
    outBit := outBit' } .stay realFlip cdir

private def reduceStep (dF dB : Desc) (pB : Polynomial ℕ) (x : StepInput ReduceSimState) :
    StepAction ReduceSimState :=
  let st := x.state
  if st.phase then
    if st.cfgB.state.isNone then
      .halt (st.outBit.getD false)
    else if st.cfgF.state.isSome then
      stepRecomputeF dF x
    else
      stepSimB dF dB x
  else
    stepPhase0 dF pB x

private def reduceStepMachine (dF dB : Desc) (pB : Polynomial ℕ) :
    CatalyticStepMachine ReduceSimState where
  init := ⟨false, 0, 1, 0, 1, init dB, init dF, 1, 0, 0, none⟩
  step := reduceStep dF dB pB

@[local fun_prop]
private theorem unaryToNat_inSpace :
    ComputableInSpaceWithOutput (fun n : ℕ => n) encUnary encNat fun n => (encUnary n).length :=
  (ComputableInSpaceWithOutput.of_inO ComputableInOWithOutput.unaryToNat).mono_le fun n => by
    simp [encUnary_apply]

@[local fun_prop]
private theorem budget_stepWith {d : Desc}
    {cfg : StepInput ReduceSimState → SCfg} {sym : StepInput ReduceSimState → Option ℕ}
    (hcfg : ComputableInSpaceWithOutput cfg (encStepInput eReduceState) eCfg
      fun x => (encStepInput eReduceState x).length)
    (hsym : ComputableInSpaceWithOutput sym (encStepInput eReduceState) eSym
      fun x => (encStepInput eReduceState x).length) :
    ComputableInSpaceWithOutput (fun x => stepWith d (cfg x) (sym x))
      (encStepInput eReduceState) (encProd eCfg eSym)
      fun x => (encStepInput eReduceState x).length :=
  ComputableInSpaceWithOutput.budget_comp_linear (encB := eWCtx)
    (f := fun x => ((d, cfg x), sym x)) (g := fun c : WCtx => stepWith c.desc c.cfg c.sym)
    (ComputableInSpaceWithOutput.of_inO stepWith_inO)
    (by space [eWCtx] : ComputableInSpaceWithOutput (fun x => ((d, cfg x), sym x))
      (encStepInput eReduceState) eWCtx fun x => (encStepInput eReduceState x).length)

@[local fun_prop]
private theorem scfg_state_inSpace {f : StepInput ReduceSimState → SCfg}
    (hf : ComputableInSpaceWithOutput f (encStepInput eReduceState) eCfg
      fun x => (encStepInput eReduceState x).length) :
    ComputableInSpaceWithOutput (fun x => (f x).state) (encStepInput eReduceState) eSym
      fun x => (encStepInput eReduceState x).length :=
  ComputableInSpaceWithOutput.budget_comp_linear (encB := eCfg) (f := f) (g := SCfg.state)
    (ComputableInSpaceWithOutput.of_inO state_inO) hf

@[local fun_prop]
private theorem scfg_inputPos_inSpace {f : StepInput ReduceSimState → SCfg}
    (hf : ComputableInSpaceWithOutput f (encStepInput eReduceState) eCfg
      fun x => (encStepInput eReduceState x).length) :
    ComputableInSpaceWithOutput (fun x => (f x).inputPos) (encStepInput eReduceState) encNat
      fun x => (encStepInput eReduceState x).length := by
  have h1 : ComputableInSpaceWithOutput
      (fun x => ((f x).state, (f x).inputPos, (f x).workTapes))
      (encStepInput eReduceState) (encProd eSym (encProd encNat (encList eTape)))
      fun x => (encStepInput eReduceState x).length :=
    hf.of_enc_eq fun x => by simp [eCfg_apply]
  exact ComputableInSpaceWithOutput.fst' (ComputableInSpaceWithOutput.snd' h1)

attribute [local fun_prop] budget_polyEval computableInSpace_stepAction_cont_const

private theorem stepPhase0_inSpace (dF : Desc) (pB : Polynomial ℕ) :
    ComputableInSpaceWithOutput (stepPhase0 dF pB) (encStepInput eReduceState)
      (encStepAction eReduceState) fun x => (encStepInput eReduceState x).length := by
  have hst := computableInSpace_stepInput_state eReduceState
  have hin := computableInSpace_stepInput_inSym eReduceState
  space [stepPhase0]

private theorem stepRecomputeF_inSpace (dF : Desc) :
    ComputableInSpaceWithOutput (stepRecomputeF dF) (encStepInput eReduceState)
      (encStepAction eReduceState) fun x => (encStepInput eReduceState x).length := by
  have hst := computableInSpace_stepInput_state eReduceState
  have hin := computableInSpace_stepInput_inSym eReduceState
  have hEmitNat : ComputableInSpaceWithOutput
      (fun x : StepInput ReduceSimState =>
        (stepWith dF x.state.cfgF (unaryOptMap x.inSym)).2.getD 0)
      (encStepInput eReduceState) encNat fun x => (encStepInput eReduceState x).length :=
    ComputableInSpaceWithOutput.budget_comp_linear unaryToNat_inSpace (by space)
  space [stepRecomputeF]

private theorem stepSimB_inSpace (dF dB : Desc) :
    ComputableInSpaceWithOutput (stepSimB dF dB) (encStepInput eReduceState)
      (encStepAction eReduceState) fun x => (encStepInput eReduceState x).length := by
  let E := encStepInput eReduceState
  let B (x : StepInput ReduceSimState) := (E x).length
  let inSymBFn (x : StepInput ReduceSimState) : Option Bool :=
    if x.state.yPos = 0 || decide (x.state.count ≠ 0) then none else some (decide (x.state.cur ≠ 0))
  let inBoundsFn (x : StepInput ReduceSimState) : Bool :=
    decide (1 ≤ x.state.catPosP1) && decide (x.state.catPosP1 ≤ x.state.cY)
  let resBFn (x : StepInput ReduceSimState) : SCfg × Option ℕ :=
    stepWith dB x.state.cfgB (encodeIn9FinSym (inSymBFn x, x.catSym, inBoundsFn x))
  let codeFn (x : StepInput ReduceSimState) : ℕ := (resBFn x).2.getD 0
  have hst := computableInSpace_stepInput_state eReduceState
  have hcat := computableInSpace_stepInput_catSym eReduceState
  have hinSymB : ComputableInSpaceWithOutput inSymBFn E (encOption encBool) B := by space [inSymBFn]
  have hinBounds : ComputableInSpaceWithOutput inBoundsFn E encBool B := by space [inBoundsFn]
  have hIn9 : ComputableInSpaceWithOutput
      (fun x => encodeIn9FinSym (inSymBFn x, x.catSym, inBoundsFn x)) E eSym B :=
    ComputableInSpaceWithOutput.budget_finite (encC := eSym) encodeIn9FinSym (by space)
  have hresB : ComputableInSpaceWithOutput resBFn E (encProd eCfg eSym) B :=
    budget_stepWith (d := dB) (by space) hIn9
  have hcode : ComputableInSpaceWithOutput codeFn E encNat B :=
    ComputableInSpaceWithOutput.budget_comp_linear unaryToNat_inSpace
      (ComputableInSpaceWithOutput.budget_optionGetD 0 (ComputableInSpaceWithOutput.snd' hresB))
  have hcase3 {β : Type} {enc : β ↪ List Bool} (idx : StepInput ReduceSimState → ℕ)
      (v0 v1 v2 : StepInput ReduceSimState → β) {f : StepInput ReduceSimState → β}
      (hf : ∀ x, f x = match idx x with | 0 => v0 x | 1 => v1 x | _ => v2 x)
      (hi : ComputableInSpaceWithOutput idx E encNat B)
      (h0 : ComputableInSpaceWithOutput v0 E enc B)
      (h1 : ComputableInSpaceWithOutput v1 E enc B)
      (h2 : ComputableInSpaceWithOutput v2 E enc B) : ComputableInSpaceWithOutput f E enc B :=
    (by space : ComputableInSpaceWithOutput
      (fun x => if idx x = 0 then v0 x else if idx x = 1 then v1 x else v2 x) E enc B).of_enc_eq
      fun x => congrArg enc (by
        rw [hf x]
        rcases idx x with _ | _ | _ <;> rfl)
  have houtB : ComputableInSpaceWithOutput
      (fun x => codeOptBool (codeFn x / 18)) E (encOption encBool) B :=
    hcase3 (fun x => codeFn x / 18) (fun _ => none) (fun _ => some false) (fun _ => some true)
      (fun x => by rcases codeFn x / 18 with _ | _ | _ <;> rfl)
      (by space) (by space) (by space) (by space)
  have hyPos' : ComputableInSpaceWithOutput
      (fun x => moveInPos x.state.yLen x.state.yPos (codeToStepDir (codeFn x % 3))) E encNat B :=
    hcase3 (fun x => codeFn x % 3) (fun x => x.state.yPos - 1) (fun x => x.state.yPos)
      (fun x => min (x.state.yPos + 1) (x.state.yLen + 1))
      (fun x => by rcases codeFn x % 3 with _ | _ | _ <;> rfl)
      (by space) (by space) (by space) (by space)
  have hcatP1' : ComputableInSpaceWithOutput
      (fun x => moveCatPos x.state.catPosP1 (codeToStepDir ((codeFn x / 3) % 3))) E encNat B :=
    hcase3 (fun x => (codeFn x / 3) % 3) (fun x => x.state.catPosP1 - 1)
      (fun x => x.state.catPosP1) (fun x => x.state.catPosP1 + 1)
      (fun x => by rcases (codeFn x / 3) % 3 with _ | _ | _ <;> rfl)
      (by space) (by space) (by space) (by space)
  have hcdBit0 : ComputableInSpaceWithOutput (fun x => (codeToStepDir ((codeFn x / 3) % 3)).bit0)
      E encBool B :=
    (by space : ComputableInSpaceWithOutput (fun x => decide (2 ≤ (codeFn x / 3) % 3))
      E encBool B).of_enc_eq fun x =>
        congrArg encBool (by rcases (codeFn x / 3) % 3 with _ | _ | _ <;> rfl)
  have hcdBit1 : ComputableInSpaceWithOutput (fun x => (codeToStepDir ((codeFn x / 3) % 3)).bit1)
      E encBool B :=
    (by space : ComputableInSpaceWithOutput (fun x => decide ((codeFn x / 3) % 3 = 0))
      E encBool B).of_enc_eq fun x =>
        congrArg encBool (by rcases (codeFn x / 3) % 3 with _ | _ | _ <;> rfl)
  exact (computableInSpace_stepAction_cont eReduceState (by space) (idir := fun _ => .stay)
    (by space) (by space)
    (by space : ComputableInSpaceWithOutput
      (fun x => decide ((codeFn x / 9) % 2 = 1) && inBoundsFn x) E encBool B)
    hcdBit0 hcdBit1).of_enc_eq fun _ => rfl

private theorem reduceStep_inSpace (dF dB : Desc) (pB : Polynomial ℕ) :
    ComputableInSpaceWithOutput (reduceStep dF dB pB) (encStepInput eReduceState)
      (encStepAction eReduceState) fun x => (encStepInput eReduceState x).length := by
  have hst := computableInSpace_stepInput_state eReduceState
  have := computableInSpace_stepAction_halt eReduceState
    (by space :
      ComputableInSpaceWithOutput (fun x : StepInput ReduceSimState => x.state.outBit.getD false)
      (encStepInput eReduceState) encBool _)
  have := stepRecomputeF_inSpace dF
  have := stepSimB_inSpace dF dB
  have := stepPhase0_inSpace dF pB
  space [reduceStep]

/-! ### Simulation correctness and space bounds -/

/-- Moving from `inOff` to `cfgF.inputPos` while keeping the rest of `st` fixed. -/
private theorem macroStep_walk_inPos (dF dB : Desc) (pB : Polynomial ℕ) (w : List Bool)
    (st : ReduceSimState) (catTape : ℤ → Option Bool) (catPos : ℤ)
    (hph : (st.phase = false ∧ st.cfgF.state.isSome = true) ∨
      (st.phase = true ∧ st.cfgB.state.isSome = true ∧ st.cfgF.state.isSome = true))
    (htgt : st.cfgF.inputPos ≤ w.length + 1) :
    ∀ (dist inOff : ℕ) (hin : inOff ≤ w.length + 1),
      (if inOff ≤ st.cfgF.inputPos then st.cfgF.inputPos - inOff else inOff - st.cfgF.inputPos) =
        dist →
      let c0 : CatalyticStepCfg ReduceSimState w :=
        ⟨some { st with inOff := inOff }, none, ⟨inOff, by omega⟩, catTape, catPos⟩
      let cEnd : CatalyticStepCfg ReduceSimState w :=
        ⟨some { st with inOff := st.cfgF.inputPos }, none, ⟨st.cfgF.inputPos, by omega⟩,
          catTape, catPos⟩
      ((reduceStepMachine dF dB pB).macroStep w)^[dist] c0 = cEnd ∧
      ∀ k ≤ dist, ∃ (io : ℕ) (hio : io ≤ w.length + 1),
        ((reduceStepMachine dF dB pB).macroStep w)^[k] c0 =
          ⟨some { st with inOff := io }, none, ⟨io, by omega⟩, catTape, catPos⟩ := by
  have hmv {inOff io' : ℕ} (hin : inOff ≤ w.length + 1) (hio' : io' ≤ w.length + 1) (d : SignType)
      (hd : (d = 1 ∧ inOff < w.length + 1 ∧ io' = inOff + 1) ∨
        (d = -1 ∧ 0 < inOff ∧ io' = inOff - 1)) :
      moveInputPos (⟨inOff, by omega⟩ : Fin (w.length + 2)) d = ⟨io', by omega⟩ :=
    Fin.ext (by
      rw [val_moveInputPos_eq_moveInputPosNat]
      rcases hd with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
        simp only [moveInputPosNat, SignType.coe_neg, SignType.coe_one] <;> omega)
  refine iterate_walk_to_goal ((reduceStepMachine dF dB pB).macroStep w) htgt
    (fun io hio => ⟨some { st with inOff := io }, none, ⟨io, by omega⟩, catTape, catPos⟩)
    (fun inOff hin hlt => ?_) (fun inOff hin hgt => ?_)
  · rcases hph with ⟨hp0, hf1⟩ | ⟨hp1, hb1, hf1⟩
    · simp [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepPhase0, hp0,
        Option.isNone_eq_false_iff.mpr hf1, hlt, StepDir.toSign, StepDir.toInt,
        hmv hin (by omega) 1 (Or.inl ⟨rfl, by omega, rfl⟩)]
    · simp [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepRecomputeF, hp1,
        Option.isNone_eq_false_iff.mpr hb1, hf1, hlt, StepDir.toSign, StepDir.toInt,
        hmv hin (by omega) 1 (Or.inl ⟨rfl, by omega, rfl⟩)]
  · rcases hph with ⟨hp0, hf1⟩ | ⟨hp1, hb1, hf1⟩
    · simp [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepPhase0, hp0,
        Option.isNone_eq_false_iff.mpr hf1, Nat.not_lt.mpr (Nat.le_of_lt hgt), hgt,
        StepDir.toSign, StepDir.toInt, hmv hin (by omega) (-1) (Or.inr ⟨rfl, by omega, rfl⟩)]
    · simp [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepRecomputeF, hp1,
        Option.isNone_eq_false_iff.mpr hb1, hf1, Nat.not_lt.mpr (Nat.le_of_lt hgt), hgt,
        StepDir.toSign, StepDir.toInt, hmv hin (by omega) (-1) (Or.inr ⟨rfl, by omega, rfl⟩)]

private theorem inputSymAt_map_eBit {w : List Bool} {p : Fin (w.length + 2)} :
    unaryOptMap (inputSymAt w p) = inputSymbol (w.map eBit) p.val := by
  simp only [unaryOptMap, inputSymAt, inputSymbol]
  by_cases hp0 : p.val = 0
  · simp [hp0]
  · by_cases hpw : p.val ≤ w.length
    · simp [hp0, hpw, show 1 ≤ p.val ∧ p.val ≤ w.length by omega, List.head?_drop,
        List.getElem?_eq_getElem (show p.val - 1 < w.length by omega)]
    · have hdrop : (w.map eBit).drop (p.val - 1) = [] :=
        List.drop_of_length_le ((List.length_map ..).trans_le (by omega))
      simp [hp0, hpw, hdrop]

private theorem inputSymbol_emitCount {dF : Desc} {xF y : List ℕ} {uf p : ℕ}
    (hy : ((List.range uf).map fun j => (step dF xF (run dF xF j)).2.toList).flatten = y) :
    (if p = 0 ∨ (emitCount dF xF p uf).1 ≠ 0 then none else some (emitCount dF xF p uf).2) =
      inputSymbol y p := by
  rw [inputSymbol_scan, emitCount, foldl_emitScan, List.map_map]
  simp only [Function.comp_def, hy]
  rfl

private theorem catalyticTape_take (τ : List Bool) {c : ℕ} (_hc : c ≤ τ.length) (z : ℤ) :
    catalyticTape (τ.take c) z = if 0 ≤ z ∧ z < c then catalyticTape τ z else none := by
  simp only [catalyticTape]
  split_ifs with h1 h2 h3
  · exact List.getElem?_take_of_lt (by omega)
  · exact List.getElem?_eq_none (by simp only [List.length_take]; omega)
  · omega
  · rfl

/-- Invariant matching the simulated clean configuration `cfgB` with
`tmB.step^[t] (catalyticInit ...)` while keeping `Inv (descLen dB) 1 t cfgB` and
`Tape.Covered (Icc (-sB) sB)` so `eCfg` stays in `O(sB)`. -/
private structure MatchCfgB {kB : ℕ} {StateB : Type} [Fintype StateB]
    (eSB : StateB ↪ ℕ) (tmB : MultiTapeTM (kB + 1) Bool StateB)
    (sB : ℕ) (wB : List Bool) (τB : List Bool) (t : ℕ) (cfgB : SCfg) : Prop where
  inv : Inv (descLen (desc eSB Fin.valEmbedding (stripCatTM tmB))) 1 t cfgB
  wtLen : cfgB.workTapes.length = kB
  inPos : cfgB.inputPos = 1
  state : cfgB.state = (tmB.step^[t] (catalyticInit tmB wB τB)).state.map eSB
  head : ∀ j : Fin kB,
    (cfgB.workTapes.getD j.val .blank).head =
      (tmB.step^[t] (catalyticInit tmB wB τB)).workTapePos j.castSucc
  covered : ∀ j : Fin kB,
    (cfgB.workTapes.getD j.val .blank).Covered (Finset.Icc (-sB : ℤ) sB)
  cell : ∀ (j : Fin kB) (z : ℤ),
    (cfgB.workTapes.getD j.val .blank).cellAt z =
      ((tmB.step^[t] (catalyticInit tmB wB τB)).workTapes j.castSucc z).map
        fun b => if b then 1 else 0

private theorem matchCfgB_zero {kB : ℕ} {StateB : Type} [Fintype StateB]
    (eSB : StateB ↪ ℕ) (tmB : MultiTapeTM (kB + 1) Bool StateB)
    (sB : ℕ) (wB τB : List Bool) :
    MatchCfgB eSB tmB sB wB τB 0 (init (desc eSB Fin.valEmbedding (stripCatTM tmB))) where
  inv := inv_init _ [0]
  wtLen := by simp [init, desc]
  inPos := by simp [init]
  state := by simp [init, desc, stripCatTM, catalyticInit]
  head j := by simp [init, desc, Tape.blank, catalyticInit]
  covered j := ⟨fun k hk => by simp [init, desc, Tape.blank] at hk,
    fun k hk => by simp [init, desc, Tape.blank] at hk⟩
  cell j z := by
    simp [init, desc, Tape.blank, Tape.cellAt, catalyticInit, Fin.castSucc_ne_last]

/-- Lookup in the description table of `stripCatTM tmB` hits the exact renamed transition entry. -/
private theorem stripCatTM_desc_find {kB : ℕ} {StateB : Type} [Fintype StateB]
    (eSB : StateB ↪ ℕ) (tmB : MultiTapeTM (kB + 1) Bool StateB)
    (qB : StateB) (inpCode : Fin 54) (wFun : Fin kB → Option (Fin 54)) :
    let dB := desc eSB Fin.valEmbedding (stripCatTM tmB)
    let k0 := key (eSB qB) (some inpCode.val) (Option.map Fin.valEmbedding ∘ wFun)
    let a0 := Act.ofAction (((stripCatTM tmB).tr qB (some inpCode) wFun).map eSB Fin.valEmbedding)
    dB.table.find? (fun e => decide (e.1 = k0)) = some (k0, a0) := by
  intro dB k0 a0
  have hmem : (k0, a0) ∈ dB.table :=
    List.mem_map.mpr ⟨(qB, some inpCode, wFun), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  cases h : dB.table.find? (fun e => decide (e.1 = k0)) with
  | none => exact absurd (List.find?_eq_none.mp h _ hmem) (by simp)
  | some p =>
    obtain ⟨⟨q', i', w'⟩, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have hk : key (eSB q') (i'.map Fin.valEmbedding) (Option.map Fin.valEmbedding ∘ w') = k0 := by
      simpa using List.find?_some h
    cases key_injective eSB Fin.valEmbedding
      (a₁ := (q', i', w')) (a₂ := (qB, some inpCode, wFun)) hk
    rfl

private theorem stripCatTM_tr_eq {kB : ℕ} {StateB : Type} {wB : List Bool}
    (tmB : MultiTapeTM (kB + 1) Bool StateB) (cB : Cfg (kB + 1) Bool StateB wB)
    (qB : StateB) :
    let inpCode :=
      encodeIn9 cB.inputSymbol (cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)))
    let wFun : Fin kB → Option (Fin 54) := fun j =>
      boolToSym54 (cB.workTapes j.castSucc (cB.workTapePos j.castSucc))
    let act := tmB.tr qB cB.inputSymbol cB.workTapeSymbols
    let rawFlip := match cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)),
        (act.workTapes (Fin.last kB)).1.getD
          (cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB))) with
      | some b, some b' => b != b'
      | _, _ => false
    (stripCatTM tmB).tr qB (some inpCode) wFun =
      { inputTape := 0
        workTapes := fun j =>
          ((act.workTapes j.castSucc).1.map boolToSym54, (act.workTapes j.castSucc).2)
        output := some (encodeAction54 act.output rawFlip
          (signToStepDir (act.workTapes (Fin.last kB)).2) (signToStepDir act.inputTape))
        state := act.state } := by
  intro inpCode wFun act rawFlip
  have hdec : codeOptBool (inpCode.val / 3) = cB.inputSymbol ∧
      codeOptBool (inpCode.val % 3) =
        cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)) := by
    dsimp only [inpCode]
    rcases cB.inputSymbol with _ | (_ | _) <;>
      rcases cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)) with _ | (_ | _) <;>
      exact ⟨rfl, rfl⟩
  have hwork_dec :
      Fin.lastCases (codeOptBool (inpCode.val % 3)) (fun j => sym54ToBool (wFun j)) =
        cB.workTapeSymbols := funext fun i => i.lastCases (by simp [hdec.2, Cfg.workTapeSymbols])
    fun j => by
      simp only [Fin.lastCases_castSucc, wFun, Cfg.workTapeSymbols]
      rcases cB.workTapes j.castSucc (cB.workTapePos j.castSucc) with _ | (_ | _) <;> rfl
  dsimp only [stripCatTM, act, rawFlip]
  rw [tr_ofTr]
  dsimp only
  rw [hdec.1, hwork_dec, hdec.2]

private theorem matchCfgB_step {kB : ℕ} {StateB : Type} [Fintype StateB]
    (eSB : StateB ↪ ℕ) (tmB : MultiTapeTM (kB + 1) Bool StateB)
    (sB : ℕ) (wB τB : List Bool)
    (hsB : ∀ t, CleanInWindow sB (tmB.step^[t] (catalyticInit tmB wB τB)))
    {t : ℕ} {cfgB : SCfg}
    (hm : MatchCfgB eSB tmB sB wB τB t cfgB)
    {qB : StateB}
    (hq : (tmB.step^[t] (catalyticInit tmB wB τB)).state = some qB) :
    let dB := desc eSB Fin.valEmbedding (stripCatTM tmB)
    let cB := tmB.step^[t] (catalyticInit tmB wB τB)
    let inpCode :=
      encodeIn9 cB.inputSymbol (cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)))
    let res := stepWith dB cfgB (some inpCode.val)
    let act := tmB.tr qB cB.inputSymbol cB.workTapeSymbols
    let rawFlip := match cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)),
        (act.workTapes (Fin.last kB)).1.getD
          (cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB))) with
      | some b, some b' => b != b'
      | _, _ => false
    MatchCfgB eSB tmB sB wB τB (t + 1) res.1 ∧
    res.2 = some (encodeAction54 act.output rawFlip
      (signToStepDir (act.workTapes (Fin.last kB)).2) (signToStepDir act.inputTape)).val := by
  intro dB cB inpCode res act rawFlip
  let cB' := tmB.step^[t + 1] (catalyticInit tmB wB τB)
  let x : List ℕ := [inpCode.val]
  have hstep_eq : res = step dB x cfgB := by
    rw [step_eq_stepWith]
    simp [res, x, inputSymbol, hm.inPos]
  have hws : cfgB.WellShaped kB x := ⟨hm.wtLen, by simp [hm.inPos, x]⟩
  let wFun : Fin kB → Option (Fin 54) := fun j =>
    boolToSym54 (cB.workTapes j.castSucc (cB.workTapePos j.castSucc))
  have hi_sym : (cfgB.toCfg kB x []).inputSymbol = some inpCode.val := by
    simp [SCfg.toCfg, Cfg.inputSymbol, hm.inPos, x]
  have hw_sym : (cfgB.toCfg kB x []).workTapeSymbols = Option.map Fin.valEmbedding ∘ wFun :=
    funext fun j => by
      change (cfgB.workTapes.getD j.val .blank).cellAt (cfgB.workTapes.getD j.val .blank).head = _
      rw [hm.head j, hm.cell j]
      dsimp only [Function.comp_apply, wFun, cB]
      rcases (tmB.step^[t] (catalyticInit tmB wB τB)).workTapes j.castSucc
          ((tmB.step^[t] (catalyticInit tmB wB τB)).workTapePos j.castSucc) with _ | (_ | _) <;> rfl
  let a0 := Act.ofAction (((stripCatTM tmB).tr qB (some inpCode) wFun).map eSB Fin.valEmbedding)
  have hfind := stripCatTM_desc_find eSB tmB qB inpCode wFun
  have hq_cfgB : cfgB.state = some (eSB qB) := by simp [hm.state, hq]
  have hto := toCfg_step (k := kB) (x := x) (tm := (stripCatTM tmB).map eSB Fin.valEmbedding)
    (d := dB) (s := cfgB) (out := []) hws fun q' hq' => by
      obtain rfl : q' = eSB qB := Option.some.inj (hq_cfgB.symm.trans hq').symm
      rw [hi_sym, hw_sym, Desc.holds_iff, hfind]
      simp only [Option.map_some, Option.some.injEq]
      rw [show (some inpCode.val : Option ℕ) = (some inpCode).map Fin.valEmbedding from rfl, tr_map]
  have hcB'_eq : cB' = act.apply cB := (Function.iterate_succ_apply' ..).trans (step_of_state hq)
  have hcfg_step : res.1.toCfg kB x ([] ++ res.2.toList) =
      (((stripCatTM tmB).tr qB (some inpCode) wFun).map eSB Fin.valEmbedding).apply
        (cfgB.toCfg kB x []) := by
    rw [← hstep_eq, step_of_state (q := eSB qB) (by simp [SCfg.toCfg, hq_cfgB]), hi_sym, hw_sym,
      show (some inpCode.val : Option ℕ) = (some inpCode).map Fin.valEmbedding from rfl,
      tr_map] at hto
    exact hto.1
  have hstep_val : res = (a0.apply x cfgB, a0.output) := by
    dsimp only at hfind
    rw [hstep_eq]
    simp only [Universal.step, hq_cfgB, key_toCfg hws [] (eSB qB), hi_sym, hw_sym, dB, hfind]
    rfl
  have htr := stripCatTM_tr_eq tmB cB qB
  dsimp only at htr
  have hres1_eq : res.1 = a0.apply x cfgB := congrArg Prod.fst hstep_val
  have hhead_next (j : Fin kB) :
      (res.1.workTapes.getD j.val .blank).head = cB'.workTapePos j.castSucc := by
    have hh := congrFun (congrArg Cfg.workTapePos hcfg_step) j
    simp only [SCfg.toCfg, Action.apply, Action.map, inpCode, wFun, htr, hm.head j] at hh
    exact hh.trans (congrArg (·.workTapePos j.castSucc) hcB'_eq.symm)
  refine ⟨⟨hres1_eq ▸ (show Inv (descLen dB) x.length t cfgB from hm.inv).apply
      (List.mem_of_find?_eq_some hfind),
    hstep_eq ▸ hto.2.length_workTapes,
    by simp [hres1_eq, a0, Act.apply, Act.ofAction, Action.map, inpCode, wFun, htr,
      moveInput, hm.inPos],
    ?_, hhead_next, fun j => ?_, fun j z => ?_⟩,
    by simp [congrArg Prod.snd hstep_val, a0, Act.ofAction, Action.map, inpCode, wFun,
      htr, act, rawFlip]⟩
  · have hs := congrArg Cfg.state hcfg_step
    simp only [SCfg.toCfg, Action.apply, Action.map, inpCode, wFun, htr] at hs
    exact hs.trans (congrArg (Option.map eSB ·.state) hcB'_eq.symm)
  · obtain ⟨ta, hta⟩ := Act.apply_tape a0 x cfgB j.val
    rw [← hres1_eq] at hta
    have h0 := hsB t j
    have h1 := hsB (t + 1) j
    refine hta ▸ (hm.covered j).apply (Finset.mem_Icc.mpr ?_) ta (Finset.mem_Icc.mpr ?_)
    · rw [hm.head j]
      omega
    · rw [← hta, hhead_next j]
      dsimp only [cB']
      omega
  · have hcell := congrFun (congrFun (congrArg Cfg.workTapes hcfg_step) j) z
    simp only [SCfg.toCfg, Action.apply_workTapes_eq_ite, Action.map, inpCode, wFun, htr, hm.head j]
      at hcell
    rw [show tmB.step^[t + 1] (catalyticInit tmB wB τB) = cB' from rfl,
      hcB'_eq, Action.apply_workTapes_eq_ite, hcell]
    rcases ((tmB.tr qB _ _).workTapes j.castSucc).1 with _ | (_ | (_ | _)) <;>
      split_ifs <;> first | exact hm.cell j z | rfl

private theorem length_eReduceState_le (st : ReduceSimState) :
    (eReduceState st).length ≤
      2 * (encNat st.yLen).length + 2 * (encNat st.yPos).length +
      2 * (encNat st.cY).length + 2 * (encNat st.catPosP1).length +
      2 * (eCfg st.cfgB).length + 2 * (eCfg st.cfgF).length +
      2 * (encNat st.inOff).length + 2 * (encNat st.cur).length +
      2 * (encNat st.count).length + 16 := by
  rcases h : st.outBit with _ | b <;> enc_len [eReduceState_apply, h]

/-- Phase-1 simulation invariant bundling all 13 matching fields between `(st, catTape, catPos)`
and `tmB.step^[t] (catalyticInit tmB yB (τ.take cY))`. -/
private structure Phase1Inv {kB : ℕ} {StateB : Type} [Fintype StateB]
    (eSB : StateB ↪ ℕ) (tmB : MultiTapeTM (kB + 1) Bool StateB)
    (dF : Desc) (sB cY : ℕ) (w yB τ : List Bool) (t : ℕ)
    (st : ReduceSimState) (catTape : ℤ → Option Bool) (catPos : ℤ) : Prop where
  inOff_le : st.inOff ≤ w.length + 1
  phase : st.phase = true
  yLen : st.yLen = yB.length
  yPos : st.yPos = (tmB.step^[t] (catalyticInit tmB yB (τ.take cY))).inputPos.val
  cY_eq : st.cY = cY
  catPosP1 : st.catPosP1 =
    ((tmB.step^[t] (catalyticInit tmB yB (τ.take cY))).workTapePos (Fin.last kB) + 1).toNat
  matchB : MatchCfgB eSB tmB sB yB (τ.take cY) t st.cfgB
  cfgF : st.cfgF = init dF
  cur : st.cur = 0
  count : st.count = st.yPos
  outBit : st.outBit = (tmB.step^[t] (catalyticInit tmB yB (τ.take cY))).output.getLast?
  catTape_eq : ∀ z, catTape z =
    if 0 ≤ z ∧ z < cY then
      (tmB.step^[t] (catalyticInit tmB yB (τ.take cY))).workTapes (Fin.last kB) z
    else catalyticTape τ z
  catPos_eq : catPos = (tmB.step^[t] (catalyticInit tmB yB (τ.take cY))).workTapePos (Fin.last kB)

/-- Shared walk-and-step loop for running `dF` to completion in both Phase 0 and Phase 1
recomputation. -/
private theorem macroStep_runF_loop (dF dB : Desc) (pB : Polynomial ℕ) (w : List Bool)
    (catTape : ℤ → Option Bool) (catPos : ℤ) (uf : ℕ)
    (stAt : ℕ → ℕ → ReduceSimState) (io0 : ℕ) (hio0 : io0 ≤ w.length + 1)
    (hupd : ∀ r io io', { stAt r io with inOff := io' } = stAt r io')
    (hcfgF : ∀ r ≤ uf, ∀ io, (stAt r io).cfgF = run dF (w.map eBit) r)
    (hph : ∀ r < uf, ∀ io,
      ((stAt r io).phase = false ∧ (stAt r io).cfgF.state.isSome = true) ∨
      ((stAt r io).phase = true ∧ (stAt r io).cfgB.state.isSome = true ∧
        (stAt r io).cfgF.state.isSome = true))
    (hpos : ∀ r ≤ uf, (run dF (w.map eBit) r).inputPos ≤ w.length + 1)
    (hstep1 : ∀ r (hr : r < uf),
      (reduceStepMachine dF dB pB).macroStep w
        ⟨some (stAt r (run dF (w.map eBit) r).inputPos), none,
          ⟨(run dF (w.map eBit) r).inputPos, by have := hpos r (Nat.le_of_lt hr); omega⟩,
          catTape, catPos⟩ =
        ⟨some (stAt (r + 1) (run dF (w.map eBit) r).inputPos), none,
          ⟨(run dF (w.map eBit) r).inputPos, by have := hpos r (Nat.le_of_lt hr); omega⟩,
          catTape, catPos⟩) :
    ∀ r ≤ uf, ∃ (Tr io' : ℕ) (hio' : io' ≤ w.length + 1),
      ((reduceStepMachine dF dB pB).macroStep w)^[Tr]
        ⟨some (stAt 0 io0), none, ⟨io0, by omega⟩, catTape, catPos⟩ =
          ⟨some (stAt r io'), none, ⟨io', by omega⟩, catTape, catPos⟩ ∧
      ∀ k ≤ Tr, ∃ j ≤ r, ∃ (io : ℕ) (hio : io ≤ w.length + 1),
        ((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some (stAt 0 io0), none, ⟨io0, by omega⟩, catTape, catPos⟩ =
            ⟨some (stAt j io), none, ⟨io, by omega⟩, catTape, catPos⟩ := by
  intro r
  induction r with
  | zero =>
    exact fun _ => ⟨0, io0, hio0, rfl, fun k hk => ⟨0, le_rfl, io0, hio0, by
      rw [Nat.le_zero.mp hk]
      rfl⟩⟩
  | succ r ih =>
    intro hr
    obtain ⟨Tr, io, hio, hTr, hpre⟩ := ih (Nat.le_of_succ_le hr)
    let pos_r := (run dF (w.map eBit) r).inputPos
    let dist := if io ≤ pos_r then pos_r - io else io - pos_r
    have hpos_r : pos_r ≤ w.length + 1 := hpos r (Nat.le_of_succ_le hr)
    have hwalk := macroStep_walk_inPos dF dB pB w (stAt r io) catTape catPos
      (hph r hr io) (by rw [hcfgF r (Nat.le_of_succ_le hr) io]; exact hpos_r) dist io hio
      (by rw [hcfgF r (Nat.le_of_succ_le hr) io])
    dsimp only at hwalk
    simp only [hupd] at hwalk
    simp only [hcfgF r (Nat.le_of_succ_le hr) io] at hwalk
    refine ⟨Tr + (dist + 1), pos_r, hpos_r, ?_, fun k hk => ?_⟩
    · rw [Nat.add_comm Tr (dist + 1), Function.iterate_add_apply, hTr,
        Function.iterate_succ_apply', hwalk.1, hstep1 r hr]
    · rcases le_or_gt k Tr with hk0 | hk0
      · obtain ⟨j, hj, io', hio', hkj⟩ := hpre k hk0
        exact ⟨j, Nat.le_succ_of_le hj, io', hio', hkj⟩
      · rcases le_or_gt (k - Tr) dist with hk1 | hk1
        · obtain ⟨io', hio', hwk⟩ := hwalk.2 (k - Tr) hk1
          refine ⟨r, Nat.le_succ r, io', hio', ?_⟩
          rw [show k = (k - Tr) + Tr by omega, Function.iterate_add_apply, hTr, hwk]
        · refine ⟨r + 1, le_rfl, pos_r, hpos_r, ?_⟩
          rw [show k = (dist + 1) + Tr by omega, Function.iterate_add_apply, hTr,
            Function.iterate_succ_apply', hwalk.1, hstep1 r hr]

private theorem macroStep_phase0 {α : Type} {encA : α ↪ List Bool}
    (dF dB : Desc) (pB : Polynomial ℕ) (a : α) (yB τ : List Bool) (uf : ℕ)
    {boundF stateB : ℕ}
    (hnhF : ∀ r < uf, (run dF ((encA a).map eBit) r).state.isSome = true)
    (hhF : (run dF ((encA a).map eBit) uf).state = none)
    (hy : ((List.range uf).map fun j =>
        (step dF ((encA a).map eBit) (run dF ((encA a).map eBit) j)).2.toList).flatten =
      yB.map eBit)
    (hboundF : ∀ r ≤ uf, (eCfg (run dF ((encA a).map eBit) r)).length ≤ boundF)
    (hinvPos : ∀ r ≤ uf, (run dF ((encA a).map eBit) r).inputPos ≤ (encA a).length + 1)
    (hstateB : ∀ st : ReduceSimState,
      st.phase = false → st.yLen ≤ yB.length → st.yPos = 1 → st.cY = 0 → st.catPosP1 = 1 →
      st.cfgB = init dB → (eCfg st.cfgF).length ≤ boundF → st.inOff ≤ (encA a).length + 1 →
      st.cur = 0 → st.count = 0 → st.outBit = none → (eReduceState st).length ≤ stateB) :
    let w := encA a
    ∃ (T₀ io0 : ℕ) (_ : 0 < T₀) (hio0 : io0 ≤ w.length + 1),
      ((reduceStepMachine dF dB pB).macroStep w)^[T₀]
        ((reduceStepMachine dF dB pB).initCfg w τ) =
          ⟨some ⟨true, yB.length, 1, pB.eval yB.length, 1, init dB, init dF, io0, 0, 1, none⟩,
           none, ⟨io0, by omega⟩, catalyticTape τ, 0⟩ ∧
      ∀ k < T₀, ∃ st,
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).state = some st ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).out = none ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).catPos = 0 ∧
        (eReduceState st).length ≤ stateB := by
  intro w
  let xF := w.map eBit
  let emitLen (r : ℕ) : ℕ :=
    ((List.range r).map fun j => (step dF xF (run dF xF j)).2.toList).flatten.length
  let stAt (r io : ℕ) : ReduceSimState :=
    ⟨false, emitLen r, 1, 0, 1, init dB, run dF xF r, io, 0, 0, none⟩
  have hemit_le (r : ℕ) (hr : r ≤ uf) : emitLen r ≤ yB.length := by
    have : emitLen r ≤ (yB.map eBit).length := by
      rw [← hy, show uf = r + (uf - r) by omega, List.range_add, List.map_append,
        List.flatten_append, List.length_append]
      exact Nat.le_add_right _ _
    simpa using this
  obtain ⟨Tuf, io0, hio0, hTuf, hpre⟩ :=
    macroStep_runF_loop dF dB pB w (catalyticTape τ) 0 uf stAt 1 (by omega)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun r hr _ => Or.inl ⟨rfl, hnhF r hr⟩) hinvPos
      (fun r hr => by
        have hstepW : stepWith dF (run dF xF r)
            (unaryOptMap (inputSymAt w ⟨(run dF xF r).inputPos,
              Nat.lt_succ_of_le (hinvPos r (Nat.le_of_lt hr))⟩)) =
            step dF xF (run dF xF r) := by rw [step_eq_stepWith, inputSymAt_map_eBit]
        have hemit : (if (step dF xF (run dF xF r)).2.isSome then emitLen r + 1 else emitLen r) =
            emitLen (r + 1) := by
          simp only [emitLen, List.range_succ, List.map_append, List.flatten_append,
            List.map_singleton, List.flatten_singleton, List.length_append]
          cases (step dF xF (run dF xF r)).2 <;> simp
        simp only [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepPhase0, stAt,
          xF, w, Option.isNone_eq_false_iff.mpr (hnhF r hr), Bool.false_eq_true, ↓reduceIte,
          lt_self_iff_false, hstepW, hemit, run_succ, StepDir.toSign, StepDir.toInt,
          moveInputPos_zero, add_zero])
      uf le_rfl
  have hemit_uf : emitLen uf = yB.length := (congrArg List.length hy).trans (List.length_map ..)
  have hinit : (reduceStepMachine dF dB pB).initCfg w τ =
      ⟨some (stAt 0 1), none, ⟨1, by omega⟩, catalyticTape τ, 0⟩ := rfl
  refine ⟨Tuf + 1, io0, Nat.succ_pos _, hio0, ?_, fun k hk => ?_⟩
  · rw [Function.iterate_succ_apply', hinit, hTuf]
    simp [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepPhase0, stAt,
      xF, w, hhF, hemit_uf, StepDir.toSign, StepDir.toInt]
  · obtain ⟨j, hj, io, hio, hkj⟩ := hpre k (Nat.lt_succ_iff.mp hk)
    rw [hinit, hkj]
    exact ⟨stAt j io, rfl, rfl, rfl, hstateB _ rfl (hemit_le j hj) rfl rfl rfl rfl
      (by simpa [stAt, xF] using hboundF j hj) hio rfl rfl rfl⟩

private theorem macroStep_recomputeF {α : Type} {encA : α ↪ List Bool}
    (dF dB : Desc) (pB : Polynomial ℕ) (a : α) (uf : ℕ)
    (hnhF : ∀ r < uf, (run dF ((encA a).map eBit) r).state.isSome = true)
    (hinvPos : ∀ r ≤ uf, (run dF ((encA a).map eBit) r).inputPos ≤ (encA a).length + 1)
    (st : ReduceSimState) (hst_ph : st.phase = true) (hst_cfgB : st.cfgB.state.isSome = true)
    (hst_cfgF : st.cfgF = init dF) (hst_cur : st.cur = 0) (hst_cnt : st.count = st.yPos)
    (hst_io : st.inOff ≤ (encA a).length + 1)
    (catTape : ℤ → Option Bool) (catPos : ℤ) :
    let w := encA a
    let xF := w.map eBit
    ∃ (Tr io' : ℕ) (hio' : io' ≤ w.length + 1),
      ((reduceStepMachine dF dB pB).macroStep w)^[Tr]
        ⟨some st, none, ⟨st.inOff, by dsimp only [w]; omega⟩, catTape, catPos⟩ =
          ⟨some { st with
              cfgF := run dF xF uf, inOff := io',
              cur := (emitCount dF xF st.yPos uf).2, count := (emitCount dF xF st.yPos uf).1 },
           none, ⟨io', by omega⟩, catTape, catPos⟩ ∧
      ∀ k ≤ Tr, ∃ j ≤ uf, ∃ (io : ℕ) (hio : io ≤ w.length + 1),
        ((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some st, none, ⟨st.inOff, by dsimp only [w]; omega⟩, catTape, catPos⟩ =
            ⟨some { st with
                cfgF := run dF xF j, inOff := io,
                cur := (emitCount dF xF st.yPos j).2, count := (emitCount dF xF st.yPos j).1 },
             none, ⟨io, by omega⟩, catTape, catPos⟩ := by
  intro w xF
  let stAt (r io : ℕ) : ReduceSimState :=
    { st with
      cfgF := run dF xF r, inOff := io,
      cur := (emitCount dF xF st.yPos r).2, count := (emitCount dF xF st.yPos r).1 }
  have hst0 : stAt 0 st.inOff = st := by
    cases st
    simp only [stAt, emitCount, List.range_zero, List.map_nil, List.foldl_nil, run]
    congr 1 <;> first | exact hst_cfgF.symm | exact hst_cur.symm | exact hst_cnt.symm
  simpa only [stAt, hst0] using
    macroStep_runF_loop dF dB pB w catTape catPos uf stAt st.inOff hst_io
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun r hr _ => Or.inr ⟨hst_ph, hst_cfgB, hnhF r hr⟩)
      hinvPos (fun r hr => by
        have hstepW : stepWith dF (run dF xF r)
            (unaryOptMap (inputSymAt w ⟨(run dF xF r).inputPos,
              Nat.lt_succ_of_le (hinvPos r (Nat.le_of_lt hr))⟩)) =
            step dF xF (run dF xF r) := by rw [step_eq_stepWith, inputSymAt_map_eBit]
        have hec : (if (step dF xF (run dF xF r)).2.isSome then (emitCount dF xF st.yPos r).1 - 1
              else (emitCount dF xF st.yPos r).1) = (emitCount dF xF st.yPos (r + 1)).1 ∧
            (if (step dF xF (run dF xF r)).2.isSome &&
                decide ((emitCount dF xF st.yPos r).1 = 1) then
                (emitCount dF xF st.yPos r).2 + (step dF xF (run dF xF r)).2.getD 0
              else (emitCount dF xF st.yPos r).2) = (emitCount dF xF st.yPos (r + 1)).2 := by
          rw [show emitCount dF xF st.yPos (r + 1) =
              emitScan (emitCount dF xF st.yPos r) (step dF xF (run dF xF r)).2 by
            simp [emitCount, List.range_succ]]
          cases (step dF xF (run dF xF r)).2 with
          | none => simp [emitScan]
          | some _ => simp [emitScan_some]
        simp only [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepRecomputeF,
          stAt, xF, w, hst_ph, Option.isNone_eq_false_iff.mpr hst_cfgB, Bool.false_eq_true,
          ↓reduceIte, hnhF r hr, lt_self_iff_false, hstepW, run_succ, StepDir.toSign, StepDir.toInt,
          moveInputPos_zero, add_zero, hec.1, hec.2])
      uf le_rfl

private theorem macroStep_simB_inSym {kB : ℕ} {StateB : Type}
    {dF : Desc} {xF : List ℕ} {wB : List Bool} {uf yPos : ℕ}
    (hy : ((List.range uf).map fun j => (step dF xF (run dF xF j)).2.toList).flatten =
      wB.map eBit)
    (cB : Cfg (kB + 1) Bool StateB wB) (hyPos : yPos = cB.inputPos.val) :
    let ec := emitCount dF xF yPos uf
    (if yPos = 0 || decide (ec.1 ≠ 0) then none else some (decide (ec.2 ≠ 0))) =
      cB.inputSymbol := by
  intro ec
  have hinSym := inputSymbol_emitCount (dF := dF) (xF := xF) (y := wB.map eBit) (uf := uf)
    (p := yPos) hy
  have hi_val : inputSymbol (wB.map eBit) yPos = cB.inputSymbol.map eBit := by
    rw [hyPos]
    simpa [Cfg.inputSymbol_map] using inputSymbol_val (cB.map (Function.Embedding.refl _) eBit)
  rw [hi_val] at hinSym
  change (if yPos = 0 ∨ ec.1 ≠ 0 then none else some ec.2) = cB.inputSymbol.map eBit at hinSym
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  cases hcs : cB.inputSymbol with
  | none =>
    simp only [hcs, Option.map_none] at hinSym
    split_ifs at hinSym with h0
    simp [h0]
  | some b =>
    simp only [hcs, Option.map_some] at hinSym
    split_ifs at hinSym with h0
    simp only [h0, ↓reduceIte, Option.some.inj hinSym]
    cases b <;> rfl

private theorem macroStep_simB_catTape {kB : ℕ} {StateB : Type} {wB : List Bool}
    (tmB : MultiTapeTM (kB + 1) Bool StateB) (τ : List Bool) (cY : ℕ)
    (cB cB' : Cfg (kB + 1) Bool StateB wB) {qB : StateB}
    (hcB'_eq : cB' = (tmB.tr qB cB.inputSymbol cB.workTapeSymbols).apply cB)
    (hhcB_t : IsBinaryCatalytic cY (cB.workTapes (Fin.last kB)) (cB.workTapePos (Fin.last kB)))
    (hhcB_t1 : IsBinaryCatalytic cY (cB'.workTapes (Fin.last kB)) (cB'.workTapePos (Fin.last kB)))
    (catTape : ℤ → Option Bool) (catPos : ℤ)
    (hcatT : ∀ z, catTape z =
      if 0 ≤ z ∧ z < cY then cB.workTapes (Fin.last kB) z else catalyticTape τ z)
    (hcatP : catPos = cB.workTapePos (Fin.last kB)) :
    let act := tmB.tr qB cB.inputSymbol cB.workTapeSymbols
    let rawFlip := match cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)),
        (act.workTapes (Fin.last kB)).1.getD
          (cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB))) with
      | some b, some b' => b != b'
      | _, _ => false
    ∀ z, (if rawFlip && decide (0 ≤ catPos ∧ catPos < cY) then
          flipCell catTape catPos else catTape) z =
        if 0 ≤ z ∧ z < cY then cB'.workTapes (Fin.last kB) z else catalyticTape τ z := by
  intro act rawFlip z
  rw [hcB'_eq, Action.apply_workTapes_eq_ite, ← hcatP]
  by_cases hbd : 0 ≤ catPos ∧ catPos < cY
  · obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp (by simpa [hbd] using hhcB_t.2.2 catPos)
    have hsome1 := hhcB_t1.2.2 catPos
    rw [hcB'_eq, Action.apply_workTapes_eq_ite, ← hcatP] at hsome1
    simp only [hbd, and_self, ↓reduceIte] at hsome1
    by_cases hzc : z = catPos
    · subst hzc
      have hct : catTape z = some b0 := by simpa [hbd, hb0] using hcatT z
      simp only [hbd, ↓reduceIte, rawFlip, ← hcatP, hb0]
      rcases hw : (act.workTapes (Fin.last kB)).1 with _ | (_ | b1)
      · cases b0 <;> simp [hct]
      · simp [act, hw] at hsome1
      · cases b0 <;> cases b1 <;> simp [hct, flipCell]
    · simp only [hzc, ↓reduceIte, ← hcatT z]
      split_ifs <;> simp [flipCell, hzc]
  · simp only [hbd, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcatT z]
    split_ifs with hzc heq <;> first | rfl | exact absurd (heq ▸ hzc) hbd

private theorem macroStep_simB_step_core {α : Type} {encA : α ↪ List Bool}
    {kB : ℕ} {StateB : Type} [Fintype StateB] (eSB : StateB ↪ ℕ)
    (tmB : MultiTapeTM (kB + 1) Bool StateB)
    (dF : Desc) (pB : Polynomial ℕ) (a : α) (wB τ : List Bool) (sB cY uf io' : ℕ)
    (hhF : (run dF ((encA a).map eBit) uf).state = none)
    (hy : ((List.range uf).map fun j =>
        (step dF ((encA a).map eBit) (run dF ((encA a).map eBit) j)).2.toList).flatten =
      wB.map eBit)
    (hsB : ∀ t, CleanInWindow sB (tmB.step^[t] (catalyticInit tmB wB (τ.take cY))))
    (hcB : ∀ t, IsBinaryCatalytic cY
      ((tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).workTapes (Fin.last kB))
      ((tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).workTapePos (Fin.last kB)))
    (t : ℕ) {qB : StateB}
    (hq : (tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).state = some qB)
    (st : ReduceSimState) (catTape : ℤ → Option Bool) (catPos : ℤ)
    (hinv : Phase1Inv eSB tmB dF sB cY (encA a) wB τ t st catTape catPos)
    (hio' : io' ≤ (encA a).length + 1) :
    let dB := desc eSB Fin.valEmbedding (stripCatTM tmB)
    let w := encA a
    let xF := w.map eBit
    let ec := emitCount dF xF st.yPos uf
    let st_mid : ReduceSimState :=
      { st with cfgF := run dF xF uf, inOff := io', cur := ec.2, count := ec.1 }
    ∃ st' catTape' catPos',
      st'.inOff = io' ∧
      (reduceStepMachine dF dB pB).macroStep w
        ⟨some st_mid, none, ⟨io', by dsimp only [w]; omega⟩, catTape, catPos⟩ =
          ⟨some st', none, ⟨io', by dsimp only [w]; omega⟩, catTape', catPos'⟩ ∧
      Phase1Inv eSB tmB dF sB cY w wB τ (t + 1) st' catTape' catPos' := by
  intro dB w xF ec st_mid
  let cB := tmB.step^[t] (catalyticInit tmB wB (τ.take cY))
  let cB' := tmB.step^[t + 1] (catalyticInit tmB wB (τ.take cY))
  let act := tmB.tr qB cB.inputSymbol cB.workTapeSymbols
  let catCell := cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB))
  have hcB'_eq : cB' = act.apply cB := (Function.iterate_succ_apply' ..).trans (step_of_state hq)
  have hinBounds : (decide (1 ≤ st_mid.catPosP1) && decide (st_mid.catPosP1 ≤ st_mid.cY)) =
      decide (0 ≤ catPos ∧ catPos < cY) := by
    rw [Bool.eq_iff_iff]
    have := hinv.catPos_eq ▸ (hcB t).1
    simp only [st_mid, Bool.and_eq_true, decide_eq_true_eq, hinv.catPosP1, hinv.cY_eq,
      ← hinv.catPos_eq]
    omega
  have hcatSym_eq : (if decide (1 ≤ st_mid.catPosP1) && decide (st_mid.catPosP1 ≤ st_mid.cY) then
      catTape catPos else none) = catCell := by
    dsimp only [catCell]
    rw [hinBounds, ← hinv.catPos_eq]
    by_cases h : 0 ≤ catPos ∧ catPos < cY
    · simpa [h, cB] using hinv.catTape_eq catPos
    · have hctB := (hcB t).2.2 catPos
      simp only [h, ↓reduceIte] at hctB
      simp [h, hctB, cB]
  obtain ⟨hm', hres2⟩ := matchCfgB_step eSB tmB sB wB (τ.take cY) hsB hinv.matchB hq
  have hcode : encodeIn9FinSym ((if st_mid.yPos = 0 || decide (st_mid.count ≠ 0) then none
      else some (decide (st_mid.cur ≠ 0))), catTape catPos,
        decide (1 ≤ st_mid.catPosP1) && decide (st_mid.catPosP1 ≤ st_mid.cY)) =
      some (encodeIn9 cB.inputSymbol catCell).val := by
    simp only [encodeIn9FinSym]
    rw [macroStep_simB_inSym hy cB hinv.yPos, hcatSym_eq]
  let rawFlip := match catCell, (act.workTapes (Fin.last kB)).1.getD catCell with
    | some b, some b' => b != b'
    | _, _ => false
  let cdir := signToStepDir (act.workTapes (Fin.last kB)).2
  let idir := signToStepDir act.inputTape
  have hdec : codeToStepDir ((encodeAction54 act.output rawFlip cdir idir).val % 3) = idir ∧
      codeToStepDir (((encodeAction54 act.output rawFlip cdir idir).val / 3) % 3) = cdir ∧
      decide (((encodeAction54 act.output rawFlip cdir idir).val / 9) % 2 = 1) = rawFlip ∧
      codeOptBool ((encodeAction54 act.output rawFlip cdir idir).val / 18) = act.output := by
    rcases act.output with _ | (_ | _) <;> cases rawFlip <;> cases cdir <;> cases idir <;> decide
  have hact_code : (stepWith dB st.cfgB (some (encodeIn9 cB.inputSymbol catCell).val)).2.getD 0 =
      (encodeAction54 act.output rawFlip cdir idir).val := congrArg (·.getD 0) hres2
  let st_next : ReduceSimState :=
    { st with
      yPos := moveInPos wB.length st.yPos idir, catPosP1 := moveCatPos st.catPosP1 cdir,
      cfgB := (stepWith dB st.cfgB (some (encodeIn9 cB.inputSymbol catCell).val)).1,
      cfgF := init dF, inOff := io', cur := 0, count := moveInPos wB.length st.yPos idir,
      outBit := if act.output.isSome then act.output else st.outBit }
  have hcatPos' : catPos + cdir.toInt = cB'.workTapePos (Fin.last kB) := by
    rw [hinv.catPos_eq, hcB'_eq, Action.apply_workTapePos, signToStepDir_toInt]
  refine ⟨st_next,
    if rawFlip && decide (0 ≤ catPos ∧ catPos < cY) then flipCell catTape catPos else catTape,
    catPos + cdir.toInt, rfl, ?_, ⟨hio', hinv.phase, hinv.yLen, ?_, hinv.cY_eq, ?_, hm', rfl,
    rfl, rfl, ?_, macroStep_simB_catTape tmB τ cY cB cB' hcB'_eq (hcB t) (hcB (t + 1)) catTape
      catPos hinv.catTape_eq hinv.catPos_eq, hcatPos'⟩⟩
  · simp only [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepSimB,
      show st_mid.phase = true from hinv.phase,
      show st_mid.cfgB.state.isNone = false by simp [st_mid, hinv.matchB.state, hq],
      show st_mid.cfgF.state.isSome = false by simp [st_mid, xF, w, hhF],
      Bool.false_eq_true, ↓reduceIte]
    simp only [st_mid] at hcode hinBounds ⊢
    rw [hcode, hact_code]
    simp only [hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2, hinBounds, hinv.yLen, hinv.phase,
      StepDir.toSign, StepDir.toInt, moveInputPos_zero, st_next]
  · have := cB.inputPos.isLt
    change moveInPos wB.length st.yPos idir = cB'.inputPos.val
    rw [hinv.yPos, hcB'_eq, Action.apply_inputPos, val_moveInputPos_eq_moveInputPosNat]
    dsimp only [cB]
    rcases hd : act.inputTape with _ | _ | _ <;>
      simp [idir, moveInPos, signToStepDir, moveInputPosNat, hd] <;> omega
  · have hg0 := hinv.catPos_eq ▸ (hcB t).1
    have hg1 := hcatPos' ▸ (hcB (t + 1)).1
    rw [show st_next.catPosP1 = moveCatPos st.catPosP1 cdir from rfl, ← hcatPos', hinv.catPosP1,
      ← hinv.catPos_eq]
    rcases hd : (act.workTapes (Fin.last kB)).2 with _ | _ | _ <;>
      simp [cdir, moveCatPos, signToStepDir, StepDir.toInt, hd] at hg1 ⊢ <;> omega
  · change (if act.output.isSome then act.output else st.outBit) = cB'.output.getLast?
    rw [hinv.outBit, hcB'_eq, Action.apply_output]
    dsimp only [cB]
    rcases act.output with _ | b <;> simp

private theorem macroStep_simB_step {α : Type} {encA : α ↪ List Bool}
    {kB : ℕ} {StateB : Type} [Fintype StateB] (eSB : StateB ↪ ℕ)
    (tmB : MultiTapeTM (kB + 1) Bool StateB)
    (dF : Desc) (pB : Polynomial ℕ) (a : α) (wB τ : List Bool) (sB cY uf : ℕ)
    (hnhF : ∀ r < uf, (run dF ((encA a).map eBit) r).state.isSome = true)
    (hhF : (run dF ((encA a).map eBit) uf).state = none)
    (hy : ((List.range uf).map fun j =>
        (step dF ((encA a).map eBit) (run dF ((encA a).map eBit) j)).2.toList).flatten =
      wB.map eBit)
    (hinvPos : ∀ r ≤ uf, (run dF ((encA a).map eBit) r).inputPos ≤ (encA a).length + 1)
    (hsB : ∀ t, CleanInWindow sB (tmB.step^[t] (catalyticInit tmB wB (τ.take cY))))
    (hcB : ∀ t, IsBinaryCatalytic cY
      ((tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).workTapes (Fin.last kB))
      ((tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).workTapePos (Fin.last kB)))
    (t : ℕ) {qB : StateB}
    (hq : (tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).state = some qB)
    (st : ReduceSimState) (catTape : ℤ → Option Bool) (catPos : ℤ)
    (hinv : Phase1Inv eSB tmB dF sB cY (encA a) wB τ t st catTape catPos) :
    let dB := desc eSB Fin.valEmbedding (stripCatTM tmB)
    let w := encA a
    let xF := w.map eBit
    ∃ Tstep st' catTape' catPos', 0 < Tstep ∧
      ∃ (hinv' : Phase1Inv eSB tmB dF sB cY w wB τ (t + 1) st' catTape' catPos'),
      ((reduceStepMachine dF dB pB).macroStep w)^[Tstep]
        ⟨some st, none, ⟨st.inOff, Nat.lt_succ_of_le hinv.inOff_le⟩, catTape, catPos⟩ =
          ⟨some st', none, ⟨st'.inOff, Nat.lt_succ_of_le hinv'.inOff_le⟩, catTape', catPos'⟩ ∧
      ∀ k < Tstep, ∃ stk,
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some st, none, ⟨st.inOff, Nat.lt_succ_of_le hinv.inOff_le⟩, catTape, catPos⟩).state =
          some stk ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some st, none, ⟨st.inOff, Nat.lt_succ_of_le hinv.inOff_le⟩, catTape, catPos⟩).out =
          none ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some st, none, ⟨st.inOff, Nat.lt_succ_of_le hinv.inOff_le⟩, catTape, catPos⟩).catPos =
          catPos ∧
        stk.phase = true ∧ stk.yLen = wB.length ∧ stk.yPos = st.yPos ∧ stk.cY = cY ∧
        stk.catPosP1 = st.catPosP1 ∧ stk.cfgB = st.cfgB ∧
        (∃ j ≤ uf, stk.cfgF = run dF xF j) ∧
        stk.inOff ≤ w.length + 1 ∧ stk.cur ≤ 1 ∧ stk.count ≤ st.yPos := by
  intro dB w xF
  obtain ⟨Tr, io', hio', hrec, hrec_pre⟩ :=
    macroStep_recomputeF dF dB pB a uf hnhF hinvPos st hinv.phase
      (by simp [hinv.matchB.state, hq]) hinv.cfgF hinv.cur hinv.count hinv.inOff_le catTape catPos
  obtain ⟨st_next, catT', catP', hst_io', hstepB, hinv'⟩ :=
    macroStep_simB_step_core eSB tmB dF pB a wB τ sB cY uf io' hhF hy hsB hcB t hq st catTape
      catPos hinv hio'
  refine ⟨Tr + 1, st_next, catT', catP', Nat.succ_pos _, hinv', ?_, fun k hk => ?_⟩
  · rw [Function.iterate_succ_apply', hrec, hstepB]
    simp only [hst_io']
  · obtain ⟨j, hj, io_k, hio_k, hkj⟩ := hrec_pre k (Nat.lt_succ_iff.mp hk)
    have hle := emitScan_le ((List.range j).map fun i => (step dF xF (run dF xF i)).2)
      (fun o ho => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
        cases h : (step dF xF (run dF xF i)).2 with
        | none => simp
        | some v =>
          dsimp only [xF, w] at h
          obtain ⟨b, -, rfl⟩ := List.mem_map.mp <| hy ▸ List.mem_flatten.mpr ⟨[v], List.mem_map.mpr
            ⟨i, List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hj), by simp [h]⟩,
            List.mem_singleton_self v⟩
          cases b <;> decide)
      st.yPos 0 (Nat.zero_le _) fun _ => rfl
    rw [hkj]
    exact ⟨_, rfl, rfl, rfl, hinv.phase, hinv.yLen, rfl, hinv.cY_eq, rfl, rfl,
      ⟨j, hj, rfl⟩, hio_k, hle.2, hle.1⟩

private theorem reduceSim_cfgB_bound {kB : ℕ} {StateB : Type} [Fintype StateB]
    (eSB : StateB ↪ ℕ) (tmB : MultiTapeTM (kB + 1) Bool StateB)
    {sB Ks L : ℕ} (h1L : 1 ≤ L) (hsB_le : sB ≤ Ks * L)
    {yB τB : List Bool} {t : ℕ} {cfgB : SCfg}
    (hm : MatchCfgB eSB tmB sB yB τB t cfgB)
    (hsB_all : ∀ ti, CleanInWindow sB (tmB.step^[ti] (catalyticInit tmB yB τB))) :
    let dB := desc eSB Fin.valEmbedding (stripCatTM tmB)
    let cB_const := 2 * descLen dB + 3 + 2 * (encNat 2).length + 1 +
      3 * (2 * descLen dB + 5) * 2 * (kB * (2 * Ks + 1)) + kB + (eCfg (init dB)).length
    (eCfg cfgB).length ≤ cB_const * L := by
  intro dB cB_const
  let V : ℕ → Finset ℤ := fun _ => Finset.Icc (-sB : ℤ) sB
  have hcardV (i : ℕ) : (V i).card = 2 * sB + 1 := by
    simp only [V, Int.card_Icc]
    omega
  have hle := length_eCfg_le_of_covered hm.inv hm.wtLen (fun i hi => hm.covered ⟨i, hi⟩)
    (fun i hi => by
      rw [hcardV i, hm.head ⟨i, hi⟩]
      have := hsB_all t ⟨i, hi⟩
      omega)
    (show ∑ i ∈ Finset.range kB, (V i).card ≤ kB * (2 * sB + 1) by simp [hcardV])
  have hK_le : kB * (2 * sB + 1) ≤ kB * (2 * Ks + 1) * L := by nlinarith
  dsimp only [cfgSpaceBound, cB_const] at hle ⊢
  rw [show (1 + 1 : ℕ) = 2 from rfl] at hle
  nlinarith

private theorem reduceSim_cfgF_bound {kF : ℕ} {StateF : Type} [Fintype StateF]
    (eSF : StateF ↪ ℕ) (tmF : MultiTapeTM kF Bool StateF) (cF : ℕ) (w : List Bool)
    (hsp : tmF.RunsInSpace w (cF * (Nat.log2 w.length + 1))) (r : ℕ) :
    let dF := desc eSF eBit tmF
    let cF_const := 2 * descLen dF + 3 + 4 + 1 + 3 * (2 * descLen dF + 5) * 2 * cF + dF.tapes
    (eCfg (run dF (w.map eBit) r)).length ≤ cF_const * (Nat.log2 w.length + 1) := by
  intro dF cF_const
  have h1L : 1 ≤ Nat.log2 w.length + 1 := Nat.succ_pos _
  have hle := length_eCfg_le_space dF (w.map eBit) r
  have hsim : simSpace dF (w.map eBit) r ≤ cF * (Nat.log2 w.length + 1) := by
    simpa [dF] using (simSpace_desc eSF eBit tmF w r).le.trans (RunsInSpace.space_le hsp r)
  have hlenN : (encNat ((w.map eBit).length + 1)).length ≤ Nat.log2 w.length + 2 := by
    simpa using length_encNat_le_log2_add_two (j := w.length + 1) (N := w.length) le_rfl
  dsimp only [cF_const]
  nlinarith

private theorem reduceSim_state_bound {wLen yLen cY cF_len dF_len AX DX cB_const cF_const : ℕ}
    (hyLen_le : yLen ≤ cF_len * (wLen + 1) ^ dF_len)
    (hcY_le : cY ≤ AX * (wLen + 1) ^ DX) (st : ReduceSimState)
    (hyL : st.yLen ≤ yLen) (hyP : st.yPos ≤ yLen + 1)
    (hcy : st.cY ≤ cY) (hcp : st.catPosP1 ≤ cY + 1)
    (hcfgB_e : (eCfg st.cfgB).length ≤ cB_const * (Nat.log2 wLen + 1))
    (hcfgF_e : (eCfg st.cfgF).length ≤ cF_const * (Nat.log2 wLen + 1))
    (hio : st.inOff ≤ wLen + 1) (hcur : st.cur ≤ 1)
    (hcnt : st.count ≤ max 1 (yLen + 1)) :
    let cLen := Nat.size cF_len + 2 * dF_len + 1
    let cLen1 := Nat.size (cF_len + 1) + 2 * dF_len + 1
    let cCX := Nat.size AX + 2 * DX + 1
    let cCX1 := Nat.size (AX + 1) + 2 * DX + 1
    let cL := 2 * cLen + 2 * cLen1 + 2 * cCX + 2 * cCX1 + 2 * cB_const + 2 * cF_const +
      4 + 2 + 2 * cLen1 + 16
    (eReduceState st).length ≤ cL * (Nat.log2 wLen + 1) := by
  intro cLen cLen1 cCX cCX1 cL
  let L := Nat.log2 wLen + 1
  have h1L : 1 ≤ L := Nat.succ_pos _
  have hsucc {x a d : ℕ} (h : x ≤ a * (wLen + 1) ^ d) : x + 1 ≤ (a + 1) * (wLen + 1) ^ d := by
    have := Nat.one_le_pow d (wLen + 1) (Nat.succ_pos _)
    nlinarith
  have h1 := length_encNat_le_of_le_mul_pow (hyL.trans hyLen_le)
  have h2 := length_encNat_le_of_le_mul_pow (hyP.trans (hsucc hyLen_le))
  have h3 := length_encNat_le_of_le_mul_pow (hcy.trans hcY_le)
  have h4 := length_encNat_le_of_le_mul_pow (hcp.trans (hsucc hcY_le))
  have h5 := length_encNat_le_log2_add_two hio
  have h6 : (encNat st.cur).length ≤ L := (length_encNat_le_log2 hcur).trans (by simp [L])
  have h7 := length_encNat_le_of_le_mul_pow ((hcnt.trans (by omega)).trans (hsucc hyLen_le))
  have h8 := length_eReduceState_le st
  dsimp only [cLen, cLen1, cCX, cCX1, cL, L] at *
  nlinarith

private theorem reduceSim_phase1_run {α : Type} {encA : α ↪ List Bool}
    {kB : ℕ} {StateB : Type} [Fintype StateB] (eSB : StateB ↪ ℕ)
    (tmB : MultiTapeTM (kB + 1) Bool StateB)
    (dF : Desc) (pB pX : Polynomial ℕ) (a : α) (yB τ : List Bool)
    (sB cY uf cL T₀ io0 Th : ℕ)
    (hcY_le_pX : cY ≤ pX.eval (encA a).length) (hcY_le : cY ≤ τ.length)
    (hnhF : ∀ r < uf, (run dF ((encA a).map eBit) r).state.isSome = true)
    (hhF : (run dF ((encA a).map eBit) uf).state = none)
    (hyF : ((List.range uf).map fun j =>
        (step dF ((encA a).map eBit) (run dF ((encA a).map eBit) j)).2.toList).flatten =
      yB.map eBit)
    (hinvPosF : ∀ r ≤ uf, (run dF ((encA a).map eBit) r).inputPos ≤ (encA a).length + 1)
    (hio0 : io0 ≤ (encA a).length + 1)
    (hph0_end : ((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).macroStep
        (encA a))^[T₀]
        ((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).initCfg
          (encA a) τ) =
      ⟨some ⟨true, yB.length, 1, cY, 1, init (desc eSB Fin.valEmbedding (stripCatTM tmB)),
        init dF, io0, 0, 1, none⟩, none, ⟨io0, by omega⟩, catalyticTape τ, 0⟩)
    (hph0_pre : ∀ k < T₀, ∃ st,
      (((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).macroStep
        (encA a))^[k]
        ((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).initCfg
          (encA a) τ)).state = some st ∧
      (((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).macroStep
        (encA a))^[k]
        ((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).initCfg
          (encA a) τ)).out = none ∧
      (((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).macroStep
        (encA a))^[k]
        ((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).initCfg
          (encA a) τ)).catPos = 0 ∧
      (eReduceState st).length ≤ cL * (Nat.log2 (encA a).length + 1))
    (hsB_all : ∀ t, CleanInWindow sB (tmB.step^[t] (catalyticInit tmB yB (τ.take cY))))
    (hcB_all : ∀ t, IsBinaryCatalytic cY
      ((tmB.step^[t] (catalyticInit tmB yB (τ.take cY))).workTapes (Fin.last kB))
      ((tmB.step^[t] (catalyticInit tmB yB (τ.take cY))).workTapePos (Fin.last kB)))
    (hTh_min : ∀ t < Th, ∃ qB, (tmB.step^[t] (catalyticInit tmB yB (τ.take cY))).state = some qB)
    (hstate_bound : ∀ (t : ℕ) (st : ReduceSimState),
      st.yLen ≤ yB.length → st.yPos ≤ yB.length + 1 → st.cY ≤ cY → st.catPosP1 ≤ cY + 1 →
      MatchCfgB eSB tmB sB yB (τ.take cY) t st.cfgB →
      (∃ j ≤ uf, st.cfgF = run dF ((encA a).map eBit) j) →
      st.inOff ≤ (encA a).length + 1 → st.cur ≤ 1 → st.count ≤ max 1 (yB.length + 1) →
      (eReduceState st).length ≤ cL * (Nat.log2 (encA a).length + 1)) :
    let dB := desc eSB Fin.valEmbedding (stripCatTM tmB)
    let w := encA a
    ∀ t ≤ Th, ∃ Tt st_t catT_t catP_t,
      ∃ (hinv_t : Phase1Inv eSB tmB dF sB cY w yB τ t st_t catT_t catP_t),
      ((reduceStepMachine dF dB pB).macroStep w)^[Tt]
        ((reduceStepMachine dF dB pB).initCfg w τ) =
        ⟨some st_t, none, ⟨st_t.inOff, by have := hinv_t.inOff_le; omega⟩, catT_t, catP_t⟩ ∧
      (∀ k < Tt, ∃ st,
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).state = some st ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).out = none ∧
        (eReduceState st).length ≤ cL * (Nat.log2 w.length + 1)) ∧
      (∀ k ≤ Tt,
        -1 ≤ (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).catPos ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).catPos ≤ pX.eval w.length) := by
  intro dB w t
  have hcatBnd (u : ℕ) :
      -1 ≤ (tmB.step^[u] (catalyticInit tmB yB (τ.take cY))).workTapePos (Fin.last kB) ∧
      (tmB.step^[u] (catalyticInit tmB yB (τ.take cY))).workTapePos (Fin.last kB) ≤
        pX.eval w.length :=
    ⟨(hcB_all u).1, (hcB_all u).2.1.trans (Int.ofNat_le.mpr hcY_le_pX)⟩
  induction t with
  | zero =>
    exact fun _ => ⟨T₀, _, catalyticTape τ, 0,
      ⟨hio0, rfl, rfl, by simp [catalyticInit], rfl, by simp [catalyticInit],
        matchCfgB_zero eSB tmB sB yB (τ.take cY), rfl, rfl, rfl, by simp [catalyticInit],
        fun z => by split_ifs with hz <;> simp [catalyticInit, catalyticTape_take τ hcY_le z, hz],
        by simp [catalyticInit]⟩,
      hph0_end, fun k hk => let ⟨st, hs, ho, _, hlen⟩ := hph0_pre k hk; ⟨st, hs, ho, hlen⟩,
      fun k hk => by
        rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · obtain ⟨_, _, _, hc, _⟩ := hph0_pre k hlt
          rw [hc]
          omega
        · rw [hph0_end]
          dsimp only
          omega⟩
  | succ t ih =>
    intro ht
    obtain ⟨Tt, st_t, catT_t, catP_t, hinv_t, hTt, hpre_t, hpos_t⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨qB, hqB⟩ := hTh_min t ht
    obtain ⟨Tstep, st', catT', catP', hTs_pos, hinv', hTs_eq, hpre'⟩ :=
      macroStep_simB_step eSB tmB dF pB a yB τ sB cY uf hnhF hhF hyF hinvPosF hsB_all hcB_all
        t hqB st_t catT_t catP_t hinv_t
    have hEnd : ((reduceStepMachine dF dB pB).macroStep w)^[Tt + Tstep]
        ((reduceStepMachine dF dB pB).initCfg w τ) =
        ⟨some st', none, ⟨st'.inOff, Nat.lt_succ_of_le hinv'.inOff_le⟩, catT', catP'⟩ := by
      rw [Nat.add_comm Tt Tstep, Function.iterate_add_apply, hTt, hTs_eq]
    refine ⟨Tt + Tstep, st', catT', catP', hinv', hEnd,
      fun k hk => (lt_or_ge k Tt).elim (hpre_t k) fun hk0 => ?_,
      fun k hk => (le_or_gt k Tt).elim (hpos_t k) fun hk0 => ?_⟩
    · obtain ⟨stk, hst_k, hout_k, _, _, hyLk, hyPk, hcYk, hcpk, hcfgBk, hcfgFk,
        hiok, hcurk, hcntk⟩ := hpre' (k - Tt) (by omega)
      rw [show k = (k - Tt) + Tt by omega, Function.iterate_add_apply, hTt]
      have hi := (tmB.step^[t] (catalyticInit tmB yB (τ.take cY))).inputPos.isLt
      have hp := (hcB_all t).2.1
      have := hinv_t.yPos
      have := hinv_t.catPosP1
      exact ⟨stk, hst_k, hout_k, hstate_bound t stk hyLk.le (by omega) (by omega) (by omega)
        (hcfgBk ▸ hinv_t.matchB) hcfgFk hiok hcurk (by omega)⟩
    · rcases Nat.lt_or_eq_of_le hk with hk1 | rfl
      · obtain ⟨_, _, _, hc_k, _⟩ := hpre' (k - Tt) (by omega)
        rw [show k = (k - Tt) + Tt by omega, Function.iterate_add_apply, hTt, hc_k,
          hinv_t.catPos_eq]
        exact hcatBnd t
      · rw [hEnd]
        simpa [hinv'.catPos_eq] using hcatBnd (t + 1)

private theorem reduceSim_halts_from_phase1 {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β} {kB : ℕ} {StateB : Type} [Fintype StateB]
    (eSB : StateB ↪ ℕ) (tmB : MultiTapeTM (kB + 1) Bool StateB)
    (dF : Desc) (pB pX : Polynomial ℕ) (f : α → β) (a : α) (τ : List Bool)
    (sB cY cL TB Tfin Th : ℕ) (st_f : ReduceSimState) (catT_f : ℤ → Option Bool) (catP_f : ℤ)
    (hiff : a ∈ A ↔ f a ∈ B) (hcY_le_pX : cY ≤ pX.eval (encA a).length) (hcY_le : cY ≤ τ.length)
    (hTB_cat : (tmB.step^[TB] (catalyticInit tmB (encB (f a)) (τ.take cY))).workTapes
      (Fin.last kB) = catalyticTape (τ.take cY))
    (hTB_out : (tmB.step^[TB] (catalyticInit tmB (encB (f a)) (τ.take cY))).output =
      [open scoped Classical in decide (f a ∈ B)])
    (hcB_Th : IsBinaryCatalytic cY
      ((tmB.step^[Th] (catalyticInit tmB (encB (f a)) (τ.take cY))).workTapes (Fin.last kB))
      ((tmB.step^[Th] (catalyticInit tmB (encB (f a)) (τ.take cY))).workTapePos (Fin.last kB)))
    (hTh_halt : (tmB.step^[Th] (catalyticInit tmB (encB (f a)) (τ.take cY))).state = none)
    (hTh_le : Th ≤ TB)
    (hinv_f : Phase1Inv eSB tmB dF sB cY (encA a) (encB (f a)) τ Th st_f catT_f catP_f)
    (hTfin : ((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).macroStep
        (encA a))^[Tfin]
        ((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).initCfg
          (encA a) τ) =
      ⟨some st_f, none, ⟨st_f.inOff, by have := hinv_f.inOff_le; omega⟩, catT_f, catP_f⟩)
    (hpre_f : ∀ k < Tfin, ∃ st,
      (((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).macroStep
        (encA a))^[k]
        ((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).initCfg
          (encA a) τ)).state = some st ∧
      (((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).macroStep
        (encA a))^[k]
        ((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).initCfg
          (encA a) τ)).out = none ∧
      (eReduceState st).length ≤ cL * (Nat.log2 (encA a).length + 1))
    (hpos_f : ∀ k ≤ Tfin,
      -1 ≤ (((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).macroStep
        (encA a))^[k]
        ((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).initCfg
          (encA a) τ)).catPos ∧
      (((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).macroStep
        (encA a))^[k]
        ((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).initCfg
          (encA a) τ)).catPos ≤ pX.eval (encA a).length)
    (hstf_len : (eReduceState st_f).length ≤ cL * (Nat.log2 (encA a).length + 1)) :
    let dB := desc eSB Fin.valEmbedding (stripCatTM tmB)
    let w := encA a
    ∃ T,
      (∀ k < T, ∃ st,
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).state = some st ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).out = none ∧
        (eReduceState st).length ≤ cL * (Nat.log2 w.length + 1)) ∧
      (∀ k ≤ T,
        -1 ≤ (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).catPos ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).catPos ≤ pX.eval w.length) ∧
      (((reduceStepMachine dF dB pB).macroStep w)^[T]
        ((reduceStepMachine dF dB pB).initCfg w τ)).state = none ∧
      (((reduceStepMachine dF dB pB).macroStep w)^[T]
        ((reduceStepMachine dF dB pB).initCfg w τ)).catTape = catalyticTape τ ∧
      (((reduceStepMachine dF dB pB).macroStep w)^[T]
        ((reduceStepMachine dF dB pB).initCfg w τ)).out =
        some (open scoped Classical in decide (a ∈ A)) := by
  intro dB w
  let cB0 := catalyticInit tmB (encB (f a)) (τ.take cY)
  have hTB_eq_Th : tmB.step^[TB] cB0 = tmB.step^[Th] cB0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hTh_le
    rw [hm]
    clear hm
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, step_of_halt hTh_halt]
  have hEnd : ((reduceStepMachine dF dB pB).macroStep w)^[Tfin + 1]
      ((reduceStepMachine dF dB pB).initCfg w τ) =
      ⟨none, some (st_f.outBit.getD false), ⟨st_f.inOff, Nat.lt_succ_of_le hinv_f.inOff_le⟩,
        catT_f, catP_f⟩ := by
    rw [Function.iterate_succ_apply', hTfin]
    simp [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, hinv_f.phase,
      show st_f.cfgB.state.isNone = true by simp [hinv_f.matchB.state, hTh_halt]]
  have hcat_fin : catT_f = catalyticTape τ := funext fun z => by
    rw [hinv_f.catTape_eq z, ← hTB_eq_Th, hTB_cat, catalyticTape_take τ hcY_le z]
    split_ifs <;> rfl
  open scoped Classical in
  have hout_fin : st_f.outBit.getD false = decide (a ∈ A) := by
    rw [hinv_f.outBit, ← hTB_eq_Th, hTB_out]
    simp [hiff]
  open scoped Classical in
  refine ⟨Tfin + 1,
    fun k hk => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk)).elim (hpre_f k) fun h =>
      h ▸ ⟨st_f, by rw [hTfin], by rw [hTfin], hstf_len⟩,
    fun k hk => (Nat.le_or_eq_of_le_succ hk).elim (hpos_f k) fun h => by
      rw [h, hEnd]
      simpa [hinv_f.catPos_eq] using ⟨hcB_Th.1, hcB_Th.2.1.trans (Int.ofNat_le.mpr hcY_le_pX)⟩,
    by rw [hEnd], hEnd ▸ hcat_fin, by simp [hEnd, hout_fin]⟩

private theorem reduceSim_phase0_desc {kF : ℕ} {StateF : Type} [Fintype StateF]
    (eSF : StateF ↪ ℕ) (tmF : MultiTapeTM kF Bool StateF) (w yB : List Bool) {tF : ℕ}
    (heval : tmF.Computes w yB) (htime : tmF.RunsInTime w tF) :
    let dF := desc eSF eBit tmF
    let xF := w.map eBit
    ∃ uf,
      (∀ r < uf, (run dF xF r).state.isSome = true) ∧
      (run dF xF uf).state = none ∧
      ((List.range uf).map fun j => (step dF xF (run dF xF j)).2.toList).flatten = yB.map eBit ∧
      (∀ r ≤ uf, (run dF xF r).inputPos ≤ w.length + 1) := by
  intro dF xF
  obtain ⟨uf, _, huf_halt⟩ := exists_haltsAt_of_runsInTime htime
  have hstepOut : ∀ r, (stepOut dF xF)^[r] (init dF, []) =
      (run dF xF r, ((List.range r).map fun j => (step dF xF (run dF xF j)).2.toList).flatten) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, stepOut, List.range_succ, List.map_append,
        List.flatten_append, List.map_singleton, List.flatten_singleton, run_succ]
  refine ⟨uf,
    fun r hr => Option.isSome_iff_ne_none.mpr ((run_desc_halted eSF tmF w huf_halt r).not.mpr
      (by omega)),
    (run_desc_halted eSF tmF w huf_halt uf).mpr le_rfl, ?_,
    fun r _ => by simpa [run, xF] using (inv_iterate dF xF r).1.inputPos⟩
  simpa [simulate, hstepOut, dF, xF] using simulate_desc_output eSF tmF w heval huf_halt

/-- **`Cslib.Complexity.CL` is closed under logspace many-one reductions.** -/
theorem LogSpaceReducible.mem_CL {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hAB : LogSpaceReducible encA encB A B) (hB : B ∈ CL encB) :
    A ∈ CL encA := by
  obtain ⟨f, hf, hiff⟩ := hAB
  obtain ⟨dB_sp, pB, _haddr, kB, StateB, hFinB, tmB, hdecB⟩ := hB
  obtain ⟨tF, cF, _, kF, StateF, hFinF, tmF, htmF⟩ := hf.exists_polyBounded_time
  obtain ⟨cF_len, dF_len, hcF_len⟩ := hf.polyBounded_length.exists_le
  let _ := Fintype.ofFinite StateF
  let _ := Fintype.ofFinite StateB
  let eSF : StateF ↪ ℕ := ⟨_, (Countable.exists_injective_nat StateF).choose_spec⟩
  let eSB : StateB ↪ ℕ := ⟨_, (Countable.exists_injective_nat StateB).choose_spec⟩
  let dF := desc eSF eBit tmF
  let dB := desc eSB Fin.valEmbedding (stripCatTM tmB)
  let pF : Polynomial ℕ := Polynomial.C cF_len * (Polynomial.X + 1) ^ dF_len
  let pX : Polynomial ℕ := pB.comp pF
  obtain ⟨CX, hpX⟩ := exists_natPoly_eval_le_mul_pow pX
  let Ks := dB_sp * (Nat.size (cF_len + 1) + 2 * dF_len + 1)
  let cB_const := 2 * descLen dB + 3 + 2 * (encNat 2).length + 1 +
    3 * (2 * descLen dB + 5) * 2 * (kB * (2 * Ks + 1)) + kB + (eCfg (init dB)).length
  let cF_const := 2 * descLen dF + 3 + 4 + 1 + 3 * (2 * descLen dF + 5) * 2 * cF + dF.tapes
  let cL := 2 * (Nat.size cF_len + 2 * dF_len + 1) + 2 * (Nat.size (cF_len + 1) + 2 * dF_len + 1) +
    2 * (Nat.size (CX + 1) + 2 * pX.natDegree + 1) +
    2 * (Nat.size (CX + 1 + 1) + 2 * pX.natDegree + 1) + 2 * cB_const + 2 * cF_const + 4 + 2 +
    2 * (Nat.size (cF_len + 1) + 2 * dF_len + 1) + 16
  refine (reduceStepMachine dF dB pB).mem_CL (reduceStep_inSpace dF dB pB) cL pX fun a τ hτ => ?_
  let w := encA a
  let yB := encB (f a)
  let cY := pB.eval yB.length
  let sB := dB_sp * (Nat.log2 yB.length + 1)
  let L := Nat.log2 w.length + 1
  have h1L : 1 ≤ L := Nat.succ_pos _
  have hyLen_le : yB.length ≤ cF_len * (w.length + 1) ^ dF_len := hcF_len a
  have hcY_le_pX : cY ≤ pX.eval w.length := by
    have hpF : yB.length ≤ pF.eval w.length := by simpa [pF] using hyLen_le
    dsimp only [cY, pX]
    rw [Polynomial.eval_comp, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpF i)
  have hcY_le : cY ≤ τ.length := hcY_le_pX.trans hτ.symm.le
  have hsB_le : sB ≤ Ks * L := by
    have := Nat.one_le_pow dF_len (w.length + 1) (Nat.succ_pos _)
    exact (Nat.mul_le_mul_left dB_sp ((log2_succ_le_length_encNat _).trans
      (length_encNat_le_of_le_mul_pow (A := cF_len + 1) (by nlinarith)))).trans
      (by rw [← Nat.mul_assoc])
  have hF_bound (r : ℕ) := reduceSim_cfgF_bound eSF tmF cF w (htmF a).2.2 r
  obtain ⟨hsB_all, hcB_all, TB, hTB_halt, hTB_cat, hTB_out⟩ :=
    hdecB (f a) (τ.take cY) (List.length_take_of_le hcY_le)
  have hsb_gen := reduceSim_state_bound hyLen_le (hcY_le_pX.trans (hpX w.length))
    (cB_const := cB_const) (cF_const := cF_const)
  obtain ⟨uf, hnhF, hhF, hyF, hinvPosF⟩ :=
    reduceSim_phase0_desc eSF tmF w yB (htmF a).1 (htmF a).2.1
  obtain ⟨T₀, io0, _, hio0, hph0_end, hph0_pre⟩ :=
    macroStep_phase0 (encA := encA) dF dB pB a yB τ uf hnhF hhF hyF
      (fun r _ => hF_bound r) hinvPosF fun st _ hyL _ hcy _ hcb hcf hio hcur hcnt _ =>
        hsb_gen st hyL (by omega) (by omega) (by omega)
          (hcb ▸ (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right cB_const h1L))
          hcf hio (by omega) (by omega)
  let cB0 := catalyticInit tmB yB (τ.take cY)
  classical
  have hTh_ex : ∃ t, (tmB.step^[t] cB0).Halted := ⟨TB, hTB_halt⟩
  let Th := Nat.find hTh_ex
  obtain ⟨Tfin, st_f, catT_f, catP_f, hinv_f, hTfin, hpre_f, hpos_f⟩ :=
    reduceSim_phase1_run eSB tmB dF pB pX a yB τ sB cY uf cL T₀ io0 Th hcY_le_pX hcY_le
      hnhF hhF hyF hinvPosF hio0 hph0_end hph0_pre hsB_all hcB_all
      (fun t ht => Option.ne_none_iff_exists'.mp (Nat.find_min hTh_ex ht))
      (fun t st hyL hyP hcy hcp hm ⟨j, _, hj⟩ hio hcur hcnt =>
        hsb_gen st hyL hyP hcy hcp (reduceSim_cfgB_bound eSB tmB h1L hsB_le hm hsB_all)
          (hj ▸ hF_bound j) hio hcur hcnt) Th le_rfl
  have hyP_f : st_f.yPos ≤ yB.length + 1 :=
    hinv_f.yPos ▸ Nat.le_of_lt_succ (tmB.step^[Th] cB0).inputPos.isLt
  have hcp_f : st_f.catPosP1 ≤ cY + 1 := by
    have hp := (hcB_all Th).2.1
    rw [hinv_f.catPosP1]
    dsimp only [cB0, cY, yB] at hp ⊢
    omega
  exact reduceSim_halts_from_phase1 eSB tmB dF pB pX f a τ sB cY cL TB Tfin Th st_f catT_f catP_f
    (hiff a) hcY_le_pX hcY_le hTB_cat hTB_out (hcB_all Th) (Nat.find_spec hTh_ex)
    (Nat.find_min' hTh_ex hTB_halt) hinv_f hTfin hpre_f hpos_f
    (hsb_gen st_f hinv_f.yLen.le hyP_f hinv_f.cY_eq.le hcp_f
      (reduceSim_cfgB_bound eSB tmB h1L hsB_le hinv_f.matchB hsB_all) (hinv_f.cfgF ▸ hF_bound 0)
      hinv_f.inOff_le (hinv_f.cur ▸ Nat.zero_le 1) (hinv_f.count ▸ hyP_f.trans (le_max_right ..)))

end Cslib.Complexity
