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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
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

private theorem codeOptBool_optBoolCode (o : Option Bool) :
    codeOptBool (optBoolCode o).val = o := by
  rcases o with _ | _ | _ <;> rfl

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

private theorem codeToStepDir_stepDirCode (d : StepDir) :
    codeToStepDir (stepDirCode d).val = d := by
  cases d <;> rfl

private def boolToSym54 : Option Bool → Option (Fin 54)
  | none => none
  | some false => some ⟨0, by decide⟩
  | some true => some ⟨1, by decide⟩

private def sym54ToBool : Option (Fin 54) → Option Bool
  | some ⟨0, _⟩ => some false
  | some ⟨1, _⟩ => some true
  | _ => none

private theorem sym54ToBool_boolToSym54 (o : Option Bool) :
    sym54ToBool (boolToSym54 o) = o := by
  rcases o with _ | _ | _ <;> rfl

private def encodeIn9 (inB catB : Option Bool) : Fin 54 :=
  ⟨(optBoolCode inB).val * 3 + (optBoolCode catB).val, by
    have h1 := (optBoolCode inB).isLt
    have h2 := (optBoolCode catB).isLt
    omega⟩

private theorem encodeIn9_div (inB catB : Option Bool) :
    (encodeIn9 inB catB).val / 3 = (optBoolCode inB).val := by
  have h2 := (optBoolCode catB).isLt
  dsimp only [encodeIn9]
  omega

private theorem encodeIn9_mod (inB catB : Option Bool) :
    (encodeIn9 inB catB).val % 3 = (optBoolCode catB).val := by
  have h2 := (optBoolCode catB).isLt
  dsimp only [encodeIn9]
  omega

private def encodeAction54 (out : Option Bool) (flip : Bool) (cdir idir : StepDir) : Fin 54 :=
  ⟨(((optBoolCode out).val * 2 + flip.toNat) * 3 + (stepDirCode cdir).val) * 3 +
      (stepDirCode idir).val, by
    have h1 := (optBoolCode out).isLt
    have h2 := (stepDirCode cdir).isLt
    have h3 := (stepDirCode idir).isLt
    cases flip <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩

private theorem encodeAction54_mod3 (out : Option Bool) (flip : Bool) (cdir idir : StepDir) :
    (encodeAction54 out flip cdir idir).val % 3 = (stepDirCode idir).val := by
  have h3 := (stepDirCode idir).isLt
  dsimp only [encodeAction54]
  omega

private theorem encodeAction54_div3_mod3 (out : Option Bool) (flip : Bool) (cdir idir : StepDir) :
    ((encodeAction54 out flip cdir idir).val / 3) % 3 = (stepDirCode cdir).val := by
  have h2 := (stepDirCode cdir).isLt
  have h3 := (stepDirCode idir).isLt
  dsimp only [encodeAction54]
  omega

private theorem encodeAction54_div9_mod2 (out : Option Bool) (flip : Bool) (cdir idir : StepDir) :
    ((encodeAction54 out flip cdir idir).val / 9) % 2 = flip.toNat := by
  have h2 := (stepDirCode cdir).isLt
  have h3 := (stepDirCode idir).isLt
  dsimp only [encodeAction54]
  cases flip <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem encodeAction54_div18 (out : Option Bool) (flip : Bool) (cdir idir : StepDir) :
    (encodeAction54 out flip cdir idir).val / 18 = (optBoolCode out).val := by
  have h2 := (stepDirCode cdir).isLt
  have h3 := (stepDirCode idir).isLt
  dsimp only [encodeAction54]
  cases flip <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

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

private theorem stepSimB_codeOptBool_inSpace {f : StepInput ReduceSimState → ℕ}
    (hf : ComputableInSpaceWithOutput f (encStepInput eReduceState) encNat
      fun x => (encStepInput eReduceState x).length) :
    ComputableInSpaceWithOutput (fun x => codeOptBool (f x)) (encStepInput eReduceState)
      (encOption encBool) fun x => (encStepInput eReduceState x).length :=
  (by space : ComputableInSpaceWithOutput (fun x => if f x = 0 then (none : Option Bool)
      else some (if f x = 1 then false else true)) (encStepInput eReduceState)
      (encOption encBool) _).of_enc_eq fun x => by
    congr 1
    rcases f x with _ | _ | k <;> rfl

private theorem stepSimB_dirBit0_inSpace {f : StepInput ReduceSimState → ℕ}
    (hf : ComputableInSpaceWithOutput f (encStepInput eReduceState) encNat
      fun x => (encStepInput eReduceState x).length) :
    ComputableInSpaceWithOutput (fun x => (codeToStepDir (f x)).bit0)
      (encStepInput eReduceState) encBool
      fun x => (encStepInput eReduceState x).length :=
  (by space : ComputableInSpaceWithOutput (fun x => if f x = 0 then false else if f x = 1 then false
      else true) (encStepInput eReduceState) encBool _).of_enc_eq fun x => by
    congr 1
    rcases f x with _ | _ | k <;> rfl

private theorem stepSimB_inSpace (dF dB : Desc) :
    ComputableInSpaceWithOutput (stepSimB dF dB) (encStepInput eReduceState)
      (encStepAction eReduceState) fun x => (encStepInput eReduceState x).length := by
  let inSymBFn : StepInput ReduceSimState → Option Bool := fun x =>
    if x.state.yPos = 0 || decide (x.state.count ≠ 0) then none else some (decide (x.state.cur ≠ 0))
  let inBoundsFn : StepInput ReduceSimState → Bool := fun x =>
    decide (1 ≤ x.state.catPosP1) && decide (x.state.catPosP1 ≤ x.state.cY)
  let resBFn : StepInput ReduceSimState → SCfg × Option ℕ := fun x =>
    stepWith dB x.state.cfgB (encodeIn9FinSym (inSymBFn x, x.catSym, inBoundsFn x))
  let codeFn : StepInput ReduceSimState → ℕ := fun x => (resBFn x).2.getD 0
  have hst := computableInSpace_stepInput_state eReduceState
  have hcat := computableInSpace_stepInput_catSym eReduceState
  have hinSymB :
    ComputableInSpaceWithOutput inSymBFn (encStepInput eReduceState) (encOption encBool)
      fun x => (encStepInput eReduceState x).length := by space [inSymBFn]
  have hinBounds : ComputableInSpaceWithOutput inBoundsFn (encStepInput eReduceState) encBool
      fun x => (encStepInput eReduceState x).length := by space [inBoundsFn]
  have hIn9 :
    ComputableInSpaceWithOutput (fun x => encodeIn9FinSym (inSymBFn x, x.catSym, inBoundsFn x))
      (encStepInput eReduceState) eSym fun x => (encStepInput eReduceState x).length :=
    ComputableInSpaceWithOutput.budget_finite (encC := eSym) encodeIn9FinSym (by space)
  have hresB : ComputableInSpaceWithOutput resBFn (encStepInput eReduceState) (encProd eCfg eSym)
      fun x => (encStepInput eReduceState x).length :=
    budget_stepWith (d := dB) (by space) hIn9
  have hcode : ComputableInSpaceWithOutput codeFn (encStepInput eReduceState) encNat
      fun x => (encStepInput eReduceState x).length :=
    ComputableInSpaceWithOutput.budget_comp_linear unaryToNat_inSpace
      (ComputableInSpaceWithOutput.budget_optionGetD 0 (ComputableInSpaceWithOutput.snd' hresB))
  have hcdCode :
    ComputableInSpaceWithOutput (fun x => (codeFn x / 3) % 3) (encStepInput eReduceState) encNat
      fun x => (encStepInput eReduceState x).length := by space
  have houtB :=
    stepSimB_codeOptBool_inSpace (by space : ComputableInSpaceWithOutput (fun x => codeFn x / 18)
      (encStepInput eReduceState) encNat fun x => (encStepInput eReduceState x).length)
  have hyPos' : ComputableInSpaceWithOutput
      (fun x => moveInPos x.state.yLen x.state.yPos (codeToStepDir (codeFn x % 3)))
      (encStepInput eReduceState) encNat fun x => (encStepInput eReduceState x).length :=
    (by space : ComputableInSpaceWithOutput (fun x =>
      if codeFn x % 3 = 0 then x.state.yPos - 1
      else if codeFn x % 3 = 1 then x.state.yPos
      else min (x.state.yPos + 1) (x.state.yLen + 1)) (encStepInput eReduceState) encNat
      _).of_enc_eq fun x => by
      congr 1
      rcases codeFn x % 3 with _ | _ | k <;> rfl
  have hcatP1' : ComputableInSpaceWithOutput
      (fun x => moveCatPos x.state.catPosP1 (codeToStepDir ((codeFn x / 3) % 3)))
      (encStepInput eReduceState) encNat fun x => (encStepInput eReduceState x).length :=
    (by space : ComputableInSpaceWithOutput (fun x =>
      if (codeFn x / 3) % 3 = 0 then x.state.catPosP1 - 1
      else if (codeFn x / 3) % 3 = 1 then x.state.catPosP1
      else x.state.catPosP1 + 1) (encStepInput eReduceState) encNat _).of_enc_eq fun x => by
      congr 1
      rcases (codeFn x / 3) % 3 with _ | _ | k <;> rfl
  have hcdBit1 : ComputableInSpaceWithOutput (fun x => (codeToStepDir ((codeFn x / 3) % 3)).bit1)
      (encStepInput eReduceState) encBool fun x => (encStepInput eReduceState x).length :=
    (ComputableInSpaceWithOutput.budget_natIsZero hcdCode).of_enc_eq fun x => by
      congr 1
      rcases (codeFn x / 3) % 3 with _ | _ | k <;> rfl
  have hrealFlip : ComputableInSpaceWithOutput
      (fun x : StepInput ReduceSimState => decide ((codeFn x / 9) % 2 = 1) && inBoundsFn x)
      (encStepInput eReduceState) encBool fun x => (encStepInput eReduceState x).length := by space
  exact (computableInSpace_stepAction_cont eReduceState (by space) (idir := fun _ => .stay)
    (ComputableInSpaceWithOutput.budget_const false)
      (ComputableInSpaceWithOutput.budget_const false) hrealFlip
    (stepSimB_dirBit0_inSpace hcdCode) hcdBit1).of_enc_eq fun _ => rfl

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
  refine iterate_walk_to_goal ((reduceStepMachine dF dB pB).macroStep w) htgt
    (fun io hio => ⟨some { st with inOff := io }, none, ⟨io, by omega⟩, catTape, catPos⟩)
    (fun inOff hin hlt => ?_) (fun inOff hin hgt => ?_)
  · rcases hph with ⟨hp0, hf1⟩ | ⟨hp1, hb1, hf1⟩
    · have hfNone : st.cfgF.state.isNone = false := by cases h : st.cfgF.state <;> simp_all
      simp only [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepPhase0, hp0,
        hfNone, Bool.false_eq_true, ↓reduceIte, hlt, StepDir.toSign, StepDir.toInt, add_zero]
      congr 1
      exact Fin.ext (by rw [val_moveInputPos_eq_moveInputPosNat]
                        simp only [moveInputPosNat, SignType.coe_one]; omega)
    · have hbNone : st.cfgB.state.isNone = false := by cases h : st.cfgB.state <;> simp_all
      simp only [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepRecomputeF,
        hp1, hbNone, Bool.false_eq_true, ↓reduceIte, hf1, hlt, StepDir.toSign, StepDir.toInt,
        add_zero]
      congr 1
      exact Fin.ext (by rw [val_moveInputPos_eq_moveInputPosNat]
                        simp only [moveInputPosNat, SignType.coe_one]; omega)
  · have hnlt : ¬ inOff < st.cfgF.inputPos := by omega
    rcases hph with ⟨hp0, hf1⟩ | ⟨hp1, hb1, hf1⟩
    · have hfNone : st.cfgF.state.isNone = false := by cases h : st.cfgF.state <;> simp_all
      simp only [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepPhase0, hp0,
        hfNone, Bool.false_eq_true, ↓reduceIte, hnlt, hgt, StepDir.toSign, StepDir.toInt, add_zero]
      congr 1
      exact Fin.ext (by rw [val_moveInputPos_eq_moveInputPosNat]
                        simp only [moveInputPosNat, SignType.coe_neg, SignType.coe_one]; omega)
    · have hbNone : st.cfgB.state.isNone = false := by cases h : st.cfgB.state <;> simp_all
      simp only [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepRecomputeF,
        hp1, hbNone, Bool.false_eq_true, ↓reduceIte, hf1, hnlt, hgt, StepDir.toSign, StepDir.toInt,
        add_zero]
      congr 1
      exact Fin.ext (by rw [val_moveInputPos_eq_moveInputPosNat]
                        simp only [moveInputPosNat, SignType.coe_neg, SignType.coe_one]; omega)

private theorem inputSymAt_map_eBit {w : List Bool} {p : Fin (w.length + 2)} :
    unaryOptMap (inputSymAt w p) = inputSymbol (w.map eBit) p.val := by
  simp only [unaryOptMap, inputSymAt, inputSymbol]
  by_cases hp0 : p.val = 0
  · simp [hp0]
  · have hlt := p.isLt
    by_cases hpw : p.val ≤ w.length
    · have h1 : 1 ≤ p.val ∧ p.val ≤ w.length := by omega
      simp [hp0, hpw, h1, List.head?_drop,
        List.getElem?_eq_getElem (show p.val - 1 < w.length by omega)]
    · have h1 : ¬ (1 ≤ p.val ∧ p.val ≤ w.length) := by omega
      have hdrop : (w.map eBit).drop (p.val - 1) = [] :=
        List.drop_of_length_le (by simp; omega)
      simp [hp0, h1, hdrop]

private theorem inputSymbol_emitCount {dF : Desc} {xF y : List ℕ} {uf p : ℕ}
    (hy : ((List.range uf).map fun j => (step dF xF (run dF xF j)).2.toList).flatten = y) :
    (if p = 0 ∨ (emitCount dF xF p uf).1 ≠ 0 then none else some (emitCount dF xF p uf).2) =
      inputSymbol y p := by
  rw [inputSymbol_scan, emitCount, foldl_emitScan, List.map_map]
  simp only [Function.comp_def, hy]
  rfl

private theorem catalyticTape_take (τ : List Bool) {c : ℕ} (_hc : c ≤ τ.length) (z : ℤ) :
    catalyticTape (τ.take c) z = if 0 ≤ z ∧ z < c then catalyticTape τ z else none := by
  by_cases h0 : 0 ≤ z
  · by_cases hzc : z < c
    · have hzn : z.toNat < c := by omega
      simp [catalyticTape, h0, hzc, List.getElem?_take_of_lt hzn]
    · have hle : (τ.take c).length ≤ z.toNat := by simp [List.length_take]; omega
      simp [catalyticTape, h0, hzc]
  · simp [catalyticTape, h0]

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
  | none =>
    exact absurd (List.find?_eq_none.mp h _ hmem) (by simp)
  | some p =>
    obtain ⟨⟨q', i', w'⟩, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have hk := List.find?_some h
    simp only [decide_eq_true_eq] at hk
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
  have hin_dec : codeOptBool (inpCode.val / 3) = cB.inputSymbol := by
    simp [inpCode, encodeIn9_div, codeOptBool_optBoolCode]
  have hcat_dec : codeOptBool (inpCode.val % 3) =
      cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)) := by
    simp [inpCode, encodeIn9_mod, codeOptBool_optBoolCode]
  have hwork_dec :
      Fin.lastCases (codeOptBool (inpCode.val % 3)) (fun j => sym54ToBool (wFun j)) =
        cB.workTapeSymbols := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hcat_dec, Cfg.workTapeSymbols]
    · simp [wFun, sym54ToBool_boolToSym54, Cfg.workTapeSymbols]
  dsimp only [stripCatTM, act, rawFlip]
  rw [tr_ofTr]
  dsimp only
  rw [hin_dec, hwork_dec, hcat_dec]

private theorem matchCfgB_step_workTapes {kB : ℕ} {StateB : Type} [Fintype StateB]
    (eSB : StateB ↪ ℕ) (tmB : MultiTapeTM (kB + 1) Bool StateB)
    {sB t : ℕ} {wB τB : List Bool} {x : List ℕ} {cfgB res1 : SCfg} {res2 : Option ℕ}
    {a0 : Act} {actStrip : Action kB (Fin 54) StateB}
    {qB : StateB}
    (hsB : ∀ ti, CleanInWindow sB (tmB.step^[ti] (catalyticInit tmB wB τB)))
    (hm : MatchCfgB eSB tmB sB wB τB t cfgB)
    (hres1_eq : res1 = a0.apply x cfgB)
    (hcB'_eq : tmB.step^[t + 1] (catalyticInit tmB wB τB) =
      (tmB.tr qB (tmB.step^[t] (catalyticInit tmB wB τB)).inputSymbol
        (tmB.step^[t] (catalyticInit tmB wB τB)).workTapeSymbols).apply
        (tmB.step^[t] (catalyticInit tmB wB τB)))
    (hactStrip_wt : ∀ j : Fin kB, actStrip.workTapes j =
      (((tmB.tr qB (tmB.step^[t] (catalyticInit tmB wB τB)).inputSymbol
        (tmB.step^[t] (catalyticInit tmB wB τB)).workTapeSymbols).workTapes j.castSucc).1.map
        boolToSym54,
       ((tmB.tr qB (tmB.step^[t] (catalyticInit tmB wB τB)).inputSymbol
        (tmB.step^[t] (catalyticInit tmB wB τB)).workTapeSymbols).workTapes j.castSucc).2))
    (hcfg_step : res1.toCfg kB x ([] ++ res2.toList) =
      (actStrip.map eSB Fin.valEmbedding).apply (cfgB.toCfg kB x []))
    (hhead_next : ∀ j : Fin kB,
      (res1.workTapes.getD j.val .blank).head =
        (tmB.step^[t + 1] (catalyticInit tmB wB τB)).workTapePos j.castSucc) :
    (∀ j : Fin kB, (res1.workTapes.getD j.val .blank).Covered (Finset.Icc (-sB : ℤ) sB)) ∧
    (∀ (j : Fin kB) (z : ℤ),
      (res1.workTapes.getD j.val .blank).cellAt z =
        ((tmB.step^[t + 1] (catalyticInit tmB wB τB)).workTapes j.castSucc z).map
          fun b => if b then 1 else 0) := by
  refine ⟨fun j => ?_, fun j z => ?_⟩
  · obtain ⟨ta, hta⟩ := Act.apply_tape a0 x cfgB j.val
    rw [← hres1_eq] at hta
    rw [hta]
    refine (hm.covered j).apply ?_ ta ?_
    · rw [hm.head j]
      have h0 := hsB t j
      exact Finset.mem_Icc.mpr (by omega)
    · rw [← hta, hhead_next j]
      have h1 := hsB (t + 1) j
      exact Finset.mem_Icc.mpr (by omega)
  · have hcell := congrFun (congrFun (congrArg Cfg.workTapes hcfg_step) j) z
    simp only [SCfg.toCfg, Action.apply_workTapes_eq_ite, Action.map, hactStrip_wt j,
      hm.head j] at hcell
    rw [hcB'_eq, Action.apply_workTapes_eq_ite, hcell]
    rcases ((tmB.tr qB _ _).workTapes j.castSucc).1 with _ | o <;> split_ifs with hz
    · exact hm.cell j z
    · exact hm.cell j z
    · rcases o with _ | (_ | _) <;> rfl
    · exact hm.cell j z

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
  have hw_sym : (cfgB.toCfg kB x []).workTapeSymbols = Option.map Fin.valEmbedding ∘ wFun := by
    funext j
    change (cfgB.workTapes.getD j.val .blank).cellAt (cfgB.workTapes.getD j.val .blank).head =
      (Option.map Fin.valEmbedding ∘ wFun) j
    rw [hm.head j, hm.cell j]
    dsimp only [Function.comp_apply, wFun, cB]
    rcases (tmB.step^[t] (catalyticInit tmB wB τB)).workTapes j.castSucc
        ((tmB.step^[t] (catalyticInit tmB wB τB)).workTapePos j.castSucc) with _ | (_ | _) <;>
      rfl
  let actStrip := (stripCatTM tmB).tr qB (some inpCode) wFun
  let a0 := Act.ofAction (actStrip.map eSB Fin.valEmbedding)
  have hfind := stripCatTM_desc_find eSB tmB qB inpCode wFun
  have hholds : dB.Holds ((stripCatTM tmB).map eSB Fin.valEmbedding) (eSB qB)
      (some inpCode.val) (Option.map Fin.valEmbedding ∘ wFun) := by
    rw [Desc.holds_iff, hfind]
    simp only [Option.map_some, Option.some.injEq]
    rw [show (some inpCode.val : Option ℕ) = (some inpCode).map Fin.valEmbedding from rfl, tr_map]
  have hto := toCfg_step (k := kB) (x := x) (tm := (stripCatTM tmB).map eSB Fin.valEmbedding)
    (d := dB) (s := cfgB) (out := []) hws fun q' hq' => by
      have hq'' : cfgB.state = some q' := hq'
      rw [hm.state, hq] at hq''
      obtain rfl : q' = eSB qB := Option.some.inj hq''.symm
      rw [hi_sym, hw_sym]
      exact hholds
  have hcB'_eq : cB' = act.apply cB := by
    dsimp only [cB', cB, act]
    rw [Function.iterate_succ_apply', step_of_state hq]
  have hactStrip : actStrip =
      { inputTape := 0
        workTapes := fun j =>
          ((act.workTapes j.castSucc).1.map boolToSym54, (act.workTapes j.castSucc).2)
        output := some (encodeAction54 act.output rawFlip
          (signToStepDir (act.workTapes (Fin.last kB)).2) (signToStepDir act.inputTape))
        state := act.state } :=
    stripCatTM_tr_eq tmB cB qB
  have hcfg_step : res.1.toCfg kB x ([] ++ res.2.toList) =
      (actStrip.map eSB Fin.valEmbedding).apply (cfgB.toCfg kB x []) := by
    rw [← hstep_eq] at hto
    have h1 := hto.1
    have hinp_eq : (some inpCode.val : Option ℕ) = (some inpCode).map Fin.valEmbedding := rfl
    rw [step_of_state (q := eSB qB) (by simp [SCfg.toCfg, hm.state, hq]), hi_sym, hw_sym, hinp_eq,
      tr_map] at h1
    exact h1
  have he_mem : (_, a0) ∈ dB.table := List.mem_of_find?_eq_some hfind
  have hq_cfgB : cfgB.state = some (eSB qB) := by
    rw [hm.state, hq]
    rfl
  have hres1_eq : res.1 = a0.apply x cfgB := by
    rw [hstep_eq]
    have hk_eq : cfgB.key x (eSB qB) =
        key (eSB qB) (some inpCode.val) (Option.map Fin.valEmbedding ∘ wFun) := by
      rw [key_toCfg hws [] (eSB qB), hi_sym, hw_sym]
    dsimp only at hfind
    simp only [Universal.step, hq_cfgB, hk_eq, dB, hfind]
    rfl
  have hhead_next : ∀ j : Fin kB,
      (res.1.workTapes.getD j.val .blank).head = cB'.workTapePos j.castSucc := fun j => by
    have hh := congrFun (congrArg Cfg.workTapePos hcfg_step) j
    simp only [SCfg.toCfg, Action.apply, Action.map, hactStrip] at hh
    rw [hm.head j] at hh
    rw [hcB'_eq]
    exact hh
  obtain ⟨hcov, hcell⟩ := matchCfgB_step_workTapes eSB tmB hsB hm hres1_eq hcB'_eq
    (fun j => by rw [hactStrip]) hcfg_step hhead_next
  refine ⟨⟨?_, hstep_eq ▸ hto.2.length_workTapes, ?_, ?_, hhead_next, hcov, hcell⟩, ?_⟩
  · rw [hres1_eq]
    exact (show Inv (descLen dB) x.length t cfgB from hm.inv).apply he_mem
  · rw [hres1_eq]
    simp [a0, Act.apply, Act.ofAction, Action.map, actStrip, hactStrip, moveInput, hm.inPos]
  · have hs := congrArg Cfg.state hcfg_step
    simp only [SCfg.toCfg, Action.apply, Action.map, hactStrip] at hs
    change res.1.state = cB'.state.map eSB
    rw [hcB'_eq]
    exact hs
  · have hout := congrArg Cfg.output hcfg_step
    simp only [SCfg.toCfg, List.nil_append, Action.apply, Action.map, hactStrip] at hout
    cases hres2 : res.2 with
    | none => simp [hres2] at hout
    | some v =>
      simp only [hres2, Option.map_some, Option.toList_some, List.cons.injEq, and_true,
        Fin.valEmbedding_apply] at hout
      rw [hout]

private theorem log2_add_one_le_of_le_mul_pow {M A D L : ℕ} (h : M ≤ A * (L + 1) ^ D) :
    Nat.log2 M + 1 ≤ (Nat.size (A + 1) + 2 * D + 1) * (Nat.log2 L + 1) := by
  have h1 : 1 ≤ (L + 1) ^ D := Nat.one_le_pow D (L + 1) (Nat.succ_pos L)
  have hM : M + 1 ≤ (A + 1) * (L + 1) ^ D := by nlinarith
  exact (log2_succ_le_length_encNat M).trans (length_encNat_le_of_le_mul_pow hM)

private theorem length_eReduceState_le (st : ReduceSimState) :
    (eReduceState st).length ≤
      2 * (encNat st.yLen).length + 2 * (encNat st.yPos).length +
      2 * (encNat st.cY).length + 2 * (encNat st.catPosP1).length +
      2 * (eCfg st.cfgB).length + 2 * (eCfg st.cfgF).length +
      2 * (encNat st.inOff).length + 2 * (encNat st.cur).length +
      2 * (encNat st.count).length + 16 := by
  rcases h : st.outBit with _ | b <;> enc_len [eReduceState_apply, h]

private theorem stepOut_iterate_eq (d : Desc) (x : List ℕ) (r : ℕ) :
    (stepOut d x)^[r] (init d, []) =
      (run d x r, ((List.range r).map fun j => (step d x (run d x j)).2.toList).flatten) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, stepOut, List.range_succ, List.map_append,
      List.flatten_append, List.map_singleton, List.flatten_singleton, run_succ]

private theorem emitLen_range_le {dF : Desc} {xF y : List ℕ} {uf r : ℕ} (hr : r ≤ uf)
    (hy : ((List.range uf).map fun j => (step dF xF (run dF xF j)).2.toList).flatten = y) :
    ((List.range r).map fun j => (step dF xF (run dF xF j)).2.toList).flatten.length ≤
      y.length := by
  rw [← hy, show uf = r + (uf - r) by omega, List.range_add, List.map_append,
    List.flatten_append, List.length_append]
  omega

private theorem emit_mem_le_one {dF : Desc} {xF : List ℕ} {yB : List Bool} {uf j : ℕ}
    (hj : j < uf)
    (hy : ((List.range uf).map fun i => (step dF xF (run dF xF i)).2.toList).flatten =
      yB.map eBit) :
    (step dF xF (run dF xF j)).2.getD 0 ≤ 1 := by
  cases h : (step dF xF (run dF xF j)).2 with
  | none => simp
  | some v =>
    have hv_mem : v ∈
        ((List.range uf).map fun i => (step dF xF (run dF xF i)).2.toList).flatten := by
      refine List.mem_flatten.mpr ⟨[v], List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩,
        List.mem_singleton_self v⟩
      rw [h]; rfl
    rw [hy] at hv_mem
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hv_mem
    cases b <;> decide

private theorem macroStep_phase0_step {α : Type} {encA : α ↪ List Bool}
    (dF dB : Desc) (pB : Polynomial ℕ) (a : α) (yB : List Bool) (τ : List Bool) (uf r io : ℕ)
    {boundF stateB : ℕ} (hr : r < uf)
    (hnh_r : (run dF ((encA a).map eBit) r).state.isSome = true)
    (hy : ((List.range uf).map fun j =>
        (step dF ((encA a).map eBit) (run dF ((encA a).map eBit) j)).2.toList).flatten =
      yB.map eBit)
    (hbound_r : (eCfg (run dF ((encA a).map eBit) r)).length ≤ boundF)
    (hbound_r1 : (eCfg (run dF ((encA a).map eBit) (r + 1))).length ≤ boundF)
    (hpos_r : (run dF ((encA a).map eBit) r).inputPos ≤ (encA a).length + 1)
    (hio : io ≤ (encA a).length + 1)
    (hstateB : ∀ st : ReduceSimState,
      st.phase = false → st.yLen ≤ yB.length → st.yPos = 1 → st.cY = 0 → st.catPosP1 = 1 →
      st.cfgB = init dB → (eCfg st.cfgF).length ≤ boundF → st.inOff ≤ (encA a).length + 1 →
      st.cur = 0 → st.count = 0 → st.outBit = none → (eReduceState st).length ≤ stateB) :
    let w := encA a
    let xF := w.map eBit
    let emitLen : ℕ → ℕ := fun j =>
      ((List.range j).map fun i => (step dF xF (run dF xF i)).2.toList).flatten.length
    let st_r : ReduceSimState :=
      ⟨false, emitLen r, 1, 0, 1, init dB, run dF xF r, io, 0, 0, none⟩
    ∃ d : ℕ,
      ((reduceStepMachine dF dB pB).macroStep w)^[d + 1]
        ⟨some st_r, none, ⟨io, by dsimp only [w]; omega⟩, catalyticTape τ, 0⟩ =
          ⟨some ⟨false, emitLen (r + 1), 1, 0, 1, init dB, run dF xF (r + 1),
            (run dF xF r).inputPos, 0, 0, none⟩,
           none, ⟨(run dF xF r).inputPos, by dsimp only [w, xF]; omega⟩, catalyticTape τ, 0⟩ ∧
      ∀ k ≤ d + 1, ∃ st,
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some st_r, none, ⟨io, by dsimp only [w]; omega⟩, catalyticTape τ, 0⟩).state = some st ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some st_r, none, ⟨io, by dsimp only [w]; omega⟩, catalyticTape τ, 0⟩).out = none ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some st_r, none, ⟨io, by dsimp only [w]; omega⟩, catalyticTape τ, 0⟩).catPos = 0 ∧
        (eReduceState st).length ≤ stateB := by
  intro w xF emitLen st_r
  have hpos_r' : (run dF xF r).inputPos ≤ w.length + 1 := hpos_r
  have hio' : io ≤ w.length + 1 := hio
  have hnh_r' : (run dF xF r).state.isSome = true := hnh_r
  let dist := if io ≤ (run dF xF r).inputPos then (run dF xF r).inputPos - io
    else io - (run dF xF r).inputPos
  have hwalk := macroStep_walk_inPos dF dB pB w st_r (catalyticTape τ) 0
    (Or.inl ⟨rfl, hnh_r'⟩) hpos_r' dist io hio' rfl
  have hfNone : (run dF xF r).state.isNone = false := by
    cases hstF : (run dF xF r).state <;> simp_all
  have hstepW : stepWith dF (run dF xF r)
      (unaryOptMap (inputSymAt w ⟨(run dF xF r).inputPos, by omega⟩)) =
      step dF xF (run dF xF r) := by
    rw [step_eq_stepWith, inputSymAt_map_eBit]
  have hemit : (if (step dF xF (run dF xF r)).2.isSome then emitLen r + 1 else emitLen r) =
      emitLen (r + 1) := by
    simp only [emitLen, List.range_succ, List.map_append, List.flatten_append,
      List.map_singleton, List.flatten_singleton, List.length_append]
    cases (step dF xF (run dF xF r)).2 <;> simp
  have hstep1 : (reduceStepMachine dF dB pB).macroStep w
      ⟨some { st_r with inOff := (run dF xF r).inputPos }, none,
        ⟨(run dF xF r).inputPos, by omega⟩, catalyticTape τ, 0⟩ =
      ⟨some ⟨false, emitLen (r + 1), 1, 0, 1, init dB, run dF xF (r + 1),
        (run dF xF r).inputPos, 0, 0, none⟩,
       none, ⟨(run dF xF r).inputPos, by omega⟩, catalyticTape τ, 0⟩ := by
    simp only [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepPhase0,
      hfNone, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false, hstepW, hemit, run_succ,
      StepDir.toSign, StepDir.toInt, moveInputPos_zero, add_zero, st_r]
  refine ⟨dist, ?_, fun k hk => ?_⟩
  · rw [Function.iterate_succ_apply', hwalk.1, hstep1]
  · by_cases hk1 : k ≤ dist
    · obtain ⟨io', hio'', hwk⟩ := hwalk.2 k hk1
      rw [hwk]
      refine ⟨_, rfl, rfl, rfl, hstateB _ rfl ?_ rfl rfl rfl rfl ?_ hio'' rfl rfl rfl⟩
      · exact (emitLen_range_le (by omega) hy).trans (by simp)
      · simpa [st_r, xF] using hbound_r
    · obtain rfl : k = dist + 1 := by omega
      rw [Function.iterate_succ_apply', hwalk.1, hstep1]
      refine ⟨_, rfl, rfl, rfl, hstateB _ rfl ?_ rfl rfl rfl rfl ?_ hpos_r' rfl rfl rfl⟩
      · exact (emitLen_range_le (by omega) hy).trans (by simp)
      · simpa [xF] using hbound_r1

private theorem macroStep_phase0 {α : Type} {encA : α ↪ List Bool}
    (dF dB : Desc) (pB : Polynomial ℕ) (a : α) (yB : List Bool) (τ : List Bool) (uf : ℕ)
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
          ⟨some ⟨true, yB.length, 1, pB.eval yB.length, 1, init dB, init dF,
            io0, 0, 1, none⟩,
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
  let emitLen : ℕ → ℕ := fun r =>
    ((List.range r).map fun j => (step dF xF (run dF xF j)).2.toList).flatten.length
  have hstep_run : ∀ r ≤ uf, ∃ (Tr io : ℕ) (hio : io ≤ w.length + 1),
      ((reduceStepMachine dF dB pB).macroStep w)^[Tr]
        ((reduceStepMachine dF dB pB).initCfg w τ) =
          ⟨some ⟨false, emitLen r, 1, 0, 1, init dB, run dF xF r, io, 0, 0, none⟩,
           none, ⟨io, by omega⟩, catalyticTape τ, 0⟩ ∧
      ∀ k ≤ Tr, ∃ st,
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).state = some st ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).out = none ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ((reduceStepMachine dF dB pB).initCfg w τ)).catPos = 0 ∧
        (eReduceState st).length ≤ stateB := by
    intro r
    induction r with
    | zero =>
      intro hr
      refine ⟨0, 1, by omega, ?_, fun k hk => ?_⟩
      · simp only [Function.iterate_zero_apply, CatalyticStepMachine.initCfg, reduceStepMachine,
          emitLen, List.range_zero, List.map_nil, List.flatten_nil, List.length_nil]
        rfl
      · obtain rfl : k = 0 := by omega
        refine ⟨(reduceStepMachine dF dB pB).init, rfl, rfl, rfl,
          hstateB _ rfl (Nat.zero_le _) rfl rfl rfl rfl ?_ ?_ rfl rfl rfl⟩
        · simpa [reduceStepMachine, xF, run] using hboundF 0 hr
        · simp [reduceStepMachine]
    | succ r ih =>
      intro hr
      obtain ⟨Tr, io, hio, hTr, hpre⟩ := ih (by omega)
      obtain ⟨dist, hstep, hstep_pre⟩ := macroStep_phase0_step (encA := encA) dF dB pB a yB τ uf r
        io (by omega) (hnhF r (by omega)) hy (hboundF r (by omega)) (hboundF (r + 1) hr)
        (hinvPos r (by omega)) hio hstateB
      refine ⟨Tr + (dist + 1), (run dF xF r).inputPos, hinvPos r (by omega), ?_, fun k hk => ?_⟩
      · rw [Nat.add_comm Tr (dist + 1), Function.iterate_add_apply, hTr, hstep]
      · by_cases hk0 : k ≤ Tr
        · exact hpre k hk0
        · rw [show k = (k - Tr) + Tr by omega, Function.iterate_add_apply, hTr]
          exact hstep_pre (k - Tr) (by omega)
  obtain ⟨Tuf, io0, hio0, hTuf, hpre⟩ := hstep_run uf le_rfl
  have hemit_uf : emitLen uf = yB.length := by
    have hmap : (yB.map eBit).length = yB.length := List.length_map _
    dsimp only [emitLen, xF]
    rw [show (encA a).map eBit = w.map eBit from rfl] at hy
    rw [hy, hmap]
  have hhalted_st : (run dF xF uf).state.isNone = true := by
    dsimp only [xF, w]
    simp [hhF]
  have hstep_sw : (reduceStepMachine dF dB pB).macroStep w
      ⟨some ⟨false, emitLen uf, 1, 0, 1, init dB, run dF xF uf, io0, 0, 0, none⟩,
       none, ⟨io0, by omega⟩, catalyticTape τ, 0⟩ =
      ⟨some ⟨true, yB.length, 1, pB.eval yB.length, 1, init dB, init dF, io0, 0, 1, none⟩,
       none, ⟨io0, by omega⟩, catalyticTape τ, 0⟩ := by
    simp only [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepPhase0,
      hhalted_st, Bool.false_eq_true, ↓reduceIte, hemit_uf, StepDir.toSign, StepDir.toInt,
      moveInputPos_zero, add_zero]
  refine ⟨Tuf + 1, io0, by omega, hio0, ?_, fun k hk => hpre k (by omega)⟩
  rw [Function.iterate_succ_apply', hTuf, hstep_sw]

private theorem macroStep_recomputeF_step {α : Type} {encA : α ↪ List Bool}
    (dF dB : Desc) (pB : Polynomial ℕ) (a : α) (r io : ℕ)
    (hnh_r : (run dF ((encA a).map eBit) r).state.isSome = true)
    (hpos_r : (run dF ((encA a).map eBit) r).inputPos ≤ (encA a).length + 1)
    (st : ReduceSimState) (hst_ph : st.phase = true) (hst_cfgB : st.cfgB.state.isSome = true)
    (hio : io ≤ (encA a).length + 1) (catTape : ℤ → Option Bool) (catPos : ℤ) :
    let w := encA a
    let xF := w.map eBit
    let st_r : ReduceSimState :=
      { st with
        cfgF := run dF xF r
        inOff := io
        cur := (emitCount dF xF st.yPos r).2
        count := (emitCount dF xF st.yPos r).1 }
    ∃ dist : ℕ,
      ((reduceStepMachine dF dB pB).macroStep w)^[dist + 1]
        ⟨some st_r, none, ⟨io, by dsimp only [w]; omega⟩, catTape, catPos⟩ =
          ⟨some { st with
              cfgF := run dF xF (r + 1)
              inOff := (run dF xF r).inputPos
              cur := (emitCount dF xF st.yPos (r + 1)).2
              count := (emitCount dF xF st.yPos (r + 1)).1 },
           none, ⟨(run dF xF r).inputPos, by dsimp only [w, xF]; omega⟩, catTape, catPos⟩ ∧
      ∀ k ≤ dist + 1, ∃ j ≤ 1, ∃ (io' : ℕ) (hio' : io' ≤ w.length + 1),
        ((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some st_r, none, ⟨io, by dsimp only [w]; omega⟩, catTape, catPos⟩ =
            ⟨some { st with
                cfgF := run dF xF (r + j)
                inOff := io'
                cur := (emitCount dF xF st.yPos (r + j)).2
                count := (emitCount dF xF st.yPos (r + j)).1 },
             none, ⟨io', by omega⟩, catTape, catPos⟩ := by
  intro w xF st_r
  have hpos_r' : (run dF xF r).inputPos ≤ w.length + 1 := hpos_r
  have hio' : io ≤ w.length + 1 := hio
  have hnh_r' : (run dF xF r).state.isSome = true := hnh_r
  have hbNone : st.cfgB.state.isNone = false := by
    cases hb : st.cfgB.state <;> simp_all
  let dist := if io ≤ (run dF xF r).inputPos then (run dF xF r).inputPos - io
    else io - (run dF xF r).inputPos
  have hwalk := macroStep_walk_inPos dF dB pB w st_r catTape catPos
    (Or.inr ⟨hst_ph, hst_cfgB, hnh_r'⟩) hpos_r' dist io hio' rfl
  have hstepW : stepWith dF (run dF xF r)
      (unaryOptMap (inputSymAt w ⟨(run dF xF r).inputPos, by omega⟩)) =
      step dF xF (run dF xF r) := by
    rw [step_eq_stepWith, inputSymAt_map_eBit]
  have hemit : ∀ p : ℕ × ℕ,
      (if (step dF xF (run dF xF r)).2.isSome then p.1 - 1 else p.1) =
        (emitScan p (step dF xF (run dF xF r)).2).1 ∧
      (if (step dF xF (run dF xF r)).2.isSome && decide (p.1 = 1) then
          p.2 + (step dF xF (run dF xF r)).2.getD 0 else p.2) =
        (emitScan p (step dF xF (run dF xF r)).2).2 := fun p => by
    cases (step dF xF (run dF xF r)).2 with
    | none => simp [emitScan]
    | some v => simp [emitScan_some]
  have hstep1 : (reduceStepMachine dF dB pB).macroStep w
      ⟨some { st_r with inOff := (run dF xF r).inputPos }, none,
        ⟨(run dF xF r).inputPos, by omega⟩, catTape, catPos⟩ =
      ⟨some { st with
          cfgF := run dF xF (r + 1)
          inOff := (run dF xF r).inputPos
          cur := (emitCount dF xF st.yPos (r + 1)).2
          count := (emitCount dF xF st.yPos (r + 1)).1 },
       none, ⟨(run dF xF r).inputPos, by omega⟩, catTape, catPos⟩ := by
    have hp1 := (hemit (emitCount dF xF st.yPos r)).1
    have hp2 := (hemit (emitCount dF xF st.yPos r)).2
    have hec1 : (emitCount dF xF st.yPos (r + 1)).1 =
        (emitScan (emitCount dF xF st.yPos r) (step dF xF (run dF xF r)).2).1 := by
      simp [emitCount, List.range_succ]
    have hec2 : (emitCount dF xF st.yPos (r + 1)).2 =
        (emitScan (emitCount dF xF st.yPos r) (step dF xF (run dF xF r)).2).2 := by
      simp [emitCount, List.range_succ]
    simp only [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepRecomputeF,
      hst_ph, hbNone, Bool.false_eq_true, ↓reduceIte, hnh_r', lt_self_iff_false, hstepW,
      run_succ, StepDir.toSign, StepDir.toInt, moveInputPos_zero, add_zero, st_r, hp1, hp2,
      ← hec1, ← hec2]
  refine ⟨dist, ?_, fun k hk => ?_⟩
  · rw [Function.iterate_succ_apply', hwalk.1, hstep1]
  · by_cases hk1 : k ≤ dist
    · obtain ⟨io'', hio'', hwk⟩ := hwalk.2 k hk1
      exact ⟨0, by decide, io'', hio'', hwk⟩
    · obtain rfl : k = dist + 1 := by omega
      exact ⟨1, le_rfl, (run dF xF r).inputPos, hpos_r', by
        rw [Function.iterate_succ_apply', hwalk.1, hstep1]⟩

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
              cfgF := run dF xF uf
              inOff := io'
              cur := (emitCount dF xF st.yPos uf).2
              count := (emitCount dF xF st.yPos uf).1 },
           none, ⟨io', by omega⟩, catTape, catPos⟩ ∧
      ∀ k ≤ Tr, ∃ j ≤ uf, ∃ (io : ℕ) (hio : io ≤ w.length + 1),
        ((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some st, none, ⟨st.inOff, by dsimp only [w]; omega⟩, catTape, catPos⟩ =
            ⟨some { st with
                cfgF := run dF xF j
                inOff := io
                cur := (emitCount dF xF st.yPos j).2
                count := (emitCount dF xF st.yPos j).1 },
             none, ⟨io, by omega⟩, catTape, catPos⟩ := by
  intro w xF
  have hmain : ∀ r ≤ uf, ∃ (Tr io' : ℕ) (hio' : io' ≤ w.length + 1),
      ((reduceStepMachine dF dB pB).macroStep w)^[Tr]
        ⟨some st, none, ⟨st.inOff, by dsimp only [w]; omega⟩, catTape, catPos⟩ =
          ⟨some { st with
              cfgF := run dF xF r
              inOff := io'
              cur := (emitCount dF xF st.yPos r).2
              count := (emitCount dF xF st.yPos r).1 },
           none, ⟨io', by omega⟩, catTape, catPos⟩ ∧
      ∀ k ≤ Tr, ∃ j ≤ r, ∃ (io : ℕ) (hio : io ≤ w.length + 1),
        ((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some st, none, ⟨st.inOff, by dsimp only [w]; omega⟩, catTape, catPos⟩ =
            ⟨some { st with
                cfgF := run dF xF j
                inOff := io
                cur := (emitCount dF xF st.yPos j).2
                count := (emitCount dF xF st.yPos j).1 },
             none, ⟨io, by omega⟩, catTape, catPos⟩ := by
    intro r
    induction r with
    | zero =>
      intro _
      have hs : ({ st with
          cfgF := run dF xF 0
          inOff := st.inOff
          cur := (emitCount dF xF st.yPos 0).2
          count := (emitCount dF xF st.yPos 0).1 } : ReduceSimState) = st := by
        cases st
        simp only [emitCount, List.range_zero, List.map_nil, List.foldl_nil, run]
        congr 1 <;> first | exact hst_cfgF.symm | exact hst_cur.symm | exact hst_cnt.symm
      refine ⟨0, st.inOff, hst_io, ?_, fun k hk => ?_⟩
      · rw [Function.iterate_zero_apply, hs]
      · obtain rfl : k = 0 := by omega
        exact ⟨0, le_rfl, st.inOff, hst_io, by rw [Function.iterate_zero_apply, hs]⟩
    | succ r ih =>
      intro hr
      obtain ⟨Tr, io, hio, hTr, hpre⟩ := ih (by omega)
      obtain ⟨dist, hstep, hstep_pre⟩ := macroStep_recomputeF_step (encA := encA) dF dB pB a r io
        (hnhF r (by omega)) (hinvPos r (by omega)) st hst_ph hst_cfgB hio catTape catPos
      refine ⟨Tr + (dist + 1), (run dF xF r).inputPos, hinvPos r (by omega), ?_, fun k hk => ?_⟩
      · rw [Nat.add_comm Tr (dist + 1), Function.iterate_add_apply, hTr, hstep]
      · by_cases hk0 : k ≤ Tr
        · obtain ⟨j, hj, io', hio', hkj⟩ := hpre k hk0
          exact ⟨j, by omega, io', hio', hkj⟩
        · obtain ⟨j, hj, io', hio', hkj⟩ := hstep_pre (k - Tr) (by omega)
          refine ⟨r + j, by omega, io', hio', ?_⟩
          rw [show k = (k - Tr) + Tr by omega, Function.iterate_add_apply, hTr, hkj]
  exact hmain uf le_rfl

private theorem macroStep_simB_inSym {kB : ℕ} {StateB : Type}
    {dF : Desc} {xF : List ℕ} {wB : List Bool} {uf yPos : ℕ}
    (hy : ((List.range uf).map fun j => (step dF xF (run dF xF j)).2.toList).flatten =
      wB.map eBit)
    (cB : Cfg (kB + 1) Bool StateB wB) (hyPos : yPos = cB.inputPos.val) :
    let ec := emitCount dF xF yPos uf
    (if yPos = 0 || decide (ec.1 ≠ 0) then none else some (decide (ec.2 ≠ 0))) =
      cB.inputSymbol := by
  intro ec
  have hinSym := inputSymbol_emitCount (dF := dF) (xF := xF) (y := wB.map eBit)
    (uf := uf) (p := yPos) hy
  have hi_val : inputSymbol (wB.map eBit) yPos = cB.inputSymbol.map eBit := by
    rw [hyPos]
    simpa [Cfg.inputSymbol_map] using inputSymbol_val (cB.map (Function.Embedding.refl _) eBit)
  rw [hi_val] at hinSym
  have hemit : (if yPos = 0 ∨ ec.1 ≠ 0 then none else some (decide (ec.2 ≠ 0))) =
      cB.inputSymbol := by
    change (if yPos = 0 ∨ ec.1 ≠ 0 then none else some ec.2) = cB.inputSymbol.map eBit at hinSym
    cases hcs : cB.inputSymbol with
    | none =>
      simp only [hcs, Option.map_none] at hinSym
      split_ifs at hinSym with h0
      simp [h0]
    | some b =>
      simp only [hcs, Option.map_some] at hinSym
      split_ifs at hinSym with h0
      have hne : ec.2 = eBit b := Option.some.inj hinSym
      simp only [h0, ↓reduceIte, hne]
      cases b <;> rfl
  simpa [Bool.or_eq_true, decide_eq_true_iff] using hemit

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
  · have hsome0 := hhcB_t.2.2 catPos
    simp only [hbd, and_self, ↓reduceIte] at hsome0
    obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp hsome0
    have hsome1 : (cB'.workTapes (Fin.last kB) catPos).isSome = true := by
      have h := hhcB_t1.2.2 catPos
      simp only [hbd, and_self, ↓reduceIte] at h
      exact h
    rw [hcB'_eq, Action.apply_workTapes_eq_ite, ← hcatP] at hsome1
    simp only [↓reduceIte] at hsome1
    by_cases hzc : z = catPos
    · subst hzc
      simp only [hbd, ↓reduceIte]
      have hct := hcatT z
      simp only [hbd, and_self, ↓reduceIte, hb0] at hct
      have hrf_eq : rawFlip = match some b0, (act.workTapes (Fin.last kB)).1.getD (some b0) with
          | some b, some b' => b != b'
          | _, _ => false := by
        dsimp only [rawFlip]
        rw [← hcatP, hb0]
      rcases hw : (act.workTapes (Fin.last kB)).1 with _ | (_ | b1)
      · have hrf_f : rawFlip = false := by
          rw [hrf_eq, hw]
          cases b0 <;> rfl
        simp [hrf_f, hct, hb0]
      · simp [act, hw] at hsome1
      · by_cases heqb : b0 = b1
        · subst heqb
          have hrf_f : rawFlip = false := by
            rw [hrf_eq, hw]
            cases b0 <;> rfl
          simp [hrf_f, hct]
        · have hrf_t : rawFlip = true := by
            rw [hrf_eq, hw]
            cases b0 <;> cases b1 <;> first | rfl | exact absurd rfl heqb
          simp only [hrf_t, and_self, decide_true, Bool.and_true, ↓reduceIte, flipCell,
            Function.update_self, hct, Option.getD_some]
          cases b0 <;> cases b1 <;> first | rfl | exact absurd rfl heqb
    · have hlhs : (if rawFlip && decide (0 ≤ catPos ∧ catPos < cY) then
          flipCell catTape catPos else catTape) z = catTape z := by
        split_ifs
        · simp [flipCell, hzc]
        · rfl
      rw [hlhs, hcatT z]
      simp [hzc]
  · simp only [hbd, decide_false, Bool.and_false]
    have hne_bd : ∀ z : ℤ, 0 ≤ z ∧ z < (cY : ℤ) → z ≠ catPos := fun z hz heq => hbd (heq ▸ hz)
    have hct := hcatT z
    by_cases hzc : 0 ≤ z ∧ z < (cY : ℤ)
    · simp [hzc, hne_bd z hzc, hct]
    · simp [hzc, hct]

private theorem macroStep_simB_step_pos {kB : ℕ} {StateB : Type} {wB : List Bool} {cY : ℕ}
    {cB cB' : Cfg (kB + 1) Bool StateB wB} {act : Action (kB + 1) Bool StateB}
    (hcB'_eq : cB' = act.apply cB)
    (hhcB_t : IsBinaryCatalytic cY (cB.workTapes (Fin.last kB)) (cB.workTapePos (Fin.last kB)))
    (hhcB_t1 : IsBinaryCatalytic cY (cB'.workTapes (Fin.last kB)) (cB'.workTapePos (Fin.last kB)))
    {yPos catPosP1 : ℕ} {outBit : Option Bool} {catPos : ℤ}
    (hst_yPos : yPos = cB.inputPos.val)
    (hst_cp1 : catPosP1 = (cB.workTapePos (Fin.last kB) + 1).toNat)
    (hst_out : outBit = cB.output.getLast?)
    (hcatP : catPos = cB.workTapePos (Fin.last kB)) :
    let cdir := signToStepDir (act.workTapes (Fin.last kB)).2
    let idir := signToStepDir act.inputTape
    moveInPos wB.length yPos idir = cB'.inputPos.val ∧
    catPos + cdir.toInt = cB'.workTapePos (Fin.last kB) ∧
    moveCatPos catPosP1 cdir = (cB'.workTapePos (Fin.last kB) + 1).toNat ∧
    (if act.output.isSome then act.output else outBit) = cB'.output.getLast? := by
  intro cdir idir
  have hyPos' : moveInPos wB.length yPos idir = cB'.inputPos.val := by
    have hlt_in := cB.inputPos.isLt
    rw [hst_yPos, hcB'_eq, Action.apply_inputPos, val_moveInputPos_eq_moveInputPosNat]
    rcases hd : act.inputTape with _ | _ | _ <;>
      simp [idir, moveInPos, signToStepDir, moveInputPosNat, hd] <;> omega
  have hcatPos' : catPos + cdir.toInt = cB'.workTapePos (Fin.last kB) := by
    rw [hcatP, hcB'_eq, Action.apply_workTapePos, signToStepDir_toInt]
  have hcp1' : moveCatPos catPosP1 cdir = (cB'.workTapePos (Fin.last kB) + 1).toNat := by
    rw [← hcatPos', hst_cp1, ← hcatP]
    have hg0 := hhcB_t.1
    have hg1 := hhcB_t1.1
    rw [← hcatP] at hg0
    rw [← hcatPos'] at hg1
    dsimp only [cdir] at hg1 ⊢
    rcases hd : (act.workTapes (Fin.last kB)).2 with _ | _ | _ <;>
      simp [moveCatPos, signToStepDir, StepDir.toInt, hd] at hg1 ⊢ <;> omega
  have hout' : (if act.output.isSome then act.output else outBit) = cB'.output.getLast? := by
    rw [hst_out, hcB'_eq, Action.apply_output]
    rcases act.output with _ | b <;> simp
  exact ⟨hyPos', hcatPos', hcp1', hout'⟩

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
    (hst_ph : st.phase = true) (hst_yLen : st.yLen = wB.length)
    (hst_yPos : st.yPos = (tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).inputPos.val)
    (hst_cY : st.cY = cY)
    (hst_cp1 : st.catPosP1 =
      ((tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).workTapePos (Fin.last kB) + 1).toNat)
    (hmB : MatchCfgB eSB tmB sB wB (τ.take cY) t st.cfgB)
    (hio' : io' ≤ (encA a).length + 1)
    (hst_out : st.outBit = (tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).output.getLast?)
    (hcatT : ∀ z, catTape z =
      if 0 ≤ z ∧ z < cY then
        (tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).workTapes (Fin.last kB) z
      else catalyticTape τ z)
    (hcatP : catPos = (tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).workTapePos (Fin.last kB)) :
    let dB := desc eSB Fin.valEmbedding (stripCatTM tmB)
    let w := encA a
    let xF := w.map eBit
    let ec := emitCount dF xF st.yPos uf
    let st_mid : ReduceSimState :=
      { st with cfgF := run dF xF uf, inOff := io', cur := ec.2, count := ec.1 }
    let cB' := tmB.step^[t + 1] (catalyticInit tmB wB (τ.take cY))
    ∃ st' catTape' catPos',
      st'.inOff = io' ∧
      (reduceStepMachine dF dB pB).macroStep w
        ⟨some st_mid, none, ⟨io', by dsimp only [w]; omega⟩, catTape, catPos⟩ =
          ⟨some st', none, ⟨io', by dsimp only [w]; omega⟩, catTape', catPos'⟩ ∧
      st'.phase = true ∧ st'.yLen = wB.length ∧ st'.yPos = cB'.inputPos.val ∧ st'.cY = cY ∧
      st'.catPosP1 = (cB'.workTapePos (Fin.last kB) + 1).toNat ∧
      MatchCfgB eSB tmB sB wB (τ.take cY) (t + 1) st'.cfgB ∧
      st'.cfgF = init dF ∧ st'.cur = 0 ∧ st'.count = st'.yPos ∧
      st'.outBit = cB'.output.getLast? ∧
      (∀ z, catTape' z =
        if 0 ≤ z ∧ z < cY then cB'.workTapes (Fin.last kB) z else catalyticTape τ z) ∧
      catPos' = cB'.workTapePos (Fin.last kB) := by
  intro dB w xF ec st_mid cB'
  have hbNone : st.cfgB.state.isNone = false := by
    rw [hmB.state, hq]
    rfl
  let cB := tmB.step^[t] (catalyticInit tmB wB (τ.take cY))
  let act := tmB.tr qB cB.inputSymbol cB.workTapeSymbols
  have hcB'_eq : cB' = act.apply cB := by
    dsimp only [cB', cB, act]
    rw [Function.iterate_succ_apply', step_of_state hq]
  have hhcB_t := hcB t
  have hhcB_t1 := hcB (t + 1)
  have hinBounds : (decide (1 ≤ st_mid.catPosP1) && decide (st_mid.catPosP1 ≤ st_mid.cY)) =
      decide (0 ≤ catPos ∧ catPos < cY) := by
    rw [Bool.eq_iff_iff]
    simp only [st_mid, Bool.and_eq_true, decide_eq_true_eq, hst_cp1, hst_cY, ← hcatP]
    have hge := hhcB_t.1
    rw [← hcatP] at hge
    omega
  have hcatSym_eq : (if decide (1 ≤ st_mid.catPosP1) && decide (st_mid.catPosP1 ≤ st_mid.cY) then
      catTape catPos else none) = cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)) := by
    rw [hinBounds, ← hcatP]
    have hct := hcatT catPos
    by_cases h : 0 ≤ catPos ∧ catPos < cY
    · simp [h, hct, cB]
    · have hctB := hhcB_t.2.2 catPos
      simp only [h, ↓reduceIte] at hctB
      simp [h, hctB, cB]
  have hinSymB_eq := macroStep_simB_inSym hy cB hst_yPos
  obtain ⟨hm', hres2⟩ := matchCfgB_step eSB tmB sB wB (τ.take cY) hsB hmB hq
  have hcode : (encodeIn9FinSym ((if st_mid.yPos = 0 || decide (st_mid.count ≠ 0) then none
      else some (decide (st_mid.cur ≠ 0))), catTape catPos,
        decide (1 ≤ st_mid.catPosP1) && decide (st_mid.catPosP1 ≤ st_mid.cY))) =
      some (encodeIn9 cB.inputSymbol
        (cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)))).val := by
    simp only [encodeIn9FinSym]
    rw [hinSymB_eq, hcatSym_eq]
  let rawFlip := match cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)),
      (act.workTapes (Fin.last kB)).1.getD
        (cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB))) with
    | some b, some b' => b != b'
    | _, _ => false
  let cdir := signToStepDir (act.workTapes (Fin.last kB)).2
  let idir := signToStepDir act.inputTape
  have hact_code :
      (stepWith dB st.cfgB (some (encodeIn9 cB.inputSymbol
        (cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)))).val)).2.getD 0 =
        (encodeAction54 act.output rawFlip cdir idir).val := by
    have hres2' : (stepWith dB st.cfgB (some (encodeIn9 cB.inputSymbol
        (cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)))).val)).2 =
        some (encodeAction54 act.output rawFlip cdir idir).val := hres2
    rw [hres2']
    rfl
  have hflip_dec :
      decide (((encodeAction54 act.output rawFlip cdir idir).val / 9) % 2 = 1) = rawFlip := by
    rw [encodeAction54_div9_mod2]
    cases rawFlip <;> rfl
  let st_next : ReduceSimState :=
    { st with
      yPos := moveInPos wB.length st.yPos idir
      catPosP1 := moveCatPos st.catPosP1 cdir
      cfgB := (stepWith dB st.cfgB (some (encodeIn9 cB.inputSymbol
        (cB.workTapes (Fin.last kB) (cB.workTapePos (Fin.last kB)))).val)).1
      cfgF := init dF
      inOff := io'
      cur := 0
      count := moveInPos wB.length st.yPos idir
      outBit := if act.output.isSome then act.output else st.outBit }
  have hstepB : (reduceStepMachine dF dB pB).macroStep w
      ⟨some st_mid, none, ⟨io', by dsimp only [w]; omega⟩, catTape, catPos⟩ =
      ⟨some st_next, none, ⟨io', by dsimp only [w]; omega⟩,
       if rawFlip && decide (0 ≤ catPos ∧ catPos < cY) then flipCell catTape catPos else catTape,
       catPos + cdir.toInt⟩ := by
    have hfSome_f : st_mid.cfgF.state.isSome = false := by
      dsimp only [st_mid, xF, w]
      simp [hhF]
    simp only [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, stepSimB,
      show st_mid.phase = true from hst_ph, show st_mid.cfgB.state.isNone = false from hbNone,
      Bool.false_eq_true, ↓reduceIte, hfSome_f]
    simp only [st_mid] at hcode hinBounds ⊢
    rw [hcode, hact_code]
    simp only [encodeAction54_mod3, encodeAction54_div3_mod3, encodeAction54_div18,
      codeToStepDir_stepDirCode, codeOptBool_optBoolCode, hflip_dec, hinBounds, hst_yLen, hst_ph,
      StepDir.toSign, StepDir.toInt, moveInputPos_zero, st_next]
  obtain ⟨hyPos', hcatPos', hcp1', hout'⟩ :=
    macroStep_simB_step_pos hcB'_eq hhcB_t hhcB_t1 hst_yPos hst_cp1 hst_out hcatP
  exact ⟨st_next, _, _, rfl, hstepB, hst_ph, hst_yLen, hyPos', hst_cY, hcp1', hm', rfl, rfl, rfl,
    hout', macroStep_simB_catTape tmB τ cY cB cB' hcB'_eq hhcB_t hhcB_t1 catTape catPos hcatT hcatP,
    hcatPos'⟩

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
    (hst_ph : st.phase = true) (hst_yLen : st.yLen = wB.length)
    (hst_yPos : st.yPos = (tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).inputPos.val)
    (hst_cY : st.cY = cY)
    (hst_cp1 : st.catPosP1 =
      ((tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).workTapePos (Fin.last kB) + 1).toNat)
    (hmB : MatchCfgB eSB tmB sB wB (τ.take cY) t st.cfgB)
    (hst_cfgF : st.cfgF = init dF) (hst_io : st.inOff ≤ (encA a).length + 1)
    (hst_cur : st.cur = 0) (hst_cnt : st.count = st.yPos)
    (hst_out : st.outBit = (tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).output.getLast?)
    (hcatT : ∀ z, catTape z =
      if 0 ≤ z ∧ z < cY then
        (tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).workTapes (Fin.last kB) z
      else catalyticTape τ z)
    (hcatP : catPos = (tmB.step^[t] (catalyticInit tmB wB (τ.take cY))).workTapePos (Fin.last kB)) :
    let dB := desc eSB Fin.valEmbedding (stripCatTM tmB)
    let w := encA a
    let xF := w.map eBit
    let cB' := tmB.step^[t + 1] (catalyticInit tmB wB (τ.take cY))
    ∃ Tstep st' catTape' catPos', ∃ (_hio' : st'.inOff ≤ w.length + 1), 0 < Tstep ∧
      ((reduceStepMachine dF dB pB).macroStep w)^[Tstep]
        ⟨some st, none, ⟨st.inOff, by dsimp only [w]; omega⟩, catTape, catPos⟩ =
          ⟨some st', none, ⟨st'.inOff, by omega⟩, catTape', catPos'⟩ ∧
      st'.phase = true ∧ st'.yLen = wB.length ∧ st'.yPos = cB'.inputPos.val ∧ st'.cY = cY ∧
      st'.catPosP1 = (cB'.workTapePos (Fin.last kB) + 1).toNat ∧
      MatchCfgB eSB tmB sB wB (τ.take cY) (t + 1) st'.cfgB ∧
      st'.cfgF = init dF ∧ st'.cur = 0 ∧ st'.count = st'.yPos ∧
      st'.outBit = cB'.output.getLast? ∧
      (∀ z, catTape' z =
        if 0 ≤ z ∧ z < cY then cB'.workTapes (Fin.last kB) z else catalyticTape τ z) ∧
      catPos' = cB'.workTapePos (Fin.last kB) ∧
      ∀ k < Tstep, ∃ stk,
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some st, none, ⟨st.inOff, by dsimp only [w]; omega⟩, catTape, catPos⟩).state =
          some stk ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some st, none, ⟨st.inOff, by dsimp only [w]; omega⟩, catTape, catPos⟩).out = none ∧
        (((reduceStepMachine dF dB pB).macroStep w)^[k]
          ⟨some st, none, ⟨st.inOff, by dsimp only [w]; omega⟩, catTape, catPos⟩).catPos =
          catPos ∧
        stk.phase = true ∧ stk.yLen = wB.length ∧ stk.yPos = st.yPos ∧ stk.cY = cY ∧
        stk.catPosP1 = st.catPosP1 ∧ stk.cfgB = st.cfgB ∧
        (∃ j ≤ uf, stk.cfgF = run dF xF j) ∧
        stk.inOff ≤ w.length + 1 ∧ stk.cur ≤ 1 ∧ stk.count ≤ st.yPos := by
  intro dB w xF cB'
  have hst_cfgB : st.cfgB.state.isSome = true := by
    rw [hmB.state, hq]
    rfl
  obtain ⟨Tr, io', hio', hrec, hrec_pre⟩ :=
    macroStep_recomputeF dF dB pB a uf hnhF hinvPos st hst_ph hst_cfgB hst_cfgF
      hst_cur hst_cnt hst_io catTape catPos
  obtain ⟨st_next, catT', catP', hst_io', hstepB, hph', hyL', hyP', hcY', hcp1', hm', hcfgF',
      hcur', hcnt', hout', hcatTape', hcatPos'⟩ :=
    macroStep_simB_step_core eSB tmB dF pB a wB τ sB cY uf io' hhF hy hsB hcB t hq st catTape
      catPos hst_ph hst_yLen hst_yPos hst_cY hst_cp1 hmB hio' hst_out hcatT hcatP
  refine ⟨Tr + 1, st_next, catT', catP', hst_io'.symm ▸ hio', by omega, ?_, hph', hyL', hyP', hcY',
    hcp1', hm', hcfgF', hcur', hcnt', hout', hcatTape', hcatPos', fun k hk => ?_⟩
  · rw [Function.iterate_succ_apply', hrec, hstepB]
    simp only [hst_io']
  · obtain ⟨j, hj, io_k, hio_k, hkj⟩ := hrec_pre k (by omega)
    have hle := emitScan_le ((List.range j).map fun i => (step dF xF (run dF xF i)).2)
      (fun o ho => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
        exact emit_mem_le_one (by have := List.mem_range.mp hi; omega) hy)
      st.yPos 0 (Nat.zero_le _) fun _ => rfl
    rw [hkj]
    exact ⟨_, rfl, rfl, rfl, hst_ph, hst_yLen, hst_yPos ▸ rfl, hst_cY, hst_cp1 ▸ rfl, rfl,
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
  have hcardV : ∀ i, (V i).card = 2 * sB + 1 := fun i => by
    simp only [V, Int.card_Icc]
    omega
  have hS : ∑ i ∈ Finset.range kB, (V i).card ≤ kB * (2 * sB + 1) := by
    simp [hcardV]
  have hle := length_eCfg_le_of_covered hm.inv hm.wtLen
    (fun i hi => hm.covered ⟨i, hi⟩)
    (fun i hi => by
      rw [hcardV i, hm.head ⟨i, hi⟩]
      have := hsB_all t ⟨i, hi⟩
      omega) hS
  have hK_le : kB * (2 * sB + 1) ≤ kB * (2 * Ks + 1) * L := by
    calc kB * (2 * sB + 1) ≤ kB * (2 * (Ks * L) + L) :=
          Nat.mul_le_mul_left kB (Nat.add_le_add (Nat.mul_le_mul_left 2 hsB_le) h1L)
      _ = kB * (2 * Ks + 1) * L := by ring
  have h_const : cfgSpaceBound (descLen dB) 1 kB (kB * (2 * sB + 1)) ≤ cB_const * L := by
    have h1 : 2 * descLen dB + 3 + 2 * (encNat 2).length + 1 ≤
        (2 * descLen dB + 3 + 2 * (encNat 2).length + 1) * L :=
      Nat.le_mul_of_pos_right _ h1L
    have h2 := Nat.mul_le_mul_left (3 * (2 * descLen dB + 5) * 2) hK_le
    have hkB : kB ≤ kB * L := Nat.le_mul_of_pos_right _ h1L
    have hcB_expand : cB_const * L = (2 * descLen dB + 3 + 2 * (encNat 2).length + 1) * L +
        3 * (2 * descLen dB + 5) * 2 * (kB * (2 * Ks + 1) * L) + kB * L +
        (eCfg (init dB)).length * L := by
      dsimp only [cB_const]
      ring
    dsimp only [cfgSpaceBound]
    rw [show (1 + 1 : ℕ) = 2 from rfl]
    omega
  exact hle.trans h_const

private theorem reduceSim_cfgF_bound {kF : ℕ} {StateF : Type} [Fintype StateF]
    (eSF : StateF ↪ ℕ) (tmF : MultiTapeTM kF Bool StateF) (cF : ℕ) (w : List Bool)
    (hsp : tmF.RunsInSpace w (cF * (Nat.log2 w.length + 1))) (r : ℕ) :
    let dF := desc eSF eBit tmF
    let cF_const := 2 * descLen dF + 3 + 4 + 1 + 3 * (2 * descLen dF + 5) * 2 * cF + dF.tapes
    (eCfg (run dF (w.map eBit) r)).length ≤ cF_const * (Nat.log2 w.length + 1) := by
  intro dF cF_const
  let xF := w.map eBit
  let L := Nat.log2 w.length + 1
  have h1L : 1 ≤ L := by dsimp only [L]; omega
  have hle := length_eCfg_le_space dF xF r
  have hsim : simSpace dF xF r ≤ cF * L := by
    simpa [dF, xF, L] using (simSpace_desc eSF eBit tmF w r).le.trans (RunsInSpace.space_le hsp r)
  have hlenN : (encNat (xF.length + 1)).length ≤ L + 1 := by
    simpa [xF, L] using
      length_encNat_le_log2_add_two (j := w.length + 1) (N := w.length) le_rfl
  have hbase : 2 * descLen dF + 3 + 2 * (encNat (xF.length + 1)).length + 1 +
      3 * (2 * descLen dF + 5) * 2 * simSpace dF xF r + dF.tapes ≤ cF_const * L := by
    have h_mul : 2 * (encNat (xF.length + 1)).length ≤ 4 * L := by omega
    have h1 : 2 * descLen dF + 3 ≤ (2 * descLen dF + 3) * L := Nat.le_mul_of_pos_right _ h1L
    have h2 := Nat.mul_le_mul_left (3 * (2 * descLen dF + 5) * 2) hsim
    have h3 : dF.tapes ≤ dF.tapes * L := Nat.le_mul_of_pos_right _ h1L
    have hcF_expand : cF_const * L = (2 * descLen dF + 3) * L + 4 * L + 1 * L +
        3 * (2 * descLen dF + 5) * 2 * (cF * L) + dF.tapes * L := by
      dsimp only [cF_const]
      ring
    omega
  exact hle.trans hbase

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
  have h1L : 1 ≤ L := by dsimp only [L]; omega
  have h1pL : 1 ≤ (wLen + 1) ^ dF_len := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1pX : 1 ≤ (wLen + 1) ^ DX := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hyB_succ : yLen + 1 ≤ (cF_len + 1) * (wLen + 1) ^ dF_len := by
    calc yLen + 1 ≤ cF_len * (wLen + 1) ^ dF_len + (wLen + 1) ^ dF_len :=
          Nat.add_le_add hyLen_le h1pL
      _ = (cF_len + 1) * (wLen + 1) ^ dF_len := by ring
  have hcY_succ : cY + 1 ≤ (AX + 1) * (wLen + 1) ^ DX := by
    calc cY + 1 ≤ AX * (wLen + 1) ^ DX + (wLen + 1) ^ DX := Nat.add_le_add hcY_le h1pX
      _ = (AX + 1) * (wLen + 1) ^ DX := by ring
  have hyLen_e : (encNat st.yLen).length ≤ cLen * L :=
    length_encNat_le_of_le_mul_pow (hyL.trans hyLen_le)
  have hyPos_e : (encNat st.yPos).length ≤ cLen1 * L :=
    length_encNat_le_of_le_mul_pow (hyP.trans hyB_succ)
  have hcY_e : (encNat st.cY).length ≤ cCX * L :=
    length_encNat_le_of_le_mul_pow (hcy.trans hcY_le)
  have hcp_e : (encNat st.catPosP1).length ≤ cCX1 * L :=
    length_encNat_le_of_le_mul_pow (hcp.trans hcY_succ)
  have hio_e : (encNat st.inOff).length ≤ 2 * L :=
    (length_encNat_le_log2_add_two hio).trans (by dsimp only [L]; omega)
  have hcur_e : (encNat st.cur).length ≤ L :=
    (length_encNat_le_log2 hcur).trans (by dsimp only [L]; simp)
  have hcnt_e : (encNat st.count).length ≤ cLen1 * L :=
    length_encNat_le_of_le_mul_pow ((hcnt.trans (by omega)).trans hyB_succ)
  have h4_le : (4 : ℕ) ≤ 4 * L := Nat.le_mul_of_pos_right 4 h1L
  have h2_le : (2 : ℕ) ≤ 2 * L := Nat.le_mul_of_pos_right 2 h1L
  have h16_le : (16 : ℕ) ≤ 16 * L := Nat.le_mul_of_pos_right 16 h1L
  have hcL_eq : cL * L = 2 * (cLen * L) + 2 * (cLen1 * L) + 2 * (cCX * L) +
      2 * (cCX1 * L) + 2 * (cB_const * L) + 2 * (cF_const * L) + 4 * L + 2 * L +
      2 * (cLen1 * L) + 16 * L := by
    dsimp only [cL]
    ring
  have hlen_st := length_eReduceState_le st
  change (eCfg st.cfgB).length ≤ cB_const * L at hcfgB_e
  change (eCfg st.cfgF).length ≤ cF_const * L at hcfgF_e
  change (eReduceState st).length ≤ cL * L
  omega

private theorem reduceSim_cfgB_pos_le {kB : ℕ} {StateB : Type} {yB : List Bool} {cY : ℕ}
    {c : Cfg (kB + 1) Bool StateB yB}
    (hc : IsBinaryCatalytic cY (c.workTapes (Fin.last kB)) (c.workTapePos (Fin.last kB))) :
    c.inputPos.val ≤ yB.length + 1 ∧ (c.workTapePos (Fin.last kB) + 1).toNat ≤ cY + 1 := by
  have hi := c.inputPos.isLt
  have hp := hc.2.1
  omega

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
    let cB0 := catalyticInit tmB yB (τ.take cY)
    ∀ t ≤ Th, ∃ Tt st_t catT_t catP_t, ∃ (_hio_t : st_t.inOff ≤ w.length + 1),
      ((reduceStepMachine dF dB pB).macroStep w)^[Tt]
        ((reduceStepMachine dF dB pB).initCfg w τ) =
        ⟨some st_t, none, ⟨st_t.inOff, by omega⟩, catT_t, catP_t⟩ ∧
      st_t.phase = true ∧ st_t.yLen = yB.length ∧
      st_t.yPos = (tmB.step^[t] cB0).inputPos.val ∧ st_t.cY = cY ∧
      st_t.catPosP1 = ((tmB.step^[t] cB0).workTapePos (Fin.last kB) + 1).toNat ∧
      MatchCfgB eSB tmB sB yB (τ.take cY) t st_t.cfgB ∧
      st_t.cfgF = init dF ∧ st_t.cur = 0 ∧
      st_t.count = st_t.yPos ∧ st_t.outBit = (tmB.step^[t] cB0).output.getLast? ∧
      (∀ z, catT_t z = if 0 ≤ z ∧ z < cY then (tmB.step^[t] cB0).workTapes (Fin.last kB) z
        else catalyticTape τ z) ∧
      catP_t = (tmB.step^[t] cB0).workTapePos (Fin.last kB) ∧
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
  intro dB w cB0 t
  induction t with
  | zero =>
    intro _
    refine ⟨T₀, _, catalyticTape τ, 0, hio0, hph0_end, rfl, rfl,
      by simp [cB0, catalyticInit], rfl, by simp [cB0, catalyticInit],
      matchCfgB_zero eSB tmB sB yB (τ.take cY), rfl, rfl, rfl,
      by simp [cB0, catalyticInit], fun z => ?_, by simp [cB0, catalyticInit],
      fun k hk => ?_, fun k hk => ?_⟩
    · split_ifs with hz
      · simp [cB0, catalyticInit, catalyticTape_take τ hcY_le z, hz]
      · rfl
    · obtain ⟨st, hs, ho, _, hlen⟩ := hph0_pre k hk
      exact ⟨st, hs, ho, hlen⟩
    · by_cases hlt : k < T₀
      · obtain ⟨_, _, _, hc, _⟩ := hph0_pre k hlt
        rw [hc]
        omega
      · obtain rfl : k = T₀ := by omega
        rw [hph0_end]
        dsimp only
        omega
  | succ t ih =>
    intro ht
    obtain ⟨Tt, st_t, catT_t, catP_t, hio_t, hTt, hph_t, hyL_t, hyP_t, hcY_t, hcp_t, hm_t,
      hcfgF_t, hcur_t, hcnt_t, hout_t, hcatT_t, hcatP_t, hpre_t, hpos_t⟩ := ih (by omega)
    obtain ⟨qB, hqB⟩ := hTh_min t (by omega)
    obtain ⟨Tstep, st', catT', catP', hio', hTs_pos, hTs_eq, hph', hyL', hyP', hcY', hcp', hm',
      hcfgF', hcur', hcnt', hout', hcatT', hcatP', hpre'⟩ :=
      macroStep_simB_step eSB tmB dF pB a yB τ sB cY uf hnhF hhF hyF hinvPosF hsB_all hcB_all
        t hqB st_t catT_t catP_t hph_t hyL_t hyP_t hcY_t hcp_t hm_t hcfgF_t hio_t hcur_t hcnt_t
        hout_t hcatT_t hcatP_t
    refine ⟨Tt + Tstep, st', catT', catP', hio', ?_, hph', hyL', hyP', hcY', hcp', hm', hcfgF',
      hcur', hcnt', hout', hcatT', hcatP', fun k hk => ?_, fun k hk => ?_⟩
    · rw [Nat.add_comm Tt Tstep, Function.iterate_add_apply, hTt, hTs_eq]
    · by_cases hk0 : k < Tt
      · exact hpre_t k hk0
      · obtain ⟨stk, hst_k, hout_k, _, _, hyLk, hyPk, hcYk, hcpk, hcfgBk, hcfgFk,
          hiok, hcurk, hcntk⟩ := hpre' (k - Tt) (by omega)
        rw [show k = (k - Tt) + Tt by omega, Function.iterate_add_apply, hTt]
        obtain ⟨hyB_pos, hcp_le⟩ := reduceSim_cfgB_pos_le (c := tmB.step^[t] cB0) (hcB_all t)
        exact ⟨stk, hst_k, hout_k, hstate_bound t stk hyLk.le (by omega) (by omega) (by omega)
          (hcfgBk ▸ hm_t) hcfgFk hiok hcurk (by omega)⟩
    · by_cases hk0 : k ≤ Tt
      · exact hpos_t k hk0
      · by_cases hk1 : k < Tt + Tstep
        · obtain ⟨_, _, _, hc_k, _⟩ := hpre' (k - Tt) (by omega)
          rw [show k = (k - Tt) + Tt by omega, Function.iterate_add_apply, hTt, hc_k, hcatP_t]
          exact ⟨(hcB_all t).1, (hcB_all t).2.1.trans (Int.ofNat_le.mpr hcY_le_pX)⟩
        · obtain rfl : k = Tt + Tstep := by omega
          rw [Nat.add_comm Tt Tstep, Function.iterate_add_apply, hTt, hTs_eq]
          dsimp only
          rw [hcatP']
          exact ⟨(hcB_all (t + 1)).1, (hcB_all (t + 1)).2.1.trans (Int.ofNat_le.mpr hcY_le_pX)⟩

private theorem reduceSim_halts_from_phase1 {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β} {kB : ℕ} {StateB : Type} [Fintype StateB]
    (eSB : StateB ↪ ℕ) (tmB : MultiTapeTM (kB + 1) Bool StateB)
    (dF : Desc) (pB pX : Polynomial ℕ) (f : α → β) (a : α) (τ : List Bool)
    (sB cY cL TB Tfin : ℕ) (st_f : ReduceSimState) (catT_f : ℤ → Option Bool) (catP_f : ℤ)
    (hiff : a ∈ A ↔ f a ∈ B) (hcY_le_pX : cY ≤ pX.eval (encA a).length) (hcY_le : cY ≤ τ.length)
    (hTB_cat : (tmB.step^[TB] (catalyticInit tmB (encB (f a)) (τ.take cY))).workTapes
      (Fin.last kB) = catalyticTape (τ.take cY))
    (hTB_out : (tmB.step^[TB] (catalyticInit tmB (encB (f a)) (τ.take cY))).output =
      [open scoped Classical in decide (f a ∈ B)])
    (hcB_all : ∀ t, IsBinaryCatalytic cY
      ((tmB.step^[t] (catalyticInit tmB (encB (f a)) (τ.take cY))).workTapes (Fin.last kB))
      ((tmB.step^[t] (catalyticInit tmB (encB (f a)) (τ.take cY))).workTapePos (Fin.last kB)))
    (Th : ℕ) (hTh_halt : (tmB.step^[Th] (catalyticInit tmB (encB (f a)) (τ.take cY))).state = none)
    (hTh_le : Th ≤ TB)
    (hio_f : st_f.inOff ≤ (encA a).length + 1)
    (hTfin : ((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).macroStep
        (encA a))^[Tfin]
        ((reduceStepMachine dF (desc eSB Fin.valEmbedding (stripCatTM tmB)) pB).initCfg
          (encA a) τ) =
      ⟨some st_f, none, ⟨st_f.inOff, by omega⟩, catT_f, catP_f⟩)
    (hph_f : st_f.phase = true)
    (hm_f : MatchCfgB eSB tmB sB (encB (f a)) (τ.take cY) Th st_f.cfgB)
    (hout_f : st_f.outBit =
      (tmB.step^[Th] (catalyticInit tmB (encB (f a)) (τ.take cY))).output.getLast?)
    (hcatT_f : ∀ z, catT_f z =
      if 0 ≤ z ∧ z < cY then
        (tmB.step^[Th] (catalyticInit tmB (encB (f a)) (τ.take cY))).workTapes (Fin.last kB) z
      else catalyticTape τ z)
    (hcatP_f : catP_f =
      (tmB.step^[Th] (catalyticInit tmB (encB (f a)) (τ.take cY))).workTapePos (Fin.last kB))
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
    have hstay : ∀ m : ℕ, tmB.step^[Th + m] cB0 = tmB.step^[Th] cB0 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, step_of_halt hTh_halt]
    simpa [Nat.add_sub_of_le hTh_le] using hstay (TB - Th)
  have hcb_none : st_f.cfgB.state.isNone = true := by
    have hst_eq := hm_f.state
    rw [show catalyticInit tmB (encB (f a)) (τ.take cY) = cB0 from rfl, hTh_halt] at hst_eq
    simp [hst_eq]
  have hhalt_step : (reduceStepMachine dF dB pB).macroStep w
      ⟨some st_f, none, ⟨st_f.inOff, by dsimp only [w]; omega⟩, catT_f, catP_f⟩ =
      ⟨none, some (st_f.outBit.getD false),
        ⟨st_f.inOff, by dsimp only [w]; omega⟩, catT_f, catP_f⟩ := by
    simp [CatalyticStepMachine.macroStep, reduceStepMachine, reduceStep, hph_f, hcb_none]
  have hcat_fin : catT_f = catalyticTape τ := by
    funext z
    rw [hcatT_f z, ← hTB_eq_Th, hTB_cat, catalyticTape_take τ hcY_le z]
    split_ifs <;> rfl
  open scoped Classical in
  have hout_fin : (st_f.outBit.getD false) = decide (a ∈ A) := by
    rw [hout_f, ← hTB_eq_Th, hTB_out]
    simp only [List.getLast?_singleton, Option.getD_some]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact hiff.symm
  refine ⟨Tfin + 1, fun k hk => ?_, fun k hk => ?_, ?_, ?_, ?_⟩
  · by_cases hk0 : k < Tfin
    · exact hpre_f k hk0
    · obtain rfl : k = Tfin := by omega
      rw [hTfin]
      exact ⟨st_f, rfl, rfl, hstf_len⟩
  · by_cases hk0 : k ≤ Tfin
    · exact hpos_f k hk0
    · obtain rfl : k = Tfin + 1 := by omega
      rw [Function.iterate_succ_apply', hTfin, hhalt_step]
      simpa [hcatP_f] using ⟨(hcB_all Th).1, (hcB_all Th).2.1.trans (Int.ofNat_le.mpr hcY_le_pX)⟩
  · rw [Function.iterate_succ_apply', hTfin, hhalt_step]
  · rw [Function.iterate_succ_apply', hTfin, hhalt_step]
    exact hcat_fin
  · rw [Function.iterate_succ_apply', hTfin, hhalt_step]
    simp [hout_fin]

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
  refine ⟨uf,
    fun r hr => Option.isSome_iff_ne_none.mpr ((run_desc_halted eSF tmF w huf_halt r).not.mpr
      (by omega)),
    (run_desc_halted eSF tmF w huf_halt uf).mpr le_rfl, ?_,
    fun r _ => by simpa [run, xF] using (inv_iterate dF xF r).1.inputPos⟩
  have h1 := simulate_desc_output eSF tmF w heval huf_halt
  have h2 : (simulate dF xF uf).1 =
      ((List.range uf).map fun j => (step dF xF (run dF xF j)).2.toList).flatten := by
    simp [simulate, stepOut_iterate_eq]
  simpa [h2, dF, xF] using h1

/-- **`Cslib.Complexity.CL` is closed under logspace many-one reductions.** -/
theorem LogSpaceReducible.mem_CL {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hAB : LogSpaceReducible encA encB A B) (hB : B ∈ CL encB) :
    A ∈ CL encA := by
  obtain ⟨f, hf, hiff⟩ := hAB
  obtain ⟨dB_sp, pB, _haddr, kB, StateB, hFinB, tmB, hdecB⟩ := hB
  obtain ⟨tF, cF, _, kF, StateF, hFinF, tmF, htmF⟩ := hf.exists_polyBounded_time
  obtain ⟨cF_len, dF_len, hcF_len⟩ := hf.polyBounded_length.exists_le
  let hFinF' := Fintype.ofFinite StateF
  let hFinB' := Fintype.ofFinite StateB
  obtain ⟨eSF_fn, heSF_inj⟩ := Countable.exists_injective_nat StateF
  obtain ⟨eSB_fn, heSB_inj⟩ := Countable.exists_injective_nat StateB
  let eSF : StateF ↪ ℕ := ⟨eSF_fn, heSF_inj⟩
  let eSB : StateB ↪ ℕ := ⟨eSB_fn, heSB_inj⟩
  let dF := desc eSF eBit tmF
  let dB := desc eSB Fin.valEmbedding (stripCatTM tmB)
  let pF : Polynomial ℕ := Polynomial.C cF_len * (Polynomial.X + 1) ^ dF_len
  let pX : Polynomial ℕ := pB.comp pF
  obtain ⟨CX, hpX⟩ := exists_natPoly_eval_le_mul_pow pX
  let Ks := dB_sp * (Nat.size (cF_len + 1) + 2 * dF_len + 1)
  let cB_const := 2 * descLen dB + 3 + 2 * (encNat 2).length + 1 +
    3 * (2 * descLen dB + 5) * 2 * (kB * (2 * Ks + 1)) + kB + (eCfg (init dB)).length
  let cF_const := 2 * descLen dF + 3 + 4 + 1 + 3 * (2 * descLen dF + 5) * 2 * cF + dF.tapes
  let cLen := Nat.size cF_len + 2 * dF_len + 1
  let cLen1 := Nat.size (cF_len + 1) + 2 * dF_len + 1
  let cCX := Nat.size (CX + 1) + 2 * pX.natDegree + 1
  let cCX1 := Nat.size (CX + 1 + 1) + 2 * pX.natDegree + 1
  let cL := 2 * cLen + 2 * cLen1 + 2 * cCX + 2 * cCX1 + 2 * cB_const + 2 * cF_const +
    4 + 2 + 2 * cLen1 + 16
  refine (reduceStepMachine dF dB pB).mem_CL (reduceStep_inSpace dF dB pB) cL pX fun a τ hτ => ?_
  let w := encA a
  let yB := encB (f a)
  let cY := pB.eval yB.length
  let sB := dB_sp * (Nat.log2 yB.length + 1)
  let L := Nat.log2 w.length + 1
  have h1L : 1 ≤ L := by dsimp only [L]; omega
  have hyLen_le : yB.length ≤ cF_len * (w.length + 1) ^ dF_len := hcF_len a
  have hcY_le_pX : cY ≤ pX.eval w.length := by
    have hpF : yB.length ≤ pF.eval w.length := by
      simp only [pF, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact hyLen_le
    dsimp only [cY, pX]
    rw [Polynomial.eval_comp]
    conv_lhs => rw [Polynomial.eval_eq_sum_range]
    conv_rhs => rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpF i)
  have hcY_le : cY ≤ τ.length := hcY_le_pX.trans hτ.symm.le
  have hsB_le : sB ≤ Ks * L :=
    (Nat.mul_le_mul_left dB_sp (log2_add_one_le_of_le_mul_pow hyLen_le)).trans
      (by rw [← Nat.mul_assoc])
  have hF_bound (r : ℕ) := reduceSim_cfgF_bound eSF tmF cF w (htmF a).2.2 r
  obtain ⟨hsB_all, hcB_all, TB, hTB_halt, hTB_cat, hTB_out⟩ :=
    hdecB (f a) (τ.take cY) (List.length_take_of_le hcY_le)
  have hsb_gen (st : ReduceSimState) (hyL : st.yLen ≤ yB.length) (hyP : st.yPos ≤ yB.length + 1)
      (hcy : st.cY ≤ cY) (hcp : st.catPosP1 ≤ cY + 1)
      (hcb : (eCfg st.cfgB).length ≤ cB_const * L) (hcf : (eCfg st.cfgF).length ≤ cF_const * L)
      (hio : st.inOff ≤ w.length + 1) (hcur : st.cur ≤ 1)
      (hcnt : st.count ≤ max 1 (yB.length + 1)) :=
    reduceSim_state_bound hyLen_le (hcY_le_pX.trans (hpX w.length)) st hyL hyP hcy hcp
      hcb hcf hio hcur hcnt
  obtain ⟨uf, hnhF, hhF, hyF, hinvPosF⟩ :=
    reduceSim_phase0_desc eSF tmF w yB (htmF a).1 (htmF a).2.1
  obtain ⟨T₀, io0, _, hio0, hph0_end, hph0_pre⟩ :=
    macroStep_phase0 (encA := encA) dF dB pB a yB τ uf hnhF hhF hyF
      (fun r _ => hF_bound r) hinvPosF fun st _ hyL _ hcy _ hcb hcf hio hcur hcnt _ =>
        hsb_gen st hyL (by omega) (by omega) (by omega)
          (by rw [hcb]; exact (show (eCfg (init dB)).length ≤ cB_const by
            dsimp only [cB_const]; omega).trans (Nat.le_mul_of_pos_right _ h1L))
          hcf hio (by omega) (by omega)
  let cB0 := catalyticInit tmB yB (τ.take cY)
  classical
  let Th := Nat.find (⟨TB, hTB_halt⟩ : ∃ t, (tmB.step^[t] cB0).Halted)
  have hTh_halt : (tmB.step^[Th] cB0).state = none :=
    Nat.find_spec (⟨TB, hTB_halt⟩ : ∃ t, (tmB.step^[t] cB0).Halted)
  have hTh_le : Th ≤ TB :=
    Nat.find_min' (⟨TB, hTB_halt⟩ : ∃ t, (tmB.step^[t] cB0).Halted) hTB_halt
  have hTh_min : ∀ t < Th, ∃ qB, (tmB.step^[t] cB0).state = some qB := fun t ht =>
    Option.ne_none_iff_exists'.mp
      (Nat.find_min (⟨TB, hTB_halt⟩ : ∃ t, (tmB.step^[t] cB0).Halted) ht)
  obtain ⟨Tfin, st_f, catT_f, catP_f, hio_f, hTfin, hph_f, hyL_f, hyP_f, hcY_f, hcp_f, hm_f,
    hcfgF_f, hcur_f, hcnt_f, hout_f, hcatT_f, hcatP_f, hpre_f, hpos_f⟩ :=
    reduceSim_phase1_run eSB tmB dF pB pX a yB τ sB cY uf cL T₀ io0 Th hcY_le_pX hcY_le
      hnhF hhF hyF hinvPosF hio0 hph0_end hph0_pre hsB_all hcB_all hTh_min
      (fun t st hyL hyP hcy hcp hm ⟨j, _, hj⟩ hio hcur hcnt =>
        hsb_gen st hyL hyP hcy hcp (reduceSim_cfgB_bound eSB tmB h1L hsB_le hm hsB_all)
          (hj ▸ hF_bound j) hio hcur hcnt) Th le_rfl
  obtain ⟨hyB_pos, hcp_le⟩ := reduceSim_cfgB_pos_le (c := tmB.step^[Th] cB0) (hcB_all Th)
  dsimp only [cB0, cY, yB] at hyB_pos hcp_le hcY_f hcp_f hyP_f hcnt_f
  exact reduceSim_halts_from_phase1 eSB tmB dF pB pX f a τ sB cY cL TB Tfin st_f catT_f catP_f
    (hiff a) hcY_le_pX hcY_le hTB_cat hTB_out hcB_all Th hTh_halt hTh_le hio_f hTfin
    hph_f hm_f hout_f hcatT_f hcatP_f hpre_f hpos_f
    (hsb_gen st_f hyL_f.le (by dsimp only [yB]; omega) hcY_f.le (by dsimp only [cY, yB]; omega)
      (reduceSim_cfgB_bound eSB tmB h1L hsB_le hm_f hsB_all) (hcfgF_f ▸ hF_bound 0)
      hio_f (by omega) (by dsimp only [yB]; omega))

end Cslib.Complexity
