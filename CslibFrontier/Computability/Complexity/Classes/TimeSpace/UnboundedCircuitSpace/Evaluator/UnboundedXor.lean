/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.TreeReduction
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.Evaluator.Subroutines
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.NormalizePoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.RawControllerNeed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.TreeEval.Ary.Packed.ParametersSpace
import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerOutput
import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerPoint
import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerZero
import CslibFrontier.Foundations.Data.Nat.AffineBound
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith

/-!
# `O(√(g log g) + log |enc|)`-space evaluation of unbounded-fan-in `{NOT, AND, OR, XOR}` circuits

Connects the leaf and gate-vector subroutines (`Evaluator.Subroutines`) into the packed
Cook–Mertz controller (`RawController.Query`, `BalancedParameters`) and top-level `MultiTapeTM`
evaluator following [SibgatullinWilliams2026] and [Shalunov2025].

## Main results

* `Cslib.Complexity.UnboundedCircuitSpace.computableInSpace_eval_unboundedXorCircuit`:
  evaluates any `g`-gate `{NOT, AND, OR, XOR}` circuit on `MultiTapeTM` in deterministic space
  `O(√(g · (⌊log₂ g⌋ + 1)) + ⌊log₂ |enc(c, x)|⌋ + 1)`.
* `Cslib.Complexity.UnboundedCircuitSpace.unboundedXorCircuitValue_mem_DSPACE_sqrt`:
  `UnboundedXorCircuitValue ∈ DSPACE encUnboundedXorCircuitValue (fun L => √(L · (⌊log₂ L⌋ + 1)))`.
-/

public section

namespace Cslib.Complexity.UnboundedCircuitSpace

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Complexity
open Cslib.TreeEval.Ary Cslib.TreeEval.Ary.Packed
open Evaluator
open scoped Evaluator RawController RawController.Query QueryGate
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open _root_.Turing.MultiTapePTM.BlockComputation
open _root_.Turing.MultiTapePTM.BlockComputation.BalancedParameters (blockWidth)

/-! ### 1. `nodeCoords` space certificate -/

private def nodeCoordsStep (ji : ℕ × ℕ) (c : ℕ) : ℕ × ℕ :=
  (if c = 0 then ji.1 else ji.2 - 1, ji.2 - 1)

private theorem nodeCoords_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × List ℕ => nodeCoords q.1 q.2)
      (encProd encNat (encList encNat)) (encProd encNat encNat)
      fun q => (encProd encNat (encList encNat) q).length := by
  let encIn := encProd encNat (encList encNat)
  have hstep : ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × ℕ => nodeCoordsStep q.1 q.2)
      (encProd (encProd encNat encNat) encNat) (encProd encNat encNat)
      fun q => (encProd (encProd encNat encNat) encNat q).length := by
    space [nodeCoordsStep]
  have hstate (q : ℕ × List ℕ) (i : ℕ) (_hi : i ≤ q.2.length) :
      (encProd encNat encNat ((q.2.take i).foldl nodeCoordsStep (q.1, q.1))).length ≤
        2 * (encIn q).length + 1 := by
    obtain ⟨-, h21, h1⟩ := nodeCoords_bounds q.1 (q.2.take i)
    have hl1 := length_encNat_mono h1
    have hl2 := length_encNat_mono (h21.trans h1)
    have heq : (q.2.take i).foldl nodeCoordsStep (q.1, q.1) = nodeCoords q.1 (q.2.take i) := rfl
    rw [heq]
    dsimp only [encIn]
    enc_len
  have hspace (q : ℕ × List ℕ) (i : ℕ) (hi : i < q.2.length) :
      (encProd (encProd encNat encNat) encNat
        ((q.2.take i).foldl nodeCoordsStep (q.1, q.1), q.2[i])).length ≤
        8 * ((encIn q).length + 1) := by
    have hs := hstate q i hi.le
    have he := length_le_encList_of_mem encNat (List.getElem_mem hi)
    dsimp only [encIn] at hs ⊢
    rw [length_encProd, length_encProd] at hs
    enc_len
  have hfold := ComputableInSpaceWithOutput.foldl (step := nodeCoordsStep)
    (Q := fun q => 8 * ((encIn q).length + 1)) (B := fun q => 2 * (encIn q).length + 1)
    (snd encNat (encList encNat))
    (budget_prod (fst encNat (encList encNat)) (fst encNat (encList encNat)))
    hstep hspace hstate
  exact (hfold.weaken (.of_le_linear 16 16 fun q => by
    dsimp only [encIn]
    enc_len)).of_enc_eq fun _ => rfl

/-! ### 2. Unified supplier, packed Cook–Mertz controller, and top-level `topQM` -/

private structure EvalContext where
  n : ℕ
  g : ℕ
  circLen : ℕ
  jOut : ℕ
  outBitIdx : ℕ
  b : ℕ
  m : ℕ
  alphabet : ℕ
  limit : ℕ

private enc_structure encEvalContext : EvalContext where
  n : encNat, g : encNat, circLen : encNat, jOut : encNat, outBitIdx : encNat,
  b : encNat, m : encNat, alphabet : encNat, limit : encNat

private abbrev SupplierState := RawController.Reply ⊕ (LeafState ⊕ GateVecState)

private abbrev encSupplierState : SupplierState ↪ List Bool :=
  encSum RawController.encReply (encSum encLeafState encGateVecState)

private def supplierStart (args : RawController.Query.RequestArgs EvalContext) : SupplierState :=
  let ctx := args.reader
  let r := args.params.width
  if args.need.tag = 0 then
    if args.need.path.length < ctx.jOut then .inl ⟨2, []⟩
    else if args.need.path.length = ctx.jOut then
      let ji := nodeCoords ctx.jOut args.need.path
      .inr (.inl (leafInit ⟨ctx.n, ctx.g, ctx.circLen, ctx.b, ctx.m, r, ji.1, 0, 0⟩
        ctx.alphabet r))
    else .inl ⟨0, []⟩
  else if args.need.tag = 1 then
    if args.need.path.length < ctx.jOut then
      let ji := nodeCoords ctx.jOut args.need.path
      let q : QueryGate.Params BlockEvalParams :=
        ⟨⟨ctx.n, ctx.g, ctx.circLen, ctx.b, ctx.m, r, ji.1, ji.2, 0⟩,
          ⟨args.params.modulus, ctx.alphabet, args.params.fanIn * r⟩,
          NormalizePoint.normalize args.params.modulus args.need.point, ctx.limit⟩
      .inr (.inr (gateVecInitial ⟨q, r⟩))
    else .inl ⟨0, []⟩
  else .inl ⟨0, []⟩

private def supplierQM : QueryMachine SupplierState where
  init := .inl ⟨0, []⟩
  query := Sum.elim (fun _ => 0) (Sum.elim leafQM.query gateVecQM.query)
  next p := p.1.elim
    (fun rep => .inl rep)
    (fun s => s.elim
      (fun ls => .inr (.inl (leafQM.next (ls, p.2))))
      (fun gs => .inr (.inr (gateVecQM.next (gs, p.2)))))
  emit _ := []
  halted := Sum.elim (fun _ => true) (Sum.elim leafQM.halted gateVecQM.halted)
  finish _ := []

private def supplierAnswer : SupplierState → RawController.Reply :=
  Sum.elim id (Sum.elim leafAnswer gateVecAnswer)

attribute [local fun_prop] nodeCoords_inSpace leafInit_inSpace gateVecInitial_inSpace
  NormalizePoint.normalize_inSpace NormalizePoint.encArgs_mk_budget

private theorem supplierStart_inSpace :
    ComputableInSpaceWithOutput supplierStart (RawController.Query.encRequestArgs encEvalContext)
      encSupplierState fun a => (RawController.Query.encRequestArgs encEvalContext a).length := by
  have : ComputableInSpaceWithOutput
      (fun a : RawController.Query.RequestArgs EvalContext =>
        NormalizePoint.normalize a.params.modulus a.need.point)
      (RawController.Query.encRequestArgs encEvalContext) (encList encNat)
      fun a => (RawController.Query.encRequestArgs encEvalContext a).length :=
    budget_comp_linear NormalizePoint.normalize_inSpace
      (NormalizePoint.encArgs_mk_budget (by space) (by space))
  space [supplierStart]

private theorem supplierQM_linearSpace : supplierQM.LinearSpace encSupplierState where
  query := sumElim (budget_const 0) (sumElim leafQM_linearSpace.query gateVecQM_linearSpace.query)
  next := by
    have := leafQM_linearSpace.next
    have := gateVecQM_linearSpace.next
    space [supplierQM]
  emit := budget_const []
  halted := sumElim (budget_const true)
    (sumElim leafQM_linearSpace.halted gateVecQM_linearSpace.halted)
  finish := budget_const []

private theorem supplierAnswer_inSpace :
    ComputableInSpaceWithOutput supplierAnswer encSupplierState RawController.encReply
      fun s => (encSupplierState s).length :=
  sumElim (of_inO ComputableInDegree.id'.inO_one)
    (sumElim leafAnswer_inSpace gateVecAnswer_inSpace)

private def rawTemplate : RawController.Query.Context EvalContext :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨[], [], none⟩⟩

private abbrev RawEvalState :=
  RawController.Query.Context EvalContext ⊕
    (RawController.Query.Context EvalContext × SupplierState)

private abbrev encRawEvalState : RawEvalState ↪ List Bool :=
  RawController.Query.encMachineState encEvalContext encSupplierState

private def rawEvalQM : QueryMachine RawEvalState :=
  RawController.Query.machine rawTemplate supplierQM supplierStart supplierAnswer

private structure DirectState where
  wirePos : ℕ
  done : Bool
  bit : Bool

private enc_structure encDirectState : DirectState where
  wirePos : encNat, done : encBool, bit : encBool

private abbrev TopState := DirectState ⊕ RawEvalState
private abbrev encTopState : TopState ↪ List Bool := encSum encDirectState encRawEvalState

private def topQM : QueryMachine TopState where
  init := .inl ⟨0, true, false⟩
  query := Sum.elim (fun s => s.wirePos) rawEvalQM.query
  next p := p.1.elim
    (fun s => .inl ⟨s.wirePos, true, p.2.getD false⟩)
    (fun s => .inr (rawEvalQM.next (s, p.2)))
  emit _ := []
  halted := Sum.elim (fun s => s.done) rawEvalQM.halted
  finish := Sum.elim (fun s => [s.bit])
    (Sum.elim
      (fun q => [RawController.Output.bit
        ⟨⟨q.reader.b, q.reader.m, q.params.modulus, q.params.width, 0⟩, q.state.bank⟩
        q.reader.outBitIdx])
      (fun _ => [false]))

private theorem topQM_linearSpace : topQM.LinearSpace encTopState where
  query := sumElim (by space)
    (RawController.Query.machine_query_inSpace encEvalContext encSupplierState rawTemplate
      supplierQM supplierStart supplierAnswer supplierQM_linearSpace.query supplierStart_inSpace)
  next := by
    have := RawController.Query.machine_next_inSpace encEvalContext encSupplierState rawTemplate
      supplierQM supplierStart supplierAnswer supplierQM_linearSpace.next
      supplierQM_linearSpace.halted supplierStart_inSpace supplierAnswer_inSpace
    space [topQM]
  emit := budget_const []
  halted := sumElim (by space)
    (RawController.Query.machine_halted_inSpace encEvalContext encSupplierState rawTemplate
      supplierQM supplierStart supplierAnswer)
  finish := by
    have hbit : ComputableInSpaceWithOutput
        (fun q : RawController.Query.Context EvalContext =>
          RawController.Output.bit
            ⟨⟨q.reader.b, q.reader.m, q.params.modulus, q.params.width, 0⟩, q.state.bank⟩
            q.reader.outBitIdx)
        (RawController.Query.encContext encEvalContext) encBool
        fun q => (RawController.Query.encContext encEvalContext q).length := by
      space [RawController.Output.bit]
    exact sumElim ((encDirectState_bit_budget (budget_id (.refl _))).of_enc_eq fun _ => rfl)
      (sumElim (hbit.of_enc_eq fun _ => rfl) (budget_const [false]))

/-! ### 3. Native initializer (`startStateOfHeader`) -/

private def startStateOfHeader (h : HeaderInfo) : TopState :=
  if h.outWire < h.numInputs then
    .inl ⟨2 * h.circLen + 1 + h.outWire, false, false⟩
  else
    let gOut := h.outWire - h.numInputs
    let b := blockWidth h.numGates
    let m := evalM h.numGates
    let r := evalR h.numGates
    let alphabet := 2 ^ m
    let p := evalP h.numGates
    let ctx : EvalContext :=
      ⟨h.numInputs, h.numGates, h.circLen, gOut / b, gOut % b, b, m, alphabet, alphabet ^ (2 * r)⟩
    .inr (.inl ⟨ctx, ⟨p, 2, r⟩, ⟨List.replicate (3 * r) p, [], some (1, 0)⟩⟩)

private abbrev headerBudget (h : HeaderInfo) : ℕ :=
  blockWidth h.numGates + (encHeaderInfo h).length + 1

attribute [local fun_prop] BalancedParameters.blockWidth_inSpace

@[local fun_prop] private theorem chunkWidth2_inSpace :
    ComputableInSpaceWithOutput (chunkWidth 2) encNat encNat fun b => (encNat b).length :=
  budget_comp_linear Packed.chunkWidth_inSpace (f := fun b => (2, b)) (by space)

@[local fun_prop] private theorem chunkCount2_inSpace :
    ComputableInSpaceWithOutput (chunkCount 2) encNat encNat fun b => (encNat b).length :=
  budget_comp_linear Packed.chunkCount_inSpace (f := fun b => (2, b)) (by space)

@[local fun_prop] private theorem fieldModulus2_inSpace :
    ComputableInSpaceWithOutput (fieldModulus 2) encNat encNat fun b => (encNat b).length :=
  budget_comp_linear Packed.fieldModulus_inSpace (f := fun b => (2, b)) (by space)

private theorem headerInput_le_budget : (fun h => (encHeaderInfo h).length) ≼ headerBudget :=
  .of_le fun _ => Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)

private theorem headerAlphabet_inSpace :
    ComputableInSpaceWithOutput (fun h : HeaderInfo => 2 ^ evalM h.numGates)
      encHeaderInfo encNat headerBudget :=
  (budget_comp_linear Packed.alphabetSize_inSpace
    (f := fun h : HeaderInfo => (2, blockWidth h.numGates)) (by space)).weaken headerInput_le_budget

private theorem packedLimit_inSpace :
    ComputableInSpaceWithOutput
      (fun h : HeaderInfo => (2 ^ evalM h.numGates) ^ (2 * evalR h.numGates))
      encHeaderInfo encNat headerBudget := by
  have := headerInput_le_budget
  refine budget_natPow_variable headerAlphabet_inSpace (by space) (.of_le_linear 32 32 fun h => ?_)
  obtain ⟨-, hrle, hmle, hrm, halph_len, -⟩ := packedParams_bounds h.numGates
  have h2r_len : (encNat (2 * evalR h.numGates)).length ≤ 2 * blockWidth h.numGates :=
    (length_encNat_le_self _).trans (by omega)
  rw [halph_len]
  dsimp only [headerBudget]
  nlinarith

private theorem packedBank_inSpace :
    ComputableInSpaceWithOutput
      (fun h : HeaderInfo => List.replicate (3 * evalR h.numGates) (evalP h.numGates))
      encHeaderInfo (encList encNat) headerBudget := by
  have := headerInput_le_budget
  refine budget_comp ComputableInSpaceWithOutput.replicate
    (f := fun h : HeaderInfo => (3 * evalR h.numGates, fieldModulus 2 (blockWidth h.numGates)))
    (by space) (.of_le_linear 4096 4096 fun h => ?_)
  obtain ⟨hbpos, hrle, hmle, hrm, -, -⟩ := packedParams_bounds h.numGates
  have hp_sz := Packed.fieldModulus_size_le (d := 2) (by decide) hbpos
  have h3r_len : (encNat (3 * evalR h.numGates)).length ≤ evalM h.numGates + 1 := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr (by
      have h2b : 2 * blockWidth h.numGates < 2 ^ evalM h.numGates := Nat.lt_size_self _
      rw [pow_succ']
      omega)
  dsimp only [headerBudget] at *
  simp only [length_encProd, length_encNat_eq_size] at *
  nlinarith

private theorem startStateOfHeader_inSpace :
    ComputableInSpaceWithOutput startStateOfHeader encHeaderInfo encTopState headerBudget := by
  have := headerInput_le_budget
  have := headerAlphabet_inSpace
  have := packedLimit_inSpace
  have := packedBank_inSpace
  space [startStateOfHeader, evalP]

/-! ### 4. Supplier correctness and top-level bounded run (`topQM_runs_bounded`) -/

private def evalCtx {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (jOut outBitIdx : ℕ) :
    EvalContext :=
  ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, jOut, outBitIdx, blockWidth c.size,
    evalM c.size, 2 ^ evalM c.size, (2 ^ evalM c.size) ^ (2 * evalR c.size)⟩

private theorem supplierImmediate {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) {rep : RawController.Reply} {P : SupplierState → Prop}
    (hlen : (encSupplierState (.inl rep)).length ≤ 10) (hP : P (.inl rep)) :
    QueryMachine.BoundedHalt supplierQM (evalWord c x) encSupplierState (.inl rep)
      (200000 * evalS c x) P :=
  QueryMachine.BoundedHalt.immediate rfl hP (by
    dsimp only [evalS]
    omega)

private theorem supplierQM_call_correct {n jOut outBitIdx : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hjOut_le : jOut ≤ (evalWord c x).length)
    (regs : Cslib.TreeEval.Ary.State (ZMod (evalP c.size)) 2 (evalR c.size))
    (stack : List (Iter.Frame (ZMod (evalP c.size)) 2))
    (coeff : ZMod (evalP c.size)) (target : Fin 3) :
    QueryMachine.BoundedHalt supplierQM (evalWord c x) encSupplierState
      (supplierStart ⟨evalCtx c jOut outBitIdx, ⟨evalP c.size, 2, evalR c.size⟩,
        ⟨0, (Iter.path stack).map Fin.val, [], 0⟩⟩)
      (200000 * evalS c x) fun st =>
        RawController.ReplyCorrect (evalEncFn c.size) (evalExtFn c.size)
          (evalTree c x jOut).nodeAt ⟨regs, stack, .call coeff target⟩ (supplierAnswer st) := by
  set path := Iter.path stack
  have hnode := nodeAt_circuitSubtree n c.code.1 (List.ofFn x) (blockWidth c.size) jOut path
  by_cases hlt_p : path.length < jOut
  · rw [show supplierStart _ = .inl ⟨2, []⟩ by
      simp only [supplierStart, evalCtx, List.length_map, hlt_p, ↓reduceIte]]
    refine supplierImmediate c x (by decide) ?_
    simp only [RawController.ReplyCorrect, supplierAnswer, Sum.elim_inl]
    rw [hnode]
    simp only [path, hlt_p, ↓reduceIte]
    rfl
  · by_cases heq_p : path.length = jOut
    · set ji := nodeCoords jOut (path.map Fin.val)
      obtain ⟨-, -, hji1⟩ := nodeCoords_bounds jOut (path.map Fin.val)
      rw [show supplierStart _ =
          .inr (.inl (leafInit (evalBlockParams c ji.1 0 0) (2 ^ evalM c.size) (evalR c.size))) by
        simp only [supplierStart, evalCtx, List.length_map, heq_p, lt_irrefl, ↓reduceIte, ji]]
      refine (leafQM_runs_circuit c x (hji1.trans hjOut_le)).map
        (fun ls : LeafState => (Sum.inr (Sum.inl ls) : SupplierState))
        (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) ?_ fun ls hls => by
          change (encLeafState ls).length + 2 ≤ 200000 * evalS c x
          dsimp only [evalS] at hls ⊢
          omega
      intro ls ⟨htag, hvals⟩
      simp only [RawController.ReplyCorrect, supplierAnswer, Sum.elim_inr, Sum.elim_inl]
      rw [hnode]
      simp only [path, heq_p, lt_irrefl, ↓reduceIte]
      exact ⟨by rw [htag], hvals⟩
    · rw [show supplierStart _ = .inl ⟨0, []⟩ by
        simp only [supplierStart, evalCtx, List.length_map, hlt_p, heq_p, ↓reduceIte]]
      refine supplierImmediate c x (by decide) ?_
      simp only [RawController.ReplyCorrect, supplierAnswer, Sum.elim_inl]
      rw [hnode]
      simp only [path, hlt_p, heq_p, ↓reduceIte]
      rfl

private theorem supplierQM_ret_correct {n jOut outBitIdx : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hjOut_le : jOut ≤ (evalWord c x).length)
    (regs : Cslib.TreeEval.Ary.State (ZMod (evalP c.size)) 2 (evalR c.size))
    (fr : Iter.Frame (ZMod (evalP c.size)) 2)
    (stack : List (Iter.Frame (ZMod (evalP c.size)) 2))
    (hguard : fr.undo = false ∧ ¬fr.child.val + 1 < 2) :
    let req : RawController.Need :=
      ⟨1, (Iter.path stack).map Fin.val, RawController.point 2 (evalR c.size) fr.target.val
        (RawController.ofRegs regs), 0⟩
    QueryMachine.BoundedHalt supplierQM (evalWord c x) encSupplierState
      (supplierStart ⟨evalCtx c jOut outBitIdx, ⟨evalP c.size, 2, evalR c.size⟩, req⟩)
      (200000 * evalS c x) fun st =>
        RawController.ReplyCorrect (evalEncFn c.size) (evalExtFn c.size)
          (evalTree c x jOut).nodeAt ⟨regs, fr :: stack, .ret⟩ (supplierAnswer st) := by
  intro req
  set path := Iter.path stack
  have hnode := nodeAt_circuitSubtree n c.code.1 (List.ofFn x) (blockWidth c.size) jOut path
  by_cases hlt_p : path.length < jOut
  · set ji := nodeCoords jOut (path.map Fin.val)
    obtain ⟨-, hji21, hji1⟩ := nodeCoords_bounds jOut (path.map Fin.val)
    let xv : Fin 2 → Fin (evalR c.size) → ZMod (evalP c.size) := fun c' => regs (reg fr.target c')
    have hnorm_pt : NormalizePoint.normalize (evalP c.size)
        (RawController.point 2 (evalR c.size) fr.target.val (RawController.ofRegs regs)) =
        List.ofFn fun a : Fin (2 * evalR c.size) => (blocksEquiv.symm xv a).val := by
      rw [RawController.point_ofRegs]
      exact NormalizePoint.normalize_ofFn (Fact.out : (evalP c.size).Prime).pos
        (blocksEquiv.symm xv)
    rw [show supplierStart ⟨evalCtx c jOut outBitIdx, ⟨evalP c.size, 2, evalR c.size⟩, req⟩ =
        .inr (.inr (gateVecInitial ⟨evalGateParams c ji.1 ji.2 0 xv, evalR c.size⟩)) by
      simp only [supplierStart, evalCtx, req, path, one_ne_zero, List.length_map, hlt_p,
        hnorm_pt, evalGateParams, QueryGate.gateParams, evalBlockParams, ji, ↓reduceIte]]
    refine (gateVecQM_runs_circuit c x (hji1.trans hjOut_le)
      ((hji21.trans hji1).trans hjOut_le) xv).map
      (fun gs : GateVecState => (Sum.inr (Sum.inr gs) : SupplierState))
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) ?_ fun gs hgs => by
        change (encGateVecState gs).length + 2 ≤ 200000 * evalS c x
        dsimp only [evalS] at hgs ⊢
        omega
    intro gs hvals
    simp only [RawController.ReplyCorrect, supplierAnswer, Sum.elim_inr, hguard, and_self,
      not_false_eq_true, ↓reduceIte, RawController.expectedGate, evalTree]
    rw [show Iter.path stack = path from rfl, hnode]
    simp only [hlt_p, ↓reduceIte]
    exact hvals
  · rw [show supplierStart ⟨evalCtx c jOut outBitIdx, ⟨evalP c.size, 2, evalR c.size⟩, req⟩ =
        .inl ⟨0, []⟩ by
      simp only [supplierStart, evalCtx, req, path, one_ne_zero, List.length_map, hlt_p,
        ↓reduceIte]]
    refine supplierImmediate c x (by decide) ?_
    simp only [RawController.ReplyCorrect, supplierAnswer, Sum.elim_inl, hguard, and_self,
      not_false_eq_true, ↓reduceIte, RawController.expectedGate, evalTree]
    intro ch
    rw [show Iter.path stack = path from rfl, hnode]
    simp only [hlt_p, ↓reduceIte]
    split_ifs <;> simp

private theorem supplierQM_all_correct {n jOut outBitIdx : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hjOut_le : jOut ≤ (evalWord c x).length) (stepIdx : ℕ) (req : RawController.Need)
    (hneed : RawController.need (evalP c.size) 2 (evalR c.size) (RawController.ofCfg
      (Iter.runFrom (by decide) (evalEncFn c.size) (evalExtFn c.size)
        (RawController.units (evalP c.size)) (evalTree c x jOut).nodeAt
        (Iter.initialCfg 0 1 0) stepIdx)) = some req) :
    QueryMachine.BoundedHalt supplierQM (evalWord c x) encSupplierState
      (supplierStart ⟨evalCtx c jOut outBitIdx, ⟨evalP c.size, 2, evalR c.size⟩, req⟩)
      (200000 * evalS c x) fun st =>
        RawController.ReplyCorrect (evalEncFn c.size) (evalExtFn c.size) (evalTree c x jOut).nodeAt
          (Iter.runFrom (by decide) (evalEncFn c.size) (evalExtFn c.size)
            (RawController.units (evalP c.size)) (evalTree c x jOut).nodeAt
            (Iter.initialCfg 0 1 0) stepIdx)
          (supplierAnswer st) := by
  rcases hcfg : Iter.runFrom (by decide) (evalEncFn c.size) (evalExtFn c.size)
      (RawController.units (evalP c.size)) (evalTree c x jOut).nodeAt
      (Iter.initialCfg 0 1 0) stepIdx with ⟨regs, stack, mode⟩
  rw [hcfg] at hneed
  cases mode with
  | call coeff target =>
    rw [Turing.MultiTapePTM.BlockComputation.need_ofCfg_call] at hneed
    cases hneed
    exact supplierQM_call_correct c x hjOut_le regs stack coeff target
  | ret =>
    cases stack with
    | nil =>
      have hv := RawController.validBank_ofRegs (Fact.out : (evalP c.size).Prime).two_le regs
      simp [RawController.need, RawController.ofCfg, RawController.ofMode, hv,
        RawController.needCore] at hneed
    | cons fr stack =>
      by_cases hguard : fr.undo = false ∧ ¬fr.child.val + 1 < 2
      · rw [Turing.MultiTapePTM.BlockComputation.need_ofCfg_ret regs fr stack hguard.1 hguard.2]
          at hneed
        cases hneed
        exact supplierQM_ret_correct c x hjOut_le regs fr stack hguard
      · have hv := RawController.validBank_ofRegs (Fact.out : (evalP c.size).Prime).two_le regs
        simp_all [RawController.need, RawController.ofCfg, RawController.ofMode,
          RawController.needCore, RawController.ofFrame]

private theorem evalContext_enc_le {n jOut outBitIdx : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hjOut_le : jOut ≤ (evalWord c x).length) (houtBit_lt : outBitIdx < blockWidth c.size) :
    (encEvalContext (evalCtx c jOut outBitIdx)).length ≤ 600 * evalS c x := by
  obtain ⟨-, hm_le, -, halph, hlim, h1, h2, h3⟩ := balancedParams_enc_bounds c x
  have h4 := (length_encNat_le_log2 hjOut_le).trans (Nat.add_le_add_left (by decide : 1 ≤ 4) _)
  have h5 : (encNat outBitIdx).length ≤ blockWidth c.size := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr (houtBit_lt.trans Nat.lt_two_pow_self)
  have h6 := length_encNat_le_self (blockWidth c.size)
  have h7 := length_encNat_le_self (evalM c.size)
  enc_len [encEvalContext_apply, evalCtx, evalS]

private theorem topQM_runs_direct {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hlt_n : (c.outputs 0).toNat < n) :
    QueryMachine.BoundedHalt topQM (evalWord c x) encTopState
      (startStateOfHeader (headerInfoOf ⟨n, c, x⟩))
      (500000 * evalS c x) fun st =>
        encBool (c.eval (Unbounded.extInterpretation (modGate 2)) x 0) = topQM.finish st := by
  set h := headerInfoOf ⟨n, c, x⟩
  set pos := 2 * h.circLen + 1 + h.outWire
  obtain ⟨hcirc_le, -, -, hn_le⟩ := inst_length_bounds c x
  have hstart : startStateOfHeader h = .inl ⟨pos, false, false⟩ := by
    simp only [startStateOfHeader, h, headerInfoOf, hlt_n, ↓reduceIte, pos]
  have hread : topQM.read (evalWord c x) (.inl ⟨pos, false, false⟩) =
      some (x ⟨h.outWire, hlt_n⟩) := by
    change (evalWord c x)[2 * (Unbounded.encExtCircuit 1 ⟨n, c⟩).length + 1 +
      (c.outputs 0).toNat]? = some (x ⟨(c.outputs 0).toNat, hlt_n⟩)
    rw [evalWord, encUnboundedXorCircuitValue_apply, encProd_apply]
    dsimp only
    rw [List.getElem?_append_right (by enc_len), length_delimit, Nat.add_sub_cancel_left]
    simp [encBits_apply, hlt_n]
  have hstep1 : topQM.runFrom (evalWord c x) (startStateOfHeader h) 1 =
      .inl ⟨pos, true, x ⟨h.outWire, hlt_n⟩⟩ := by
    rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, hstart, QueryMachine.step]
    change topQM.next (.inl ⟨pos, false, false⟩,
      topQM.read (evalWord c x) (.inl ⟨pos, false, false⟩)) = _
    rw [hread]
    rfl
  refine QueryMachine.BoundedHalt.of_halt (U := 1) (hstep1.symm ▸ rfl) ?_ fun t ht => ?_
  · rw [hstep1]
    change [c.eval (Unbounded.extInterpretation (modGate 2)) x 0] = [x ⟨h.outWire, hlt_n⟩]
    rw [Circuit.eval_eq_getD,
      getD_evalCode_of_lt (Unbounded.extInterpretation (modGate 2)) false (List.ofFn x) c.code.1
        (by simpa only [List.length_ofFn] using hlt_n)]
    simp [h, headerInfoOf, List.getD_eq_getElem?_getD, hlt_n]
  · have hsz : (encNat pos).length ≤ Nat.log2 (evalWord c x).length + 4 :=
      length_encNat_le_of_lt_two_pow <| by
        have hlt := Nat.lt_log2_self (n := (evalWord c x).length)
        rw [show Nat.log2 (evalWord c x).length + 4 = (Nat.log2 (evalWord c x).length + 1) + 3 by
          omega, pow_add]
        have h8 : (2 : ℕ) ^ 3 = 8 := rfl
        dsimp only [pos, h, headerInfoOf, evalWord] at hcirc_le hn_le hlt ⊢
        omega
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rw [QueryMachine.runFrom_zero, hstart]
      enc_len [encTopState, encDirectState_apply, evalS]
    · obtain rfl : t = 1 := by omega
      rw [hstep1]
      enc_len [encTopState, encDirectState_apply, evalS]

private theorem topQM_runs_bounded (inst : UnboundedXorCircuitValueInstance) :
    QueryMachine.BoundedHalt topQM (encUnboundedXorCircuitValue inst) encTopState
      (startStateOfHeader (headerInfoOf inst))
      (500000 * (blockWidth inst.circuit.size +
        Nat.log2 (encUnboundedXorCircuitValue inst).length + 1))
      fun st =>
        encBool (inst.circuit.eval (Unbounded.extInterpretation (modGate 2)) inst.input 0) =
          topQM.finish st := by
  classical
  rcases inst with ⟨n, c, x⟩
  by_cases hlt_n : (c.outputs 0).toNat < n
  · exact topQM_runs_direct c x hlt_n
  · set gOut := (c.outputs 0).toNat - n
    set jOut := gOut / blockWidth c.size
    set outBitIdx := gOut % blockWidth c.size
    have hb_pos : 0 < blockWidth c.size := BalancedParameters.blockWidth_pos c.size
    obtain ⟨-, -, hg_le, -⟩ := inst_length_bounds c x
    have hgo_lt : gOut < c.size :=
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt_n) (c.outputs 0).toNat_lt
    have hjOut_le_hz : jOut ≤ BalancedParameters.horizon c.size :=
      Nat.div_le_of_le_mul (hgo_lt.le.trans (Nat.mul_comm _ _ ▸ BalancedParameters.coverage c.size))
    have hjOut_le_L : jOut ≤ (evalWord c x).length :=
      (Nat.div_le_self gOut _).trans (hgo_lt.le.trans hg_le)
    have houtBit_lt : outBitIdx < blockWidth c.size := Nat.mod_lt _ hb_pos
    obtain ⟨clock, hrun, hbound⟩ := RawController.Query.exists_runFrom_root_encoded_bound
      encEvalContext encSupplierState rawTemplate supplierQM supplierStart supplierAnswer
      (evalWord c x) (evalCtx c jOut outBitIdx) (by decide) (evalEncFn c.size) (evalExtFn c.size)
      (evalTree c x jOut) 0 1 0 (200000 * evalS c x)
      (supplierQM_all_correct (outBitIdx := outBitIdx) c x hjOut_le_L)
    have hstart_eq : startStateOfHeader (headerInfoOf ⟨n, c, x⟩) =
        .inr (.inl ⟨evalCtx c jOut outBitIdx, ⟨evalP c.size, 2, evalR c.size⟩,
          RawController.ofCfg (Iter.initialCfg
            (0 : State (ZMod (evalP c.size)) 2 (evalR c.size)) 1 0)⟩) := by
      simp only [startStateOfHeader, headerInfoOf, hlt_n, ↓reduceIte,
        RawController.ofCfg_initial_zero, evalCtx, gOut, jOut, outBitIdx]
    have hlift := QueryMachine.runFrom_map (M := rawEvalQM) (N := topQM) Sum.inr (evalWord c x)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    have hrun_top := (hstart_eq.symm ▸ (hlift _ clock).trans (congrArg Sum.inr hrun) :
      topQM.runFrom (evalWord c x) (startStateOfHeader (headerInfoOf ⟨n, c, x⟩)) clock = _)
    refine QueryMachine.BoundedHalt.of_halt (U := clock) ?_ ?_ fun t ht => ?_
    · rw [hrun_top]
      change RawController.Query.halted _ = true
      simp [RawController.Query.halted, RawController.ofCfg, RawController.ofMode]
    · rw [hrun_top]
      refine congrArg (fun b => [b]) ?_
      have hdec := RawController.Output.decode_packed_procWith_zero_target (d := 2)
        (b := blockWidth c.size) (by decide) hb_pos (evalTree c x jOut) 0 0 rfl
      rw [RawController.Output.decode] at hdec
      split_ifs at hdec with hval
      · have hget := congrArg (fun l : List Bool => l[outBitIdx]?) hdec
        simp only [List.getElem?_ofFn, dite_eq_left houtBit_lt, Option.some.injEq] at hget
        exact hget.symm ▸ (eval_circuitSubtree_output c x hb_pos (by omega)).symm
      · exact absurd (congrArg List.length hdec) (by simpa using hb_pos.ne)
    · rw [hstart_eq, hlift]
      have hctx_len := evalContext_enc_le c x hjOut_le_L houtBit_lt
      have hbd := hbound t ht
      have hpack := RawController.Query.queryStateBound_packed_le
        (encEvalContext (evalCtx c jOut outBitIdx)).length (200000 * evalS c x)
        (d := 2) (b := blockWidth c.size) (H := jOut) (by decide) hb_pos
      have h2sz : (2 : ℕ).size = 2 := by decide
      have h1 : evalM c.size ≤ 2 + (blockWidth c.size).size := Nat.size_mul_le 2 _
      have h2 := Nat.mul_left_comm _ _ _ ▸ Nat.mul_le_mul hjOut_le_hz
        (show evalM c.size + 1 ≤ 3 * ((blockWidth c.size).size + 1) by omega)
      have h3 := Nat.mul_le_mul_left 3 (BalancedParameters.storage_le c.size)
      change (encRawEvalState (rawEvalQM.runFrom (evalWord c x) _ t)).length + 1 ≤ _
      dsimp only [encRawEvalState, rawEvalQM, evalM, evalR, evalP, evalS, evalWord] at *
      omega

/-! ### 5. Main space-bounded evaluation theorems for `{NOT, AND, OR, XOR}` circuits -/

private theorem blockWidth_le_sqrt_log2 (g : ℕ) :
    blockWidth g ≤ 5 * Nat.sqrt (g * (Nat.log2 g + 1)) + 5 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · decide
  · have hsq := BalancedParameters.blockWidth_sq_le hg
    have hsize : g.size ≤ Nat.log2 g + 1 := by
      simpa only [length_encNat_eq_size] using length_encNat_le_log2 (j := g) le_rfl
    exact Nat.le_affine_sqrt_of_sq_le (by nlinarith [Nat.mul_le_mul_left g hsize])

/-- **Unbounded-fan-in `{NOT, AND, OR, XOR}` circuit evaluation in `O(√(g log g) + log |enc|)`
space** (following [SibgatullinWilliams2026] and [Shalunov2025]): every single-output `g`-gate
unbounded-fan-in `{NOT, AND, OR, XOR}` circuit can be evaluated deterministically on a native
`MultiTapeTM` in space `O(√(g · (⌊log₂ g⌋ + 1)) + ⌊log₂ |enc(c, x)|⌋ + 1)`, with no restriction on
gate fan-ins or total wire count. -/
theorem computableInSpace_eval_unboundedXorCircuit :
    ∃ time c, ComputableInTimeAndSpace
      (fun x : UnboundedXorCircuitValueInstance =>
        x.circuit.eval (Unbounded.extInterpretation (modGate 2)) x.input 0)
      encUnboundedXorCircuitValue encBool time
      (fun x => c * (Nat.sqrt (x.circuit.size * (Nat.log2 x.circuit.size + 1)) +
        Nat.log2 (encUnboundedXorCircuitValue x).length + 1)) := by
  classical
  let S (x : UnboundedXorCircuitValueInstance) : ℕ :=
    blockWidth x.circuit.size + Nat.log2 (encUnboundedXorCircuitValue x).length + 1
  have hinit : ComputableInSpaceWithOutput (fun x => startStateOfHeader (headerInfoOf x))
      encUnboundedXorCircuitValue encTopState S :=
    budget_comp startStateOfHeader_inSpace
      (computableInSpace_headerInfo.weaken (.of_le fun x => by
        dsimp only [S]
        omega))
      (.of_le_linear 40 40 fun x => by
        have hlen := length_encHeaderInfo_le x
        change blockWidth x.circuit.size + (encHeaderInfo (headerInfoOf x)).length + 1 ≤
          40 * S x + 40
        dsimp only [S]
        omega)
  choose T _ hhalt hfin hsize using topQM_runs_bounded
  obtain ⟨time, c, hcomp⟩ := QueryMachine.computableInSpaceFrom topQM
    topQM_linearSpace.query topQM_linearSpace.next topQM_linearSpace.emit topQM_linearSpace.halted
    topQM_linearSpace.finish T S hinit hhalt
    (fun x => (hfin x).trans
      (QueryMachine.outputFrom_eq_finish_of_emit_nil topQM _ (fun _ => rfl) _ _).symm)
    (fun x => by
      dsimp only [S]
      omega) ⟨500000, hsize⟩
  refine ⟨time, 6 * c, hcomp.mono (fun _ => le_rfl) fun x => ?_⟩
  have hbw := blockWidth_le_sqrt_log2 x.circuit.size
  dsimp only [S]
  nlinarith

/-- **Class-level `DSPACE(√(L log L))` upper bound for unbounded-fan-in `{NOT, AND, OR, XOR}`
circuit evaluation** (following [SibgatullinWilliams2026] and [Shalunov2025]):
`UnboundedXorCircuitValue` belongs to
`DSPACE encUnboundedXorCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1)))`. -/
theorem unboundedXorCircuitValue_mem_DSPACE_sqrt :
    UnboundedXorCircuitValue ∈
      DSPACE encUnboundedXorCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1))) :=
  mem_DSPACE_sqrt_of_eval encUnboundedXorCircuitValue UnboundedXorCircuitValue
    (fun x => x.circuit.eval (Unbounded.extInterpretation (modGate 2)) x.input 0)
    (fun x => x.circuit.size) (fun _ => Iff.rfl)
    (fun x => by
      have h1 := Circuit.size_le_length_encCircuit (σ := Unbounded.extSignature) (m := 1)
        Unbounded.encExtOp ⟨x.arity, x.circuit⟩
      rw [encUnboundedXorCircuitValue_apply, length_encProd]
      dsimp only [Unbounded.encExtCircuit] at h1 ⊢
      omega)
    computableInSpace_eval_unboundedXorCircuit

end Cslib.Complexity.UnboundedCircuitSpace
