/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.AuxPDA.BoundedSurface
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Routines

/-!
# Native numeric queries on bounded AuxPDA surfaces

The finite surface encoding has one ternary digit per work-tape cell. From the window radius
and the binary input length, the routines compute the surface count and initial surface index.
They also decode binary surface IDs, read the original input at a stored head position, and
decide bounded stay and matched push-pop edges using a fixed machine's transition table.
-/

public section

namespace Turing.AuxPDA

open MultiTapeTM MultiTapeTM.ComputableInSpace
open MultiTapeNTM.ConfigurationGraph (inputMove_budget outputStep_budget symbolCode)

private theorem workTapeRadix_inSpace {α : Type} {enc : α ↪ List Bool} {s budget : α → ℕ}
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => 3 ^ (2 * s x + 1)) enc encNat budget :=
  budget_natPow_constBase 3 (budget_natSucc (budget_natMul (budget_const 2) hs))
    (BigOLe.trans (.of_le_linear 2 1 fun _ => le_rfl) hRadius)

private theorem boundedWorkTapeWord_inSpace {α : Type} {enc : α ↪ List Bool}
    {s contents budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hc : ComputableInSpace contents enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => boundedWorkTapeWord k (s x) i.val (contents x))
      enc encNat budget := by
  have hwords := workTapeRadix_inSpace hs hRadius
  simp only [boundedWorkTapeWord, Cslib.Radix.digit_eq_div_pow_mod]
  fun_prop

/-- Compute the exact surface count with a budget covering the radius and the binary input
length. The tape count, state count and stack alphabet size are fixed. -/
theorem boundedSurfaceCard_inSpace {α : Type} {enc : α ↪ List Bool}
    {n s budget : α → ℕ} (stackSize stateCount tapes : ℕ)
    (hn : ComputableInSpace n enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => boundedSurfaceCard stackSize stateCount tapes (n x) (s x))
      enc encNat budget := by
  have hwords := workTapeRadix_inSpace hs hRadius
  unfold boundedSurfaceCard
  fun_prop

/-- Compute the initial surface index within the budget of the window radius. -/
theorem boundedSurfaceStartIndex_inSpace {α : Type} {enc : α ↪ List Bool} {s budget : α → ℕ}
    (mStack mState k stateCode : ℕ) (hs : ComputableInSpace s enc encNat budget)
    (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => boundedSurfaceStartIndex mStack mState k (s x) stateCode)
      enc encNat budget := by
  have hpositions := budget_natPow (budget_natSucc (budget_natMul (budget_const 2) hs)) k
  have hcontents := budget_natPow (workTapeRadix_inSpace hs hRadius) k
  simp only [boundedSurfaceStartIndex]
  fun_prop

/-- Framed binary encodings of the six surface digits. -/
enc_structure encBoundedSurfaceDigits : BoundedSurfaceDigits where
  inputPos : encNat, state : encNat, workPositions : encNat, workContents : encNat,
  top : encNat, output : encNat

/-- Decode a binary surface ID within a budget covering the ID and the window radius. -/
theorem boundedSurfaceDigits_inSpace {α : Type} {enc : α ↪ List Bool}
    {s index budget : α → ℕ} (stackSize stateCount tapes : ℕ)
    (hi : ComputableInSpace index enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => boundedSurfaceDigits stackSize stateCount tapes (s x) (index x))
      enc encBoundedSurfaceDigits budget := by
  have hwords := workTapeRadix_inSpace hs hRadius
  simp only [boundedSurfaceDigits]
  apply encBoundedSurfaceDigits_mk_budget <;> fun_prop

/-- Read the original input at the head position stored in a numbered bounded surface. -/
@[expose] def boundedSurfaceInputSymbol (mStack mState k s index : ℕ)
    (input : List Bool) : Option Bool :=
  Turing.inputAt input (boundedSurfaceDigits mStack mState k s index).inputPos

/-- Reading the original input through a valid surface ID agrees with the native input head. -/
theorem boundedSurfaceInputSymbol_eq {k mStack mState : ℕ} {StackSym State : Type*}
    {input : List Bool} {s : ℕ} (u : BoundedSurfaceCfg k StackSym State input s)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState) :
    boundedSurfaceInputSymbol mStack mState k s
        (boundedSurfaceEquivFin eStack eState input s u).val input = u.inputSymbol := by
  rw [boundedSurfaceInputSymbol, boundedSurfaceDigits_equivFin, u.digits_readInput]

/-- A numbered surface reads the original input within the workspace for its stored ID. -/
theorem boundedSurfaceInputSymbol_inSpace {α ρ : Type} {encA : α ↪ List Bool}
    {encR : ρ ↪ List Bool} {s index budget : ρ × α → ℕ} (mStack mState k : ℕ)
    (hContext : CoversContext encR encA budget)
    (hi : ComputableInSpace index (encPair encR encA) encNat budget)
    (hs : ComputableInSpace s (encPair encR encA) encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun p => boundedSurfaceInputSymbol mStack mState k (s p) (index p)
      (encA p.2)) (encPair encR encA) (encOption encBool) budget := by
  have hpos := encBoundedSurfaceDigits_inputPos_budget
    (boundedSurfaceDigits_inSpace mStack mState k hi hs hRadius)
  have hRead := budget_inputBit (budget_natPred hpos) hContext
  exact budget_iteProp (budget_natIsZero hpos) (budget_const none) hRead

/-- Recognize an accepting empty-stack surface from its binary ID within the decoder's budget. -/
theorem boundedSurfaceDigits_acceptsEmpty_inSpace {α : Type} {enc : α ↪ List Bool}
    {s index budget : α → ℕ} (stackSize stateCount tapes : ℕ)
    (hi : ComputableInSpace index enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace
      (fun x => (boundedSurfaceDigits stackSize stateCount tapes (s x) (index x)).acceptsEmpty)
      enc encBool budget := by
  have hd := boundedSurfaceDigits_inSpace stackSize stateCount tapes hi hs hRadius
  have hstate := budget_natIsZero (encBoundedSurfaceDigits_state_budget hd)
  have hstack := budget_natIsZero (encBoundedSurfaceDigits_top_budget hd)
  have hout := budget_natEq (encBoundedSurfaceDigits_output_budget hd) (budget_const 1)
  exact budget_boolAnd (budget_boolAnd hstate hstack) hout

/-- Read a selected work-head offset within the supplied workspace budget. -/
theorem BoundedSurfaceDigits.workHead_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpace d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) :
    ComputableInSpace (fun x => (d x).workHead k (s x) i.val) enc encNat budget := by
  have hpos := encBoundedSurfaceDigits_workPositions_budget hd
  simp only [BoundedSurfaceDigits.workHead, Cslib.Radix.digit_eq_div_pow_mod]
  fun_prop

private theorem workCellWeight_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpace d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => 3 ^ (2 * s x - (d x).workHead k (s x) i.val))
      enc encNat budget := by
  have hhead := BoundedSurfaceDigits.workHead_inSpace i hd hs
  exact budget_natPow_constBase 3 (budget_natSub (budget_natMul (budget_const 2) hs) hhead)
    (BigOLe.trans (.of_le_linear 2 0 fun x => by
      simpa only [Nat.add_zero] using Nat.sub_le (2 * s x) ((d x).workHead k (s x) i.val)) hRadius)

/-- Read a selected work symbol within the supplied workspace budget. Only powers whose exponent
is bounded by the window width are used to extract the ternary digit. -/
theorem BoundedSurfaceDigits.workSymbol_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpace d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => (d x).workSymbol k (s x) i.val) enc encNat budget := by
  have htape := boundedWorkTapeWord_inSpace i
    (encBoundedSurfaceDigits_workContents_budget hd) hs hRadius
  have hpow := workCellWeight_inSpace i hd hs hRadius
  simp only [BoundedSurfaceDigits.workSymbol, Cslib.Radix.digit_eq_div_pow_mod]
  exact budget_natMod (budget_natDiv htape hpow) (budget_const 3)

/-- Compute the selected work tape's ternary word after a write within the supplied budget. -/
theorem BoundedSurfaceDigits.writtenWorkTapeWord_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s value budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpace d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget)
    (hv : ComputableInSpace value enc encNat budget) :
    ComputableInSpace (fun x => (d x).writtenWorkTapeWord k (s x) i.val (value x))
      enc encNat budget := by
  have htape := boundedWorkTapeWord_inSpace i
    (encBoundedSurfaceDigits_workContents_budget hd) hs hRadius
  have hcell := workCellWeight_inSpace i hd hs hRadius
  simp only [BoundedSurfaceDigits.writtenWorkTapeWord, Cslib.Radix.replaceDigit,
    Cslib.Radix.digit_eq_div_pow_mod]
  fun_prop

private theorem boundedWorkHeadMove_inSpace {α : Type} {enc : α ↪ List Bool}
    {s head budget : α → ℕ} (step : SignType)
    (hh : ComputableInSpace head enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) :
    ComputableInSpace (fun x => boundedWorkHeadMove (s x) (head x) step)
      enc (encOption encNat) budget := by
  cases step with
  | zero => exact budget_optionSome hh
  | neg =>
    exact budget_iteProp (budget_natIsZero hh) (budget_const none)
      (budget_optionSome (budget_natPred hh))
  | pos =>
    exact budget_iteProp (budget_natLt hh (budget_natMul (budget_const 2) hs))
      (budget_optionSome (budget_natSucc hh)) (budget_const none)

/-- Test a fixed work-tape action against two decoded surface IDs within the same workspace. -/
theorem BoundedSurfaceDigits.matchesWorkTape_inSpace {α : Type} {enc : α ↪ List Bool}
    {before after : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ}
    (i : Fin k) (write : Option (Option Bool)) (step : SignType)
    (hb : ComputableInSpace before enc encBoundedSurfaceDigits budget)
    (ha : ComputableInSpace after enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace
      (fun x => (before x).matchesWorkTape (after x) k (s x) i.val write step)
      enc encBool budget := by
  have hmove := budget_decideEq
    (boundedWorkHeadMove_inSpace step (BoundedSurfaceDigits.workHead_inSpace i hb hs) hs)
    (budget_optionSome (BoundedSurfaceDigits.workHead_inSpace i ha hs))
  have hafter := boundedWorkTapeWord_inSpace i
    (encBoundedSurfaceDigits_workContents_budget ha) hs hRadius
  cases write with
  | none =>
    have hbefore := boundedWorkTapeWord_inSpace i
      (encBoundedSurfaceDigits_workContents_budget hb) hs hRadius
    exact budget_boolAnd hmove (budget_natEq hbefore hafter)
  | some value =>
    have hwrite := BoundedSurfaceDigits.writtenWorkTapeWord_inSpace i hb hs hRadius
      (budget_const (symbolCode value))
    exact budget_boolAnd hmove (budget_natEq hwrite hafter)

/-- Test all work-tape components of a fixed action within the same workspace. -/
private theorem BoundedSurfaceDigits.matchesWorkTapes_inSpace {α : Type} {enc : α ↪ List Bool}
    {before after : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ}
    (action : Fin k → Option (Option Bool) × SignType)
    (hb : ComputableInSpace before enc encBoundedSurfaceDigits budget)
    (ha : ComputableInSpace after enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => (before x).matchesWorkTapes (after x) (s x) action)
      enc encBool budget := by
  have h := budget_listAll (List.ofFn fun i : Fin k => i) fun i =>
    BoundedSurfaceDigits.matchesWorkTape_inSpace i (action i).1 (action i).2 hb ha hs hRadius
  exact h.of_enc_eq fun x => by
    simp only [BoundedSurfaceDigits.matchesWorkTapes, List.map_ofFn, Function.comp_def]

/-- Check a fixed transition's required observation within the supplied workspace. -/
theorem BoundedSurfaceDigits.matchesObservation_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k mStack mState : ℕ}
    {StackSym State : Type*} (state : State) (top : Option StackSym)
    (work : Fin k → Option Bool) (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (hd : ComputableInSpace d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => (d x).matchesObservation (s x) state top work eStack eState)
      enc encBool budget := by
  have hstate := budget_natEq (encBoundedSurfaceDigits_state_budget hd)
    (budget_const (optionEquivFin eState (some state)).val)
  have htop := budget_natEq (encBoundedSurfaceDigits_top_budget hd)
    (budget_const (optionEquivFin eStack top).val)
  have hwork := budget_listAll (List.ofFn fun i : Fin k => i) fun i =>
    budget_natEq (BoundedSurfaceDigits.workSymbol_inSpace i hd hs hRadius)
      (budget_const (symbolCode (work i)))
  refine (budget_boolAnd (budget_boolAnd hstate htop) hwork).of_enc_eq fun x => ?_
  simp only [BoundedSurfaceDigits.matchesObservation, List.map_ofFn, Function.comp_def]

/-- Test a fixed tape action and destination stack top within the same workspace budget. -/
theorem BoundedSurfaceDigits.matchesTapeAction_inSpace {α : Type} {enc : α ↪ List Bool}
    {before after : α → BoundedSurfaceDigits} {n s budget : α → ℕ}
    {k mStack mState : ℕ} {StackSym State : Type*}
    (act : Turing.Action k Bool State) (newTop : Option StackSym)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (hb : ComputableInSpace before enc encBoundedSurfaceDigits budget)
    (ha : ComputableInSpace after enc encBoundedSurfaceDigits budget)
    (hn : ComputableInSpace n enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace
      (fun x => (before x).matchesTapeAction (after x) (n x) (s x) act newTop eStack eState)
      enc encBool budget := by
  have hpos := budget_natEq (encBoundedSurfaceDigits_inputPos_budget ha)
    (inputMove_budget act.inputTape hn
      (encBoundedSurfaceDigits_inputPos_budget hb))
  have hout := budget_natEq (encBoundedSurfaceDigits_output_budget ha)
    (outputStep_budget act.output
      (encBoundedSurfaceDigits_output_budget hb))
  have hstate := budget_natEq (encBoundedSurfaceDigits_state_budget ha)
    (budget_const (optionEquivFin eState act.state).val)
  have htop := budget_natEq (encBoundedSurfaceDigits_top_budget ha)
    (budget_const (optionEquivFin eStack newTop).val)
  exact budget_boolAnd
    (budget_boolAnd (budget_boolAnd (budget_boolAnd hpos hstate) htop) hout)
    (BoundedSurfaceDigits.matchesWorkTapes_inSpace act.workTapes hb ha hs hRadius)

section TransitionQueries

variable {k mStack mState : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

/-- One entry in the fixed transition table of a binary auxiliary pushdown automaton. -/
private structure SurfaceInstruction (k : ℕ) (StackSym State : Type) where
  /-- The state before taking the action. -/
  state : State
  /-- The input symbol required by the action. -/
  input : Option Bool
  /-- The symbols required under the work heads. -/
  work : Fin k → Option Bool
  /-- The required top of the stack. -/
  top : Option StackSym
  /-- The machine action. -/
  action : AuxPDA.Action k Bool StackSym State

private noncomputable instance : Fintype (SurfaceInstruction k StackSym State) :=
  Fintype.ofEquiv
    (State × Option Bool × (Fin k → Option Bool) × Option StackSym ×
      AuxPDA.Action k Bool StackSym State)
    { toFun := fun ⟨q, input, work, top, action⟩ => ⟨q, input, work, top, action⟩
      invFun := fun t => ⟨t.state, t.input, t.work, t.top, t.action⟩
      left_inv := by rintro ⟨q, input, work, top, action⟩; rfl
      right_inv := fun _ => rfl }

private noncomputable def instructions (M : AuxPDA k Bool StackSym State)
    (op : StackOp StackSym) (top : Option StackSym) :
    List (SurfaceInstruction k StackSym State) := by
  classical
  exact (Finset.univ.filter fun t => t.action.stackOp = op ∧ t.top = top ∧
    M.Tr t.state t.input t.work t.top t.action).toList

private theorem mem_instructions {M : AuxPDA k Bool StackSym State}
    {t : SurfaceInstruction k StackSym State} {op : StackOp StackSym} {top : Option StackSym} :
    t ∈ instructions M op top ↔
      t.action.stackOp = op ∧ t.top = top ∧ M.Tr t.state t.input t.work t.top t.action := by
  classical
  simp [instructions]

variable (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)

private noncomputable def transitionWithSymbol (M : AuxPDA k Bool StackSym State)
    (n s : ℕ) (before after : BoundedSurfaceDigits) (symbol : Option Bool)
    (op : StackOp StackSym) (oldTop newTop : Option StackSym) : Bool :=
  (instructions M op oldTop).any fun t =>
    decide (symbol = t.input) &&
      before.matchesObservation s t.state t.top t.work eStack eState &&
      before.matchesTapeAction after n s t.action.tape newTop eStack eState

private theorem transitionWithSymbol_eq_true {M : AuxPDA k Bool StackSym State}
    {input : List Bool} {s : ℕ} (before after : BoundedSurfaceCfg k StackSym State input s)
    (op : StackOp StackSym) (oldTop newTop : Option StackSym) :
    transitionWithSymbol eStack eState M input.length s (before.digits eStack eState)
      (after.digits eStack eState) before.inputSymbol op oldTop newTop = true ↔
    before.topSym = oldTop ∧ ∃ q act, before.state = some q ∧
      M.Tr q before.inputSymbol before.workTapeSymbols oldTop act ∧ act.stackOp = op ∧
      applyBoundedTapes? act.tape before newTop = some after := by
  simp only [transitionWithSymbol, List.any_eq_true, mem_instructions, Bool.and_eq_true,
    decide_eq_true_eq, BoundedSurfaceCfg.digits_matchesObservation,
    BoundedSurfaceCfg.digits_matchesTapeAction]
  constructor
  · rintro ⟨t, ⟨hop, htop, htr⟩, ⟨hin, hstate, hbefore, hwork⟩, haction⟩
    exact ⟨hbefore.trans htop, t.state, t.action, hstate,
      hin ▸ hwork ▸ htop ▸ htr, hop, haction⟩
  · rintro ⟨htop, q, act, hstate, htr, hop, haction⟩
    exact ⟨⟨q, before.inputSymbol, before.workTapeSymbols, oldTop, act⟩,
      ⟨hop, rfl, htr⟩, ⟨rfl, hstate, htop, rfl⟩, haction⟩

private theorem transitionWithSymbol_inSpace {α : Type} {enc : α ↪ List Bool}
    {before after : α → BoundedSurfaceDigits} {symbol : α → Option Bool} {n s budget : α → ℕ}
    (M : AuxPDA k Bool StackSym State) (op : StackOp StackSym) (oldTop newTop : Option StackSym)
    (hb : ComputableInSpace before enc encBoundedSurfaceDigits budget)
    (ha : ComputableInSpace after enc encBoundedSurfaceDigits budget)
    (hSymbol : ComputableInSpace symbol enc (encOption encBool) budget)
    (hn : ComputableInSpace n enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x =>
      transitionWithSymbol eStack eState M (n x) (s x) (before x) (after x)
        (symbol x) op oldTop newTop) enc encBool budget :=
  budget_listAny (instructions M op oldTop) fun t =>
    budget_boolAnd
      (budget_boolAnd (budget_decideEq hSymbol (budget_const t.input))
        (BoundedSurfaceDigits.matchesObservation_inSpace t.state t.top t.work eStack eState
          hb hs hRadius))
      (BoundedSurfaceDigits.matchesTapeAction_inSpace t.action.tape newTop eStack eState
        hb ha hn hs hRadius)

/-- Test a stay edge between numbered surfaces using the symbol read at the source input head. -/
noncomputable def boundedStayWithSymbol (M : AuxPDA k Bool StackSym State)
    (n s u v : ℕ) (symbol : Option Bool) : Bool :=
  let before := boundedSurfaceDigits mStack mState k s u
  let after := boundedSurfaceDigits mStack mState k s v
  (decide (before.state = 0) && decide (v = u)) ||
    (Finset.univ.toList : List (Option StackSym)).any fun top =>
      transitionWithSymbol eStack eState M n s before after symbol .stay top top

/-- The query recognizes exactly a stay edge, including the halted self-loop. -/
theorem boundedStayWithSymbol_eq_true (M : AuxPDA k Bool StackSym State)
    {input : List Bool} {s : ℕ} (u v : BoundedSurfaceCfg k StackSym State input s) :
    boundedStayWithSymbol eStack eState M input.length s
      (boundedSurfaceEquivFin eStack eState input s u).val
      (boundedSurfaceEquivFin eStack eState input s v).val u.inputSymbol = true ↔
      M.BoundedStayStep u v := by
  simp only [boundedStayWithSymbol, boundedSurfaceDigits_equivFin, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, BoundedSurfaceCfg.digits_state_eq_zero,
    Fin.val_inj, Equiv.apply_eq_iff_eq,
    List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
    transitionWithSymbol_eq_true, boundedStayStep_iff]
  refine or_congr_right ⟨?_, fun h => ⟨u.topSym, rfl, h⟩⟩
  rintro ⟨_, rfl, h⟩
  exact h

/-- Test a matched push-pop edge using the symbols read at the push and pop source heads. -/
noncomputable def boundedPushPopWithSymbols (M : AuxPDA k Bool StackSym State)
    (n s u u' v' v : ℕ) (pushSymbol popSymbol : Option Bool) : Bool :=
  let beforePush := boundedSurfaceDigits mStack mState k s u
  let afterPush := boundedSurfaceDigits mStack mState k s u'
  let beforePop := boundedSurfaceDigits mStack mState k s v'
  let afterPop := boundedSurfaceDigits mStack mState k s v
  (Finset.univ.toList : List (Option StackSym × StackSym)).any fun frame =>
    transitionWithSymbol eStack eState M n s beforePush afterPush pushSymbol
      (.push frame.2) frame.1 (some frame.2) &&
    transitionWithSymbol eStack eState M n s beforePop afterPop popSymbol
      .pop (some frame.2) frame.1

/-- The push and pop use the same pushed symbol and restore the original top of the stack. -/
theorem boundedPushPopWithSymbols_eq_true (M : AuxPDA k Bool StackSym State)
    {input : List Bool} {s : ℕ} (u u' v' v : BoundedSurfaceCfg k StackSym State input s) :
    boundedPushPopWithSymbols eStack eState M input.length s
      (boundedSurfaceEquivFin eStack eState input s u).val
      (boundedSurfaceEquivFin eStack eState input s u').val
      (boundedSurfaceEquivFin eStack eState input s v').val
      (boundedSurfaceEquivFin eStack eState input s v).val
      u.inputSymbol v'.inputSymbol = true ↔ M.BoundedPushPopStep u u' v' v := by
  simp only [boundedPushPopWithSymbols, boundedSurfaceDigits_equivFin, List.any_eq_true,
    Finset.mem_toList, Finset.mem_univ, true_and, Bool.and_eq_true,
    transitionWithSymbol_eq_true, BoundedPushPopStep, boundedPushStep_iff, boundedPopStep_iff]
  constructor
  · rintro ⟨⟨top, γ⟩, ⟨htop, hpush⟩, hpop⟩
    change u.topSym = top at htop
    subst top
    exact ⟨γ, hpush, hpop⟩
  · rintro ⟨γ, hpush, hpop⟩
    exact ⟨(u.topSym, γ), ⟨rfl, hpush⟩, hpop⟩

/-- The numbered stay-edge query preserves the common budget of the indices and input symbol. -/
theorem boundedStayWithSymbol_inSpace {α : Type} {enc : α ↪ List Bool}
    {n s u v budget : α → ℕ} {symbol : α → Option Bool} (M : AuxPDA k Bool StackSym State)
    (hn : ComputableInSpace n enc encNat budget) (hs : ComputableInSpace s enc encNat budget)
    (hRadius : s ≼ budget)
    (hu : ComputableInSpace u enc encNat budget) (hv : ComputableInSpace v enc encNat budget)
    (hSymbol : ComputableInSpace symbol enc (encOption encBool) budget) :
    ComputableInSpace (fun x =>
      boundedStayWithSymbol eStack eState M (n x) (s x) (u x) (v x) (symbol x))
      enc encBool budget := by
  have hb := boundedSurfaceDigits_inSpace mStack mState k hu hs hRadius
  have ha := boundedSurfaceDigits_inSpace mStack mState k hv hs hRadius
  have hhalt := budget_boolAnd (budget_natIsZero (encBoundedSurfaceDigits_state_budget hb))
    (budget_natEq hv hu)
  have hsteps := budget_listAny (Finset.univ.toList : List (Option StackSym)) fun top =>
    transitionWithSymbol_inSpace eStack eState M .stay top top hb ha hSymbol hn hs hRadius
  exact budget_boolOr hhalt hsteps

/-- Both halves of the numbered push-pop query preserve the common workspace budget. -/
theorem boundedPushPopWithSymbols_inSpace {α : Type} {enc : α ↪ List Bool}
    {n s u u' v' v budget : α → ℕ} {pushSymbol popSymbol : α → Option Bool}
    (M : AuxPDA k Bool StackSym State)
    (hn : ComputableInSpace n enc encNat budget) (hs : ComputableInSpace s enc encNat budget)
    (hRadius : s ≼ budget)
    (hu : ComputableInSpace u enc encNat budget) (hu' : ComputableInSpace u' enc encNat budget)
    (hv' : ComputableInSpace v' enc encNat budget) (hv : ComputableInSpace v enc encNat budget)
    (hPush : ComputableInSpace pushSymbol enc (encOption encBool) budget)
    (hPop : ComputableInSpace popSymbol enc (encOption encBool) budget) :
    ComputableInSpace (fun x =>
      boundedPushPopWithSymbols eStack eState M (n x) (s x) (u x) (u' x) (v' x) (v x)
        (pushSymbol x) (popSymbol x)) enc encBool budget := by
  have hb := boundedSurfaceDigits_inSpace mStack mState k hu hs hRadius
  have hm := boundedSurfaceDigits_inSpace mStack mState k hu' hs hRadius
  have hm' := boundedSurfaceDigits_inSpace mStack mState k hv' hs hRadius
  have ha := boundedSurfaceDigits_inSpace mStack mState k hv hs hRadius
  exact budget_listAny (Finset.univ.toList : List (Option StackSym × StackSym)) fun (top, γ) =>
    budget_boolAnd
      (transitionWithSymbol_inSpace eStack eState M (.push γ) top (some γ)
        hb hm hPush hn hs hRadius)
      (transitionWithSymbol_inSpace eStack eState M .pop (some γ) top
        hm' ha hPop hn hs hRadius)

end TransitionQueries

end Turing.AuxPDA
